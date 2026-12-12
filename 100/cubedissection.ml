(* ========================================================================= *)
(* Impossibility of cube dissection into finitely many smaller cubes of      *)
(* pairwise distinct sizes ("cubing the cube"), originally proved by         *)
(* R. L. Brooks, C. A. B. Smith, A. H. Stone and W. T. Tutte,                *)
(* "The Dissection of Rectangles into Squares",                              *)
(* Duke Mathematical Journal, vol. 7 (1940), pp. 312-340.                    *)
(*                                                                           *)
(* The proof follows the elegant argument presented in J. E. Littlewood,     *)
(* "A Mathematician's Miscellany" (CUP, 1953), revised edition               *)
(* "Littlewood's Miscellany" (ed. B. Bollobas, CUP, 1986), pp. 28-29.        *)
(*                                                                           *)
(* Formalized in HOL Light by Claude Code (Opus 4.6), February 2026.         *)
(* ========================================================================= *)

needs "Multivariate/integration.ml";;

(* ------------------------------------------------------------------------- *)
(* Cube-shaped boxes in R^N (we only really use it for R^3 here)             *)
(* ------------------------------------------------------------------------- *)

let cube = new_definition
 `cube k <=>
     ?a:real^N d. &0 < d /\ k = interval[a,a + d % vec 1]`;;

let CUBE_IMP_NONEMPTY_INTERIOR = Miz3_inline.prove
 (`!k:real^N->bool. cube k ==> ~(interior k = {})`,
  ("@binding:100/cubedissection.ml:25:4:CUBE_IMP_NONEMPTY_INTERIOR:0", {miz|!(k:real^N->bool). (cube k ==> ~(interior k = {}))
proof
  forall k a d.
      &0 < d /\ k = interval [a,a + d % (vec 1 :real^N)]
      ==> (forall i.
               1 <= i /\ i <= dimindex (:N)
               ==> a$i < a$i + d * (vec 1 :real^N)$i) [sufficient2] by (REWRITE_TAC [VEC_COMPONENT] THEN REAL_ARITH_TAC);
  forall (k :real^N->bool) a d.
      &0 < d /\ (k :real^N->bool) = interval [a,a + d % vec 1]
      ==> ~(interval (a,a + d % vec 1) = {}) [sufficient] by SIMP_TAC [INTERVAL_NE_EMPTY; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT], sufficient2;
qed by SIMP_TAC [cube; LEFT_IMP_EXISTS_THM; INTERIOR_INTERVAL], sufficient;
|miz}));;

let CUBE_IMP_NONEMPTY = Miz3_inline.prove
 (`!k:real^N->bool. cube k ==> ~(k = {})`,
  ("@binding:100/cubedissection.ml:31:4:CUBE_IMP_NONEMPTY:0", {miz|!(k:real^N->bool). (cube k ==> ~(k = {})) by MESON_TAC [CUBE_IMP_NONEMPTY_INTERIOR; INTERIOR_EMPTY];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The length of an interval (first component; we only use it for cubes).    *)
(* ------------------------------------------------------------------------- *)

let interval_length = new_definition
 `interval_length (s:real^N->bool) =
        if s = {} then &0
        else interval_upperbound s$1 - interval_lowerbound s$1`;;

let INTERVAL_LENGTH_CUBE = Miz3_inline.prove
 (`!(a:real^N) d. interval_length(interval[a,a + d % vec 1]) = max d (&0)`,
  ("@binding:100/cubedissection.ml:44:4:INTERVAL_LENGTH_CUBE:0", {miz|!(a:real^N) d. (interval_length (interval [a,a + d % vec 1]) = max d (&0))
proof
  let a be real^N;
  let d be real;
  (if exists i. 1 <= i /\ i <= dimindex (:N) /\ a$i + d < a$i
   then &0
   else d) =
  (if d < &0 then &0 else d) [sufficient3]
  proof
    cases;
    suppose d < &0 [case_hyp];
      (if exists i. 1 <= i /\ i <= dimindex (:N) then &0 else d) = &0 [sufficient4] by ASM_MESON_TAC [LE_REFL; DIMINDEX_GE_1], case_hyp;
    qed by ASM_REWRITE_TAC [REAL_ARITH `a + d < a <=> d < &0`], case_hyp, sufficient4;
    suppose ~(d < &0) [case_hyp2];
    qed by ASM_REWRITE_TAC [REAL_ARITH `a + d < a <=> d < &0`], case_hyp2;
  end;
  (if interval [a,a + d % vec 1] = {}
   then &0
   else (a + d % vec 1)$1 - a$1) =
  max d (&0) [sufficient2] by REWRITE_TAC
    [VECTOR_ADD_COMPONENT;
    VECTOR_MUL_COMPONENT;
    VEC_COMPONENT;
    INTERVAL_EQ_EMPTY;
    REAL_ADD_SUB;
    REAL_MUL_RID;
    REAL_ARITH `max d (&0) = if d < &0 then &0 else d`], sufficient3;
  (if interval [a,a + d % vec 1] = {}
   then &0
   else interval_upperbound (interval [a,a + d % vec 1])$1 -
        interval_lowerbound (interval [a,a + d % vec 1])$1) =
  max d (&0) [sufficient] by SIMP_TAC [INTERVAL_UPPERBOUND_NONEMPTY; INTERVAL_LOWERBOUND_NONEMPTY], sufficient2;
qed by REWRITE_TAC [interval_length], sufficient;
|miz}));;

let INTERVAL_LENGTH_CUBE_COMPONENT = Miz3_inline.prove
 (`!(k:real^N->bool) i.
        cube k
        ==> interval_upperbound k$i - interval_lowerbound k$i =
            interval_length k`,
  ("@binding:100/cubedissection.ml:55:4:INTERVAL_LENGTH_CUBE_COMPONENT:0", {miz|!(k :real^N->bool) i.
    cube (k :real^N->bool)
    ==> real_sub (interval_upperbound (k :real^N->bool)$i)
        (interval_lowerbound (k :real^N->bool)$i) =
        interval_length (k :real^N->bool) [1]
proof
  !a d i (k :real^N->bool).
      (k :real^N->bool) = closed_interval [a,vector_add a (d % vec 1)]
      ==> real_lt (real_of_num 0) d
      ==> real_sub (interval_upperbound (k :real^N->bool)$i)
          (interval_lowerbound (k :real^N->bool)$i) =
          interval_length (k :real^N->bool) [2]
  proof
    let a be real^N;
    let d be real;
    let i be num;
    let k be real^N->bool;
    assume (k = closed_interval [a,vector_add a (d % vec 1)]) [3];
    assume real_lt (real_of_num 0) d [4];
    real_sub (real_add (a$i) d) (a$i) = real_sub (real_add (a$1) d) (a$1) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),4,3;
    real_sub (interval_upperbound k$i) (interval_lowerbound k$i) =
    (if ~(k = {})
     then real_sub (interval_upperbound k$1) (interval_lowerbound k$1)
     else (real_of_num 0)) [6] by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC
  [INTERVAL_NE_EMPTY;
  VECTOR_ADD_COMPONENT;
  VECTOR_MUL_COMPONENT;
  VEC_COMPONENT;
  REAL_MUL_RID;
  REAL_LE_ADDR;
  REAL_LT_IMP_LE;
  INTERVAL_LOWERBOUND;
  INTERVAL_UPPERBOUND]),4,3,5;
    real_sub (interval_upperbound k$i) (interval_lowerbound k$i) =
    (if k = {}
     then (real_of_num 0)
     else real_sub (interval_upperbound k$1) (interval_lowerbound k$1)) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [GSYM COND_SWAP]),4,3,6;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [interval_length]),4,3,7;
  !(k :real^N->bool) i.
      (?a d.
           real_lt (real_of_num 0) d /\
           (k :real^N->bool) =
           closed_interval [a,vector_add a (d % vec 1)])
      ==> real_sub (interval_upperbound (k :real^N->bool)$i)
          (interval_lowerbound (k :real^N->bool)$i) =
          interval_length (k :real^N->bool) [8]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [cube]),8;
|miz}));;

let INTERVAL_LENGTH_CUBE_POS = Miz3_inline.prove
 (`!(a:real^N) d. &0 < d ==> interval_length(interval[a, a + d % vec 1]) = d`,
  ("@binding:100/cubedissection.ml:66:4:INTERVAL_LENGTH_CUBE_POS:0", {miz|!(a:real^N) d. (&0 < d ==> interval_length (interval [a,a + d % vec 1]) = d) by (REWRITE_TAC [INTERVAL_LENGTH_CUBE] THEN REAL_ARITH_TAC);
|miz}));;

let VECTOR2_CUBE = Miz3_inline.prove
 (`!c:real^3 s. vector[c$2 + s; c$3 + s]:real^2 =
                vector[c$2; c$3] + s % vec 1`,
  ("@binding:100/cubedissection.ml:70:4:VECTOR2_CUBE:0", {miz|!(c:real^3) s. ((vector :(real)list->real^2) [c$2 + s; c$3 + s] =
(vector :(real)list->real^2) [c$2; c$3] + s % vec 1) by SIMP_TAC
  [CART_EQ;
  DIMINDEX_2;
  FORALL_2;
  VECTOR_ADD_COMPONENT;
  VECTOR_MUL_COMPONENT;
  VEC_COMPONENT;
  VECTOR_2;
  REAL_MUL_RID];
|miz}));;

let CUBE_BOUNDS_TAC =
  ASM_SIMP_TAC[INTERVAL_LOWERBOUND; INTERVAL_UPPERBOUND;
    VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; VEC_COMPONENT;
    REAL_MUL_RID; REAL_LE_ADDR; REAL_LT_IMP_LE];;

let MESON_ASSUME_TAC lemmas tm =
  SUBGOAL_THEN tm ASSUME_TAC THENL [ASM_MESON_TAC lemmas; ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* Dissection of a set into pairwise differently-sized nonempty cubes.       *)
(* ------------------------------------------------------------------------- *)

let cube_dissection = new_definition
 `cube_dissection (d:(real^N->bool)->bool) <=>
        d division_of UNIONS d /\
        (!k. k IN d ==> cube k) /\
        pairwise (\k k'. ~(interval_length k = interval_length k')) d`;;

(* ------------------------------------------------------------------------- *)
(* A point on the boundary of a division element must belong to another.     *)
(* ------------------------------------------------------------------------- *)

let POINT_IN_MULTIPLE_DIVISION_OF_GEN = Miz3_inline.prove
 (`!D a b u v (x:real^N) i.
        D division_of UNIONS D /\
        interval[u,v] IN D /\ x IN interval[u,v] /\
        interval[a,b] SUBSET UNIONS D /\
        interval[u,v] SUBSET interval[a,b] /\
        1 <= i /\ i <= dimindex(:N) /\
        a$i < x$i /\ x$i < b$i /\ (x$i = u$i \/ x$i = v$i)
        ==> ?j'. j' IN D /\ ~(j' = interval[u,v]) /\ x IN j'`,
  ("@binding:100/cubedissection.ml:98:4:POINT_IN_MULTIPLE_DIVISION_OF_GEN:0", {miz|!(D:(real^N->bool)->bool) a b u v x i. (D division_of UNIONS D /\
interval [u,v] IN D /\
x IN interval [u,v] /\
interval [a,b] SUBSET UNIONS D /\
interval [u,v] SUBSET interval [a,b] /\
1 <= i /\
i <= dimindex (:N) /\
a$i < x$i /\
x$i < b$i /\
(x$i = u$i \/ x$i = v$i)
==> (exists j'. j' IN D /\ ~(j' = interval [u,v]) /\ x IN j'))
proof
  let D be (real^N->bool)->bool;
  let a b u v x be real^N;
  let i be num;
  assume D division_of UNIONS D /\
  interval [u,v] IN D /\
  x IN interval [u,v] /\
  interval [a,b] SUBSET UNIONS D /\
  interval [u,v] SUBSET interval [a,b] /\
  1 <= i /\
  i <= dimindex (:N) /\
  a$i < x$i /\
  x$i < b$i /\
  (x$i = u$i \/ x$i = v$i) [hyp];
  D division_of UNIONS D [part] by MESON_TAC, hyp;
  interval [u,v] IN D [part2] by MESON_TAC, hyp;
  (x IN interval [u,v]) [part3] by MESON_TAC, hyp;
  interval [a,b] SUBSET UNIONS D [part4] by MESON_TAC, hyp;
  (interval [u,v] SUBSET interval [a,b]) [part5] by MESON_TAC, hyp;
  1 <= i [part6] by MESON_TAC, hyp;
  i <= dimindex (:N) [part7] by MESON_TAC, hyp;
  a$i < x$i [part8] by MESON_TAC, hyp;
  x$i < b$i [part9] by MESON_TAC, hyp;
  x$i = u$i \/ x$i = v$i [part10] by MESON_TAC, hyp;
  x IN UNIONS (D DELETE interval [u,v]) [first]
  proof
    closed (UNIONS (D DELETE interval [u,v])) /\
    x IN closure (UNIONS (D DELETE interval [u,v])) [sufficient]
    proof
      thus closed (UNIONS (D DELETE interval [u,v]))
      proof
        FINITE (D DELETE interval [u,v]) /\
        (forall t. t IN D DELETE interval [u,v] ==> closed t) [sufficient13] by ASM_MESON_TAC [FINITE_DELETE; IN_DELETE; division_of; CLOSED_INTERVAL], part, part2, part3, part4, part5, part6, part7, part8, part9, part10;
      qed by MATCH_MP_TAC CLOSED_UNIONS, sufficient13;
      thus x IN closure (UNIONS (D DELETE interval [u,v]))
      proof
        UNIONS D DIFF interval [u,v] SUBSET UNIONS (D DELETE interval [u,v]) /\
        x IN closure (UNIONS D DIFF interval [u,v]) [sufficient2]
        proof
          thus UNIONS D DIFF interval [u,v] SUBSET UNIONS (D DELETE interval [u,v]) by SET_TAC [], part, part2, part3, part4, part5, part6, part7, part8, part9, part10;
          thus x IN closure (UNIONS D DIFF interval [u,v])
          proof
            (interval [a,b] DIFF interval [u,v] SUBSET UNIONS D DIFF interval [u,v]) [first2] by SET_TAC, part4;
            interval [a,b] DIFF interval [u,v] SUBSET UNIONS D DIFF interval [u,v]
            ==> x IN closure (UNIONS D DIFF interval [u,v]) [second]
            proof
              (forall i. 1 <= i /\ i <= dimindex (:N) ==> u$i <= x$i /\ x$i <= v$i)
              ==> ((forall i. 1 <= i /\ i <= dimindex (:N) ==> u$i <= v$i)
                   ==> (forall i.
                            1 <= i /\ i <= dimindex (:N) ==> a$i <= u$i /\ v$i <= b$i))
              ==> x IN closure (interval [a,b] DIFF interval [u,v]) [sufficient8]
              proof
                assume forall i. 1 <= i /\ i <= dimindex (:N) ==> u$i <= x$i /\ x$i <= v$i [hyp2];
                forall i. 1 <= i /\ i <= dimindex (:N) ==> u$i <= v$i [first3] by ASM_MESON_TAC [REAL_LE_TRANS], part, part2, part4, part6, part7, part8, part9, part10, hyp2;
                (forall i. 1 <= i /\ i <= dimindex (:N) ==> a$i <= u$i /\ v$i <= b$i)
                ==> x IN closure (interval [a,b] DIFF interval [u,v]) [second2]
                proof
                  assume forall i. 1 <= i /\ i <= dimindex (:N) ==> a$i <= u$i /\ v$i <= b$i [hyp3];
                  forall e.
                      &0 < e
                      ==> (exists y.
                               y IN interval [a,b] DIFF interval [u,v] /\ dist (y,x) < e) [sufficient9]
                  proof
                    let e be real;
                    assume &0 < e [hyp4];
                    now [first4]
                      assume x$i = u$i [hyp5];
                      thus exists y.
                          ((forall i.
                                1 <= i /\ i <= dimindex (:N) ==> a$i <= y$i /\ y$i <= b$i) /\
                           ~(forall i.
                                 1 <= i /\ i <= dimindex (:N) ==> u$i <= y$i /\ y$i <= v$i)) /\
                          dist (y,x) < e
                      proof
                        take ((lambda j. if j = i then max (a$i) (u$i - e / &2) else x$j) :real^N);
                        ((forall i'.
                              1 <= i' /\ i' <= dimindex (:N)
                              ==> a$i' <= (if i' = i then max (a$i) (u$i - e / &2) else x$i') /\
                                  (if i' = i then max (a$i) (u$i - e / &2) else x$i') <= b$i') /\
                         ~(forall i'.
                               1 <= i' /\ i' <= dimindex (:N)
                               ==> u$i' <= (if i' = i then max (a$i) (u$i - e / &2) else x$i') /\
                                   (if i' = i then max (a$i) (u$i - e / &2) else x$i') <= v$i')) /\
                        dist ((lambda j. if j = i then max (a$i) (u$i - e / &2) else x$j),x) <
                        e [sufficient11] by thenl_ CONJ_TAC
                          [thenl_ CONJ_TAC
                             [then_
                                (then_
                                   (then_
                                      (then_
                                         (then_ (then_ (X_GEN_TAC `j:num`) STRIP_TAC)
                                            (REPEAT
                                               (FIRST_X_ASSUM
                                                  ((o) MP_TAC (SPEC `j:num`)))))
                                         (ASM_REWRITE_TAC [])) COND_CASES_TAC) (ASM_REWRITE_TAC []))
                                ASM_REAL_ARITH_TAC;
                             then_
                               (then_ (DISCH_THEN ((o) MP_TAC (SPEC `i:num`)))
                                  (ASM_REWRITE_TAC [])) ASM_REAL_ARITH_TAC];
                          then_
                            (then_
                               (then_
                                  (then_
                                     (then_
                                        (ASM_REWRITE_TAC [dist; NORM_LT_SQUARE; dot; GSYM REAL_POW_2])
                                        (SIMP_TAC [LAMBDA_BETA; VECTOR_SUB_COMPONENT; IN_NUMSEG]))
                                     (REWRITE_TAC [COND_RAND; COND_RATOR; REAL_SUB_REFL]))
                                  (CONV_TAC REAL_RAT_REDUCE_CONV))
                               (ASM_SIMP_TAC [SUM_DELTA; IN_NUMSEG; GSYM REAL_LT_SQUARE_ABS]))
                            ASM_REAL_ARITH_TAC], part, part2, part4, part6, part7, part8, part9, hyp2, hyp3, hyp4, hyp5;
                      qed by SIMP_TAC [LAMBDA_BETA], part, part2, part4, part6, part7, part8, part9, hyp2, hyp3, hyp4, hyp5, sufficient11;
                    end;
                    now [second3]
                      assume x$i = v$i [hyp6];
                      thus exists y.
                          ((forall i.
                                1 <= i /\ i <= dimindex (:N) ==> a$i <= y$i /\ y$i <= b$i) /\
                           ~(forall i.
                                 1 <= i /\ i <= dimindex (:N) ==> u$i <= y$i /\ y$i <= v$i)) /\
                          dist (y,x) < e
                      proof
                        take ((lambda j. if j = i then min (b$i) (v$i + e / &2) else x$j) :real^N);
                        ((forall i'.
                              1 <= i' /\ i' <= dimindex (:N)
                              ==> a$i' <= (if i' = i then min (b$i) (v$i + e / &2) else x$i') /\
                                  (if i' = i then min (b$i) (v$i + e / &2) else x$i') <= b$i') /\
                         ~(forall i'.
                               1 <= i' /\ i' <= dimindex (:N)
                               ==> u$i' <= (if i' = i then min (b$i) (v$i + e / &2) else x$i') /\
                                   (if i' = i then min (b$i) (v$i + e / &2) else x$i') <= v$i')) /\
                        dist ((lambda j. if j = i then min (b$i) (v$i + e / &2) else x$j),x) <
                        e [sufficient12] by thenl_ CONJ_TAC
                          [thenl_ CONJ_TAC
                             [then_
                                (then_
                                   (then_
                                      (then_
                                         (then_ (then_ (X_GEN_TAC `j:num`) STRIP_TAC)
                                            (REPEAT
                                               (FIRST_X_ASSUM
                                                  ((o) MP_TAC (SPEC `j:num`)))))
                                         (ASM_REWRITE_TAC [])) COND_CASES_TAC) (ASM_REWRITE_TAC []))
                                ASM_REAL_ARITH_TAC;
                             then_
                               (then_ (DISCH_THEN ((o) MP_TAC (SPEC `i:num`)))
                                  (ASM_REWRITE_TAC [])) ASM_REAL_ARITH_TAC];
                          then_
                            (then_
                               (then_
                                  (then_
                                     (then_
                                        (ASM_REWRITE_TAC [dist; NORM_LT_SQUARE; dot; GSYM REAL_POW_2])
                                        (SIMP_TAC [LAMBDA_BETA; VECTOR_SUB_COMPONENT; IN_NUMSEG]))
                                     (REWRITE_TAC [COND_RAND; COND_RATOR; REAL_SUB_REFL]))
                                  (CONV_TAC REAL_RAT_REDUCE_CONV))
                               (ASM_SIMP_TAC [SUM_DELTA; IN_NUMSEG; GSYM REAL_LT_SQUARE_ABS]))
                            ASM_REAL_ARITH_TAC], part, part2, part4, part6, part7, part8, part9, hyp2, hyp3, hyp4, hyp6;
                      qed by SIMP_TAC [LAMBDA_BETA], part, part2, part4, part6, part7, part8, part9, hyp2, hyp3, hyp4, hyp6, sufficient12;
                    end;
                    exists y.
                        ((forall i.
                              1 <= i /\ i <= dimindex (:N) ==> a$i <= y$i /\ y$i <= b$i) /\
                         ~(forall i.
                               1 <= i /\ i <= dimindex (:N) ==> u$i <= y$i /\ y$i <= v$i)) /\
                        dist (y,x) < e [sufficient10] by FIRST_X_ASSUM DISJ_CASES_TAC, part, part2, part4, part6, part7, part8, part9, part10, hyp2, hyp3, hyp4, first4, second3;
                  qed by REWRITE_TAC [IN_DIFF; IN_INTERVAL], sufficient10;
                qed by REWRITE_TAC [CLOSURE_APPROACHABLE], sufficient9;
              qed by ANTS_TAC, part, part2, part4, part6, part7, part8, part9, part10, hyp2, first3, second2;
              x IN interval [u,v]
              ==> interval [u,v] SUBSET interval [a,b]
              ==> x IN closure (interval [a,b] DIFF interval [u,v]) [sufficient7] by REWRITE_TAC [SUBSET_INTERVAL; IN_INTERVAL], sufficient8;
              interval [u,v] SUBSET interval [a,b]
              ==> x IN closure (interval [a,b] DIFF interval [u,v]) [sufficient6] by MATCH_MP_TAC, sufficient7, part3;
              x IN closure (interval [a,b] DIFF interval [u,v]) [sufficient5] by MATCH_MP_TAC, sufficient6, part5;
              (forall x.
                   x IN closure (interval [a,b] DIFF interval [u,v])
                   ==> x IN closure (UNIONS D DIFF interval [u,v]))
              ==> x IN closure (UNIONS D DIFF interval [u,v]) [sufficient4] by DISCH_THEN MATCH_MP_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, sufficient5;
              closure (interval [a,b] DIFF interval [u,v]) SUBSET
              closure (UNIONS D DIFF interval [u,v])
              ==> x IN closure (UNIONS D DIFF interval [u,v]) [sufficient3] by REWRITE_TAC [SUBSET], sufficient4;
            qed by DISCH_THEN ((o) MP_TAC (MATCH_MP SUBSET_CLOSURE)), part, part2, part3, part4, part5, part6, part7, part8, part9, part10, sufficient3;
          qed by SUBGOAL_THEN
            `interval[a:real^N,b] DIFF interval[u,v] SUBSET
               UNIONS D DIFF interval[u:real^N,v]`
            MP_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, first2, second;
        end;
      qed by MATCH_MP_TAC
        (MESON [SUBSET_CLOSURE; SUBSET]
           `UNIONS (D:(real^N->bool)->bool) DIFF s SUBSET UNIONS(D DELETE s) /\
          (x:real^N) IN closure(UNIONS D DIFF s)
          ==> x IN closure(UNIONS(D DELETE s))`), sufficient2;
    end;
  qed by MATCH_MP_TAC
    (MESON [CLOSURE_CLOSED]
       `closed (s:real^N->bool) /\ (x:real^N) IN closure s ==> x IN s`), sufficient;
  x IN UNIONS (D DELETE interval [u,v])
  ==> (exists j'. j' IN D /\ ~(j' = interval [u,v]) /\ x IN j') [second4] by (REWRITE_TAC [IN_UNIONS; IN_DELETE] THEN MESON_TAC []), part, part2, part3, part4, part5, part6, part7, part8, part9, part10;
qed by SUBGOAL_THEN `(x:real^N) IN UNIONS(D DELETE interval[u,v])`
  MP_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, first, second4;
|miz}));;

(* Specialized version when D division_of interval[a,b] *)
let POINT_IN_MULTIPLE_DIVISION_OF = Miz3_inline.prove
 (`!D a b u v (x:real^N) i.
        D division_of interval[a,b] /\
        interval[u,v] IN D /\ x IN interval[u,v] /\
        1 <= i /\ i <= dimindex(:N) /\
        a$i < x$i /\ x$i < b$i /\ (x$i = u$i \/ x$i = v$i)
        ==> ?j'. j' IN D /\ ~(j' = interval[u,v]) /\ x IN j'`,
  ("@binding:100/cubedissection.ml:150:4:POINT_IN_MULTIPLE_DIVISION_OF:0", {miz|!(D:(real^N->bool)->bool) a b u v x i. (D division_of interval [a,b] /\
interval [u,v] IN D /\
x IN interval [u,v] /\
1 <= i /\
i <= dimindex (:N) /\
a$i < x$i /\
x$i < b$i /\
(x$i = u$i \/ x$i = v$i)
==> (exists j'. j' IN D /\ ~(j' = interval [u,v]) /\ x IN j'))
proof
  let D be (real^N->bool)->bool;
  let a b u v x be real^N;
  let i be num;
  now [first]
    assume (D division_of interval [a,b]) [hyp];
    assume interval [u,v] IN D [hyp2];
    assume (x IN interval [u,v]) [hyp3];
    assume 1 <= i [hyp4];
    assume i <= dimindex (:N) [hyp5];
    assume a$i < x$i [hyp6];
    assume x$i < b$i [hyp7];
    assume x$i = u$i [hyp8];
    thus exists j'. j' IN D /\ ~(j' = interval [u,v]) /\ x IN j'
    proof
      D division_of UNIONS D /\
      interval [u,v] IN D /\
      x IN interval [u,v] /\
      interval [a,b] SUBSET UNIONS D /\
      interval [u,v] SUBSET interval [a,b] /\
      1 <= i /\
      i <= dimindex (:N) /\
      a$i < x$i /\
      x$i < b$i /\
      (x$i = u$i \/ x$i = v$i) [sufficient2] by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [division_of; SUBSET_REFL]), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8;
      exists a b i.
          D division_of UNIONS D /\
          interval [u,v] IN D /\
          x IN interval [u,v] /\
          interval [a,b] SUBSET UNIONS D /\
          interval [u,v] SUBSET interval [a,b] /\
          1 <= i /\
          i <= dimindex (:N) /\
          a$i < x$i /\
          x$i < b$i /\
          (x$i = u$i \/ x$i = v$i) [sufficient] by MAP_EVERY EXISTS_TAC
        [`a:real^N`; `b:real^N`; `i:num`], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, sufficient2;
    qed by MATCH_MP_TAC POINT_IN_MULTIPLE_DIVISION_OF_GEN, sufficient;
  end;
  now [second]
    assume (D division_of interval [a,b]) [hyp9];
    assume interval [u,v] IN D [hyp10];
    assume (x IN interval [u,v]) [hyp11];
    assume 1 <= i [hyp12];
    assume i <= dimindex (:N) [hyp13];
    assume a$i < x$i [hyp14];
    assume x$i < b$i [hyp15];
    assume x$i = v$i [hyp16];
    thus exists j'. j' IN D /\ ~(j' = interval [u,v]) /\ x IN j'
    proof
      D division_of UNIONS D /\
      interval [u,v] IN D /\
      x IN interval [u,v] /\
      interval [a,b] SUBSET UNIONS D /\
      interval [u,v] SUBSET interval [a,b] /\
      1 <= i /\
      i <= dimindex (:N) /\
      a$i < x$i /\
      x$i < b$i /\
      (x$i = u$i \/ x$i = v$i) [sufficient4] by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [division_of; SUBSET_REFL]), hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16;
      exists a b i.
          D division_of UNIONS D /\
          interval [u,v] IN D /\
          x IN interval [u,v] /\
          interval [a,b] SUBSET UNIONS D /\
          interval [u,v] SUBSET interval [a,b] /\
          1 <= i /\
          i <= dimindex (:N) /\
          a$i < x$i /\
          x$i < b$i /\
          (x$i = u$i \/ x$i = v$i) [sufficient3] by MAP_EVERY EXISTS_TAC
        [`a:real^N`; `b:real^N`; `i:num`], hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, sufficient4;
    qed by MATCH_MP_TAC POINT_IN_MULTIPLE_DIVISION_OF_GEN, sufficient3;
  end;
qed by STRIP_TAC, first, second;
|miz}));;

let CUBE_EXISTS_FORM = Miz3_inline.prove
 (`!D:(real^N->bool)->bool.
        cube_dissection D /\
        (!(x:real^N) e. interval[x,x + e % vec 1] IN D /\
               P(interval[x,x + e % vec 1])
               ==> R x e)
        ==> (?j. j IN D /\ P j) ==> (?(x:real^N) e. R x e)`,
  ("@binding:100/cubedissection.ml:162:4:CUBE_EXISTS_FORM:0", {miz|parameter P be (real^N->bool)->bool;
parameter R be real^N->real->bool;
!D. (cube_dissection D /\
(forall x e.
     interval [x,x + e % vec 1] IN D /\ P (interval [x,x + e % vec 1])
     ==> R x e)
==> (exists j. j IN D /\ P j)
==> (exists x e. R x e))
proof
  let D be (real^N->bool)->bool;
  assume cube_dissection D /\
  (forall x e.
       interval [x,x + e % vec 1] IN D /\ P (interval [x,x + e % vec 1])
       ==> R x e) [hyp];
  cube_dissection D [part] by MESON_TAC, hyp;
  forall x e.
      interval [x,x + e % vec 1] IN D /\ P (interval [x,x + e % vec 1])
      ==> R x e [part2] by MESON_TAC, hyp;
  now [sufficient]
    let j be real^N->bool;
    assume j IN D [hyp2];
    assume P j [hyp3];
    thus exists x e. R x e
    proof
      cube j [first] by ASM_MESON_TAC [cube_dissection], part, part2, hyp2, hyp3;
      cube j ==> (exists x e. R x e) [second]
      proof
        now [sufficient3]
          let xx be real^N;
          let ee be real;
          thus &0 < ee /\ j = interval [xx,xx + ee % vec 1] ==> (exists x e. R x e)
          proof
            assume (&0 < ee /\ j = interval [xx,xx + ee % vec 1]) [hyp4];
            &0 < ee [part3] by MESON_TAC, hyp4;
            (j = interval [xx,xx + ee % vec 1]) [part4] by MESON_TAC, hyp4;
            take xx;
            take ee;
            interval [xx,xx + ee % vec 1] IN D /\ P (interval [xx,xx + ee % vec 1]) [sufficient4] by ASM_MESON_TAC [], part, hyp2, hyp3, part3, part4;
          qed by FIRST_X_ASSUM MATCH_MP_TAC, part, part2, hyp2, hyp3, part3, part4, sufficient4;
        end;
        forall a d.
            &0 < d /\ j = interval [a,a + d % vec 1] ==> (exists x e. R x e) [sufficient2] by MAP_EVERY X_GEN_TAC [`xx:real^N`; `ee:real`], part, part2, hyp2, hyp3, sufficient3;
      qed by REWRITE_TAC [cube; LEFT_IMP_EXISTS_THM], sufficient2;
    qed by SUBGOAL_THEN `cube(j:real^N->bool)` MP_TAC, part, part2, hyp2, hyp3, first, second;
  end;
qed by DISCH_THEN (X_CHOOSE_THEN `j:real^N->bool` STRIP_ASSUME_TAC), part, part2, sufficient;
|miz}));;

let SQUARE_DISSECTION_NONEDGE = Miz3_inline.prove
 (`!D a b j:real^2->bool.
        cube_dissection D /\ UNIONS D = interval[a,b] /\ j IN D /\
        (!j'. j' IN D /\ ~(j' = j)
             ==> interval_length(j) < interval_length j')
        ==> j = interval[a,b] \/ j SUBSET interval(a,b)`,
  ("@binding:100/cubedissection.ml:177:4:SQUARE_DISSECTION_NONEDGE:0", {miz|!D (a :real^2) b j.
    cube_dissection D /\
    UNIONS D = closed_interval [(a :real^2),b] /\
    j IN D /\
    (!j'.
         j' IN D /\ ~(j' = j)
         ==> real_lt (interval_length j) (interval_length j'))
    ==> j = closed_interval [(a :real^2),b] \/
        j SUBSET open_interval ((a :real^2),b) [1]
proof
  !D j (a :real^2) b.
      (!j'.
           j' IN D /\ ~(j' = j)
           ==> real_lt (interval_length j) (interval_length j'))
      ==> j IN D
      ==> UNIONS D = closed_interval [(a :real^2),b]
      ==> cube_dissection D
      ==> j = closed_interval [(a :real^2),b] \/
          j SUBSET open_interval ((a :real^2),b) [2]
  proof
    let D be (real^2->bool)->bool;
    let j be real^2->bool;
    let a b be real^2;
    assume !j'.
               j' IN D /\ ~(j' = j)
               ==> real_lt (interval_length j) (interval_length j') [3];
    assume j IN D [4];
    assume (UNIONS D = closed_interval [a,b]) [5];
    assume cube_dissection D [6];
    cube j [7]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [cube_dissection]),6,5,4,3;
    !u d.
    real_lt (real_of_num 0) d /\
    j = closed_interval [u,vector_add u (d % vec 1)]
    ==> j = closed_interval [a,b] \/ j SUBSET open_interval (a,b) [8]
    proof
      let u be real^2;
      let d be real;
      real_lt (real_of_num 0) d
      ==> (!j'.
               j' IN D /\
               ~(j' = closed_interval [u,vector_add u (d % vec 1)])
               ==> real_lt
                   (interval_length
                   (closed_interval [u,vector_add u (d % vec 1)]))
                   (interval_length j'))
      ==> closed_interval [u,vector_add u (d % vec 1)] IN D
      ==> closed_interval [u,vector_add u (d % vec 1)] =
          closed_interval [a,b] \/
          closed_interval [u,vector_add u (d % vec 1)] SUBSET
          open_interval (a,b) [9]
      proof
        assume real_lt (real_of_num 0) d [10];
        assume !j'.
                   j' IN D /\
                   ~(j' = closed_interval [u,vector_add u (d % vec 1)])
                   ==> real_lt
                       (interval_length
                       (closed_interval [u,vector_add u (d % vec 1)]))
                       (interval_length j') [11];
        assume closed_interval [u,vector_add u (d % vec 1)] IN D [12];
        (!j'.
             j' IN D /\
             ~(j' = closed_interval [u,vector_add u (d % vec 1)])
             ==> real_lt d (interval_length j'))
        ==> closed_interval [u,vector_add u (d % vec 1)] =
            closed_interval [a,b] \/
            closed_interval [u,vector_add u (d % vec 1)] SUBSET
            open_interval (a,b) [13]
        proof
          assume !j'.
                     j' IN D /\
                     ~(j' =
                       closed_interval [u,vector_add u (d % vec 1)])
                     ==> real_lt d (interval_length j') [14];
          ~(closed_interval [u,vector_add u (d % vec 1)] = {}) /\
          ~(closed_interval [a,b] = {}) [15]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [cube_dissection; division_of; SUBSET_EMPTY]),6,5,12,10,14;
          ~(closed_interval [a,b] = {})
          ==> ~(closed_interval [u,vector_add u (d % vec 1)] = {})
          ==> closed_interval [u,vector_add u (d % vec 1)] =
              closed_interval [a,b] \/
              closed_interval [u,vector_add u (d % vec 1)] SUBSET
              open_interval (a,b) [16]
          proof
            assume ~(closed_interval [a,b] = {}) [17];
            assume ~(closed_interval [u,vector_add u (d % vec 1)] = {}) [18];
            (closed_interval [u,vector_add u (d % vec 1)] SUBSET
            closed_interval [a,b]) [19]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [cube_dissection; division_of]),6,5,12,10,14,18,17;
            real_le (u$2) (real_add (u$2) d)
            ==> real_le (u$1) (real_add (u$1) d)
            ==> (real_le (u$1) (real_add (u$1) d) /\
                 real_le (u$2) (real_add (u$2) d)
                 ==> (real_le (a$1) (u$1) /\
                      real_le (real_add (u$1) d) (b$1)) /\
                     real_le (a$2) (u$2) /\
                     real_le (real_add (u$2) d) (b$2))
            ==> (u$1 = a$1 /\ u$2 = a$2) /\
                real_add (u$1) d = b$1 /\
                real_add (u$2) d = b$2 \/
                (real_le (u$1) (real_add (u$1) d) /\
                 real_le (u$2) (real_add (u$2) d)
                 ==> (real_lt (a$1) (u$1) /\
                      real_lt (real_add (u$1) d) (b$1)) /\
                     real_lt (a$2) (u$2) /\
                     real_lt (real_add (u$2) d) (b$2)) [20]
            proof
              assume real_le (u$2) (real_add (u$2) d) [21];
              assume real_le (u$1) (real_add (u$1) d) [22];
              real_le (real_add (u$2) d) (b$2)
              ==> real_le (a$2) (u$2)
              ==> real_le (real_add (u$1) d) (b$1)
              ==> real_le (a$1) (u$1)
              ==> (u$1 = a$1 /\ u$2 = a$2) /\
                  real_add (u$1) d = b$1 /\
                  real_add (u$2) d = b$2 \/
                  ((real_le (a$1) (u$1) /\ ~(a$1 = u$1)) /\
                   real_le (real_add (u$1) d) (b$1) /\
                   ~(real_add (u$1) d = b$1)) /\
                  (real_le (a$2) (u$2) /\ ~(a$2 = u$2)) /\
                  real_le (real_add (u$2) d) (b$2) /\
                  ~(real_add (u$2) d = b$2) [23]
              proof
                assume real_le (real_add (u$2) d) (b$2) [24];
                assume real_le (a$2) (u$2) [25];
                assume real_le (real_add (u$1) d) (b$1) [26];
                assume real_le (a$1) (u$1) [27];
                (D division_of closed_interval [a,b]) [28]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [cube_dissection]),6,5,12,10,14,17,22,21,27,26,25,24;
                (!x i.
                     x IN closed_interval [u,vector_add u (d % vec 1)] /\
                     1 <= i /\
                     i <= 2 /\
                     real_lt (a$i) (x$i) /\
                     real_lt (x$i) (b$i) /\
                     (x$i = u$i \/ x$i = vector_add u (d % vec 1)$i)
                     ==> (?j'.
                              j' IN D /\
                              ~(j' =
                                closed_interval
                                [u,vector_add u (d % vec 1)]) /\
                              x IN j'))
                ==> u$1 = a$1 /\
                    u$2 = a$2 /\
                    real_add (u$1) d = b$1 /\
                    real_add (u$2) d = b$2 \/
                    ~(u$1 = a$1) /\
                    ~(real_add (u$1) d = b$1) /\
                    ~(u$2 = a$2) /\
                    ~(real_add (u$2) d = b$2) [29]
                proof
                  assume !x i.
                             x IN
                             closed_interval
                             [u,vector_add u (d % vec 1)] /\
                             1 <= i /\
                             i <= 2 /\
                             real_lt (a$i) (x$i) /\
                             real_lt (x$i) (b$i) /\
                             (x$i = u$i \/
                              x$i = vector_add u (d % vec 1)$i)
                             ==> (?j'.
                                      j' IN D /\
                                      ~(j' =
                                        closed_interval
                                        [u,vector_add u (d % vec 1)]) /\
                                      x IN j') [30];
                  ~(u$1 = a$1)
                  ==> (?x1 e1.
                           real_lt d e1 /\
                           closed_interval
                           [x1,vector_add x1 (e1 % vec 1)] IN
                           D /\
                           real_le (a$1) (x1$1) /\
                           real_add (x1$1) e1 = u$1 /\
                           real_le (a$2) (x1$2) /\
                           real_le (real_add (x1$2) e1) (b$2) /\
                           vector
                           [u$1;
                            real_add (u$2) (real_div d (real_of_num 2))] IN
                           closed_interval
                           [x1,vector_add x1 (e1 % vec 1)]) [31]
                  proof
                    assume ~(u$1 = a$1) [32];
                    ((vector :(real)list->real^2)
                     [u$1; real_add (u$2) (real_div d (real_of_num 2))] IN
                     closed_interval [u,vector_add u (d % vec 1)] /\
                     1 <= 1 /\
                     1 <= 2 /\
                     real_lt (a$1)
                     ((vector :(real)list->real^2)
                      [u$1; real_add (u$2) (real_div d (real_of_num 2))]$
                      1) /\
                     real_lt
                     ((vector :(real)list->real^2)
                      [u$1; real_add (u$2) (real_div d (real_of_num 2))]$
                      1)
                     (b$1) /\
                     ((vector :(real)list->real^2)
                      [u$1; real_add (u$2) (real_div d (real_of_num 2))]$
                      1 =
                      u$1 \/
                      (vector :(real)list->real^2)
                      [u$1; real_add (u$2) (real_div d (real_of_num 2))]$
                      1 =
                      vector_add u (d % vec 1)$1)
                     ==> (?j'.
                              j' IN D /\
                              ~(j' =
                                closed_interval
                                [u,vector_add u (d % vec 1)]) /\
                              (vector :(real)list->real^2)
                              [u$1;
                               real_add (u$2)
                               (real_div d (real_of_num 2))] IN
                              j'))
                    ==> (?x1 e1.
                             real_lt d e1 /\
                             closed_interval
                             [x1,vector_add x1 (e1 % vec 1)] IN
                             D /\
                             real_le (a$1) (x1$1) /\
                             real_add (x1$1) e1 = u$1 /\
                             real_le (a$2) (x1$2) /\
                             real_le (real_add (x1$2) e1) (b$2) /\
                             (vector :(real)list->real^2)
                             [u$1;
                              real_add (u$2)
                              (real_div d (real_of_num 2))] IN
                             closed_interval
                             [x1,vector_add x1 (e1 % vec 1)]) [33]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (thenl_
  (then_
     (then_
        (then_
           (then_
              (then_
                 (then_
                    (thenl_ ANTS_TAC
                       [then_
                          (then_
                             (REWRITE_TAC
                                [IN_INTERVAL;
                                VECTOR_2;
                                DIMINDEX_2;
                                FORALL_2;
                                VECTOR_ADD_COMPONENT;
                                VECTOR_MUL_COMPONENT;
                                VEC_COMPONENT]) (CONV_TAC NUM_REDUCE_CONV))
                          ASM_REAL_ARITH_TAC;
                       ALL_TAC])
                    (MATCH_MP_TAC
                       (ISPEC (parse_term "D:(real^2->bool)->bool")
                          CUBE_EXISTS_FORM))) (ASM_REWRITE_TAC []))
              (MAP_EVERY X_GEN_TAC
                 [parse_term "x:real^2"; parse_term "e:real"])) STRIP_TAC)
        (ASM_REWRITE_TAC [])) CONJ_TAC)
  [then_
     (then_
        (FIRST_X_ASSUM
           ((o) MP_TAC (SPEC (parse_term "interval[x:real^2,x + e % vec 1]"))))
        (ASM_REWRITE_TAC [INTERVAL_LENGTH_CUBE])) ASM_REAL_ARITH_TAC;
  then_
    (then_
       (then_
          (then_
             (then_
                (then_
                   (then_
                      (then_
                         (FIRST_X_ASSUM
                            ((o) ((o) MP_TAC CONJUNCT1)
                               (REWRITE_RULE [cube_dissection])))
                         (ASM_REWRITE_TAC [division_of; AND_FORALL_THM]))
                      (DISCH_THEN
                         ((o)
                            ((o) MP_TAC
                               (SPEC
                                  (parse_term
                                     "interval[x:real^2,x + e % vec 1]")))
                            CONJUNCT2))) (ASM_REWRITE_TAC []))
                (DISCH_THEN
                   (CONJUNCTS_THEN2 ((o) MP_TAC CONJUNCT1)
                      ((o) MP_TAC
                         (SPEC
                            (parse_term "interval[u:real^2,u + d % vec 1]"))))))
             (ASM_REWRITE_TAC [INTERIOR_INTERVAL; SUBSET_INTERVAL]))
          (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [IN_INTERVAL]))))
       (REWRITE_TAC
          [DISJOINT_INTERVAL;
          DIMINDEX_2;
          FORALL_2;
          IN_INTERVAL;
          MESON []
            (parse_term
               "(?(i:num). 1 <= i /\\ i <= 2 /\\ (P:num->bool) i) <=>\n        ~(!i. 1 <= i /\\ i <= 2 ==> ~P i)");
          VECTOR_ADD_COMPONENT;
          VECTOR_MUL_COMPONENT;
          VECTOR_2;
          VEC_COMPONENT;
          REAL_MUL_RID])) ASM_REAL_ARITH_TAC]),6,5,12,10,14,17,22,21,27,26,25,24,32;
                  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC
     (SPECL
        [parse_term "vector[(u:real^2)$1; u$2 + d / &2]:real^2";
        parse_term "1"]))),6,5,12,10,14,17,22,21,27,26,25,24,30,32,33;
                  ~(u$2 = a$2)
                  ==> (?x2 e2.
                           real_lt d e2 /\
                           closed_interval
                           [x2,vector_add x2 (e2 % vec 1)] IN
                           D /\
                           real_le (a$1) (x2$1) /\
                           real_le (real_add (x2$1) e2) (b$1) /\
                           real_le (a$2) (x2$2) /\
                           real_add (x2$2) e2 = u$2 /\
                           vector
                           [real_add (u$1) (real_div d (real_of_num 2));
                            u$2] IN
                           closed_interval
                           [x2,vector_add x2 (e2 % vec 1)]) [34]
                  proof
                    assume ~(u$2 = a$2) [35];
                    ((vector :(real)list->real^2)
                     [real_add (u$1) (real_div d (real_of_num 2)); u$2] IN
                     closed_interval [u,vector_add u (d % vec 1)] /\
                     1 <= 2 /\
                     2 <= 2 /\
                     real_lt (a$2)
                     ((vector :(real)list->real^2)
                      [real_add (u$1) (real_div d (real_of_num 2)); u$2]$
                      2) /\
                     real_lt
                     ((vector :(real)list->real^2)
                      [real_add (u$1) (real_div d (real_of_num 2)); u$2]$
                      2)
                     (b$2) /\
                     ((vector :(real)list->real^2)
                      [real_add (u$1) (real_div d (real_of_num 2)); u$2]$
                      2 =
                      u$2 \/
                      (vector :(real)list->real^2)
                      [real_add (u$1) (real_div d (real_of_num 2)); u$2]$
                      2 =
                      vector_add u (d % vec 1)$2)
                     ==> (?j'.
                              j' IN D /\
                              ~(j' =
                                closed_interval
                                [u,vector_add u (d % vec 1)]) /\
                              (vector :(real)list->real^2)
                              [real_add (u$1)
                               (real_div d (real_of_num 2)); u$2] IN
                              j'))
                    ==> (?x2 e2.
                             real_lt d e2 /\
                             closed_interval
                             [x2,vector_add x2 (e2 % vec 1)] IN
                             D /\
                             real_le (a$1) (x2$1) /\
                             real_le (real_add (x2$1) e2) (b$1) /\
                             real_le (a$2) (x2$2) /\
                             real_add (x2$2) e2 = u$2 /\
                             (vector :(real)list->real^2)
                             [real_add (u$1)
                              (real_div d (real_of_num 2)); u$2] IN
                             closed_interval
                             [x2,vector_add x2 (e2 % vec 1)]) [36]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (thenl_
  (then_
     (then_
        (then_
           (then_
              (then_
                 (then_
                    (thenl_ ANTS_TAC
                       [then_
                          (then_
                             (REWRITE_TAC
                                [IN_INTERVAL;
                                VECTOR_2;
                                DIMINDEX_2;
                                FORALL_2;
                                VECTOR_ADD_COMPONENT;
                                VECTOR_MUL_COMPONENT;
                                VEC_COMPONENT]) (CONV_TAC NUM_REDUCE_CONV))
                          ASM_REAL_ARITH_TAC;
                       ALL_TAC])
                    (MATCH_MP_TAC
                       (ISPEC (parse_term "D:(real^2->bool)->bool")
                          CUBE_EXISTS_FORM))) (ASM_REWRITE_TAC []))
              (MAP_EVERY X_GEN_TAC
                 [parse_term "x:real^2"; parse_term "e:real"])) STRIP_TAC)
        (ASM_REWRITE_TAC [])) CONJ_TAC)
  [then_
     (then_
        (FIRST_X_ASSUM
           ((o) MP_TAC (SPEC (parse_term "interval[x:real^2,x + e % vec 1]"))))
        (ASM_REWRITE_TAC [INTERVAL_LENGTH_CUBE])) ASM_REAL_ARITH_TAC;
  then_
    (then_
       (then_
          (then_
             (then_
                (then_
                   (then_
                      (then_
                         (FIRST_X_ASSUM
                            ((o) ((o) MP_TAC CONJUNCT1)
                               (REWRITE_RULE [cube_dissection])))
                         (ASM_REWRITE_TAC [division_of; AND_FORALL_THM]))
                      (DISCH_THEN
                         ((o)
                            ((o) MP_TAC
                               (SPEC
                                  (parse_term
                                     "interval[x:real^2,x + e % vec 1]")))
                            CONJUNCT2))) (ASM_REWRITE_TAC []))
                (DISCH_THEN
                   (CONJUNCTS_THEN2 ((o) MP_TAC CONJUNCT1)
                      ((o) MP_TAC
                         (SPEC
                            (parse_term "interval[u:real^2,u + d % vec 1]"))))))
             (ASM_REWRITE_TAC [INTERIOR_INTERVAL; SUBSET_INTERVAL]))
          (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [IN_INTERVAL]))))
       (REWRITE_TAC
          [DISJOINT_INTERVAL;
          DIMINDEX_2;
          FORALL_2;
          IN_INTERVAL;
          MESON []
            (parse_term
               "(?(i:num). 1 <= i /\\ i <= 2 /\\ (P:num->bool) i) <=>\n        ~(!i. 1 <= i /\\ i <= 2 ==> ~P i)");
          VECTOR_ADD_COMPONENT;
          VECTOR_MUL_COMPONENT;
          VECTOR_2;
          VEC_COMPONENT;
          REAL_MUL_RID])) ASM_REAL_ARITH_TAC]),6,5,12,10,14,17,22,21,27,26,25,24,35;
                  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC
     (SPECL
        [parse_term "vector[(u:real^2)$1 + d / &2; u$2]:real^2";
        parse_term "2"]))),6,5,12,10,14,17,22,21,27,26,25,24,30,35,36;
                  ~(real_add (u$1) d = b$1)
                  ==> (?x3 e3.
                           real_lt d e3 /\
                           closed_interval
                           [x3,vector_add x3 (e3 % vec 1)] IN
                           D /\
                           x3$1 = real_add (u$1) d /\
                           real_le (real_add (x3$1) e3) (b$1) /\
                           real_le (a$2) (x3$2) /\
                           real_le (real_add (x3$2) e3) (b$2) /\
                           vector
                           [real_add (u$1) d;
                            real_add (u$2) (real_div d (real_of_num 2))] IN
                           closed_interval
                           [x3,vector_add x3 (e3 % vec 1)]) [37]
                  proof
                    assume ~(real_add (u$1) d = b$1) [38];
                    ((vector :(real)list->real^2)
                     [real_add (u$1) d;
                      real_add (u$2) (real_div d (real_of_num 2))] IN
                     closed_interval [u,vector_add u (d % vec 1)] /\
                     1 <= 1 /\
                     1 <= 2 /\
                     real_lt (a$1)
                     ((vector :(real)list->real^2)
                      [real_add (u$1) d;
                       real_add (u$2) (real_div d (real_of_num 2))]$
                      1) /\
                     real_lt
                     ((vector :(real)list->real^2)
                      [real_add (u$1) d;
                       real_add (u$2) (real_div d (real_of_num 2))]$
                      1)
                     (b$1) /\
                     ((vector :(real)list->real^2)
                      [real_add (u$1) d;
                       real_add (u$2) (real_div d (real_of_num 2))]$
                      1 =
                      u$1 \/
                      (vector :(real)list->real^2)
                      [real_add (u$1) d;
                       real_add (u$2) (real_div d (real_of_num 2))]$
                      1 =
                      vector_add u (d % vec 1)$1)
                     ==> (?j'.
                              j' IN D /\
                              ~(j' =
                                closed_interval
                                [u,vector_add u (d % vec 1)]) /\
                              (vector :(real)list->real^2)
                              [real_add (u$1) d;
                               real_add (u$2)
                               (real_div d (real_of_num 2))] IN
                              j'))
                    ==> (?x3 e3.
                             real_lt d e3 /\
                             closed_interval
                             [x3,vector_add x3 (e3 % vec 1)] IN
                             D /\
                             x3$1 = real_add (u$1) d /\
                             real_le (real_add (x3$1) e3) (b$1) /\
                             real_le (a$2) (x3$2) /\
                             real_le (real_add (x3$2) e3) (b$2) /\
                             (vector :(real)list->real^2)
                             [real_add (u$1) d;
                              real_add (u$2)
                              (real_div d (real_of_num 2))] IN
                             closed_interval
                             [x3,vector_add x3 (e3 % vec 1)]) [39]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (thenl_
  (then_
     (then_
        (then_
           (then_
              (then_
                 (then_
                    (thenl_ ANTS_TAC
                       [then_
                          (then_
                             (REWRITE_TAC
                                [IN_INTERVAL;
                                VECTOR_2;
                                DIMINDEX_2;
                                FORALL_2;
                                VECTOR_ADD_COMPONENT;
                                VECTOR_MUL_COMPONENT;
                                VEC_COMPONENT]) (CONV_TAC NUM_REDUCE_CONV))
                          ASM_REAL_ARITH_TAC;
                       ALL_TAC])
                    (MATCH_MP_TAC
                       (ISPEC (parse_term "D:(real^2->bool)->bool")
                          CUBE_EXISTS_FORM))) (ASM_REWRITE_TAC []))
              (MAP_EVERY X_GEN_TAC
                 [parse_term "x:real^2"; parse_term "e:real"])) STRIP_TAC)
        (ASM_REWRITE_TAC [])) CONJ_TAC)
  [then_
     (then_
        (FIRST_X_ASSUM
           ((o) MP_TAC (SPEC (parse_term "interval[x:real^2,x + e % vec 1]"))))
        (ASM_REWRITE_TAC [INTERVAL_LENGTH_CUBE])) ASM_REAL_ARITH_TAC;
  then_
    (then_
       (then_
          (then_
             (then_
                (then_
                   (then_
                      (then_
                         (FIRST_X_ASSUM
                            ((o) ((o) MP_TAC CONJUNCT1)
                               (REWRITE_RULE [cube_dissection])))
                         (ASM_REWRITE_TAC [division_of; AND_FORALL_THM]))
                      (DISCH_THEN
                         ((o)
                            ((o) MP_TAC
                               (SPEC
                                  (parse_term
                                     "interval[x:real^2,x + e % vec 1]")))
                            CONJUNCT2))) (ASM_REWRITE_TAC []))
                (DISCH_THEN
                   (CONJUNCTS_THEN2 ((o) MP_TAC CONJUNCT1)
                      ((o) MP_TAC
                         (SPEC
                            (parse_term "interval[u:real^2,u + d % vec 1]"))))))
             (ASM_REWRITE_TAC [INTERIOR_INTERVAL; SUBSET_INTERVAL]))
          (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [IN_INTERVAL]))))
       (REWRITE_TAC
          [DISJOINT_INTERVAL;
          DIMINDEX_2;
          FORALL_2;
          IN_INTERVAL;
          MESON []
            (parse_term
               "(?(i:num). 1 <= i /\\ i <= 2 /\\ (P:num->bool) i) <=>\n        ~(!i. 1 <= i /\\ i <= 2 ==> ~P i)");
          VECTOR_ADD_COMPONENT;
          VECTOR_MUL_COMPONENT;
          VECTOR_2;
          VEC_COMPONENT;
          REAL_MUL_RID])) ASM_REAL_ARITH_TAC]),6,5,12,10,14,17,22,21,27,26,25,24,38;
                  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC
     (SPECL
        [parse_term "vector[(u:real^2)$1 + d; u$2 + d / &2]:real^2";
        parse_term "1"]))),6,5,12,10,14,17,22,21,27,26,25,24,30,38,39;
                  ~(real_add (u$2) d = b$2)
                  ==> (?x4 e4.
                           real_lt d e4 /\
                           closed_interval
                           [x4,vector_add x4 (e4 % vec 1)] IN
                           D /\
                           real_le (a$1) (x4$1) /\
                           real_le (real_add (x4$1) e4) (b$1) /\
                           x4$2 = real_add (u$2) d /\
                           real_le (real_add (x4$2) e4) (b$2) /\
                           vector
                           [real_add (u$1) (real_div d (real_of_num 2));
                            real_add (u$2) d] IN
                           closed_interval
                           [x4,vector_add x4 (e4 % vec 1)]) [40]
                  proof
                    assume ~(real_add (u$2) d = b$2) [41];
                    ((vector :(real)list->real^2)
                     [real_add (u$1) (real_div d (real_of_num 2));
                      real_add (u$2) d] IN
                     closed_interval [u,vector_add u (d % vec 1)] /\
                     1 <= 2 /\
                     2 <= 2 /\
                     real_lt (a$2)
                     ((vector :(real)list->real^2)
                      [real_add (u$1) (real_div d (real_of_num 2));
                       real_add (u$2) d]$
                      2) /\
                     real_lt
                     ((vector :(real)list->real^2)
                      [real_add (u$1) (real_div d (real_of_num 2));
                       real_add (u$2) d]$
                      2)
                     (b$2) /\
                     ((vector :(real)list->real^2)
                      [real_add (u$1) (real_div d (real_of_num 2));
                       real_add (u$2) d]$
                      2 =
                      u$2 \/
                      (vector :(real)list->real^2)
                      [real_add (u$1) (real_div d (real_of_num 2));
                       real_add (u$2) d]$
                      2 =
                      vector_add u (d % vec 1)$2)
                     ==> (?j'.
                              j' IN D /\
                              ~(j' =
                                closed_interval
                                [u,vector_add u (d % vec 1)]) /\
                              (vector :(real)list->real^2)
                              [real_add (u$1)
                               (real_div d (real_of_num 2));
                               real_add (u$2) d] IN
                              j'))
                    ==> (?x4 e4.
                             real_lt d e4 /\
                             closed_interval
                             [x4,vector_add x4 (e4 % vec 1)] IN
                             D /\
                             real_le (a$1) (x4$1) /\
                             real_le (real_add (x4$1) e4) (b$1) /\
                             x4$2 = real_add (u$2) d /\
                             real_le (real_add (x4$2) e4) (b$2) /\
                             (vector :(real)list->real^2)
                             [real_add (u$1)
                              (real_div d (real_of_num 2));
                              real_add (u$2) d] IN
                             closed_interval
                             [x4,vector_add x4 (e4 % vec 1)]) [42]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (thenl_
  (then_
     (then_
        (then_
           (then_
              (then_
                 (then_
                    (thenl_ ANTS_TAC
                       [then_
                          (then_
                             (REWRITE_TAC
                                [IN_INTERVAL;
                                VECTOR_2;
                                DIMINDEX_2;
                                FORALL_2;
                                VECTOR_ADD_COMPONENT;
                                VECTOR_MUL_COMPONENT;
                                VEC_COMPONENT]) (CONV_TAC NUM_REDUCE_CONV))
                          ASM_REAL_ARITH_TAC;
                       ALL_TAC])
                    (MATCH_MP_TAC
                       (ISPEC (parse_term "D:(real^2->bool)->bool")
                          CUBE_EXISTS_FORM))) (ASM_REWRITE_TAC []))
              (MAP_EVERY X_GEN_TAC
                 [parse_term "x:real^2"; parse_term "e:real"])) STRIP_TAC)
        (ASM_REWRITE_TAC [])) CONJ_TAC)
  [then_
     (then_
        (FIRST_X_ASSUM
           ((o) MP_TAC (SPEC (parse_term "interval[x:real^2,x + e % vec 1]"))))
        (ASM_REWRITE_TAC [INTERVAL_LENGTH_CUBE])) ASM_REAL_ARITH_TAC;
  then_
    (then_
       (then_
          (then_
             (then_
                (then_
                   (then_
                      (then_
                         (FIRST_X_ASSUM
                            ((o) ((o) MP_TAC CONJUNCT1)
                               (REWRITE_RULE [cube_dissection])))
                         (ASM_REWRITE_TAC [division_of; AND_FORALL_THM]))
                      (DISCH_THEN
                         ((o)
                            ((o) MP_TAC
                               (SPEC
                                  (parse_term
                                     "interval[x:real^2,x + e % vec 1]")))
                            CONJUNCT2))) (ASM_REWRITE_TAC []))
                (DISCH_THEN
                   (CONJUNCTS_THEN2 ((o) MP_TAC CONJUNCT1)
                      ((o) MP_TAC
                         (SPEC
                            (parse_term "interval[u:real^2,u + d % vec 1]"))))))
             (ASM_REWRITE_TAC [INTERIOR_INTERVAL; SUBSET_INTERVAL]))
          (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [IN_INTERVAL]))))
       (REWRITE_TAC
          [DISJOINT_INTERVAL;
          DIMINDEX_2;
          FORALL_2;
          IN_INTERVAL;
          MESON []
            (parse_term
               "(?(i:num). 1 <= i /\\ i <= 2 /\\ (P:num->bool) i) <=>\n        ~(!i. 1 <= i /\\ i <= 2 ==> ~P i)");
          VECTOR_ADD_COMPONENT;
          VECTOR_MUL_COMPONENT;
          VECTOR_2;
          VEC_COMPONENT;
          REAL_MUL_RID])) ASM_REAL_ARITH_TAC]),6,5,12,10,14,17,22,21,27,26,25,24,41;
                  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC
     (SPECL
        [parse_term "vector[(u:real^2)$1 + d / &2; u$2 + d]:real^2";
        parse_term "2"]))),6,5,12,10,14,17,22,21,27,26,25,24,30,41,42;
                  (~(u$1 = a$1)
                   ==> (?x1 e1.
                            real_lt d e1 /\
                            closed_interval
                            [x1,vector_add x1 (e1 % vec 1)] IN
                            D /\
                            real_le (a$1) (x1$1) /\
                            real_add (x1$1) e1 = u$1 /\
                            real_le (a$2) (x1$2) /\
                            real_le (real_add (x1$2) e1) (b$2) /\
                            vector
                            [u$1;
                             real_add (u$2)
                             (real_div d (real_of_num 2))] IN
                            closed_interval
                            [x1,vector_add x1 (e1 % vec 1)])) /\
                  (~(u$2 = a$2)
                   ==> (?x2 e2.
                            real_lt d e2 /\
                            closed_interval
                            [x2,vector_add x2 (e2 % vec 1)] IN
                            D /\
                            real_le (a$1) (x2$1) /\
                            real_le (real_add (x2$1) e2) (b$1) /\
                            real_le (a$2) (x2$2) /\
                            real_add (x2$2) e2 = u$2 /\
                            vector
                            [real_add (u$1)
                             (real_div d (real_of_num 2)); u$2] IN
                            closed_interval
                            [x2,vector_add x2 (e2 % vec 1)])) /\
                  (~(real_add (u$1) d = b$1)
                   ==> (?x3 e3.
                            real_lt d e3 /\
                            closed_interval
                            [x3,vector_add x3 (e3 % vec 1)] IN
                            D /\
                            x3$1 = real_add (u$1) d /\
                            real_le (real_add (x3$1) e3) (b$1) /\
                            real_le (a$2) (x3$2) /\
                            real_le (real_add (x3$2) e3) (b$2) /\
                            vector
                            [real_add (u$1) d;
                             real_add (u$2)
                             (real_div d (real_of_num 2))] IN
                            closed_interval
                            [x3,vector_add x3 (e3 % vec 1)])) /\
                  (~(real_add (u$2) d = b$2)
                   ==> (?x4 e4.
                            real_lt d e4 /\
                            closed_interval
                            [x4,vector_add x4 (e4 % vec 1)] IN
                            D /\
                            real_le (a$1) (x4$1) /\
                            real_le (real_add (x4$1) e4) (b$1) /\
                            x4$2 = real_add (u$2) d /\
                            real_le (real_add (x4$2) e4) (b$2) /\
                            vector
                            [real_add (u$1)
                             (real_div d (real_of_num 2));
                             real_add (u$2) d] IN
                            closed_interval
                            [x4,vector_add x4 (e4 % vec 1)])) [43]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 4 (REPEAT CONJ_TAC),6,5,12,10,14,17,22,21,27,26,25,24,30,31,34,37,40;
                  (((~(u$1 = a$1)
                     ==> (?x1 e1.
                              (((((real_lt d e1 /\
                                   closed_interval
                                   [x1,vector_add x1 (e1 % vec 1)] IN
                                   D) /\
                                  real_le (a$1) (x1$1)) /\
                                 real_add (x1$1) e1 = u$1) /\
                                real_le (a$2) (x1$2)) /\
                               real_le (real_add (x1$2) e1) (b$2)) /\
                              vector
                              [u$1;
                               real_add (u$2)
                               (real_div d (real_of_num 2))] IN
                              closed_interval
                              [x1,vector_add x1 (e1 % vec 1)])) /\
                    (~(u$2 = a$2)
                     ==> (?x2 e2.
                              (((((real_lt d e2 /\
                                   closed_interval
                                   [x2,vector_add x2 (e2 % vec 1)] IN
                                   D) /\
                                  real_le (a$1) (x2$1)) /\
                                 real_le (real_add (x2$1) e2) (b$1)) /\
                                real_le (a$2) (x2$2)) /\
                               real_add (x2$2) e2 = u$2) /\
                              vector
                              [real_add (u$1)
                               (real_div d (real_of_num 2)); u$2] IN
                              closed_interval
                              [x2,vector_add x2 (e2 % vec 1)]))) /\
                   (~(vector_add u (d % vec 1)$1 = b$1)
                    ==> (?x3 e3.
                             (((((real_lt d e3 /\
                                  closed_interval
                                  [x3,vector_add x3 (e3 % vec 1)] IN
                                  D) /\
                                 x3$1 = vector_add u (d % vec 1)$1) /\
                                real_le (real_add (x3$1) e3) (b$1)) /\
                               real_le (a$2) (x3$2)) /\
                              real_le (real_add (x3$2) e3) (b$2)) /\
                             vector
                             [real_add (u$1) d;
                              real_add (u$2)
                              (real_div d (real_of_num 2))] IN
                             closed_interval
                             [x3,vector_add x3 (e3 % vec 1)]))) /\
                  (~(vector_add u (d % vec 1)$2 = b$2)
                   ==> (?x4 e4.
                            (((((real_lt d e4 /\
                                 closed_interval
                                 [x4,vector_add x4 (e4 % vec 1)] IN
                                 D) /\
                                real_le (a$1) (x4$1)) /\
                               real_le (real_add (x4$1) e4) (b$1)) /\
                              x4$2 = vector_add u (d % vec 1)$2) /\
                             real_le (real_add (x4$2) e4) (b$2)) /\
                            vector
                            [real_add (u$1)
                             (real_div d (real_of_num 2));
                             real_add (u$2) d] IN
                            closed_interval
                            [x4,vector_add x4 (e4 % vec 1)])) [44] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [VECTOR_ADD_COMPONENT;
  VECTOR_MUL_COMPONENT;
  GSYM CONJ_ASSOC;
  VEC_COMPONENT;
  REAL_MUL_RID]),6,5,12,10,14,17,22,21,27,26,25,24,30,43;
                  (~(u$1 = a$1)
                   ==> (?x1 e1.
                            real_lt d e1 /\
                            real_lt (real_of_num 0) e1 /\
                            closed_interval
                            [x1,vector_add x1 (e1 % vec 1)] IN
                            D /\
                            real_le (a$1) (x1$1) /\
                            real_add (x1$1) e1 = u$1 /\
                            real_le (a$2) (x1$2) /\
                            real_le (real_add (x1$2) e1) (b$2) /\
                            vector
                            [u$1;
                             real_add (u$2)
                             (real_div d (real_of_num 2))] IN
                            closed_interval
                            [x1,vector_add x1 (e1 % vec 1)])) /\
                  (~(u$2 = a$2)
                   ==> (?x2 e2.
                            real_lt d e2 /\
                            real_lt (real_of_num 0) e2 /\
                            closed_interval
                            [x2,vector_add x2 (e2 % vec 1)] IN
                            D /\
                            real_le (a$1) (x2$1) /\
                            real_le (real_add (x2$1) e2) (b$1) /\
                            real_le (a$2) (x2$2) /\
                            real_add (x2$2) e2 = u$2 /\
                            vector
                            [real_add (u$1)
                             (real_div d (real_of_num 2)); u$2] IN
                            closed_interval
                            [x2,vector_add x2 (e2 % vec 1)])) /\
                  (~(vector_add u (d % vec 1)$1 = b$1)
                   ==> (?x3 e3.
                            real_lt d e3 /\
                            real_lt (real_of_num 0) e3 /\
                            closed_interval
                            [x3,vector_add x3 (e3 % vec 1)] IN
                            D /\
                            x3$1 = vector_add u (d % vec 1)$1 /\
                            real_le (real_add (x3$1) e3) (b$1) /\
                            real_le (a$2) (x3$2) /\
                            real_le (real_add (x3$2) e3) (b$2) /\
                            vector
                            [real_add (u$1) d;
                             real_add (u$2)
                             (real_div d (real_of_num 2))] IN
                            closed_interval
                            [x3,vector_add x3 (e3 % vec 1)])) /\
                  (~(vector_add u (d % vec 1)$2 = b$2)
                   ==> (?x4 e4.
                            real_lt d e4 /\
                            real_lt (real_of_num 0) e4 /\
                            closed_interval
                            [x4,vector_add x4 (e4 % vec 1)] IN
                            D /\
                            real_le (a$1) (x4$1) /\
                            real_le (real_add (x4$1) e4) (b$1) /\
                            x4$2 = vector_add u (d % vec 1)$2 /\
                            real_le (real_add (x4$2) e4) (b$2) /\
                            vector
                            [real_add (u$1)
                             (real_div d (real_of_num 2));
                             real_add (u$2) d] IN
                            closed_interval
                            [x4,vector_add x4 (e4 % vec 1)])) [45]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [CONJ_ASSOC;
  REAL_ARITH (parse_term "&0 < d ==> (d < e /\\ &0 < e <=> d < e)")]),6,5,12,10,14,17,22,21,27,26,25,24,30,44;
                  real_add (u$2) d = b$2
                  ==> u$2 = a$2
                  ==> real_add (u$1) d = b$1
                  ==> u$1 = a$1
                  ==> (~(u$1 = a$1)
                       ==> (?x1 e1.
                                real_lt d e1 /\
                                real_lt (real_of_num 0) e1 /\
                                closed_interval
                                [x1,vector_add x1 (e1 % vec 1)] IN
                                D /\
                                real_le (a$1) (x1$1) /\
                                real_add (x1$1) e1 = u$1 /\
                                real_le (a$2) (x1$2) /\
                                real_le (real_add (x1$2) e1) (b$2) /\
                                (real_le (x1$1) (u$1) /\
                                 real_le (u$1) (real_add (x1$1) e1)) /\
                                real_le (x1$2)
                                (real_add (u$2)
                                (real_div d (real_of_num 2))) /\
                                real_le
                                (real_add (u$2)
                                (real_div d (real_of_num 2)))
                                (real_add (x1$2) e1))) /\
                      (~(u$2 = a$2)
                       ==> (?x2 e2.
                                real_lt d e2 /\
                                real_lt (real_of_num 0) e2 /\
                                closed_interval
                                [x2,vector_add x2 (e2 % vec 1)] IN
                                D /\
                                real_le (a$1) (x2$1) /\
                                real_le (real_add (x2$1) e2) (b$1) /\
                                real_le (a$2) (x2$2) /\
                                real_add (x2$2) e2 = u$2 /\
                                (real_le (x2$1)
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2))) /\
                                 real_le
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2)))
                                 (real_add (x2$1) e2)) /\
                                real_le (x2$2) (u$2) /\
                                real_le (u$2) (real_add (x2$2) e2))) /\
                      (~(real_add (u$1) d = b$1)
                       ==> (?x3 e3.
                                real_lt d e3 /\
                                real_lt (real_of_num 0) e3 /\
                                closed_interval
                                [x3,vector_add x3 (e3 % vec 1)] IN
                                D /\
                                x3$1 = real_add (u$1) d /\
                                real_le (real_add (x3$1) e3) (b$1) /\
                                real_le (a$2) (x3$2) /\
                                real_le (real_add (x3$2) e3) (b$2) /\
                                (real_le (x3$1) (real_add (u$1) d) /\
                                 real_le (real_add (u$1) d)
                                 (real_add (x3$1) e3)) /\
                                real_le (x3$2)
                                (real_add (u$2)
                                (real_div d (real_of_num 2))) /\
                                real_le
                                (real_add (u$2)
                                (real_div d (real_of_num 2)))
                                (real_add (x3$2) e3))) /\
                      (~(real_add (u$2) d = b$2)
                       ==> (?x4 e4.
                                real_lt d e4 /\
                                real_lt (real_of_num 0) e4 /\
                                closed_interval
                                [x4,vector_add x4 (e4 % vec 1)] IN
                                D /\
                                real_le (a$1) (x4$1) /\
                                real_le (real_add (x4$1) e4) (b$1) /\
                                x4$2 = real_add (u$2) d /\
                                real_le (real_add (x4$2) e4) (b$2) /\
                                (real_le (x4$1)
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2))) /\
                                 real_le
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2)))
                                 (real_add (x4$1) e4)) /\
                                real_le (x4$2) (real_add (u$2) d) /\
                                real_le (real_add (u$2) d)
                                (real_add (x4$2) e4)))
                  ==> u$1 = a$1 /\
                      u$2 = a$2 /\
                      real_add (u$1) d = b$1 /\
                      real_add (u$2) d = b$2 \/
                      ~(u$1 = a$1) /\
                      ~(real_add (u$1) d = b$1) /\
                      ~(u$2 = a$2) /\
                      ~(real_add (u$2) d = b$2) [46]
                  proof
                    assume real_add (u$2) d = b$2 [47];
                    assume u$2 = a$2 [48];
                    assume real_add (u$1) d = b$1 [49];
                    assume u$1 = a$1 [50];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,12,10,14,17,22,21,27,26,25,24,30,50,49,48,47;
                  ~(real_add (u$2) d = b$2)
                  ==> u$2 = a$2
                  ==> real_add (u$1) d = b$1
                  ==> u$1 = a$1
                  ==> (~(u$1 = a$1)
                       ==> (?x1 e1.
                                real_lt d e1 /\
                                real_lt (real_of_num 0) e1 /\
                                closed_interval
                                [x1,vector_add x1 (e1 % vec 1)] IN
                                D /\
                                real_le (a$1) (x1$1) /\
                                real_add (x1$1) e1 = u$1 /\
                                real_le (a$2) (x1$2) /\
                                real_le (real_add (x1$2) e1) (b$2) /\
                                (real_le (x1$1) (u$1) /\
                                 real_le (u$1) (real_add (x1$1) e1)) /\
                                real_le (x1$2)
                                (real_add (u$2)
                                (real_div d (real_of_num 2))) /\
                                real_le
                                (real_add (u$2)
                                (real_div d (real_of_num 2)))
                                (real_add (x1$2) e1))) /\
                      (~(u$2 = a$2)
                       ==> (?x2 e2.
                                real_lt d e2 /\
                                real_lt (real_of_num 0) e2 /\
                                closed_interval
                                [x2,vector_add x2 (e2 % vec 1)] IN
                                D /\
                                real_le (a$1) (x2$1) /\
                                real_le (real_add (x2$1) e2) (b$1) /\
                                real_le (a$2) (x2$2) /\
                                real_add (x2$2) e2 = u$2 /\
                                (real_le (x2$1)
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2))) /\
                                 real_le
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2)))
                                 (real_add (x2$1) e2)) /\
                                real_le (x2$2) (u$2) /\
                                real_le (u$2) (real_add (x2$2) e2))) /\
                      (~(real_add (u$1) d = b$1)
                       ==> (?x3 e3.
                                real_lt d e3 /\
                                real_lt (real_of_num 0) e3 /\
                                closed_interval
                                [x3,vector_add x3 (e3 % vec 1)] IN
                                D /\
                                x3$1 = real_add (u$1) d /\
                                real_le (real_add (x3$1) e3) (b$1) /\
                                real_le (a$2) (x3$2) /\
                                real_le (real_add (x3$2) e3) (b$2) /\
                                (real_le (x3$1) (real_add (u$1) d) /\
                                 real_le (real_add (u$1) d)
                                 (real_add (x3$1) e3)) /\
                                real_le (x3$2)
                                (real_add (u$2)
                                (real_div d (real_of_num 2))) /\
                                real_le
                                (real_add (u$2)
                                (real_div d (real_of_num 2)))
                                (real_add (x3$2) e3))) /\
                      (~(real_add (u$2) d = b$2)
                       ==> (?x4 e4.
                                real_lt d e4 /\
                                real_lt (real_of_num 0) e4 /\
                                closed_interval
                                [x4,vector_add x4 (e4 % vec 1)] IN
                                D /\
                                real_le (a$1) (x4$1) /\
                                real_le (real_add (x4$1) e4) (b$1) /\
                                x4$2 = real_add (u$2) d /\
                                real_le (real_add (x4$2) e4) (b$2) /\
                                (real_le (x4$1)
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2))) /\
                                 real_le
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2)))
                                 (real_add (x4$1) e4)) /\
                                real_le (x4$2) (real_add (u$2) d) /\
                                real_le (real_add (u$2) d)
                                (real_add (x4$2) e4)))
                  ==> u$1 = a$1 /\
                      u$2 = a$2 /\
                      real_add (u$1) d = b$1 /\
                      real_add (u$2) d = b$2 \/
                      ~(u$1 = a$1) /\
                      ~(real_add (u$1) d = b$1) /\
                      ~(u$2 = a$2) /\
                      ~(real_add (u$2) d = b$2) [51]
                  proof
                    assume ~(real_add (u$2) d = b$2) [52];
                    assume u$2 = a$2 [53];
                    assume real_add (u$1) d = b$1 [54];
                    assume u$1 = a$1 [55];
                    ~(?x4 e4.
                          real_lt d e4 /\
                          real_lt (real_of_num 0) e4 /\
                          closed_interval
                          [x4,vector_add x4 (e4 % vec 1)] IN
                          D /\
                          real_le (a$1) (x4$1) /\
                          real_le (real_add (x4$1) e4) (b$1) /\
                          x4$2 = real_add (a$2) d /\
                          real_le (real_add (x4$2) e4) (b$2) /\
                          (real_le (x4$1)
                           (real_add (a$1)
                           (real_div d (real_of_num 2))) /\
                           real_le
                           (real_add (a$1)
                           (real_div d (real_of_num 2)))
                           (real_add (x4$1) e4)) /\
                          real_le (x4$2) (real_add (a$2) d) /\
                          real_le (real_add (a$2) d)
                          (real_add (x4$2) e4)) [56]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (TRY ASM_REAL_ARITH_TAC),6,5,12,10,14,17,22,21,27,26,25,24,30,55,54,53,52;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,12,10,14,17,22,21,27,26,25,24,30,55,54,53,52,56;
                  real_add (u$2) d = b$2
                  ==> ~(u$2 = a$2)
                  ==> real_add (u$1) d = b$1
                  ==> u$1 = a$1
                  ==> (~(u$1 = a$1)
                       ==> (?x1 e1.
                                real_lt d e1 /\
                                real_lt (real_of_num 0) e1 /\
                                closed_interval
                                [x1,vector_add x1 (e1 % vec 1)] IN
                                D /\
                                real_le (a$1) (x1$1) /\
                                real_add (x1$1) e1 = u$1 /\
                                real_le (a$2) (x1$2) /\
                                real_le (real_add (x1$2) e1) (b$2) /\
                                (real_le (x1$1) (u$1) /\
                                 real_le (u$1) (real_add (x1$1) e1)) /\
                                real_le (x1$2)
                                (real_add (u$2)
                                (real_div d (real_of_num 2))) /\
                                real_le
                                (real_add (u$2)
                                (real_div d (real_of_num 2)))
                                (real_add (x1$2) e1))) /\
                      (~(u$2 = a$2)
                       ==> (?x2 e2.
                                real_lt d e2 /\
                                real_lt (real_of_num 0) e2 /\
                                closed_interval
                                [x2,vector_add x2 (e2 % vec 1)] IN
                                D /\
                                real_le (a$1) (x2$1) /\
                                real_le (real_add (x2$1) e2) (b$1) /\
                                real_le (a$2) (x2$2) /\
                                real_add (x2$2) e2 = u$2 /\
                                (real_le (x2$1)
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2))) /\
                                 real_le
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2)))
                                 (real_add (x2$1) e2)) /\
                                real_le (x2$2) (u$2) /\
                                real_le (u$2) (real_add (x2$2) e2))) /\
                      (~(real_add (u$1) d = b$1)
                       ==> (?x3 e3.
                                real_lt d e3 /\
                                real_lt (real_of_num 0) e3 /\
                                closed_interval
                                [x3,vector_add x3 (e3 % vec 1)] IN
                                D /\
                                x3$1 = real_add (u$1) d /\
                                real_le (real_add (x3$1) e3) (b$1) /\
                                real_le (a$2) (x3$2) /\
                                real_le (real_add (x3$2) e3) (b$2) /\
                                (real_le (x3$1) (real_add (u$1) d) /\
                                 real_le (real_add (u$1) d)
                                 (real_add (x3$1) e3)) /\
                                real_le (x3$2)
                                (real_add (u$2)
                                (real_div d (real_of_num 2))) /\
                                real_le
                                (real_add (u$2)
                                (real_div d (real_of_num 2)))
                                (real_add (x3$2) e3))) /\
                      (~(real_add (u$2) d = b$2)
                       ==> (?x4 e4.
                                real_lt d e4 /\
                                real_lt (real_of_num 0) e4 /\
                                closed_interval
                                [x4,vector_add x4 (e4 % vec 1)] IN
                                D /\
                                real_le (a$1) (x4$1) /\
                                real_le (real_add (x4$1) e4) (b$1) /\
                                x4$2 = real_add (u$2) d /\
                                real_le (real_add (x4$2) e4) (b$2) /\
                                (real_le (x4$1)
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2))) /\
                                 real_le
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2)))
                                 (real_add (x4$1) e4)) /\
                                real_le (x4$2) (real_add (u$2) d) /\
                                real_le (real_add (u$2) d)
                                (real_add (x4$2) e4)))
                  ==> u$1 = a$1 /\
                      u$2 = a$2 /\
                      real_add (u$1) d = b$1 /\
                      real_add (u$2) d = b$2 \/
                      ~(u$1 = a$1) /\
                      ~(real_add (u$1) d = b$1) /\
                      ~(u$2 = a$2) /\
                      ~(real_add (u$2) d = b$2) [57]
                  proof
                    assume real_add (u$2) d = b$2 [58];
                    assume ~(u$2 = a$2) [59];
                    assume real_add (u$1) d = b$1 [60];
                    assume u$1 = a$1 [61];
                    ~(?x2 e2.
                          real_lt d e2 /\
                          real_lt (real_of_num 0) e2 /\
                          closed_interval
                          [x2,vector_add x2 (e2 % vec 1)] IN
                          D /\
                          real_le (a$1) (x2$1) /\
                          real_le (real_add (x2$1) e2) (b$1) /\
                          real_le (a$2) (x2$2) /\
                          real_add (x2$2) e2 = u$2 /\
                          (real_le (x2$1)
                           (real_add (a$1)
                           (real_div d (real_of_num 2))) /\
                           real_le
                           (real_add (a$1)
                           (real_div d (real_of_num 2)))
                           (real_add (x2$1) e2)) /\
                          real_le (x2$2) (u$2) /\
                          real_le (u$2) (real_add (x2$2) e2)) [62]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (TRY ASM_REAL_ARITH_TAC),6,5,12,10,14,17,22,21,27,26,25,24,30,61,60,59,58;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,12,10,14,17,22,21,27,26,25,24,30,61,60,59,58,62;
                  ~(real_add (u$2) d = b$2)
                  ==> ~(u$2 = a$2)
                  ==> real_add (u$1) d = b$1
                  ==> u$1 = a$1
                  ==> (~(u$1 = a$1)
                       ==> (?x1 e1.
                                real_lt d e1 /\
                                real_lt (real_of_num 0) e1 /\
                                closed_interval
                                [x1,vector_add x1 (e1 % vec 1)] IN
                                D /\
                                real_le (a$1) (x1$1) /\
                                real_add (x1$1) e1 = u$1 /\
                                real_le (a$2) (x1$2) /\
                                real_le (real_add (x1$2) e1) (b$2) /\
                                (real_le (x1$1) (u$1) /\
                                 real_le (u$1) (real_add (x1$1) e1)) /\
                                real_le (x1$2)
                                (real_add (u$2)
                                (real_div d (real_of_num 2))) /\
                                real_le
                                (real_add (u$2)
                                (real_div d (real_of_num 2)))
                                (real_add (x1$2) e1))) /\
                      (~(u$2 = a$2)
                       ==> (?x2 e2.
                                real_lt d e2 /\
                                real_lt (real_of_num 0) e2 /\
                                closed_interval
                                [x2,vector_add x2 (e2 % vec 1)] IN
                                D /\
                                real_le (a$1) (x2$1) /\
                                real_le (real_add (x2$1) e2) (b$1) /\
                                real_le (a$2) (x2$2) /\
                                real_add (x2$2) e2 = u$2 /\
                                (real_le (x2$1)
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2))) /\
                                 real_le
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2)))
                                 (real_add (x2$1) e2)) /\
                                real_le (x2$2) (u$2) /\
                                real_le (u$2) (real_add (x2$2) e2))) /\
                      (~(real_add (u$1) d = b$1)
                       ==> (?x3 e3.
                                real_lt d e3 /\
                                real_lt (real_of_num 0) e3 /\
                                closed_interval
                                [x3,vector_add x3 (e3 % vec 1)] IN
                                D /\
                                x3$1 = real_add (u$1) d /\
                                real_le (real_add (x3$1) e3) (b$1) /\
                                real_le (a$2) (x3$2) /\
                                real_le (real_add (x3$2) e3) (b$2) /\
                                (real_le (x3$1) (real_add (u$1) d) /\
                                 real_le (real_add (u$1) d)
                                 (real_add (x3$1) e3)) /\
                                real_le (x3$2)
                                (real_add (u$2)
                                (real_div d (real_of_num 2))) /\
                                real_le
                                (real_add (u$2)
                                (real_div d (real_of_num 2)))
                                (real_add (x3$2) e3))) /\
                      (~(real_add (u$2) d = b$2)
                       ==> (?x4 e4.
                                real_lt d e4 /\
                                real_lt (real_of_num 0) e4 /\
                                closed_interval
                                [x4,vector_add x4 (e4 % vec 1)] IN
                                D /\
                                real_le (a$1) (x4$1) /\
                                real_le (real_add (x4$1) e4) (b$1) /\
                                x4$2 = real_add (u$2) d /\
                                real_le (real_add (x4$2) e4) (b$2) /\
                                (real_le (x4$1)
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2))) /\
                                 real_le
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2)))
                                 (real_add (x4$1) e4)) /\
                                real_le (x4$2) (real_add (u$2) d) /\
                                real_le (real_add (u$2) d)
                                (real_add (x4$2) e4)))
                  ==> u$1 = a$1 /\
                      u$2 = a$2 /\
                      real_add (u$1) d = b$1 /\
                      real_add (u$2) d = b$2 \/
                      ~(u$1 = a$1) /\
                      ~(real_add (u$1) d = b$1) /\
                      ~(u$2 = a$2) /\
                      ~(real_add (u$2) d = b$2) [63]
                  proof
                    assume ~(real_add (u$2) d = b$2) [64];
                    assume ~(u$2 = a$2) [65];
                    assume real_add (u$1) d = b$1 [66];
                    assume u$1 = a$1 [67];
                    ~((?x2 e2.
                           real_lt d e2 /\
                           real_lt (real_of_num 0) e2 /\
                           closed_interval
                           [x2,vector_add x2 (e2 % vec 1)] IN
                           D /\
                           real_le (a$1) (x2$1) /\
                           real_le (real_add (x2$1) e2) (b$1) /\
                           real_le (a$2) (x2$2) /\
                           real_add (x2$2) e2 = u$2 /\
                           (real_le (x2$1)
                            (real_add (a$1)
                            (real_div d (real_of_num 2))) /\
                            real_le
                            (real_add (a$1)
                            (real_div d (real_of_num 2)))
                            (real_add (x2$1) e2)) /\
                           real_le (x2$2) (u$2) /\
                           real_le (u$2) (real_add (x2$2) e2)) /\
                      (?x4 e4.
                           real_lt d e4 /\
                           real_lt (real_of_num 0) e4 /\
                           closed_interval
                           [x4,vector_add x4 (e4 % vec 1)] IN
                           D /\
                           real_le (a$1) (x4$1) /\
                           real_le (real_add (x4$1) e4) (b$1) /\
                           x4$2 = real_add (u$2) d /\
                           real_le (real_add (x4$2) e4) (b$2) /\
                           (real_le (x4$1)
                            (real_add (a$1)
                            (real_div d (real_of_num 2))) /\
                            real_le
                            (real_add (a$1)
                            (real_div d (real_of_num 2)))
                            (real_add (x4$1) e4)) /\
                           real_le (x4$2) (real_add (u$2) d) /\
                           real_le (real_add (u$2) d)
                           (real_add (x4$2) e4))) [68]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (TRY ASM_REAL_ARITH_TAC),6,5,12,10,14,17,22,21,27,26,25,24,30,67,66,65,64;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,12,10,14,17,22,21,27,26,25,24,30,67,66,65,64,68;
                  real_add (u$2) d = b$2
                  ==> u$2 = a$2
                  ==> ~(real_add (u$1) d = b$1)
                  ==> u$1 = a$1
                  ==> (~(u$1 = a$1)
                       ==> (?x1 e1.
                                real_lt d e1 /\
                                real_lt (real_of_num 0) e1 /\
                                closed_interval
                                [x1,vector_add x1 (e1 % vec 1)] IN
                                D /\
                                real_le (a$1) (x1$1) /\
                                real_add (x1$1) e1 = u$1 /\
                                real_le (a$2) (x1$2) /\
                                real_le (real_add (x1$2) e1) (b$2) /\
                                (real_le (x1$1) (u$1) /\
                                 real_le (u$1) (real_add (x1$1) e1)) /\
                                real_le (x1$2)
                                (real_add (u$2)
                                (real_div d (real_of_num 2))) /\
                                real_le
                                (real_add (u$2)
                                (real_div d (real_of_num 2)))
                                (real_add (x1$2) e1))) /\
                      (~(u$2 = a$2)
                       ==> (?x2 e2.
                                real_lt d e2 /\
                                real_lt (real_of_num 0) e2 /\
                                closed_interval
                                [x2,vector_add x2 (e2 % vec 1)] IN
                                D /\
                                real_le (a$1) (x2$1) /\
                                real_le (real_add (x2$1) e2) (b$1) /\
                                real_le (a$2) (x2$2) /\
                                real_add (x2$2) e2 = u$2 /\
                                (real_le (x2$1)
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2))) /\
                                 real_le
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2)))
                                 (real_add (x2$1) e2)) /\
                                real_le (x2$2) (u$2) /\
                                real_le (u$2) (real_add (x2$2) e2))) /\
                      (~(real_add (u$1) d = b$1)
                       ==> (?x3 e3.
                                real_lt d e3 /\
                                real_lt (real_of_num 0) e3 /\
                                closed_interval
                                [x3,vector_add x3 (e3 % vec 1)] IN
                                D /\
                                x3$1 = real_add (u$1) d /\
                                real_le (real_add (x3$1) e3) (b$1) /\
                                real_le (a$2) (x3$2) /\
                                real_le (real_add (x3$2) e3) (b$2) /\
                                (real_le (x3$1) (real_add (u$1) d) /\
                                 real_le (real_add (u$1) d)
                                 (real_add (x3$1) e3)) /\
                                real_le (x3$2)
                                (real_add (u$2)
                                (real_div d (real_of_num 2))) /\
                                real_le
                                (real_add (u$2)
                                (real_div d (real_of_num 2)))
                                (real_add (x3$2) e3))) /\
                      (~(real_add (u$2) d = b$2)
                       ==> (?x4 e4.
                                real_lt d e4 /\
                                real_lt (real_of_num 0) e4 /\
                                closed_interval
                                [x4,vector_add x4 (e4 % vec 1)] IN
                                D /\
                                real_le (a$1) (x4$1) /\
                                real_le (real_add (x4$1) e4) (b$1) /\
                                x4$2 = real_add (u$2) d /\
                                real_le (real_add (x4$2) e4) (b$2) /\
                                (real_le (x4$1)
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2))) /\
                                 real_le
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2)))
                                 (real_add (x4$1) e4)) /\
                                real_le (x4$2) (real_add (u$2) d) /\
                                real_le (real_add (u$2) d)
                                (real_add (x4$2) e4)))
                  ==> u$1 = a$1 /\
                      u$2 = a$2 /\
                      real_add (u$1) d = b$1 /\
                      real_add (u$2) d = b$2 \/
                      ~(u$1 = a$1) /\
                      ~(real_add (u$1) d = b$1) /\
                      ~(u$2 = a$2) /\
                      ~(real_add (u$2) d = b$2) [69]
                  proof
                    assume real_add (u$2) d = b$2 [70];
                    assume u$2 = a$2 [71];
                    assume ~(real_add (u$1) d = b$1) [72];
                    assume u$1 = a$1 [73];
                    ~(?x3 e3.
                          real_lt d e3 /\
                          real_lt (real_of_num 0) e3 /\
                          closed_interval
                          [x3,vector_add x3 (e3 % vec 1)] IN
                          D /\
                          x3$1 = real_add (a$1) d /\
                          real_le (real_add (x3$1) e3) (b$1) /\
                          real_le (a$2) (x3$2) /\
                          real_le (real_add (x3$2) e3) (b$2) /\
                          (real_le (x3$1) (real_add (a$1) d) /\
                           real_le (real_add (a$1) d)
                           (real_add (x3$1) e3)) /\
                          real_le (x3$2)
                          (real_add (a$2) (real_div d (real_of_num 2))) /\
                          real_le
                          (real_add (a$2) (real_div d (real_of_num 2)))
                          (real_add (x3$2) e3)) [74]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (TRY ASM_REAL_ARITH_TAC),6,5,12,10,14,17,22,21,27,26,25,24,30,73,72,71,70;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,12,10,14,17,22,21,27,26,25,24,30,73,72,71,70,74;
                  ~(real_add (u$2) d = b$2)
                  ==> u$2 = a$2
                  ==> ~(real_add (u$1) d = b$1)
                  ==> u$1 = a$1
                  ==> (~(u$1 = a$1)
                       ==> (?x1 e1.
                                real_lt d e1 /\
                                real_lt (real_of_num 0) e1 /\
                                closed_interval
                                [x1,vector_add x1 (e1 % vec 1)] IN
                                D /\
                                real_le (a$1) (x1$1) /\
                                real_add (x1$1) e1 = u$1 /\
                                real_le (a$2) (x1$2) /\
                                real_le (real_add (x1$2) e1) (b$2) /\
                                (real_le (x1$1) (u$1) /\
                                 real_le (u$1) (real_add (x1$1) e1)) /\
                                real_le (x1$2)
                                (real_add (u$2)
                                (real_div d (real_of_num 2))) /\
                                real_le
                                (real_add (u$2)
                                (real_div d (real_of_num 2)))
                                (real_add (x1$2) e1))) /\
                      (~(u$2 = a$2)
                       ==> (?x2 e2.
                                real_lt d e2 /\
                                real_lt (real_of_num 0) e2 /\
                                closed_interval
                                [x2,vector_add x2 (e2 % vec 1)] IN
                                D /\
                                real_le (a$1) (x2$1) /\
                                real_le (real_add (x2$1) e2) (b$1) /\
                                real_le (a$2) (x2$2) /\
                                real_add (x2$2) e2 = u$2 /\
                                (real_le (x2$1)
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2))) /\
                                 real_le
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2)))
                                 (real_add (x2$1) e2)) /\
                                real_le (x2$2) (u$2) /\
                                real_le (u$2) (real_add (x2$2) e2))) /\
                      (~(real_add (u$1) d = b$1)
                       ==> (?x3 e3.
                                real_lt d e3 /\
                                real_lt (real_of_num 0) e3 /\
                                closed_interval
                                [x3,vector_add x3 (e3 % vec 1)] IN
                                D /\
                                x3$1 = real_add (u$1) d /\
                                real_le (real_add (x3$1) e3) (b$1) /\
                                real_le (a$2) (x3$2) /\
                                real_le (real_add (x3$2) e3) (b$2) /\
                                (real_le (x3$1) (real_add (u$1) d) /\
                                 real_le (real_add (u$1) d)
                                 (real_add (x3$1) e3)) /\
                                real_le (x3$2)
                                (real_add (u$2)
                                (real_div d (real_of_num 2))) /\
                                real_le
                                (real_add (u$2)
                                (real_div d (real_of_num 2)))
                                (real_add (x3$2) e3))) /\
                      (~(real_add (u$2) d = b$2)
                       ==> (?x4 e4.
                                real_lt d e4 /\
                                real_lt (real_of_num 0) e4 /\
                                closed_interval
                                [x4,vector_add x4 (e4 % vec 1)] IN
                                D /\
                                real_le (a$1) (x4$1) /\
                                real_le (real_add (x4$1) e4) (b$1) /\
                                x4$2 = real_add (u$2) d /\
                                real_le (real_add (x4$2) e4) (b$2) /\
                                (real_le (x4$1)
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2))) /\
                                 real_le
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2)))
                                 (real_add (x4$1) e4)) /\
                                real_le (x4$2) (real_add (u$2) d) /\
                                real_le (real_add (u$2) d)
                                (real_add (x4$2) e4)))
                  ==> u$1 = a$1 /\
                      u$2 = a$2 /\
                      real_add (u$1) d = b$1 /\
                      real_add (u$2) d = b$2 \/
                      ~(u$1 = a$1) /\
                      ~(real_add (u$1) d = b$1) /\
                      ~(u$2 = a$2) /\
                      ~(real_add (u$2) d = b$2) [75]
                  proof
                    assume ~(real_add (u$2) d = b$2) [76];
                    assume u$2 = a$2 [77];
                    assume ~(real_add (u$1) d = b$1) [78];
                    assume u$1 = a$1 [79];
                    !x4 x3 e4 e3.
                        real_le (real_add (a$2) d) (real_add (x4$2) e4)
                        ==> real_le (x4$2) (real_add (a$2) d)
                        ==> real_le
                            (real_add (a$1)
                            (real_div d (real_of_num 2)))
                            (real_add (x4$1) e4)
                        ==> real_le (x4$1)
                            (real_add (a$1)
                            (real_div d (real_of_num 2)))
                        ==> real_le (real_add (x4$2) e4) (b$2)
                        ==> x4$2 = real_add (a$2) d
                        ==> real_le (real_add (x4$1) e4) (b$1)
                        ==> real_le (a$1) (x4$1)
                        ==> closed_interval
                            [x4,vector_add x4 (e4 % vec 1)] IN
                            D
                        ==> real_lt (real_of_num 0) e4
                        ==> real_lt d e4
                        ==> real_le
                            (real_add (a$2)
                            (real_div d (real_of_num 2)))
                            (real_add (x3$2) e3)
                        ==> real_le (x3$2)
                            (real_add (a$2)
                            (real_div d (real_of_num 2)))
                        ==> real_le (real_add (a$1) d)
                            (real_add (x3$1) e3)
                        ==> real_le (x3$1) (real_add (a$1) d)
                        ==> real_le (real_add (x3$2) e3) (b$2)
                        ==> real_le (a$2) (x3$2)
                        ==> real_le (real_add (x3$1) e3) (b$1)
                        ==> x3$1 = real_add (a$1) d
                        ==> closed_interval
                            [x3,vector_add x3 (e3 % vec 1)] IN
                            D
                        ==> real_lt (real_of_num 0) e3
                        ==> real_lt d e3
                        ==> F [80]
                    proof
                      let x4 x3 be real^2;
                      let e4 e3 be real;
                      assume real_le (real_add (a$2) d)
                             (real_add (x4$2) e4) [81];
                      assume real_le (x4$2) (real_add (a$2) d) [82];
                      assume real_le
                             (real_add (a$1)
                             (real_div d (real_of_num 2)))
                             (real_add (x4$1) e4) [83];
                      assume real_le (x4$1)
                             (real_add (a$1)
                             (real_div d (real_of_num 2))) [84];
                      assume real_le (real_add (x4$2) e4) (b$2) [85];
                      assume x4$2 = real_add (a$2) d [86];
                      assume real_le (real_add (x4$1) e4) (b$1) [87];
                      assume real_le (a$1) (x4$1) [88];
                      assume closed_interval
                             [x4,vector_add x4 (e4 % vec 1)] IN
                             D [89];
                      assume real_lt (real_of_num 0) e4 [90];
                      assume real_lt d e4 [91];
                      assume real_le
                             (real_add (a$2)
                             (real_div d (real_of_num 2)))
                             (real_add (x3$2) e3) [92];
                      assume real_le (x3$2)
                             (real_add (a$2)
                             (real_div d (real_of_num 2))) [93];
                      assume real_le (real_add (a$1) d)
                             (real_add (x3$1) e3) [94];
                      assume real_le (x3$1) (real_add (a$1) d) [95];
                      assume real_le (real_add (x3$2) e3) (b$2) [96];
                      assume real_le (a$2) (x3$2) [97];
                      assume real_le (real_add (x3$1) e3) (b$1) [98];
                      assume x3$1 = real_add (a$1) d [99];
                      assume closed_interval
                             [x3,vector_add x3 (e3 % vec 1)] IN
                             D [100];
                      assume real_lt (real_of_num 0) e3 [101];
                      assume real_lt d e3 [102];
                      ~((real_le (x3$2) (real_add (x3$2) e3) \/
                         real_le (x4$1) (real_add (x4$1) e4)) /\
                        ((~(real_add (a$1) d = x4$1) \/
                          ~(x3$2 = real_add (a$2) d)) \/
                         ~(real_add (real_add (a$1) d) e3 =
                           real_add (x4$1) e4) \/
                         ~(real_add (x3$2) e3 =
                           real_add (real_add (a$2) d) e4))
                        ==> (real_le (real_add (real_add (a$1) d) e3)
                             (x4$1) \/
                             real_le (real_add (x4$1) e4)
                             (real_add (a$1) d)) \/
                            real_le (real_add (x3$2) e3)
                            (real_add (a$2) d) \/
                            real_le (real_add (real_add (a$2) d) e4)
                            (x3$2)) [103]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),6,5,12,10,14,17,22,21,27,26,25,24,30,79,78,77,76,102,101,100,99,98,97,96,95,94,93,92,91,90,89,88,87,86,85,84,83,82,81;
                      ~((real_le (real_add (a$1) d)
                         (real_add (x3$1) e3) /\
                         real_le (x3$2) (real_add (x3$2) e3) \/
                         real_le (x4$1) (real_add (x4$1) e4) /\
                         real_le (real_add (a$2) d)
                         (real_add (x4$2) e4)) /\
                        ((~(real_add (a$1) d = x4$1) \/
                          ~(x3$2 = real_add (a$2) d)) \/
                         ~(real_add (x3$1) e3 = real_add (x4$1) e4) \/
                         ~(real_add (x3$2) e3 = real_add (x4$2) e4))
                        ==> (real_le (real_add (x3$1) e3)
                             (real_add (a$1) d) \/
                             real_le (real_add (x4$1) e4) (x4$1) \/
                             real_le (real_add (x3$1) e3) (x4$1) \/
                             real_le (real_add (x4$1) e4)
                             (real_add (a$1) d)) \/
                            real_le (real_add (x3$2) e3) (x3$2) \/
                            real_le (real_add (x4$2) e4)
                            (real_add (a$2) d) \/
                            real_le (real_add (x3$2) e3)
                            (real_add (a$2) d) \/
                            real_le (real_add (x4$2) e4) (x3$2)) [104]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_ARITH (parse_term "a + e:real <= a <=> ~(&0 < e)")]),6,5,12,10,14,17,22,21,27,26,25,24,30,79,78,77,76,102,101,100,99,98,97,96,95,94,93,92,91,90,89,88,87,86,85,84,83,82,81,103;
                      ~((real_le (real_add (a$1) d)
                         (vector_add x3 (e3 % vec 1)$1) /\
                         real_le (x3$2) (vector_add x3 (e3 % vec 1)$2) \/
                         real_le (x4$1) (vector_add x4 (e4 % vec 1)$1) /\
                         real_le (real_add (a$2) d)
                         (vector_add x4 (e4 % vec 1)$2)) /\
                        ((~(real_add (a$1) d = x4$1) \/
                          ~(x3$2 = real_add (a$2) d)) \/
                         ~(vector_add x3 (e3 % vec 1)$1 =
                           vector_add x4 (e4 % vec 1)$1) \/
                         ~(vector_add x3 (e3 % vec 1)$2 =
                           vector_add x4 (e4 % vec 1)$2))
                        ==> (real_le (vector_add x3 (e3 % vec 1)$1)
                             (real_add (a$1) d) \/
                             real_le (vector_add x4 (e4 % vec 1)$1)
                             (x4$1) \/
                             real_le (vector_add x3 (e3 % vec 1)$1)
                             (x4$1) \/
                             real_le (vector_add x4 (e4 % vec 1)$1)
                             (real_add (a$1) d)) \/
                            real_le (vector_add x3 (e3 % vec 1)$2)
                            (x3$2) \/
                            real_le (vector_add x4 (e4 % vec 1)$2)
                            (real_add (a$2) d) \/
                            real_le (vector_add x3 (e3 % vec 1)$2)
                            (real_add (a$2) d) \/
                            real_le (vector_add x4 (e4 % vec 1)$2)
                            (x3$2)) [105]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [VECTOR_ADD_COMPONENT;
  VECTOR_MUL_COMPONENT;
  VECTOR_2;
  VEC_COMPONENT;
  REAL_MUL_RID;
  DE_MORGAN_THM;
  INTERVAL_NE_EMPTY]),6,5,12,10,14,17,22,21,27,26,25,24,30,79,78,77,76,102,101,100,99,98,97,96,95,94,93,92,91,90,89,88,87,86,85,84,83,82,81,104;
                      (closed_interval [x3,vector_add x3 (e3 % vec 1)] IN
                       D /\
                       closed_interval [x4,vector_add x4 (e4 % vec 1)] IN
                       D /\
                       ~(closed_interval
                         [x3,vector_add x3 (e3 % vec 1)] =
                         closed_interval
                         [x4,vector_add x4 (e4 % vec 1)])
                       ==> interior
                           (closed_interval
                           [x3,vector_add x3 (e3 % vec 1)]) INTER
                           interior
                           (closed_interval
                           [x4,vector_add x4 (e4 % vec 1)]) =
                           {})
                      ==> F [106]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [EQ_INTERVAL;
  INTERIOR_INTERVAL;
  DISJOINT_INTERVAL;
  CART_EQ;
  DE_MORGAN_THM;
  DIMINDEX_2;
  FORALL_2;
  IN_INTERVAL;
  INTERVAL_NE_EMPTY;
  MESON []
    (parse_term
       "(?i. 1 <= i /\\ i <= 2 /\\ P i) <=>\n      ~(!i. 1 <= i /\\ i <= 2 ==> ~P i)")]),6,5,12,10,14,17,22,21,27,26,25,24,30,79,78,77,76,102,101,100,99,98,97,96,95,94,93,92,91,90,89,88,87,86,85,84,83,82,81,105;
                      (!k1 k2.
                           k1 IN D /\ k2 IN D /\ ~(k1 = k2)
                           ==> interior k1 INTER interior k2 = {})
                      ==> F [107]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (exec_tactic "let iterm n =\n  match n with\n  | 1 -> parse_term \"interval[x1:real^2,x1 + e1 % vec 1]\"\n  | 2 -> parse_term \"interval[x2:real^2,x2 + e2 % vec 1]\"\n  | 3 -> parse_term \"interval[x3:real^2,x3 + e3 % vec 1]\"\n  | 4 -> parse_term \"interval[x4:real^2,x4 + e4 % vec 1]\" in\nlet itspec (m::n::[]) = SPECL [iterm m; iterm n] in\nDISCH_THEN ((o) MP_TAC (itspec [3; 4]))"),6,5,12,10,14,17,22,21,27,26,25,24,30,79,78,77,76,102,101,100,99,98,97,96,95,94,93,92,91,90,89,88,87,86,85,84,83,82,81,106;
                      ~(FINITE D /\
                        (!k.
                             k IN D
                             ==> k SUBSET UNIONS D /\
                                 ~(k = {}) /\
                                 (?a b. k = closed_interval [a,b])) /\
                        (!k1 k2.
                             k1 IN D /\ k2 IN D /\ ~(k1 = k2)
                             ==> interior k1 INTER interior k2 = {}) /\
                        (!k. k IN D ==> cube k) /\
                        pairwise
                        (\k k'.
                             ~(interval_length k = interval_length k'))
                        D) [108]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) ((o) MP_TAC (el 2)) CONJUNCTS)),6,5,12,10,14,17,22,21,27,26,25,24,30,79,78,77,76,102,101,100,99,98,97,96,95,94,93,92,91,90,89,88,87,86,85,84,83,82,81,107;
                      D division_of UNIONS D /\
                      (!k. k IN D ==> cube k) /\
                      pairwise
                      (\k k'.
                           ~(interval_length k = interval_length k'))
                      D
                      ==> F [109]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [division_of; GSYM CONJ_ASSOC]),6,5,12,10,14,17,22,21,27,26,25,24,30,79,78,77,76,102,101,100,99,98,97,96,95,94,93,92,91,90,89,88,87,86,85,84,83,82,81,108;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [cube_dissection]))),6,5,12,10,14,17,22,21,27,26,25,24,30,79,78,77,76,102,101,100,99,98,97,96,95,94,93,92,91,90,89,88,87,86,85,84,83,82,81,109;
                    ~((?x3 e3.
                           real_lt d e3 /\
                           real_lt (real_of_num 0) e3 /\
                           closed_interval
                           [x3,vector_add x3 (e3 % vec 1)] IN
                           D /\
                           x3$1 = real_add (a$1) d /\
                           real_le (real_add (x3$1) e3) (b$1) /\
                           real_le (a$2) (x3$2) /\
                           real_le (real_add (x3$2) e3) (b$2) /\
                           (real_le (x3$1) (real_add (a$1) d) /\
                            real_le (real_add (a$1) d)
                            (real_add (x3$1) e3)) /\
                           real_le (x3$2)
                           (real_add (a$2)
                           (real_div d (real_of_num 2))) /\
                           real_le
                           (real_add (a$2)
                           (real_div d (real_of_num 2)))
                           (real_add (x3$2) e3)) /\
                      (?x4 e4.
                           real_lt d e4 /\
                           real_lt (real_of_num 0) e4 /\
                           closed_interval
                           [x4,vector_add x4 (e4 % vec 1)] IN
                           D /\
                           real_le (a$1) (x4$1) /\
                           real_le (real_add (x4$1) e4) (b$1) /\
                           x4$2 = real_add (a$2) d /\
                           real_le (real_add (x4$2) e4) (b$2) /\
                           (real_le (x4$1)
                            (real_add (a$1)
                            (real_div d (real_of_num 2))) /\
                            real_le
                            (real_add (a$1)
                            (real_div d (real_of_num 2)))
                            (real_add (x4$1) e4)) /\
                           real_le (x4$2) (real_add (a$2) d) /\
                           real_le (real_add (a$2) d)
                           (real_add (x4$2) e4))) [110]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,12,10,14,17,22,21,27,26,25,24,30,79,78,77,76,80;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,12,10,14,17,22,21,27,26,25,24,30,79,78,77,76,110;
                  real_add (u$2) d = b$2
                  ==> ~(u$2 = a$2)
                  ==> ~(real_add (u$1) d = b$1)
                  ==> u$1 = a$1
                  ==> (~(u$1 = a$1)
                       ==> (?x1 e1.
                                real_lt d e1 /\
                                real_lt (real_of_num 0) e1 /\
                                closed_interval
                                [x1,vector_add x1 (e1 % vec 1)] IN
                                D /\
                                real_le (a$1) (x1$1) /\
                                real_add (x1$1) e1 = u$1 /\
                                real_le (a$2) (x1$2) /\
                                real_le (real_add (x1$2) e1) (b$2) /\
                                (real_le (x1$1) (u$1) /\
                                 real_le (u$1) (real_add (x1$1) e1)) /\
                                real_le (x1$2)
                                (real_add (u$2)
                                (real_div d (real_of_num 2))) /\
                                real_le
                                (real_add (u$2)
                                (real_div d (real_of_num 2)))
                                (real_add (x1$2) e1))) /\
                      (~(u$2 = a$2)
                       ==> (?x2 e2.
                                real_lt d e2 /\
                                real_lt (real_of_num 0) e2 /\
                                closed_interval
                                [x2,vector_add x2 (e2 % vec 1)] IN
                                D /\
                                real_le (a$1) (x2$1) /\
                                real_le (real_add (x2$1) e2) (b$1) /\
                                real_le (a$2) (x2$2) /\
                                real_add (x2$2) e2 = u$2 /\
                                (real_le (x2$1)
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2))) /\
                                 real_le
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2)))
                                 (real_add (x2$1) e2)) /\
                                real_le (x2$2) (u$2) /\
                                real_le (u$2) (real_add (x2$2) e2))) /\
                      (~(real_add (u$1) d = b$1)
                       ==> (?x3 e3.
                                real_lt d e3 /\
                                real_lt (real_of_num 0) e3 /\
                                closed_interval
                                [x3,vector_add x3 (e3 % vec 1)] IN
                                D /\
                                x3$1 = real_add (u$1) d /\
                                real_le (real_add (x3$1) e3) (b$1) /\
                                real_le (a$2) (x3$2) /\
                                real_le (real_add (x3$2) e3) (b$2) /\
                                (real_le (x3$1) (real_add (u$1) d) /\
                                 real_le (real_add (u$1) d)
                                 (real_add (x3$1) e3)) /\
                                real_le (x3$2)
                                (real_add (u$2)
                                (real_div d (real_of_num 2))) /\
                                real_le
                                (real_add (u$2)
                                (real_div d (real_of_num 2)))
                                (real_add (x3$2) e3))) /\
                      (~(real_add (u$2) d = b$2)
                       ==> (?x4 e4.
                                real_lt d e4 /\
                                real_lt (real_of_num 0) e4 /\
                                closed_interval
                                [x4,vector_add x4 (e4 % vec 1)] IN
                                D /\
                                real_le (a$1) (x4$1) /\
                                real_le (real_add (x4$1) e4) (b$1) /\
                                x4$2 = real_add (u$2) d /\
                                real_le (real_add (x4$2) e4) (b$2) /\
                                (real_le (x4$1)
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2))) /\
                                 real_le
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2)))
                                 (real_add (x4$1) e4)) /\
                                real_le (x4$2) (real_add (u$2) d) /\
                                real_le (real_add (u$2) d)
                                (real_add (x4$2) e4)))
                  ==> u$1 = a$1 /\
                      u$2 = a$2 /\
                      real_add (u$1) d = b$1 /\
                      real_add (u$2) d = b$2 \/
                      ~(u$1 = a$1) /\
                      ~(real_add (u$1) d = b$1) /\
                      ~(u$2 = a$2) /\
                      ~(real_add (u$2) d = b$2) [111]
                  proof
                    assume real_add (u$2) d = b$2 [112];
                    assume ~(u$2 = a$2) [113];
                    assume ~(real_add (u$1) d = b$1) [114];
                    assume u$1 = a$1 [115];
                    !x3 x2 e3 e2.
                        real_le
                        (real_add (u$2) (real_div d (real_of_num 2)))
                        (real_add (x3$2) e3)
                        ==> real_le (x3$2)
                            (real_add (u$2)
                            (real_div d (real_of_num 2)))
                        ==> real_le (real_add (a$1) d)
                            (real_add (x3$1) e3)
                        ==> real_le (x3$1) (real_add (a$1) d)
                        ==> real_le (real_add (x3$2) e3) (b$2)
                        ==> real_le (a$2) (x3$2)
                        ==> real_le (real_add (x3$1) e3) (b$1)
                        ==> x3$1 = real_add (a$1) d
                        ==> closed_interval
                            [x3,vector_add x3 (e3 % vec 1)] IN
                            D
                        ==> real_lt (real_of_num 0) e3
                        ==> real_lt d e3
                        ==> real_le (u$2) (real_add (x2$2) e2)
                        ==> real_le (x2$2) (u$2)
                        ==> real_le
                            (real_add (a$1)
                            (real_div d (real_of_num 2)))
                            (real_add (x2$1) e2)
                        ==> real_le (x2$1)
                            (real_add (a$1)
                            (real_div d (real_of_num 2)))
                        ==> real_add (x2$2) e2 = u$2
                        ==> real_le (a$2) (x2$2)
                        ==> real_le (real_add (x2$1) e2) (b$1)
                        ==> real_le (a$1) (x2$1)
                        ==> closed_interval
                            [x2,vector_add x2 (e2 % vec 1)] IN
                            D
                        ==> real_lt (real_of_num 0) e2
                        ==> real_lt d e2
                        ==> F [116]
                    proof
                      let x3 x2 be real^2;
                      let e3 e2 be real;
                      assume real_le
                             (real_add (u$2)
                             (real_div d (real_of_num 2)))
                             (real_add (x3$2) e3) [117];
                      assume real_le (x3$2)
                             (real_add (u$2)
                             (real_div d (real_of_num 2))) [118];
                      assume real_le (real_add (a$1) d)
                             (real_add (x3$1) e3) [119];
                      assume real_le (x3$1) (real_add (a$1) d) [120];
                      assume real_le (real_add (x3$2) e3) (b$2) [121];
                      assume real_le (a$2) (x3$2) [122];
                      assume real_le (real_add (x3$1) e3) (b$1) [123];
                      assume x3$1 = real_add (a$1) d [124];
                      assume closed_interval
                             [x3,vector_add x3 (e3 % vec 1)] IN
                             D [125];
                      assume real_lt (real_of_num 0) e3 [126];
                      assume real_lt d e3 [127];
                      assume real_le (u$2) (real_add (x2$2) e2) [128];
                      assume real_le (x2$2) (u$2) [129];
                      assume real_le
                             (real_add (a$1)
                             (real_div d (real_of_num 2)))
                             (real_add (x2$1) e2) [130];
                      assume real_le (x2$1)
                             (real_add (a$1)
                             (real_div d (real_of_num 2))) [131];
                      assume real_add (x2$2) e2 = u$2 [132];
                      assume real_le (a$2) (x2$2) [133];
                      assume real_le (real_add (x2$1) e2) (b$1) [134];
                      assume real_le (a$1) (x2$1) [135];
                      assume closed_interval
                             [x2,vector_add x2 (e2 % vec 1)] IN
                             D [136];
                      assume real_lt (real_of_num 0) e2 [137];
                      assume real_lt d e2 [138];
                      ~((real_le (x2$1) (real_add (x2$1) e2) \/
                         real_le (x3$2) (real_add (x3$2) e3)) /\
                        ((~(x2$1 = real_add (a$1) d) \/ ~(x2$2 = x3$2)) \/
                         ~(real_add (x2$1) e2 =
                           real_add (real_add (a$1) d) e3) \/
                         ~(u$2 = real_add (x3$2) e3))
                        ==> (real_le (real_add (x2$1) e2)
                             (real_add (a$1) d) \/
                             real_le (real_add (real_add (a$1) d) e3)
                             (x2$1)) \/
                            real_le (u$2) (x3$2) \/
                            real_le (real_add (x3$2) e3) (x2$2)) [139]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),6,5,12,10,14,17,22,21,27,26,25,24,30,115,114,113,112,138,137,136,135,134,133,132,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117;
                      ~((real_le (x2$1) (real_add (x2$1) e2) /\
                         real_le (x2$2) (real_add (x2$2) e2) \/
                         real_le (real_add (a$1) d)
                         (real_add (x3$1) e3) /\
                         real_le (x3$2) (real_add (x3$2) e3)) /\
                        ((~(x2$1 = real_add (a$1) d) \/ ~(x2$2 = x3$2)) \/
                         ~(real_add (x2$1) e2 = real_add (x3$1) e3) \/
                         ~(real_add (x2$2) e2 = real_add (x3$2) e3))
                        ==> (real_le (real_add (x2$1) e2) (x2$1) \/
                             real_le (real_add (x3$1) e3)
                             (real_add (a$1) d) \/
                             real_le (real_add (x2$1) e2)
                             (real_add (a$1) d) \/
                             real_le (real_add (x3$1) e3) (x2$1)) \/
                            real_le (real_add (x2$2) e2) (x2$2) \/
                            real_le (real_add (x3$2) e3) (x3$2) \/
                            real_le (real_add (x2$2) e2) (x3$2) \/
                            real_le (real_add (x3$2) e3) (x2$2)) [140]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_ARITH (parse_term "a + e:real <= a <=> ~(&0 < e)")]),6,5,12,10,14,17,22,21,27,26,25,24,30,115,114,113,112,138,137,136,135,134,133,132,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,139;
                      ~((real_le (x2$1) (vector_add x2 (e2 % vec 1)$1) /\
                         real_le (x2$2) (vector_add x2 (e2 % vec 1)$2) \/
                         real_le (real_add (a$1) d)
                         (vector_add x3 (e3 % vec 1)$1) /\
                         real_le (x3$2) (vector_add x3 (e3 % vec 1)$2)) /\
                        ((~(x2$1 = real_add (a$1) d) \/ ~(x2$2 = x3$2)) \/
                         ~(vector_add x2 (e2 % vec 1)$1 =
                           vector_add x3 (e3 % vec 1)$1) \/
                         ~(vector_add x2 (e2 % vec 1)$2 =
                           vector_add x3 (e3 % vec 1)$2))
                        ==> (real_le (vector_add x2 (e2 % vec 1)$1)
                             (x2$1) \/
                             real_le (vector_add x3 (e3 % vec 1)$1)
                             (real_add (a$1) d) \/
                             real_le (vector_add x2 (e2 % vec 1)$1)
                             (real_add (a$1) d) \/
                             real_le (vector_add x3 (e3 % vec 1)$1)
                             (x2$1)) \/
                            real_le (vector_add x2 (e2 % vec 1)$2)
                            (x2$2) \/
                            real_le (vector_add x3 (e3 % vec 1)$2)
                            (x3$2) \/
                            real_le (vector_add x2 (e2 % vec 1)$2)
                            (x3$2) \/
                            real_le (vector_add x3 (e3 % vec 1)$2)
                            (x2$2)) [141]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [VECTOR_ADD_COMPONENT;
  VECTOR_MUL_COMPONENT;
  VECTOR_2;
  VEC_COMPONENT;
  REAL_MUL_RID;
  DE_MORGAN_THM;
  INTERVAL_NE_EMPTY]),6,5,12,10,14,17,22,21,27,26,25,24,30,115,114,113,112,138,137,136,135,134,133,132,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,140;
                      (closed_interval [x2,vector_add x2 (e2 % vec 1)] IN
                       D /\
                       closed_interval [x3,vector_add x3 (e3 % vec 1)] IN
                       D /\
                       ~(closed_interval
                         [x2,vector_add x2 (e2 % vec 1)] =
                         closed_interval
                         [x3,vector_add x3 (e3 % vec 1)])
                       ==> interior
                           (closed_interval
                           [x2,vector_add x2 (e2 % vec 1)]) INTER
                           interior
                           (closed_interval
                           [x3,vector_add x3 (e3 % vec 1)]) =
                           {})
                      ==> F [142]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [EQ_INTERVAL;
  INTERIOR_INTERVAL;
  DISJOINT_INTERVAL;
  CART_EQ;
  DE_MORGAN_THM;
  DIMINDEX_2;
  FORALL_2;
  IN_INTERVAL;
  INTERVAL_NE_EMPTY;
  MESON []
    (parse_term
       "(?i. 1 <= i /\\ i <= 2 /\\ P i) <=>\n      ~(!i. 1 <= i /\\ i <= 2 ==> ~P i)")]),6,5,12,10,14,17,22,21,27,26,25,24,30,115,114,113,112,138,137,136,135,134,133,132,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,141;
                      (!k1 k2.
                           k1 IN D /\ k2 IN D /\ ~(k1 = k2)
                           ==> interior k1 INTER interior k2 = {})
                      ==> F [143]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (exec_tactic "let iterm n =\n  match n with\n  | 1 -> parse_term \"interval[x1:real^2,x1 + e1 % vec 1]\"\n  | 2 -> parse_term \"interval[x2:real^2,x2 + e2 % vec 1]\"\n  | 3 -> parse_term \"interval[x3:real^2,x3 + e3 % vec 1]\"\n  | 4 -> parse_term \"interval[x4:real^2,x4 + e4 % vec 1]\" in\nlet itspec (m::n::[]) = SPECL [iterm m; iterm n] in\nDISCH_THEN ((o) MP_TAC (itspec [2; 3]))"),6,5,12,10,14,17,22,21,27,26,25,24,30,115,114,113,112,138,137,136,135,134,133,132,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,142;
                      ~(FINITE D /\
                        (!k.
                             k IN D
                             ==> k SUBSET UNIONS D /\
                                 ~(k = {}) /\
                                 (?a b. k = closed_interval [a,b])) /\
                        (!k1 k2.
                             k1 IN D /\ k2 IN D /\ ~(k1 = k2)
                             ==> interior k1 INTER interior k2 = {}) /\
                        (!k. k IN D ==> cube k) /\
                        pairwise
                        (\k k'.
                             ~(interval_length k = interval_length k'))
                        D) [144]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) ((o) MP_TAC (el 2)) CONJUNCTS)),6,5,12,10,14,17,22,21,27,26,25,24,30,115,114,113,112,138,137,136,135,134,133,132,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,143;
                      D division_of UNIONS D /\
                      (!k. k IN D ==> cube k) /\
                      pairwise
                      (\k k'.
                           ~(interval_length k = interval_length k'))
                      D
                      ==> F [145]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [division_of; GSYM CONJ_ASSOC]),6,5,12,10,14,17,22,21,27,26,25,24,30,115,114,113,112,138,137,136,135,134,133,132,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,144;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [cube_dissection]))),6,5,12,10,14,17,22,21,27,26,25,24,30,115,114,113,112,138,137,136,135,134,133,132,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,145;
                    ~((?x2 e2.
                           real_lt d e2 /\
                           real_lt (real_of_num 0) e2 /\
                           closed_interval
                           [x2,vector_add x2 (e2 % vec 1)] IN
                           D /\
                           real_le (a$1) (x2$1) /\
                           real_le (real_add (x2$1) e2) (b$1) /\
                           real_le (a$2) (x2$2) /\
                           real_add (x2$2) e2 = u$2 /\
                           (real_le (x2$1)
                            (real_add (a$1)
                            (real_div d (real_of_num 2))) /\
                            real_le
                            (real_add (a$1)
                            (real_div d (real_of_num 2)))
                            (real_add (x2$1) e2)) /\
                           real_le (x2$2) (u$2) /\
                           real_le (u$2) (real_add (x2$2) e2)) /\
                      (?x3 e3.
                           real_lt d e3 /\
                           real_lt (real_of_num 0) e3 /\
                           closed_interval
                           [x3,vector_add x3 (e3 % vec 1)] IN
                           D /\
                           x3$1 = real_add (a$1) d /\
                           real_le (real_add (x3$1) e3) (b$1) /\
                           real_le (a$2) (x3$2) /\
                           real_le (real_add (x3$2) e3) (b$2) /\
                           (real_le (x3$1) (real_add (a$1) d) /\
                            real_le (real_add (a$1) d)
                            (real_add (x3$1) e3)) /\
                           real_le (x3$2)
                           (real_add (u$2)
                           (real_div d (real_of_num 2))) /\
                           real_le
                           (real_add (u$2)
                           (real_div d (real_of_num 2)))
                           (real_add (x3$2) e3))) [146]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,12,10,14,17,22,21,27,26,25,24,30,115,114,113,112,116;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,12,10,14,17,22,21,27,26,25,24,30,115,114,113,112,146;
                  ~(real_add (u$2) d = b$2)
                  ==> ~(u$2 = a$2)
                  ==> ~(real_add (u$1) d = b$1)
                  ==> u$1 = a$1
                  ==> (~(u$1 = a$1)
                       ==> (?x1 e1.
                                real_lt d e1 /\
                                real_lt (real_of_num 0) e1 /\
                                closed_interval
                                [x1,vector_add x1 (e1 % vec 1)] IN
                                D /\
                                real_le (a$1) (x1$1) /\
                                real_add (x1$1) e1 = u$1 /\
                                real_le (a$2) (x1$2) /\
                                real_le (real_add (x1$2) e1) (b$2) /\
                                (real_le (x1$1) (u$1) /\
                                 real_le (u$1) (real_add (x1$1) e1)) /\
                                real_le (x1$2)
                                (real_add (u$2)
                                (real_div d (real_of_num 2))) /\
                                real_le
                                (real_add (u$2)
                                (real_div d (real_of_num 2)))
                                (real_add (x1$2) e1))) /\
                      (~(u$2 = a$2)
                       ==> (?x2 e2.
                                real_lt d e2 /\
                                real_lt (real_of_num 0) e2 /\
                                closed_interval
                                [x2,vector_add x2 (e2 % vec 1)] IN
                                D /\
                                real_le (a$1) (x2$1) /\
                                real_le (real_add (x2$1) e2) (b$1) /\
                                real_le (a$2) (x2$2) /\
                                real_add (x2$2) e2 = u$2 /\
                                (real_le (x2$1)
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2))) /\
                                 real_le
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2)))
                                 (real_add (x2$1) e2)) /\
                                real_le (x2$2) (u$2) /\
                                real_le (u$2) (real_add (x2$2) e2))) /\
                      (~(real_add (u$1) d = b$1)
                       ==> (?x3 e3.
                                real_lt d e3 /\
                                real_lt (real_of_num 0) e3 /\
                                closed_interval
                                [x3,vector_add x3 (e3 % vec 1)] IN
                                D /\
                                x3$1 = real_add (u$1) d /\
                                real_le (real_add (x3$1) e3) (b$1) /\
                                real_le (a$2) (x3$2) /\
                                real_le (real_add (x3$2) e3) (b$2) /\
                                (real_le (x3$1) (real_add (u$1) d) /\
                                 real_le (real_add (u$1) d)
                                 (real_add (x3$1) e3)) /\
                                real_le (x3$2)
                                (real_add (u$2)
                                (real_div d (real_of_num 2))) /\
                                real_le
                                (real_add (u$2)
                                (real_div d (real_of_num 2)))
                                (real_add (x3$2) e3))) /\
                      (~(real_add (u$2) d = b$2)
                       ==> (?x4 e4.
                                real_lt d e4 /\
                                real_lt (real_of_num 0) e4 /\
                                closed_interval
                                [x4,vector_add x4 (e4 % vec 1)] IN
                                D /\
                                real_le (a$1) (x4$1) /\
                                real_le (real_add (x4$1) e4) (b$1) /\
                                x4$2 = real_add (u$2) d /\
                                real_le (real_add (x4$2) e4) (b$2) /\
                                (real_le (x4$1)
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2))) /\
                                 real_le
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2)))
                                 (real_add (x4$1) e4)) /\
                                real_le (x4$2) (real_add (u$2) d) /\
                                real_le (real_add (u$2) d)
                                (real_add (x4$2) e4)))
                  ==> u$1 = a$1 /\
                      u$2 = a$2 /\
                      real_add (u$1) d = b$1 /\
                      real_add (u$2) d = b$2 \/
                      ~(u$1 = a$1) /\
                      ~(real_add (u$1) d = b$1) /\
                      ~(u$2 = a$2) /\
                      ~(real_add (u$2) d = b$2) [147]
                  proof
                    assume ~(real_add (u$2) d = b$2) [148];
                    assume ~(u$2 = a$2) [149];
                    assume ~(real_add (u$1) d = b$1) [150];
                    assume u$1 = a$1 [151];
                    !x4 x3 x2 e4 e3 e2.
                        real_le (real_add (u$2) d) (real_add (x4$2) e4)
                        ==> real_le (x4$2) (real_add (u$2) d)
                        ==> real_le
                            (real_add (a$1)
                            (real_div d (real_of_num 2)))
                            (real_add (x4$1) e4)
                        ==> real_le (x4$1)
                            (real_add (a$1)
                            (real_div d (real_of_num 2)))
                        ==> real_le (real_add (x4$2) e4) (b$2)
                        ==> x4$2 = real_add (u$2) d
                        ==> real_le (real_add (x4$1) e4) (b$1)
                        ==> real_le (a$1) (x4$1)
                        ==> closed_interval
                            [x4,vector_add x4 (e4 % vec 1)] IN
                            D
                        ==> real_lt (real_of_num 0) e4
                        ==> real_lt d e4
                        ==> real_le
                            (real_add (u$2)
                            (real_div d (real_of_num 2)))
                            (real_add (x3$2) e3)
                        ==> real_le (x3$2)
                            (real_add (u$2)
                            (real_div d (real_of_num 2)))
                        ==> real_le (real_add (a$1) d)
                            (real_add (x3$1) e3)
                        ==> real_le (x3$1) (real_add (a$1) d)
                        ==> real_le (real_add (x3$2) e3) (b$2)
                        ==> real_le (a$2) (x3$2)
                        ==> real_le (real_add (x3$1) e3) (b$1)
                        ==> x3$1 = real_add (a$1) d
                        ==> closed_interval
                            [x3,vector_add x3 (e3 % vec 1)] IN
                            D
                        ==> real_lt (real_of_num 0) e3
                        ==> real_lt d e3
                        ==> real_le (u$2) (real_add (x2$2) e2)
                        ==> real_le (x2$2) (u$2)
                        ==> real_le
                            (real_add (a$1)
                            (real_div d (real_of_num 2)))
                            (real_add (x2$1) e2)
                        ==> real_le (x2$1)
                            (real_add (a$1)
                            (real_div d (real_of_num 2)))
                        ==> real_add (x2$2) e2 = u$2
                        ==> real_le (a$2) (x2$2)
                        ==> real_le (real_add (x2$1) e2) (b$1)
                        ==> real_le (a$1) (x2$1)
                        ==> closed_interval
                            [x2,vector_add x2 (e2 % vec 1)] IN
                            D
                        ==> real_lt (real_of_num 0) e2
                        ==> real_lt d e2
                        ==> F [152]
                    proof
                      let x4 x3 x2 be real^2;
                      let e4 e3 e2 be real;
                      assume real_le (real_add (u$2) d)
                             (real_add (x4$2) e4) [153];
                      assume real_le (x4$2) (real_add (u$2) d) [154];
                      assume real_le
                             (real_add (a$1)
                             (real_div d (real_of_num 2)))
                             (real_add (x4$1) e4) [155];
                      assume real_le (x4$1)
                             (real_add (a$1)
                             (real_div d (real_of_num 2))) [156];
                      assume real_le (real_add (x4$2) e4) (b$2) [157];
                      assume x4$2 = real_add (u$2) d [158];
                      assume real_le (real_add (x4$1) e4) (b$1) [159];
                      assume real_le (a$1) (x4$1) [160];
                      assume closed_interval
                             [x4,vector_add x4 (e4 % vec 1)] IN
                             D [161];
                      assume real_lt (real_of_num 0) e4 [162];
                      assume real_lt d e4 [163];
                      assume real_le
                             (real_add (u$2)
                             (real_div d (real_of_num 2)))
                             (real_add (x3$2) e3) [164];
                      assume real_le (x3$2)
                             (real_add (u$2)
                             (real_div d (real_of_num 2))) [165];
                      assume real_le (real_add (a$1) d)
                             (real_add (x3$1) e3) [166];
                      assume real_le (x3$1) (real_add (a$1) d) [167];
                      assume real_le (real_add (x3$2) e3) (b$2) [168];
                      assume real_le (a$2) (x3$2) [169];
                      assume real_le (real_add (x3$1) e3) (b$1) [170];
                      assume x3$1 = real_add (a$1) d [171];
                      assume closed_interval
                             [x3,vector_add x3 (e3 % vec 1)] IN
                             D [172];
                      assume real_lt (real_of_num 0) e3 [173];
                      assume real_lt d e3 [174];
                      assume real_le (u$2) (real_add (x2$2) e2) [175];
                      assume real_le (x2$2) (u$2) [176];
                      assume real_le
                             (real_add (a$1)
                             (real_div d (real_of_num 2)))
                             (real_add (x2$1) e2) [177];
                      assume real_le (x2$1)
                             (real_add (a$1)
                             (real_div d (real_of_num 2))) [178];
                      assume real_add (x2$2) e2 = u$2 [179];
                      assume real_le (a$2) (x2$2) [180];
                      assume real_le (real_add (x2$1) e2) (b$1) [181];
                      assume real_le (a$1) (x2$1) [182];
                      assume closed_interval
                             [x2,vector_add x2 (e2 % vec 1)] IN
                             D [183];
                      assume real_lt (real_of_num 0) e2 [184];
                      assume real_lt d e2 [185];
                      real_le (real_add (real_add (a$1) d) e3) (x4$1)
                      ==> ~((real_le (x2$1) (real_add (x2$1) e2) \/
                             real_le (x3$2) (real_add (x3$2) e3)) /\
                            ((~(x2$1 = real_add (a$1) d) \/
                              ~(x2$2 = x3$2)) \/
                             ~(real_add (x2$1) e2 =
                               real_add (real_add (a$1) d) e3) \/
                             ~(u$2 = real_add (x3$2) e3))
                            ==> (real_le (real_add (x2$1) e2)
                                 (real_add (a$1) d) \/
                                 real_le
                                 (real_add (real_add (a$1) d) e3)
                                 (x2$1)) \/
                                real_le (u$2) (x3$2) \/
                                real_le (real_add (x3$2) e3) (x2$2)) [186]
                      proof
                        assume real_le (real_add (real_add (a$1) d) e3)
                               (x4$1) [187];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),6,5,12,10,14,17,22,21,27,26,25,24,30,151,150,149,148,185,184,183,182,181,180,179,178,177,176,175,174,173,172,171,170,169,168,167,166,165,164,163,162,161,160,159,158,157,156,155,154,153,187;
                      real_le (real_add (x4$1) e4) (real_add (a$1) d)
                      ==> ~((real_le (x2$1) (real_add (x2$1) e2) \/
                             real_le (x3$2) (real_add (x3$2) e3)) /\
                            ((~(x2$1 = real_add (a$1) d) \/
                              ~(x2$2 = x3$2)) \/
                             ~(real_add (x2$1) e2 =
                               real_add (real_add (a$1) d) e3) \/
                             ~(u$2 = real_add (x3$2) e3))
                            ==> (real_le (real_add (x2$1) e2)
                                 (real_add (a$1) d) \/
                                 real_le
                                 (real_add (real_add (a$1) d) e3)
                                 (x2$1)) \/
                                real_le (u$2) (x3$2) \/
                                real_le (real_add (x3$2) e3) (x2$2)) [188]
                      proof
                        assume real_le (real_add (x4$1) e4)
                               (real_add (a$1) d) [189];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),6,5,12,10,14,17,22,21,27,26,25,24,30,151,150,149,148,185,184,183,182,181,180,179,178,177,176,175,174,173,172,171,170,169,168,167,166,165,164,163,162,161,160,159,158,157,156,155,154,153,189;
                      real_le (real_add (x3$2) e3) (real_add (u$2) d)
                      ==> ~((real_le (x2$1) (real_add (x2$1) e2) \/
                             real_le (x3$2) (real_add (x3$2) e3)) /\
                            ((~(x2$1 = real_add (a$1) d) \/
                              ~(x2$2 = x3$2)) \/
                             ~(real_add (x2$1) e2 =
                               real_add (real_add (a$1) d) e3) \/
                             ~(u$2 = real_add (x3$2) e3))
                            ==> (real_le (real_add (x2$1) e2)
                                 (real_add (a$1) d) \/
                                 real_le
                                 (real_add (real_add (a$1) d) e3)
                                 (x2$1)) \/
                                real_le (u$2) (x3$2) \/
                                real_le (real_add (x3$2) e3) (x2$2)) [190]
                      proof
                        assume real_le (real_add (x3$2) e3)
                               (real_add (u$2) d) [191];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),6,5,12,10,14,17,22,21,27,26,25,24,30,151,150,149,148,185,184,183,182,181,180,179,178,177,176,175,174,173,172,171,170,169,168,167,166,165,164,163,162,161,160,159,158,157,156,155,154,153,191;
                      real_le (real_add (real_add (u$2) d) e4) (x3$2)
                      ==> ~((real_le (x2$1) (real_add (x2$1) e2) \/
                             real_le (x3$2) (real_add (x3$2) e3)) /\
                            ((~(x2$1 = real_add (a$1) d) \/
                              ~(x2$2 = x3$2)) \/
                             ~(real_add (x2$1) e2 =
                               real_add (real_add (a$1) d) e3) \/
                             ~(u$2 = real_add (x3$2) e3))
                            ==> (real_le (real_add (x2$1) e2)
                                 (real_add (a$1) d) \/
                                 real_le
                                 (real_add (real_add (a$1) d) e3)
                                 (x2$1)) \/
                                real_le (u$2) (x3$2) \/
                                real_le (real_add (x3$2) e3) (x2$2)) [192]
                      proof
                        assume real_le (real_add (real_add (u$2) d) e4)
                               (x3$2) [193];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),6,5,12,10,14,17,22,21,27,26,25,24,30,151,150,149,148,185,184,183,182,181,180,179,178,177,176,175,174,173,172,171,170,169,168,167,166,165,164,163,162,161,160,159,158,157,156,155,154,153,193;
                      ((real_le (x3$2) (real_add (x3$2) e3) \/
                        real_le (x4$1) (real_add (x4$1) e4)) /\
                       ((~(real_add (a$1) d = x4$1) \/
                         ~(x3$2 = real_add (u$2) d)) \/
                        ~(real_add (real_add (a$1) d) e3 =
                          real_add (x4$1) e4) \/
                        ~(real_add (x3$2) e3 =
                          real_add (real_add (u$2) d) e4))
                       ==> (real_le (real_add (real_add (a$1) d) e3)
                            (x4$1) \/
                            real_le (real_add (x4$1) e4)
                            (real_add (a$1) d)) \/
                           real_le (real_add (x3$2) e3)
                           (real_add (u$2) d) \/
                           real_le (real_add (real_add (u$2) d) e4)
                           (x3$2))
                      ==> ~((real_le (x2$1) (real_add (x2$1) e2) \/
                             real_le (x3$2) (real_add (x3$2) e3)) /\
                            ((~(x2$1 = real_add (a$1) d) \/
                              ~(x2$2 = x3$2)) \/
                             ~(real_add (x2$1) e2 =
                               real_add (real_add (a$1) d) e3) \/
                             ~(u$2 = real_add (x3$2) e3))
                            ==> (real_le (real_add (x2$1) e2)
                                 (real_add (a$1) d) \/
                                 real_le
                                 (real_add (real_add (a$1) d) e3)
                                 (x2$1)) \/
                                real_le (u$2) (x3$2) \/
                                real_le (real_add (x3$2) e3) (x2$2)) [194]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 4 (REPEAT (thenl_ ANTS_TAC [ASM_REAL_ARITH_TAC; STRIP_TAC])),6,5,12,10,14,17,22,21,27,26,25,24,30,151,150,149,148,185,184,183,182,181,180,179,178,177,176,175,174,173,172,171,170,169,168,167,166,165,164,163,162,161,160,159,158,157,156,155,154,153,186,188,190,192;
                      ((real_le (real_add (a$1) d) (real_add (x3$1) e3) /\
                        real_le (x3$2) (real_add (x3$2) e3) \/
                        real_le (x4$1) (real_add (x4$1) e4) /\
                        real_le (real_add (u$2) d) (real_add (x4$2) e4)) /\
                       ((~(real_add (a$1) d = x4$1) \/
                         ~(x3$2 = real_add (u$2) d)) \/
                        ~(real_add (x3$1) e3 = real_add (x4$1) e4) \/
                        ~(real_add (x3$2) e3 = real_add (x4$2) e4))
                       ==> (real_le (real_add (x3$1) e3)
                            (real_add (a$1) d) \/
                            real_le (real_add (x4$1) e4) (x4$1) \/
                            real_le (real_add (x3$1) e3) (x4$1) \/
                            real_le (real_add (x4$1) e4)
                            (real_add (a$1) d)) \/
                           real_le (real_add (x3$2) e3) (x3$2) \/
                           real_le (real_add (x4$2) e4)
                           (real_add (u$2) d) \/
                           real_le (real_add (x3$2) e3)
                           (real_add (u$2) d) \/
                           real_le (real_add (x4$2) e4) (x3$2))
                      ==> ((real_le (x2$1) (real_add (x2$1) e2) /\
                            real_le (x2$2) (real_add (x2$2) e2) \/
                            real_le (x4$1) (real_add (x4$1) e4) /\
                            real_le (real_add (u$2) d)
                            (real_add (x4$2) e4)) /\
                           ((~(x2$1 = x4$1) \/
                             ~(x2$2 = real_add (u$2) d)) \/
                            ~(real_add (x2$1) e2 = real_add (x4$1) e4) \/
                            ~(real_add (x2$2) e2 = real_add (x4$2) e4))
                           ==> (real_le (real_add (x2$1) e2) (x2$1) \/
                                real_le (real_add (x4$1) e4) (x4$1) \/
                                real_le (real_add (x2$1) e2) (x4$1) \/
                                real_le (real_add (x4$1) e4) (x2$1)) \/
                               real_le (real_add (x2$2) e2) (x2$2) \/
                               real_le (real_add (x4$2) e4)
                               (real_add (u$2) d) \/
                               real_le (real_add (x2$2) e2)
                               (real_add (u$2) d) \/
                               real_le (real_add (x4$2) e4) (x2$2))
                      ==> ~((real_le (x2$1) (real_add (x2$1) e2) /\
                             real_le (x2$2) (real_add (x2$2) e2) \/
                             real_le (real_add (a$1) d)
                             (real_add (x3$1) e3) /\
                             real_le (x3$2) (real_add (x3$2) e3)) /\
                            ((~(x2$1 = real_add (a$1) d) \/
                              ~(x2$2 = x3$2)) \/
                             ~(real_add (x2$1) e2 = real_add (x3$1) e3) \/
                             ~(real_add (x2$2) e2 = real_add (x3$2) e3))
                            ==> (real_le (real_add (x2$1) e2) (x2$1) \/
                                 real_le (real_add (x3$1) e3)
                                 (real_add (a$1) d) \/
                                 real_le (real_add (x2$1) e2)
                                 (real_add (a$1) d) \/
                                 real_le (real_add (x3$1) e3) (x2$1)) \/
                                real_le (real_add (x2$2) e2) (x2$2) \/
                                real_le (real_add (x3$2) e3) (x3$2) \/
                                real_le (real_add (x2$2) e2) (x3$2) \/
                                real_le (real_add (x3$2) e3) (x2$2)) [195]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_ARITH (parse_term "a + e:real <= a <=> ~(&0 < e)")]),6,5,12,10,14,17,22,21,27,26,25,24,30,151,150,149,148,185,184,183,182,181,180,179,178,177,176,175,174,173,172,171,170,169,168,167,166,165,164,163,162,161,160,159,158,157,156,155,154,153,194;
                      ((real_le (real_add (a$1) d)
                        (vector_add x3 (e3 % vec 1)$1) /\
                        real_le (x3$2) (vector_add x3 (e3 % vec 1)$2) \/
                        real_le (x4$1) (vector_add x4 (e4 % vec 1)$1) /\
                        real_le (real_add (u$2) d)
                        (vector_add x4 (e4 % vec 1)$2)) /\
                       ((~(real_add (a$1) d = x4$1) \/
                         ~(x3$2 = real_add (u$2) d)) \/
                        ~(vector_add x3 (e3 % vec 1)$1 =
                          vector_add x4 (e4 % vec 1)$1) \/
                        ~(vector_add x3 (e3 % vec 1)$2 =
                          vector_add x4 (e4 % vec 1)$2))
                       ==> (real_le (vector_add x3 (e3 % vec 1)$1)
                            (real_add (a$1) d) \/
                            real_le (vector_add x4 (e4 % vec 1)$1)
                            (x4$1) \/
                            real_le (vector_add x3 (e3 % vec 1)$1)
                            (x4$1) \/
                            real_le (vector_add x4 (e4 % vec 1)$1)
                            (real_add (a$1) d)) \/
                           real_le (vector_add x3 (e3 % vec 1)$2)
                           (x3$2) \/
                           real_le (vector_add x4 (e4 % vec 1)$2)
                           (real_add (u$2) d) \/
                           real_le (vector_add x3 (e3 % vec 1)$2)
                           (real_add (u$2) d) \/
                           real_le (vector_add x4 (e4 % vec 1)$2)
                           (x3$2))
                      ==> ((real_le (x2$1)
                            (vector_add x2 (e2 % vec 1)$1) /\
                            real_le (x2$2)
                            (vector_add x2 (e2 % vec 1)$2) \/
                            real_le (x4$1)
                            (vector_add x4 (e4 % vec 1)$1) /\
                            real_le (real_add (u$2) d)
                            (vector_add x4 (e4 % vec 1)$2)) /\
                           ((~(x2$1 = x4$1) \/
                             ~(x2$2 = real_add (u$2) d)) \/
                            ~(vector_add x2 (e2 % vec 1)$1 =
                              vector_add x4 (e4 % vec 1)$1) \/
                            ~(vector_add x2 (e2 % vec 1)$2 =
                              vector_add x4 (e4 % vec 1)$2))
                           ==> (real_le (vector_add x2 (e2 % vec 1)$1)
                                (x2$1) \/
                                real_le (vector_add x4 (e4 % vec 1)$1)
                                (x4$1) \/
                                real_le (vector_add x2 (e2 % vec 1)$1)
                                (x4$1) \/
                                real_le (vector_add x4 (e4 % vec 1)$1)
                                (x2$1)) \/
                               real_le (vector_add x2 (e2 % vec 1)$2)
                               (x2$2) \/
                               real_le (vector_add x4 (e4 % vec 1)$2)
                               (real_add (u$2) d) \/
                               real_le (vector_add x2 (e2 % vec 1)$2)
                               (real_add (u$2) d) \/
                               real_le (vector_add x4 (e4 % vec 1)$2)
                               (x2$2))
                      ==> ~((real_le (x2$1)
                             (vector_add x2 (e2 % vec 1)$1) /\
                             real_le (x2$2)
                             (vector_add x2 (e2 % vec 1)$2) \/
                             real_le (real_add (a$1) d)
                             (vector_add x3 (e3 % vec 1)$1) /\
                             real_le (x3$2)
                             (vector_add x3 (e3 % vec 1)$2)) /\
                            ((~(x2$1 = real_add (a$1) d) \/
                              ~(x2$2 = x3$2)) \/
                             ~(vector_add x2 (e2 % vec 1)$1 =
                               vector_add x3 (e3 % vec 1)$1) \/
                             ~(vector_add x2 (e2 % vec 1)$2 =
                               vector_add x3 (e3 % vec 1)$2))
                            ==> (real_le (vector_add x2 (e2 % vec 1)$1)
                                 (x2$1) \/
                                 real_le (vector_add x3 (e3 % vec 1)$1)
                                 (real_add (a$1) d) \/
                                 real_le (vector_add x2 (e2 % vec 1)$1)
                                 (real_add (a$1) d) \/
                                 real_le (vector_add x3 (e3 % vec 1)$1)
                                 (x2$1)) \/
                                real_le (vector_add x2 (e2 % vec 1)$2)
                                (x2$2) \/
                                real_le (vector_add x3 (e3 % vec 1)$2)
                                (x3$2) \/
                                real_le (vector_add x2 (e2 % vec 1)$2)
                                (x3$2) \/
                                real_le (vector_add x3 (e3 % vec 1)$2)
                                (x2$2)) [196]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [VECTOR_ADD_COMPONENT;
  VECTOR_MUL_COMPONENT;
  VECTOR_2;
  VEC_COMPONENT;
  REAL_MUL_RID;
  DE_MORGAN_THM;
  INTERVAL_NE_EMPTY]),6,5,12,10,14,17,22,21,27,26,25,24,30,151,150,149,148,185,184,183,182,181,180,179,178,177,176,175,174,173,172,171,170,169,168,167,166,165,164,163,162,161,160,159,158,157,156,155,154,153,195;
                      (closed_interval [x3,vector_add x3 (e3 % vec 1)] IN
                       D /\
                       closed_interval [x4,vector_add x4 (e4 % vec 1)] IN
                       D /\
                       ~(closed_interval
                         [x3,vector_add x3 (e3 % vec 1)] =
                         closed_interval
                         [x4,vector_add x4 (e4 % vec 1)])
                       ==> interior
                           (closed_interval
                           [x3,vector_add x3 (e3 % vec 1)]) INTER
                           interior
                           (closed_interval
                           [x4,vector_add x4 (e4 % vec 1)]) =
                           {})
                      ==> (closed_interval
                           [x2,vector_add x2 (e2 % vec 1)] IN
                           D /\
                           closed_interval
                           [x4,vector_add x4 (e4 % vec 1)] IN
                           D /\
                           ~(closed_interval
                             [x2,vector_add x2 (e2 % vec 1)] =
                             closed_interval
                             [x4,vector_add x4 (e4 % vec 1)])
                           ==> interior
                               (closed_interval
                               [x2,vector_add x2 (e2 % vec 1)]) INTER
                               interior
                               (closed_interval
                               [x4,vector_add x4 (e4 % vec 1)]) =
                               {})
                      ==> (closed_interval
                           [x2,vector_add x2 (e2 % vec 1)] IN
                           D /\
                           closed_interval
                           [x3,vector_add x3 (e3 % vec 1)] IN
                           D /\
                           ~(closed_interval
                             [x2,vector_add x2 (e2 % vec 1)] =
                             closed_interval
                             [x3,vector_add x3 (e3 % vec 1)])
                           ==> interior
                               (closed_interval
                               [x2,vector_add x2 (e2 % vec 1)]) INTER
                               interior
                               (closed_interval
                               [x3,vector_add x3 (e3 % vec 1)]) =
                               {})
                      ==> F [197]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [EQ_INTERVAL;
  INTERIOR_INTERVAL;
  DISJOINT_INTERVAL;
  CART_EQ;
  DE_MORGAN_THM;
  DIMINDEX_2;
  FORALL_2;
  IN_INTERVAL;
  INTERVAL_NE_EMPTY;
  MESON []
    (parse_term
       "(?i. 1 <= i /\\ i <= 2 /\\ P i) <=>\n      ~(!i. 1 <= i /\\ i <= 2 ==> ~P i)")]),6,5,12,10,14,17,22,21,27,26,25,24,30,151,150,149,148,185,184,183,182,181,180,179,178,177,176,175,174,173,172,171,170,169,168,167,166,165,164,163,162,161,160,159,158,157,156,155,154,153,196;
                      (!k1 k2.
                           k1 IN D /\ k2 IN D /\ ~(k1 = k2)
                           ==> interior k1 INTER interior k2 = {})
                      ==> F [198]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (exec_tactic "let iterm n =\n  match n with\n  | 1 -> parse_term \"interval[x1:real^2,x1 + e1 % vec 1]\"\n  | 2 -> parse_term \"interval[x2:real^2,x2 + e2 % vec 1]\"\n  | 3 -> parse_term \"interval[x3:real^2,x3 + e3 % vec 1]\"\n  | 4 -> parse_term \"interval[x4:real^2,x4 + e4 % vec 1]\" in\nlet itspec (m::n::[]) = SPECL [iterm m; iterm n] in\nDISCH_THEN\n  (fun t -> MAP_EVERY ((o) MP_TAC (C itspec t)) [[2; 3]; [2; 4]; [3; 4]])"),6,5,12,10,14,17,22,21,27,26,25,24,30,151,150,149,148,185,184,183,182,181,180,179,178,177,176,175,174,173,172,171,170,169,168,167,166,165,164,163,162,161,160,159,158,157,156,155,154,153,197;
                      ~(FINITE D /\
                        (!k.
                             k IN D
                             ==> k SUBSET UNIONS D /\
                                 ~(k = {}) /\
                                 (?a b. k = closed_interval [a,b])) /\
                        (!k1 k2.
                             k1 IN D /\ k2 IN D /\ ~(k1 = k2)
                             ==> interior k1 INTER interior k2 = {}) /\
                        (!k. k IN D ==> cube k) /\
                        pairwise
                        (\k k'.
                             ~(interval_length k = interval_length k'))
                        D) [199]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) ((o) MP_TAC (el 2)) CONJUNCTS)),6,5,12,10,14,17,22,21,27,26,25,24,30,151,150,149,148,185,184,183,182,181,180,179,178,177,176,175,174,173,172,171,170,169,168,167,166,165,164,163,162,161,160,159,158,157,156,155,154,153,198;
                      D division_of UNIONS D /\
                      (!k. k IN D ==> cube k) /\
                      pairwise
                      (\k k'.
                           ~(interval_length k = interval_length k'))
                      D
                      ==> F [200]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [division_of; GSYM CONJ_ASSOC]),6,5,12,10,14,17,22,21,27,26,25,24,30,151,150,149,148,185,184,183,182,181,180,179,178,177,176,175,174,173,172,171,170,169,168,167,166,165,164,163,162,161,160,159,158,157,156,155,154,153,199;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [cube_dissection]))),6,5,12,10,14,17,22,21,27,26,25,24,30,151,150,149,148,185,184,183,182,181,180,179,178,177,176,175,174,173,172,171,170,169,168,167,166,165,164,163,162,161,160,159,158,157,156,155,154,153,200;
                    ~((?x2 e2.
                           real_lt d e2 /\
                           real_lt (real_of_num 0) e2 /\
                           closed_interval
                           [x2,vector_add x2 (e2 % vec 1)] IN
                           D /\
                           real_le (a$1) (x2$1) /\
                           real_le (real_add (x2$1) e2) (b$1) /\
                           real_le (a$2) (x2$2) /\
                           real_add (x2$2) e2 = u$2 /\
                           (real_le (x2$1)
                            (real_add (a$1)
                            (real_div d (real_of_num 2))) /\
                            real_le
                            (real_add (a$1)
                            (real_div d (real_of_num 2)))
                            (real_add (x2$1) e2)) /\
                           real_le (x2$2) (u$2) /\
                           real_le (u$2) (real_add (x2$2) e2)) /\
                      (?x3 e3.
                           real_lt d e3 /\
                           real_lt (real_of_num 0) e3 /\
                           closed_interval
                           [x3,vector_add x3 (e3 % vec 1)] IN
                           D /\
                           x3$1 = real_add (a$1) d /\
                           real_le (real_add (x3$1) e3) (b$1) /\
                           real_le (a$2) (x3$2) /\
                           real_le (real_add (x3$2) e3) (b$2) /\
                           (real_le (x3$1) (real_add (a$1) d) /\
                            real_le (real_add (a$1) d)
                            (real_add (x3$1) e3)) /\
                           real_le (x3$2)
                           (real_add (u$2)
                           (real_div d (real_of_num 2))) /\
                           real_le
                           (real_add (u$2)
                           (real_div d (real_of_num 2)))
                           (real_add (x3$2) e3)) /\
                      (?x4 e4.
                           real_lt d e4 /\
                           real_lt (real_of_num 0) e4 /\
                           closed_interval
                           [x4,vector_add x4 (e4 % vec 1)] IN
                           D /\
                           real_le (a$1) (x4$1) /\
                           real_le (real_add (x4$1) e4) (b$1) /\
                           x4$2 = real_add (u$2) d /\
                           real_le (real_add (x4$2) e4) (b$2) /\
                           (real_le (x4$1)
                            (real_add (a$1)
                            (real_div d (real_of_num 2))) /\
                            real_le
                            (real_add (a$1)
                            (real_div d (real_of_num 2)))
                            (real_add (x4$1) e4)) /\
                           real_le (x4$2) (real_add (u$2) d) /\
                           real_le (real_add (u$2) d)
                           (real_add (x4$2) e4))) [201]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,12,10,14,17,22,21,27,26,25,24,30,151,150,149,148,152;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,12,10,14,17,22,21,27,26,25,24,30,151,150,149,148,201;
                  real_add (u$2) d = b$2
                  ==> u$2 = a$2
                  ==> real_add (u$1) d = b$1
                  ==> ~(u$1 = a$1)
                  ==> (~(u$1 = a$1)
                       ==> (?x1 e1.
                                real_lt d e1 /\
                                real_lt (real_of_num 0) e1 /\
                                closed_interval
                                [x1,vector_add x1 (e1 % vec 1)] IN
                                D /\
                                real_le (a$1) (x1$1) /\
                                real_add (x1$1) e1 = u$1 /\
                                real_le (a$2) (x1$2) /\
                                real_le (real_add (x1$2) e1) (b$2) /\
                                (real_le (x1$1) (u$1) /\
                                 real_le (u$1) (real_add (x1$1) e1)) /\
                                real_le (x1$2)
                                (real_add (u$2)
                                (real_div d (real_of_num 2))) /\
                                real_le
                                (real_add (u$2)
                                (real_div d (real_of_num 2)))
                                (real_add (x1$2) e1))) /\
                      (~(u$2 = a$2)
                       ==> (?x2 e2.
                                real_lt d e2 /\
                                real_lt (real_of_num 0) e2 /\
                                closed_interval
                                [x2,vector_add x2 (e2 % vec 1)] IN
                                D /\
                                real_le (a$1) (x2$1) /\
                                real_le (real_add (x2$1) e2) (b$1) /\
                                real_le (a$2) (x2$2) /\
                                real_add (x2$2) e2 = u$2 /\
                                (real_le (x2$1)
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2))) /\
                                 real_le
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2)))
                                 (real_add (x2$1) e2)) /\
                                real_le (x2$2) (u$2) /\
                                real_le (u$2) (real_add (x2$2) e2))) /\
                      (~(real_add (u$1) d = b$1)
                       ==> (?x3 e3.
                                real_lt d e3 /\
                                real_lt (real_of_num 0) e3 /\
                                closed_interval
                                [x3,vector_add x3 (e3 % vec 1)] IN
                                D /\
                                x3$1 = real_add (u$1) d /\
                                real_le (real_add (x3$1) e3) (b$1) /\
                                real_le (a$2) (x3$2) /\
                                real_le (real_add (x3$2) e3) (b$2) /\
                                (real_le (x3$1) (real_add (u$1) d) /\
                                 real_le (real_add (u$1) d)
                                 (real_add (x3$1) e3)) /\
                                real_le (x3$2)
                                (real_add (u$2)
                                (real_div d (real_of_num 2))) /\
                                real_le
                                (real_add (u$2)
                                (real_div d (real_of_num 2)))
                                (real_add (x3$2) e3))) /\
                      (~(real_add (u$2) d = b$2)
                       ==> (?x4 e4.
                                real_lt d e4 /\
                                real_lt (real_of_num 0) e4 /\
                                closed_interval
                                [x4,vector_add x4 (e4 % vec 1)] IN
                                D /\
                                real_le (a$1) (x4$1) /\
                                real_le (real_add (x4$1) e4) (b$1) /\
                                x4$2 = real_add (u$2) d /\
                                real_le (real_add (x4$2) e4) (b$2) /\
                                (real_le (x4$1)
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2))) /\
                                 real_le
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2)))
                                 (real_add (x4$1) e4)) /\
                                real_le (x4$2) (real_add (u$2) d) /\
                                real_le (real_add (u$2) d)
                                (real_add (x4$2) e4)))
                  ==> u$1 = a$1 /\
                      u$2 = a$2 /\
                      real_add (u$1) d = b$1 /\
                      real_add (u$2) d = b$2 \/
                      ~(u$1 = a$1) /\
                      ~(real_add (u$1) d = b$1) /\
                      ~(u$2 = a$2) /\
                      ~(real_add (u$2) d = b$2) [202]
                  proof
                    assume real_add (u$2) d = b$2 [203];
                    assume u$2 = a$2 [204];
                    assume real_add (u$1) d = b$1 [205];
                    assume ~(u$1 = a$1) [206];
                    ~(?x1 e1.
                          real_lt d e1 /\
                          real_lt (real_of_num 0) e1 /\
                          closed_interval
                          [x1,vector_add x1 (e1 % vec 1)] IN
                          D /\
                          real_le (a$1) (x1$1) /\
                          real_add (x1$1) e1 = u$1 /\
                          real_le (a$2) (x1$2) /\
                          real_le (real_add (x1$2) e1) (b$2) /\
                          (real_le (x1$1) (u$1) /\
                           real_le (u$1) (real_add (x1$1) e1)) /\
                          real_le (x1$2)
                          (real_add (a$2) (real_div d (real_of_num 2))) /\
                          real_le
                          (real_add (a$2) (real_div d (real_of_num 2)))
                          (real_add (x1$2) e1)) [207]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (TRY ASM_REAL_ARITH_TAC),6,5,12,10,14,17,22,21,27,26,25,24,30,206,205,204,203;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,12,10,14,17,22,21,27,26,25,24,30,206,205,204,203,207;
                  ~(real_add (u$2) d = b$2)
                  ==> u$2 = a$2
                  ==> real_add (u$1) d = b$1
                  ==> ~(u$1 = a$1)
                  ==> (~(u$1 = a$1)
                       ==> (?x1 e1.
                                real_lt d e1 /\
                                real_lt (real_of_num 0) e1 /\
                                closed_interval
                                [x1,vector_add x1 (e1 % vec 1)] IN
                                D /\
                                real_le (a$1) (x1$1) /\
                                real_add (x1$1) e1 = u$1 /\
                                real_le (a$2) (x1$2) /\
                                real_le (real_add (x1$2) e1) (b$2) /\
                                (real_le (x1$1) (u$1) /\
                                 real_le (u$1) (real_add (x1$1) e1)) /\
                                real_le (x1$2)
                                (real_add (u$2)
                                (real_div d (real_of_num 2))) /\
                                real_le
                                (real_add (u$2)
                                (real_div d (real_of_num 2)))
                                (real_add (x1$2) e1))) /\
                      (~(u$2 = a$2)
                       ==> (?x2 e2.
                                real_lt d e2 /\
                                real_lt (real_of_num 0) e2 /\
                                closed_interval
                                [x2,vector_add x2 (e2 % vec 1)] IN
                                D /\
                                real_le (a$1) (x2$1) /\
                                real_le (real_add (x2$1) e2) (b$1) /\
                                real_le (a$2) (x2$2) /\
                                real_add (x2$2) e2 = u$2 /\
                                (real_le (x2$1)
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2))) /\
                                 real_le
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2)))
                                 (real_add (x2$1) e2)) /\
                                real_le (x2$2) (u$2) /\
                                real_le (u$2) (real_add (x2$2) e2))) /\
                      (~(real_add (u$1) d = b$1)
                       ==> (?x3 e3.
                                real_lt d e3 /\
                                real_lt (real_of_num 0) e3 /\
                                closed_interval
                                [x3,vector_add x3 (e3 % vec 1)] IN
                                D /\
                                x3$1 = real_add (u$1) d /\
                                real_le (real_add (x3$1) e3) (b$1) /\
                                real_le (a$2) (x3$2) /\
                                real_le (real_add (x3$2) e3) (b$2) /\
                                (real_le (x3$1) (real_add (u$1) d) /\
                                 real_le (real_add (u$1) d)
                                 (real_add (x3$1) e3)) /\
                                real_le (x3$2)
                                (real_add (u$2)
                                (real_div d (real_of_num 2))) /\
                                real_le
                                (real_add (u$2)
                                (real_div d (real_of_num 2)))
                                (real_add (x3$2) e3))) /\
                      (~(real_add (u$2) d = b$2)
                       ==> (?x4 e4.
                                real_lt d e4 /\
                                real_lt (real_of_num 0) e4 /\
                                closed_interval
                                [x4,vector_add x4 (e4 % vec 1)] IN
                                D /\
                                real_le (a$1) (x4$1) /\
                                real_le (real_add (x4$1) e4) (b$1) /\
                                x4$2 = real_add (u$2) d /\
                                real_le (real_add (x4$2) e4) (b$2) /\
                                (real_le (x4$1)
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2))) /\
                                 real_le
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2)))
                                 (real_add (x4$1) e4)) /\
                                real_le (x4$2) (real_add (u$2) d) /\
                                real_le (real_add (u$2) d)
                                (real_add (x4$2) e4)))
                  ==> u$1 = a$1 /\
                      u$2 = a$2 /\
                      real_add (u$1) d = b$1 /\
                      real_add (u$2) d = b$2 \/
                      ~(u$1 = a$1) /\
                      ~(real_add (u$1) d = b$1) /\
                      ~(u$2 = a$2) /\
                      ~(real_add (u$2) d = b$2) [208]
                  proof
                    assume ~(real_add (u$2) d = b$2) [209];
                    assume u$2 = a$2 [210];
                    assume real_add (u$1) d = b$1 [211];
                    assume ~(u$1 = a$1) [212];
                    !x4 x1 e4 e1.
                        real_le (real_add (a$2) d) (real_add (x4$2) e4)
                        ==> real_le (x4$2) (real_add (a$2) d)
                        ==> real_le
                            (real_add (u$1)
                            (real_div d (real_of_num 2)))
                            (real_add (x4$1) e4)
                        ==> real_le (x4$1)
                            (real_add (u$1)
                            (real_div d (real_of_num 2)))
                        ==> real_le (real_add (x4$2) e4) (b$2)
                        ==> x4$2 = real_add (a$2) d
                        ==> real_le (real_add (x4$1) e4) (b$1)
                        ==> real_le (a$1) (x4$1)
                        ==> closed_interval
                            [x4,vector_add x4 (e4 % vec 1)] IN
                            D
                        ==> real_lt (real_of_num 0) e4
                        ==> real_lt d e4
                        ==> real_le
                            (real_add (a$2)
                            (real_div d (real_of_num 2)))
                            (real_add (x1$2) e1)
                        ==> real_le (x1$2)
                            (real_add (a$2)
                            (real_div d (real_of_num 2)))
                        ==> real_le (u$1) (real_add (x1$1) e1)
                        ==> real_le (x1$1) (u$1)
                        ==> real_le (real_add (x1$2) e1) (b$2)
                        ==> real_le (a$2) (x1$2)
                        ==> real_add (x1$1) e1 = u$1
                        ==> real_le (a$1) (x1$1)
                        ==> closed_interval
                            [x1,vector_add x1 (e1 % vec 1)] IN
                            D
                        ==> real_lt (real_of_num 0) e1
                        ==> real_lt d e1
                        ==> F [213]
                    proof
                      let x4 x1 be real^2;
                      let e4 e1 be real;
                      assume real_le (real_add (a$2) d)
                             (real_add (x4$2) e4) [214];
                      assume real_le (x4$2) (real_add (a$2) d) [215];
                      assume real_le
                             (real_add (u$1)
                             (real_div d (real_of_num 2)))
                             (real_add (x4$1) e4) [216];
                      assume real_le (x4$1)
                             (real_add (u$1)
                             (real_div d (real_of_num 2))) [217];
                      assume real_le (real_add (x4$2) e4) (b$2) [218];
                      assume x4$2 = real_add (a$2) d [219];
                      assume real_le (real_add (x4$1) e4) (b$1) [220];
                      assume real_le (a$1) (x4$1) [221];
                      assume closed_interval
                             [x4,vector_add x4 (e4 % vec 1)] IN
                             D [222];
                      assume real_lt (real_of_num 0) e4 [223];
                      assume real_lt d e4 [224];
                      assume real_le
                             (real_add (a$2)
                             (real_div d (real_of_num 2)))
                             (real_add (x1$2) e1) [225];
                      assume real_le (x1$2)
                             (real_add (a$2)
                             (real_div d (real_of_num 2))) [226];
                      assume real_le (u$1) (real_add (x1$1) e1) [227];
                      assume real_le (x1$1) (u$1) [228];
                      assume real_le (real_add (x1$2) e1) (b$2) [229];
                      assume real_le (a$2) (x1$2) [230];
                      assume real_add (x1$1) e1 = u$1 [231];
                      assume real_le (a$1) (x1$1) [232];
                      assume closed_interval
                             [x1,vector_add x1 (e1 % vec 1)] IN
                             D [233];
                      assume real_lt (real_of_num 0) e1 [234];
                      assume real_lt d e1 [235];
                      ~((real_le (x1$2) (real_add (x1$2) e1) \/
                         real_le (x4$1) (real_add (x4$1) e4)) /\
                        ((~(x1$1 = x4$1) \/ ~(x1$2 = real_add (a$2) d)) \/
                         ~(u$1 = real_add (x4$1) e4) \/
                         ~(real_add (x1$2) e1 =
                           real_add (real_add (a$2) d) e4))
                        ==> (real_le (u$1) (x4$1) \/
                             real_le (real_add (x4$1) e4) (x1$1)) \/
                            real_le (real_add (x1$2) e1)
                            (real_add (a$2) d) \/
                            real_le (real_add (real_add (a$2) d) e4)
                            (x1$2)) [236]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),6,5,12,10,14,17,22,21,27,26,25,24,30,212,211,210,209,235,234,233,232,231,230,229,228,227,226,225,224,223,222,221,220,219,218,217,216,215,214;
                      ~((real_le (x1$1) (real_add (x1$1) e1) /\
                         real_le (x1$2) (real_add (x1$2) e1) \/
                         real_le (x4$1) (real_add (x4$1) e4) /\
                         real_le (real_add (a$2) d)
                         (real_add (x4$2) e4)) /\
                        ((~(x1$1 = x4$1) \/ ~(x1$2 = real_add (a$2) d)) \/
                         ~(real_add (x1$1) e1 = real_add (x4$1) e4) \/
                         ~(real_add (x1$2) e1 = real_add (x4$2) e4))
                        ==> (real_le (real_add (x1$1) e1) (x1$1) \/
                             real_le (real_add (x4$1) e4) (x4$1) \/
                             real_le (real_add (x1$1) e1) (x4$1) \/
                             real_le (real_add (x4$1) e4) (x1$1)) \/
                            real_le (real_add (x1$2) e1) (x1$2) \/
                            real_le (real_add (x4$2) e4)
                            (real_add (a$2) d) \/
                            real_le (real_add (x1$2) e1)
                            (real_add (a$2) d) \/
                            real_le (real_add (x4$2) e4) (x1$2)) [237]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_ARITH (parse_term "a + e:real <= a <=> ~(&0 < e)")]),6,5,12,10,14,17,22,21,27,26,25,24,30,212,211,210,209,235,234,233,232,231,230,229,228,227,226,225,224,223,222,221,220,219,218,217,216,215,214,236;
                      ~((real_le (x1$1) (vector_add x1 (e1 % vec 1)$1) /\
                         real_le (x1$2) (vector_add x1 (e1 % vec 1)$2) \/
                         real_le (x4$1) (vector_add x4 (e4 % vec 1)$1) /\
                         real_le (real_add (a$2) d)
                         (vector_add x4 (e4 % vec 1)$2)) /\
                        ((~(x1$1 = x4$1) \/ ~(x1$2 = real_add (a$2) d)) \/
                         ~(vector_add x1 (e1 % vec 1)$1 =
                           vector_add x4 (e4 % vec 1)$1) \/
                         ~(vector_add x1 (e1 % vec 1)$2 =
                           vector_add x4 (e4 % vec 1)$2))
                        ==> (real_le (vector_add x1 (e1 % vec 1)$1)
                             (x1$1) \/
                             real_le (vector_add x4 (e4 % vec 1)$1)
                             (x4$1) \/
                             real_le (vector_add x1 (e1 % vec 1)$1)
                             (x4$1) \/
                             real_le (vector_add x4 (e4 % vec 1)$1)
                             (x1$1)) \/
                            real_le (vector_add x1 (e1 % vec 1)$2)
                            (x1$2) \/
                            real_le (vector_add x4 (e4 % vec 1)$2)
                            (real_add (a$2) d) \/
                            real_le (vector_add x1 (e1 % vec 1)$2)
                            (real_add (a$2) d) \/
                            real_le (vector_add x4 (e4 % vec 1)$2)
                            (x1$2)) [238]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [VECTOR_ADD_COMPONENT;
  VECTOR_MUL_COMPONENT;
  VECTOR_2;
  VEC_COMPONENT;
  REAL_MUL_RID;
  DE_MORGAN_THM;
  INTERVAL_NE_EMPTY]),6,5,12,10,14,17,22,21,27,26,25,24,30,212,211,210,209,235,234,233,232,231,230,229,228,227,226,225,224,223,222,221,220,219,218,217,216,215,214,237;
                      (closed_interval [x1,vector_add x1 (e1 % vec 1)] IN
                       D /\
                       closed_interval [x4,vector_add x4 (e4 % vec 1)] IN
                       D /\
                       ~(closed_interval
                         [x1,vector_add x1 (e1 % vec 1)] =
                         closed_interval
                         [x4,vector_add x4 (e4 % vec 1)])
                       ==> interior
                           (closed_interval
                           [x1,vector_add x1 (e1 % vec 1)]) INTER
                           interior
                           (closed_interval
                           [x4,vector_add x4 (e4 % vec 1)]) =
                           {})
                      ==> F [239]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [EQ_INTERVAL;
  INTERIOR_INTERVAL;
  DISJOINT_INTERVAL;
  CART_EQ;
  DE_MORGAN_THM;
  DIMINDEX_2;
  FORALL_2;
  IN_INTERVAL;
  INTERVAL_NE_EMPTY;
  MESON []
    (parse_term
       "(?i. 1 <= i /\\ i <= 2 /\\ P i) <=>\n      ~(!i. 1 <= i /\\ i <= 2 ==> ~P i)")]),6,5,12,10,14,17,22,21,27,26,25,24,30,212,211,210,209,235,234,233,232,231,230,229,228,227,226,225,224,223,222,221,220,219,218,217,216,215,214,238;
                      (!k1 k2.
                           k1 IN D /\ k2 IN D /\ ~(k1 = k2)
                           ==> interior k1 INTER interior k2 = {})
                      ==> F [240]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (exec_tactic "let iterm n =\n  match n with\n  | 1 -> parse_term \"interval[x1:real^2,x1 + e1 % vec 1]\"\n  | 2 -> parse_term \"interval[x2:real^2,x2 + e2 % vec 1]\"\n  | 3 -> parse_term \"interval[x3:real^2,x3 + e3 % vec 1]\"\n  | 4 -> parse_term \"interval[x4:real^2,x4 + e4 % vec 1]\" in\nlet itspec (m::n::[]) = SPECL [iterm m; iterm n] in\nDISCH_THEN ((o) MP_TAC (itspec [1; 4]))"),6,5,12,10,14,17,22,21,27,26,25,24,30,212,211,210,209,235,234,233,232,231,230,229,228,227,226,225,224,223,222,221,220,219,218,217,216,215,214,239;
                      ~(FINITE D /\
                        (!k.
                             k IN D
                             ==> k SUBSET UNIONS D /\
                                 ~(k = {}) /\
                                 (?a b. k = closed_interval [a,b])) /\
                        (!k1 k2.
                             k1 IN D /\ k2 IN D /\ ~(k1 = k2)
                             ==> interior k1 INTER interior k2 = {}) /\
                        (!k. k IN D ==> cube k) /\
                        pairwise
                        (\k k'.
                             ~(interval_length k = interval_length k'))
                        D) [241]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) ((o) MP_TAC (el 2)) CONJUNCTS)),6,5,12,10,14,17,22,21,27,26,25,24,30,212,211,210,209,235,234,233,232,231,230,229,228,227,226,225,224,223,222,221,220,219,218,217,216,215,214,240;
                      D division_of UNIONS D /\
                      (!k. k IN D ==> cube k) /\
                      pairwise
                      (\k k'.
                           ~(interval_length k = interval_length k'))
                      D
                      ==> F [242]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [division_of; GSYM CONJ_ASSOC]),6,5,12,10,14,17,22,21,27,26,25,24,30,212,211,210,209,235,234,233,232,231,230,229,228,227,226,225,224,223,222,221,220,219,218,217,216,215,214,241;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [cube_dissection]))),6,5,12,10,14,17,22,21,27,26,25,24,30,212,211,210,209,235,234,233,232,231,230,229,228,227,226,225,224,223,222,221,220,219,218,217,216,215,214,242;
                    ~((?x1 e1.
                           real_lt d e1 /\
                           real_lt (real_of_num 0) e1 /\
                           closed_interval
                           [x1,vector_add x1 (e1 % vec 1)] IN
                           D /\
                           real_le (a$1) (x1$1) /\
                           real_add (x1$1) e1 = u$1 /\
                           real_le (a$2) (x1$2) /\
                           real_le (real_add (x1$2) e1) (b$2) /\
                           (real_le (x1$1) (u$1) /\
                            real_le (u$1) (real_add (x1$1) e1)) /\
                           real_le (x1$2)
                           (real_add (a$2)
                           (real_div d (real_of_num 2))) /\
                           real_le
                           (real_add (a$2)
                           (real_div d (real_of_num 2)))
                           (real_add (x1$2) e1)) /\
                      (?x4 e4.
                           real_lt d e4 /\
                           real_lt (real_of_num 0) e4 /\
                           closed_interval
                           [x4,vector_add x4 (e4 % vec 1)] IN
                           D /\
                           real_le (a$1) (x4$1) /\
                           real_le (real_add (x4$1) e4) (b$1) /\
                           x4$2 = real_add (a$2) d /\
                           real_le (real_add (x4$2) e4) (b$2) /\
                           (real_le (x4$1)
                            (real_add (u$1)
                            (real_div d (real_of_num 2))) /\
                            real_le
                            (real_add (u$1)
                            (real_div d (real_of_num 2)))
                            (real_add (x4$1) e4)) /\
                           real_le (x4$2) (real_add (a$2) d) /\
                           real_le (real_add (a$2) d)
                           (real_add (x4$2) e4))) [243]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,12,10,14,17,22,21,27,26,25,24,30,212,211,210,209,213;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,12,10,14,17,22,21,27,26,25,24,30,212,211,210,209,243;
                  real_add (u$2) d = b$2
                  ==> ~(u$2 = a$2)
                  ==> real_add (u$1) d = b$1
                  ==> ~(u$1 = a$1)
                  ==> (~(u$1 = a$1)
                       ==> (?x1 e1.
                                real_lt d e1 /\
                                real_lt (real_of_num 0) e1 /\
                                closed_interval
                                [x1,vector_add x1 (e1 % vec 1)] IN
                                D /\
                                real_le (a$1) (x1$1) /\
                                real_add (x1$1) e1 = u$1 /\
                                real_le (a$2) (x1$2) /\
                                real_le (real_add (x1$2) e1) (b$2) /\
                                (real_le (x1$1) (u$1) /\
                                 real_le (u$1) (real_add (x1$1) e1)) /\
                                real_le (x1$2)
                                (real_add (u$2)
                                (real_div d (real_of_num 2))) /\
                                real_le
                                (real_add (u$2)
                                (real_div d (real_of_num 2)))
                                (real_add (x1$2) e1))) /\
                      (~(u$2 = a$2)
                       ==> (?x2 e2.
                                real_lt d e2 /\
                                real_lt (real_of_num 0) e2 /\
                                closed_interval
                                [x2,vector_add x2 (e2 % vec 1)] IN
                                D /\
                                real_le (a$1) (x2$1) /\
                                real_le (real_add (x2$1) e2) (b$1) /\
                                real_le (a$2) (x2$2) /\
                                real_add (x2$2) e2 = u$2 /\
                                (real_le (x2$1)
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2))) /\
                                 real_le
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2)))
                                 (real_add (x2$1) e2)) /\
                                real_le (x2$2) (u$2) /\
                                real_le (u$2) (real_add (x2$2) e2))) /\
                      (~(real_add (u$1) d = b$1)
                       ==> (?x3 e3.
                                real_lt d e3 /\
                                real_lt (real_of_num 0) e3 /\
                                closed_interval
                                [x3,vector_add x3 (e3 % vec 1)] IN
                                D /\
                                x3$1 = real_add (u$1) d /\
                                real_le (real_add (x3$1) e3) (b$1) /\
                                real_le (a$2) (x3$2) /\
                                real_le (real_add (x3$2) e3) (b$2) /\
                                (real_le (x3$1) (real_add (u$1) d) /\
                                 real_le (real_add (u$1) d)
                                 (real_add (x3$1) e3)) /\
                                real_le (x3$2)
                                (real_add (u$2)
                                (real_div d (real_of_num 2))) /\
                                real_le
                                (real_add (u$2)
                                (real_div d (real_of_num 2)))
                                (real_add (x3$2) e3))) /\
                      (~(real_add (u$2) d = b$2)
                       ==> (?x4 e4.
                                real_lt d e4 /\
                                real_lt (real_of_num 0) e4 /\
                                closed_interval
                                [x4,vector_add x4 (e4 % vec 1)] IN
                                D /\
                                real_le (a$1) (x4$1) /\
                                real_le (real_add (x4$1) e4) (b$1) /\
                                x4$2 = real_add (u$2) d /\
                                real_le (real_add (x4$2) e4) (b$2) /\
                                (real_le (x4$1)
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2))) /\
                                 real_le
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2)))
                                 (real_add (x4$1) e4)) /\
                                real_le (x4$2) (real_add (u$2) d) /\
                                real_le (real_add (u$2) d)
                                (real_add (x4$2) e4)))
                  ==> u$1 = a$1 /\
                      u$2 = a$2 /\
                      real_add (u$1) d = b$1 /\
                      real_add (u$2) d = b$2 \/
                      ~(u$1 = a$1) /\
                      ~(real_add (u$1) d = b$1) /\
                      ~(u$2 = a$2) /\
                      ~(real_add (u$2) d = b$2) [244]
                  proof
                    assume real_add (u$2) d = b$2 [245];
                    assume ~(u$2 = a$2) [246];
                    assume real_add (u$1) d = b$1 [247];
                    assume ~(u$1 = a$1) [248];
                    !x2 x1 e2 e1.
                        real_le (u$2) (real_add (x2$2) e2)
                        ==> real_le (x2$2) (u$2)
                        ==> real_le
                            (real_add (u$1)
                            (real_div d (real_of_num 2)))
                            (real_add (x2$1) e2)
                        ==> real_le (x2$1)
                            (real_add (u$1)
                            (real_div d (real_of_num 2)))
                        ==> real_add (x2$2) e2 = u$2
                        ==> real_le (a$2) (x2$2)
                        ==> real_le (real_add (x2$1) e2) (b$1)
                        ==> real_le (a$1) (x2$1)
                        ==> closed_interval
                            [x2,vector_add x2 (e2 % vec 1)] IN
                            D
                        ==> real_lt (real_of_num 0) e2
                        ==> real_lt d e2
                        ==> real_le
                            (real_add (u$2)
                            (real_div d (real_of_num 2)))
                            (real_add (x1$2) e1)
                        ==> real_le (x1$2)
                            (real_add (u$2)
                            (real_div d (real_of_num 2)))
                        ==> real_le (u$1) (real_add (x1$1) e1)
                        ==> real_le (x1$1) (u$1)
                        ==> real_le (real_add (x1$2) e1) (b$2)
                        ==> real_le (a$2) (x1$2)
                        ==> real_add (x1$1) e1 = u$1
                        ==> real_le (a$1) (x1$1)
                        ==> closed_interval
                            [x1,vector_add x1 (e1 % vec 1)] IN
                            D
                        ==> real_lt (real_of_num 0) e1
                        ==> real_lt d e1
                        ==> F [249]
                    proof
                      let x2 x1 be real^2;
                      let e2 e1 be real;
                      assume real_le (u$2) (real_add (x2$2) e2) [250];
                      assume real_le (x2$2) (u$2) [251];
                      assume real_le
                             (real_add (u$1)
                             (real_div d (real_of_num 2)))
                             (real_add (x2$1) e2) [252];
                      assume real_le (x2$1)
                             (real_add (u$1)
                             (real_div d (real_of_num 2))) [253];
                      assume real_add (x2$2) e2 = u$2 [254];
                      assume real_le (a$2) (x2$2) [255];
                      assume real_le (real_add (x2$1) e2) (b$1) [256];
                      assume real_le (a$1) (x2$1) [257];
                      assume closed_interval
                             [x2,vector_add x2 (e2 % vec 1)] IN
                             D [258];
                      assume real_lt (real_of_num 0) e2 [259];
                      assume real_lt d e2 [260];
                      assume real_le
                             (real_add (u$2)
                             (real_div d (real_of_num 2)))
                             (real_add (x1$2) e1) [261];
                      assume real_le (x1$2)
                             (real_add (u$2)
                             (real_div d (real_of_num 2))) [262];
                      assume real_le (u$1) (real_add (x1$1) e1) [263];
                      assume real_le (x1$1) (u$1) [264];
                      assume real_le (real_add (x1$2) e1) (b$2) [265];
                      assume real_le (a$2) (x1$2) [266];
                      assume real_add (x1$1) e1 = u$1 [267];
                      assume real_le (a$1) (x1$1) [268];
                      assume closed_interval
                             [x1,vector_add x1 (e1 % vec 1)] IN
                             D [269];
                      assume real_lt (real_of_num 0) e1 [270];
                      assume real_lt d e1 [271];
                      ~((real_le (x1$2) (real_add (x1$2) e1) \/
                         real_le (x2$1) (real_add (x2$1) e2)) /\
                        ((~(x1$1 = x2$1) \/ ~(x1$2 = x2$2)) \/
                         ~(u$1 = real_add (x2$1) e2) \/
                         ~(real_add (x1$2) e1 = u$2))
                        ==> (real_le (u$1) (x2$1) \/
                             real_le (real_add (x2$1) e2) (x1$1)) \/
                            real_le (real_add (x1$2) e1) (x2$2) \/
                            real_le (u$2) (x1$2)) [272]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),6,5,12,10,14,17,22,21,27,26,25,24,30,248,247,246,245,271,270,269,268,267,266,265,264,263,262,261,260,259,258,257,256,255,254,253,252,251,250;
                      ~((real_le (x1$1) (real_add (x1$1) e1) /\
                         real_le (x1$2) (real_add (x1$2) e1) \/
                         real_le (x2$1) (real_add (x2$1) e2) /\
                         real_le (x2$2) (real_add (x2$2) e2)) /\
                        ((~(x1$1 = x2$1) \/ ~(x1$2 = x2$2)) \/
                         ~(real_add (x1$1) e1 = real_add (x2$1) e2) \/
                         ~(real_add (x1$2) e1 = real_add (x2$2) e2))
                        ==> (real_le (real_add (x1$1) e1) (x1$1) \/
                             real_le (real_add (x2$1) e2) (x2$1) \/
                             real_le (real_add (x1$1) e1) (x2$1) \/
                             real_le (real_add (x2$1) e2) (x1$1)) \/
                            real_le (real_add (x1$2) e1) (x1$2) \/
                            real_le (real_add (x2$2) e2) (x2$2) \/
                            real_le (real_add (x1$2) e1) (x2$2) \/
                            real_le (real_add (x2$2) e2) (x1$2)) [273]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_ARITH (parse_term "a + e:real <= a <=> ~(&0 < e)")]),6,5,12,10,14,17,22,21,27,26,25,24,30,248,247,246,245,271,270,269,268,267,266,265,264,263,262,261,260,259,258,257,256,255,254,253,252,251,250,272;
                      ~((real_le (x1$1) (vector_add x1 (e1 % vec 1)$1) /\
                         real_le (x1$2) (vector_add x1 (e1 % vec 1)$2) \/
                         real_le (x2$1) (vector_add x2 (e2 % vec 1)$1) /\
                         real_le (x2$2) (vector_add x2 (e2 % vec 1)$2)) /\
                        ((~(x1$1 = x2$1) \/ ~(x1$2 = x2$2)) \/
                         ~(vector_add x1 (e1 % vec 1)$1 =
                           vector_add x2 (e2 % vec 1)$1) \/
                         ~(vector_add x1 (e1 % vec 1)$2 =
                           vector_add x2 (e2 % vec 1)$2))
                        ==> (real_le (vector_add x1 (e1 % vec 1)$1)
                             (x1$1) \/
                             real_le (vector_add x2 (e2 % vec 1)$1)
                             (x2$1) \/
                             real_le (vector_add x1 (e1 % vec 1)$1)
                             (x2$1) \/
                             real_le (vector_add x2 (e2 % vec 1)$1)
                             (x1$1)) \/
                            real_le (vector_add x1 (e1 % vec 1)$2)
                            (x1$2) \/
                            real_le (vector_add x2 (e2 % vec 1)$2)
                            (x2$2) \/
                            real_le (vector_add x1 (e1 % vec 1)$2)
                            (x2$2) \/
                            real_le (vector_add x2 (e2 % vec 1)$2)
                            (x1$2)) [274]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [VECTOR_ADD_COMPONENT;
  VECTOR_MUL_COMPONENT;
  VECTOR_2;
  VEC_COMPONENT;
  REAL_MUL_RID;
  DE_MORGAN_THM;
  INTERVAL_NE_EMPTY]),6,5,12,10,14,17,22,21,27,26,25,24,30,248,247,246,245,271,270,269,268,267,266,265,264,263,262,261,260,259,258,257,256,255,254,253,252,251,250,273;
                      (closed_interval [x1,vector_add x1 (e1 % vec 1)] IN
                       D /\
                       closed_interval [x2,vector_add x2 (e2 % vec 1)] IN
                       D /\
                       ~(closed_interval
                         [x1,vector_add x1 (e1 % vec 1)] =
                         closed_interval
                         [x2,vector_add x2 (e2 % vec 1)])
                       ==> interior
                           (closed_interval
                           [x1,vector_add x1 (e1 % vec 1)]) INTER
                           interior
                           (closed_interval
                           [x2,vector_add x2 (e2 % vec 1)]) =
                           {})
                      ==> F [275]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [EQ_INTERVAL;
  INTERIOR_INTERVAL;
  DISJOINT_INTERVAL;
  CART_EQ;
  DE_MORGAN_THM;
  DIMINDEX_2;
  FORALL_2;
  IN_INTERVAL;
  INTERVAL_NE_EMPTY;
  MESON []
    (parse_term
       "(?i. 1 <= i /\\ i <= 2 /\\ P i) <=>\n      ~(!i. 1 <= i /\\ i <= 2 ==> ~P i)")]),6,5,12,10,14,17,22,21,27,26,25,24,30,248,247,246,245,271,270,269,268,267,266,265,264,263,262,261,260,259,258,257,256,255,254,253,252,251,250,274;
                      (!k1 k2.
                           k1 IN D /\ k2 IN D /\ ~(k1 = k2)
                           ==> interior k1 INTER interior k2 = {})
                      ==> F [276]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (exec_tactic "let iterm n =\n  match n with\n  | 1 -> parse_term \"interval[x1:real^2,x1 + e1 % vec 1]\"\n  | 2 -> parse_term \"interval[x2:real^2,x2 + e2 % vec 1]\"\n  | 3 -> parse_term \"interval[x3:real^2,x3 + e3 % vec 1]\"\n  | 4 -> parse_term \"interval[x4:real^2,x4 + e4 % vec 1]\" in\nlet itspec (m::n::[]) = SPECL [iterm m; iterm n] in\nDISCH_THEN ((o) MP_TAC (itspec [1; 2]))"),6,5,12,10,14,17,22,21,27,26,25,24,30,248,247,246,245,271,270,269,268,267,266,265,264,263,262,261,260,259,258,257,256,255,254,253,252,251,250,275;
                      ~(FINITE D /\
                        (!k.
                             k IN D
                             ==> k SUBSET UNIONS D /\
                                 ~(k = {}) /\
                                 (?a b. k = closed_interval [a,b])) /\
                        (!k1 k2.
                             k1 IN D /\ k2 IN D /\ ~(k1 = k2)
                             ==> interior k1 INTER interior k2 = {}) /\
                        (!k. k IN D ==> cube k) /\
                        pairwise
                        (\k k'.
                             ~(interval_length k = interval_length k'))
                        D) [277]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) ((o) MP_TAC (el 2)) CONJUNCTS)),6,5,12,10,14,17,22,21,27,26,25,24,30,248,247,246,245,271,270,269,268,267,266,265,264,263,262,261,260,259,258,257,256,255,254,253,252,251,250,276;
                      D division_of UNIONS D /\
                      (!k. k IN D ==> cube k) /\
                      pairwise
                      (\k k'.
                           ~(interval_length k = interval_length k'))
                      D
                      ==> F [278]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [division_of; GSYM CONJ_ASSOC]),6,5,12,10,14,17,22,21,27,26,25,24,30,248,247,246,245,271,270,269,268,267,266,265,264,263,262,261,260,259,258,257,256,255,254,253,252,251,250,277;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [cube_dissection]))),6,5,12,10,14,17,22,21,27,26,25,24,30,248,247,246,245,271,270,269,268,267,266,265,264,263,262,261,260,259,258,257,256,255,254,253,252,251,250,278;
                    ~((?x1 e1.
                           real_lt d e1 /\
                           real_lt (real_of_num 0) e1 /\
                           closed_interval
                           [x1,vector_add x1 (e1 % vec 1)] IN
                           D /\
                           real_le (a$1) (x1$1) /\
                           real_add (x1$1) e1 = u$1 /\
                           real_le (a$2) (x1$2) /\
                           real_le (real_add (x1$2) e1) (b$2) /\
                           (real_le (x1$1) (u$1) /\
                            real_le (u$1) (real_add (x1$1) e1)) /\
                           real_le (x1$2)
                           (real_add (u$2)
                           (real_div d (real_of_num 2))) /\
                           real_le
                           (real_add (u$2)
                           (real_div d (real_of_num 2)))
                           (real_add (x1$2) e1)) /\
                      (?x2 e2.
                           real_lt d e2 /\
                           real_lt (real_of_num 0) e2 /\
                           closed_interval
                           [x2,vector_add x2 (e2 % vec 1)] IN
                           D /\
                           real_le (a$1) (x2$1) /\
                           real_le (real_add (x2$1) e2) (b$1) /\
                           real_le (a$2) (x2$2) /\
                           real_add (x2$2) e2 = u$2 /\
                           (real_le (x2$1)
                            (real_add (u$1)
                            (real_div d (real_of_num 2))) /\
                            real_le
                            (real_add (u$1)
                            (real_div d (real_of_num 2)))
                            (real_add (x2$1) e2)) /\
                           real_le (x2$2) (u$2) /\
                           real_le (u$2) (real_add (x2$2) e2))) [279]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,12,10,14,17,22,21,27,26,25,24,30,248,247,246,245,249;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,12,10,14,17,22,21,27,26,25,24,30,248,247,246,245,279;
                  ~(real_add (u$2) d = b$2)
                  ==> ~(u$2 = a$2)
                  ==> real_add (u$1) d = b$1
                  ==> ~(u$1 = a$1)
                  ==> (~(u$1 = a$1)
                       ==> (?x1 e1.
                                real_lt d e1 /\
                                real_lt (real_of_num 0) e1 /\
                                closed_interval
                                [x1,vector_add x1 (e1 % vec 1)] IN
                                D /\
                                real_le (a$1) (x1$1) /\
                                real_add (x1$1) e1 = u$1 /\
                                real_le (a$2) (x1$2) /\
                                real_le (real_add (x1$2) e1) (b$2) /\
                                (real_le (x1$1) (u$1) /\
                                 real_le (u$1) (real_add (x1$1) e1)) /\
                                real_le (x1$2)
                                (real_add (u$2)
                                (real_div d (real_of_num 2))) /\
                                real_le
                                (real_add (u$2)
                                (real_div d (real_of_num 2)))
                                (real_add (x1$2) e1))) /\
                      (~(u$2 = a$2)
                       ==> (?x2 e2.
                                real_lt d e2 /\
                                real_lt (real_of_num 0) e2 /\
                                closed_interval
                                [x2,vector_add x2 (e2 % vec 1)] IN
                                D /\
                                real_le (a$1) (x2$1) /\
                                real_le (real_add (x2$1) e2) (b$1) /\
                                real_le (a$2) (x2$2) /\
                                real_add (x2$2) e2 = u$2 /\
                                (real_le (x2$1)
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2))) /\
                                 real_le
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2)))
                                 (real_add (x2$1) e2)) /\
                                real_le (x2$2) (u$2) /\
                                real_le (u$2) (real_add (x2$2) e2))) /\
                      (~(real_add (u$1) d = b$1)
                       ==> (?x3 e3.
                                real_lt d e3 /\
                                real_lt (real_of_num 0) e3 /\
                                closed_interval
                                [x3,vector_add x3 (e3 % vec 1)] IN
                                D /\
                                x3$1 = real_add (u$1) d /\
                                real_le (real_add (x3$1) e3) (b$1) /\
                                real_le (a$2) (x3$2) /\
                                real_le (real_add (x3$2) e3) (b$2) /\
                                (real_le (x3$1) (real_add (u$1) d) /\
                                 real_le (real_add (u$1) d)
                                 (real_add (x3$1) e3)) /\
                                real_le (x3$2)
                                (real_add (u$2)
                                (real_div d (real_of_num 2))) /\
                                real_le
                                (real_add (u$2)
                                (real_div d (real_of_num 2)))
                                (real_add (x3$2) e3))) /\
                      (~(real_add (u$2) d = b$2)
                       ==> (?x4 e4.
                                real_lt d e4 /\
                                real_lt (real_of_num 0) e4 /\
                                closed_interval
                                [x4,vector_add x4 (e4 % vec 1)] IN
                                D /\
                                real_le (a$1) (x4$1) /\
                                real_le (real_add (x4$1) e4) (b$1) /\
                                x4$2 = real_add (u$2) d /\
                                real_le (real_add (x4$2) e4) (b$2) /\
                                (real_le (x4$1)
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2))) /\
                                 real_le
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2)))
                                 (real_add (x4$1) e4)) /\
                                real_le (x4$2) (real_add (u$2) d) /\
                                real_le (real_add (u$2) d)
                                (real_add (x4$2) e4)))
                  ==> u$1 = a$1 /\
                      u$2 = a$2 /\
                      real_add (u$1) d = b$1 /\
                      real_add (u$2) d = b$2 \/
                      ~(u$1 = a$1) /\
                      ~(real_add (u$1) d = b$1) /\
                      ~(u$2 = a$2) /\
                      ~(real_add (u$2) d = b$2) [280]
                  proof
                    assume ~(real_add (u$2) d = b$2) [281];
                    assume ~(u$2 = a$2) [282];
                    assume real_add (u$1) d = b$1 [283];
                    assume ~(u$1 = a$1) [284];
                    !x4 x2 x1 e4 e2 e1.
                        real_le (real_add (u$2) d) (real_add (x4$2) e4)
                        ==> real_le (x4$2) (real_add (u$2) d)
                        ==> real_le
                            (real_add (u$1)
                            (real_div d (real_of_num 2)))
                            (real_add (x4$1) e4)
                        ==> real_le (x4$1)
                            (real_add (u$1)
                            (real_div d (real_of_num 2)))
                        ==> real_le (real_add (x4$2) e4) (b$2)
                        ==> x4$2 = real_add (u$2) d
                        ==> real_le (real_add (x4$1) e4) (b$1)
                        ==> real_le (a$1) (x4$1)
                        ==> closed_interval
                            [x4,vector_add x4 (e4 % vec 1)] IN
                            D
                        ==> real_lt (real_of_num 0) e4
                        ==> real_lt d e4
                        ==> real_le (u$2) (real_add (x2$2) e2)
                        ==> real_le (x2$2) (u$2)
                        ==> real_le
                            (real_add (u$1)
                            (real_div d (real_of_num 2)))
                            (real_add (x2$1) e2)
                        ==> real_le (x2$1)
                            (real_add (u$1)
                            (real_div d (real_of_num 2)))
                        ==> real_add (x2$2) e2 = u$2
                        ==> real_le (a$2) (x2$2)
                        ==> real_le (real_add (x2$1) e2) (b$1)
                        ==> real_le (a$1) (x2$1)
                        ==> closed_interval
                            [x2,vector_add x2 (e2 % vec 1)] IN
                            D
                        ==> real_lt (real_of_num 0) e2
                        ==> real_lt d e2
                        ==> real_le
                            (real_add (u$2)
                            (real_div d (real_of_num 2)))
                            (real_add (x1$2) e1)
                        ==> real_le (x1$2)
                            (real_add (u$2)
                            (real_div d (real_of_num 2)))
                        ==> real_le (u$1) (real_add (x1$1) e1)
                        ==> real_le (x1$1) (u$1)
                        ==> real_le (real_add (x1$2) e1) (b$2)
                        ==> real_le (a$2) (x1$2)
                        ==> real_add (x1$1) e1 = u$1
                        ==> real_le (a$1) (x1$1)
                        ==> closed_interval
                            [x1,vector_add x1 (e1 % vec 1)] IN
                            D
                        ==> real_lt (real_of_num 0) e1
                        ==> real_lt d e1
                        ==> F [285]
                    proof
                      let x4 x2 x1 be real^2;
                      let e4 e2 e1 be real;
                      assume real_le (real_add (u$2) d)
                             (real_add (x4$2) e4) [286];
                      assume real_le (x4$2) (real_add (u$2) d) [287];
                      assume real_le
                             (real_add (u$1)
                             (real_div d (real_of_num 2)))
                             (real_add (x4$1) e4) [288];
                      assume real_le (x4$1)
                             (real_add (u$1)
                             (real_div d (real_of_num 2))) [289];
                      assume real_le (real_add (x4$2) e4) (b$2) [290];
                      assume x4$2 = real_add (u$2) d [291];
                      assume real_le (real_add (x4$1) e4) (b$1) [292];
                      assume real_le (a$1) (x4$1) [293];
                      assume closed_interval
                             [x4,vector_add x4 (e4 % vec 1)] IN
                             D [294];
                      assume real_lt (real_of_num 0) e4 [295];
                      assume real_lt d e4 [296];
                      assume real_le (u$2) (real_add (x2$2) e2) [297];
                      assume real_le (x2$2) (u$2) [298];
                      assume real_le
                             (real_add (u$1)
                             (real_div d (real_of_num 2)))
                             (real_add (x2$1) e2) [299];
                      assume real_le (x2$1)
                             (real_add (u$1)
                             (real_div d (real_of_num 2))) [300];
                      assume real_add (x2$2) e2 = u$2 [301];
                      assume real_le (a$2) (x2$2) [302];
                      assume real_le (real_add (x2$1) e2) (b$1) [303];
                      assume real_le (a$1) (x2$1) [304];
                      assume closed_interval
                             [x2,vector_add x2 (e2 % vec 1)] IN
                             D [305];
                      assume real_lt (real_of_num 0) e2 [306];
                      assume real_lt d e2 [307];
                      assume real_le
                             (real_add (u$2)
                             (real_div d (real_of_num 2)))
                             (real_add (x1$2) e1) [308];
                      assume real_le (x1$2)
                             (real_add (u$2)
                             (real_div d (real_of_num 2))) [309];
                      assume real_le (u$1) (real_add (x1$1) e1) [310];
                      assume real_le (x1$1) (u$1) [311];
                      assume real_le (real_add (x1$2) e1) (b$2) [312];
                      assume real_le (a$2) (x1$2) [313];
                      assume real_add (x1$1) e1 = u$1 [314];
                      assume real_le (a$1) (x1$1) [315];
                      assume closed_interval
                             [x1,vector_add x1 (e1 % vec 1)] IN
                             D [316];
                      assume real_lt (real_of_num 0) e1 [317];
                      assume real_lt d e1 [318];
                      real_le (u$1) (x4$1)
                      ==> ~((real_le (x1$2) (real_add (x1$2) e1) \/
                             real_le (x2$1) (real_add (x2$1) e2)) /\
                            ((~(x1$1 = x2$1) \/ ~(x1$2 = x2$2)) \/
                             ~(u$1 = real_add (x2$1) e2) \/
                             ~(real_add (x1$2) e1 = u$2))
                            ==> (real_le (u$1) (x2$1) \/
                                 real_le (real_add (x2$1) e2) (x1$1)) \/
                                real_le (real_add (x1$2) e1) (x2$2) \/
                                real_le (u$2) (x1$2)) [319]
                      proof
                        assume real_le (u$1) (x4$1) [320];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),6,5,12,10,14,17,22,21,27,26,25,24,30,284,283,282,281,318,317,316,315,314,313,312,311,310,309,308,307,306,305,304,303,302,301,300,299,298,297,296,295,294,293,292,291,290,289,288,287,286,320;
                      real_le (real_add (x4$1) e4) (x1$1)
                      ==> ~((real_le (x1$2) (real_add (x1$2) e1) \/
                             real_le (x2$1) (real_add (x2$1) e2)) /\
                            ((~(x1$1 = x2$1) \/ ~(x1$2 = x2$2)) \/
                             ~(u$1 = real_add (x2$1) e2) \/
                             ~(real_add (x1$2) e1 = u$2))
                            ==> (real_le (u$1) (x2$1) \/
                                 real_le (real_add (x2$1) e2) (x1$1)) \/
                                real_le (real_add (x1$2) e1) (x2$2) \/
                                real_le (u$2) (x1$2)) [321]
                      proof
                        assume real_le (real_add (x4$1) e4) (x1$1) [322];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),6,5,12,10,14,17,22,21,27,26,25,24,30,284,283,282,281,318,317,316,315,314,313,312,311,310,309,308,307,306,305,304,303,302,301,300,299,298,297,296,295,294,293,292,291,290,289,288,287,286,322;
                      real_le (real_add (x1$2) e1) (real_add (u$2) d)
                      ==> ~((real_le (x1$2) (real_add (x1$2) e1) \/
                             real_le (x2$1) (real_add (x2$1) e2)) /\
                            ((~(x1$1 = x2$1) \/ ~(x1$2 = x2$2)) \/
                             ~(u$1 = real_add (x2$1) e2) \/
                             ~(real_add (x1$2) e1 = u$2))
                            ==> (real_le (u$1) (x2$1) \/
                                 real_le (real_add (x2$1) e2) (x1$1)) \/
                                real_le (real_add (x1$2) e1) (x2$2) \/
                                real_le (u$2) (x1$2)) [323]
                      proof
                        assume real_le (real_add (x1$2) e1)
                               (real_add (u$2) d) [324];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),6,5,12,10,14,17,22,21,27,26,25,24,30,284,283,282,281,318,317,316,315,314,313,312,311,310,309,308,307,306,305,304,303,302,301,300,299,298,297,296,295,294,293,292,291,290,289,288,287,286,324;
                      real_le (real_add (real_add (u$2) d) e4) (x1$2)
                      ==> ~((real_le (x1$2) (real_add (x1$2) e1) \/
                             real_le (x2$1) (real_add (x2$1) e2)) /\
                            ((~(x1$1 = x2$1) \/ ~(x1$2 = x2$2)) \/
                             ~(u$1 = real_add (x2$1) e2) \/
                             ~(real_add (x1$2) e1 = u$2))
                            ==> (real_le (u$1) (x2$1) \/
                                 real_le (real_add (x2$1) e2) (x1$1)) \/
                                real_le (real_add (x1$2) e1) (x2$2) \/
                                real_le (u$2) (x1$2)) [325]
                      proof
                        assume real_le (real_add (real_add (u$2) d) e4)
                               (x1$2) [326];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),6,5,12,10,14,17,22,21,27,26,25,24,30,284,283,282,281,318,317,316,315,314,313,312,311,310,309,308,307,306,305,304,303,302,301,300,299,298,297,296,295,294,293,292,291,290,289,288,287,286,326;
                      ((real_le (x1$2) (real_add (x1$2) e1) \/
                        real_le (x4$1) (real_add (x4$1) e4)) /\
                       ((~(x1$1 = x4$1) \/ ~(x1$2 = real_add (u$2) d)) \/
                        ~(u$1 = real_add (x4$1) e4) \/
                        ~(real_add (x1$2) e1 =
                          real_add (real_add (u$2) d) e4))
                       ==> (real_le (u$1) (x4$1) \/
                            real_le (real_add (x4$1) e4) (x1$1)) \/
                           real_le (real_add (x1$2) e1)
                           (real_add (u$2) d) \/
                           real_le (real_add (real_add (u$2) d) e4)
                           (x1$2))
                      ==> ~((real_le (x1$2) (real_add (x1$2) e1) \/
                             real_le (x2$1) (real_add (x2$1) e2)) /\
                            ((~(x1$1 = x2$1) \/ ~(x1$2 = x2$2)) \/
                             ~(u$1 = real_add (x2$1) e2) \/
                             ~(real_add (x1$2) e1 = u$2))
                            ==> (real_le (u$1) (x2$1) \/
                                 real_le (real_add (x2$1) e2) (x1$1)) \/
                                real_le (real_add (x1$2) e1) (x2$2) \/
                                real_le (u$2) (x1$2)) [327]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 4 (REPEAT (thenl_ ANTS_TAC [ASM_REAL_ARITH_TAC; STRIP_TAC])),6,5,12,10,14,17,22,21,27,26,25,24,30,284,283,282,281,318,317,316,315,314,313,312,311,310,309,308,307,306,305,304,303,302,301,300,299,298,297,296,295,294,293,292,291,290,289,288,287,286,319,321,323,325;
                      ((real_le (x2$1) (real_add (x2$1) e2) /\
                        real_le (x2$2) (real_add (x2$2) e2) \/
                        real_le (x4$1) (real_add (x4$1) e4) /\
                        real_le (real_add (u$2) d) (real_add (x4$2) e4)) /\
                       ((~(x2$1 = x4$1) \/ ~(x2$2 = real_add (u$2) d)) \/
                        ~(real_add (x2$1) e2 = real_add (x4$1) e4) \/
                        ~(real_add (x2$2) e2 = real_add (x4$2) e4))
                       ==> (real_le (real_add (x2$1) e2) (x2$1) \/
                            real_le (real_add (x4$1) e4) (x4$1) \/
                            real_le (real_add (x2$1) e2) (x4$1) \/
                            real_le (real_add (x4$1) e4) (x2$1)) \/
                           real_le (real_add (x2$2) e2) (x2$2) \/
                           real_le (real_add (x4$2) e4)
                           (real_add (u$2) d) \/
                           real_le (real_add (x2$2) e2)
                           (real_add (u$2) d) \/
                           real_le (real_add (x4$2) e4) (x2$2))
                      ==> ((real_le (x1$1) (real_add (x1$1) e1) /\
                            real_le (x1$2) (real_add (x1$2) e1) \/
                            real_le (x4$1) (real_add (x4$1) e4) /\
                            real_le (real_add (u$2) d)
                            (real_add (x4$2) e4)) /\
                           ((~(x1$1 = x4$1) \/
                             ~(x1$2 = real_add (u$2) d)) \/
                            ~(real_add (x1$1) e1 = real_add (x4$1) e4) \/
                            ~(real_add (x1$2) e1 = real_add (x4$2) e4))
                           ==> (real_le (real_add (x1$1) e1) (x1$1) \/
                                real_le (real_add (x4$1) e4) (x4$1) \/
                                real_le (real_add (x1$1) e1) (x4$1) \/
                                real_le (real_add (x4$1) e4) (x1$1)) \/
                               real_le (real_add (x1$2) e1) (x1$2) \/
                               real_le (real_add (x4$2) e4)
                               (real_add (u$2) d) \/
                               real_le (real_add (x1$2) e1)
                               (real_add (u$2) d) \/
                               real_le (real_add (x4$2) e4) (x1$2))
                      ==> ~((real_le (x1$1) (real_add (x1$1) e1) /\
                             real_le (x1$2) (real_add (x1$2) e1) \/
                             real_le (x2$1) (real_add (x2$1) e2) /\
                             real_le (x2$2) (real_add (x2$2) e2)) /\
                            ((~(x1$1 = x2$1) \/ ~(x1$2 = x2$2)) \/
                             ~(real_add (x1$1) e1 = real_add (x2$1) e2) \/
                             ~(real_add (x1$2) e1 = real_add (x2$2) e2))
                            ==> (real_le (real_add (x1$1) e1) (x1$1) \/
                                 real_le (real_add (x2$1) e2) (x2$1) \/
                                 real_le (real_add (x1$1) e1) (x2$1) \/
                                 real_le (real_add (x2$1) e2) (x1$1)) \/
                                real_le (real_add (x1$2) e1) (x1$2) \/
                                real_le (real_add (x2$2) e2) (x2$2) \/
                                real_le (real_add (x1$2) e1) (x2$2) \/
                                real_le (real_add (x2$2) e2) (x1$2)) [328]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_ARITH (parse_term "a + e:real <= a <=> ~(&0 < e)")]),6,5,12,10,14,17,22,21,27,26,25,24,30,284,283,282,281,318,317,316,315,314,313,312,311,310,309,308,307,306,305,304,303,302,301,300,299,298,297,296,295,294,293,292,291,290,289,288,287,286,327;
                      ((real_le (x2$1) (vector_add x2 (e2 % vec 1)$1) /\
                        real_le (x2$2) (vector_add x2 (e2 % vec 1)$2) \/
                        real_le (x4$1) (vector_add x4 (e4 % vec 1)$1) /\
                        real_le (real_add (u$2) d)
                        (vector_add x4 (e4 % vec 1)$2)) /\
                       ((~(x2$1 = x4$1) \/ ~(x2$2 = real_add (u$2) d)) \/
                        ~(vector_add x2 (e2 % vec 1)$1 =
                          vector_add x4 (e4 % vec 1)$1) \/
                        ~(vector_add x2 (e2 % vec 1)$2 =
                          vector_add x4 (e4 % vec 1)$2))
                       ==> (real_le (vector_add x2 (e2 % vec 1)$1)
                            (x2$1) \/
                            real_le (vector_add x4 (e4 % vec 1)$1)
                            (x4$1) \/
                            real_le (vector_add x2 (e2 % vec 1)$1)
                            (x4$1) \/
                            real_le (vector_add x4 (e4 % vec 1)$1)
                            (x2$1)) \/
                           real_le (vector_add x2 (e2 % vec 1)$2)
                           (x2$2) \/
                           real_le (vector_add x4 (e4 % vec 1)$2)
                           (real_add (u$2) d) \/
                           real_le (vector_add x2 (e2 % vec 1)$2)
                           (real_add (u$2) d) \/
                           real_le (vector_add x4 (e4 % vec 1)$2)
                           (x2$2))
                      ==> ((real_le (x1$1)
                            (vector_add x1 (e1 % vec 1)$1) /\
                            real_le (x1$2)
                            (vector_add x1 (e1 % vec 1)$2) \/
                            real_le (x4$1)
                            (vector_add x4 (e4 % vec 1)$1) /\
                            real_le (real_add (u$2) d)
                            (vector_add x4 (e4 % vec 1)$2)) /\
                           ((~(x1$1 = x4$1) \/
                             ~(x1$2 = real_add (u$2) d)) \/
                            ~(vector_add x1 (e1 % vec 1)$1 =
                              vector_add x4 (e4 % vec 1)$1) \/
                            ~(vector_add x1 (e1 % vec 1)$2 =
                              vector_add x4 (e4 % vec 1)$2))
                           ==> (real_le (vector_add x1 (e1 % vec 1)$1)
                                (x1$1) \/
                                real_le (vector_add x4 (e4 % vec 1)$1)
                                (x4$1) \/
                                real_le (vector_add x1 (e1 % vec 1)$1)
                                (x4$1) \/
                                real_le (vector_add x4 (e4 % vec 1)$1)
                                (x1$1)) \/
                               real_le (vector_add x1 (e1 % vec 1)$2)
                               (x1$2) \/
                               real_le (vector_add x4 (e4 % vec 1)$2)
                               (real_add (u$2) d) \/
                               real_le (vector_add x1 (e1 % vec 1)$2)
                               (real_add (u$2) d) \/
                               real_le (vector_add x4 (e4 % vec 1)$2)
                               (x1$2))
                      ==> ~((real_le (x1$1)
                             (vector_add x1 (e1 % vec 1)$1) /\
                             real_le (x1$2)
                             (vector_add x1 (e1 % vec 1)$2) \/
                             real_le (x2$1)
                             (vector_add x2 (e2 % vec 1)$1) /\
                             real_le (x2$2)
                             (vector_add x2 (e2 % vec 1)$2)) /\
                            ((~(x1$1 = x2$1) \/ ~(x1$2 = x2$2)) \/
                             ~(vector_add x1 (e1 % vec 1)$1 =
                               vector_add x2 (e2 % vec 1)$1) \/
                             ~(vector_add x1 (e1 % vec 1)$2 =
                               vector_add x2 (e2 % vec 1)$2))
                            ==> (real_le (vector_add x1 (e1 % vec 1)$1)
                                 (x1$1) \/
                                 real_le (vector_add x2 (e2 % vec 1)$1)
                                 (x2$1) \/
                                 real_le (vector_add x1 (e1 % vec 1)$1)
                                 (x2$1) \/
                                 real_le (vector_add x2 (e2 % vec 1)$1)
                                 (x1$1)) \/
                                real_le (vector_add x1 (e1 % vec 1)$2)
                                (x1$2) \/
                                real_le (vector_add x2 (e2 % vec 1)$2)
                                (x2$2) \/
                                real_le (vector_add x1 (e1 % vec 1)$2)
                                (x2$2) \/
                                real_le (vector_add x2 (e2 % vec 1)$2)
                                (x1$2)) [329]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [VECTOR_ADD_COMPONENT;
  VECTOR_MUL_COMPONENT;
  VECTOR_2;
  VEC_COMPONENT;
  REAL_MUL_RID;
  DE_MORGAN_THM;
  INTERVAL_NE_EMPTY]),6,5,12,10,14,17,22,21,27,26,25,24,30,284,283,282,281,318,317,316,315,314,313,312,311,310,309,308,307,306,305,304,303,302,301,300,299,298,297,296,295,294,293,292,291,290,289,288,287,286,328;
                      (closed_interval [x2,vector_add x2 (e2 % vec 1)] IN
                       D /\
                       closed_interval [x4,vector_add x4 (e4 % vec 1)] IN
                       D /\
                       ~(closed_interval
                         [x2,vector_add x2 (e2 % vec 1)] =
                         closed_interval
                         [x4,vector_add x4 (e4 % vec 1)])
                       ==> interior
                           (closed_interval
                           [x2,vector_add x2 (e2 % vec 1)]) INTER
                           interior
                           (closed_interval
                           [x4,vector_add x4 (e4 % vec 1)]) =
                           {})
                      ==> (closed_interval
                           [x1,vector_add x1 (e1 % vec 1)] IN
                           D /\
                           closed_interval
                           [x4,vector_add x4 (e4 % vec 1)] IN
                           D /\
                           ~(closed_interval
                             [x1,vector_add x1 (e1 % vec 1)] =
                             closed_interval
                             [x4,vector_add x4 (e4 % vec 1)])
                           ==> interior
                               (closed_interval
                               [x1,vector_add x1 (e1 % vec 1)]) INTER
                               interior
                               (closed_interval
                               [x4,vector_add x4 (e4 % vec 1)]) =
                               {})
                      ==> (closed_interval
                           [x1,vector_add x1 (e1 % vec 1)] IN
                           D /\
                           closed_interval
                           [x2,vector_add x2 (e2 % vec 1)] IN
                           D /\
                           ~(closed_interval
                             [x1,vector_add x1 (e1 % vec 1)] =
                             closed_interval
                             [x2,vector_add x2 (e2 % vec 1)])
                           ==> interior
                               (closed_interval
                               [x1,vector_add x1 (e1 % vec 1)]) INTER
                               interior
                               (closed_interval
                               [x2,vector_add x2 (e2 % vec 1)]) =
                               {})
                      ==> F [330]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [EQ_INTERVAL;
  INTERIOR_INTERVAL;
  DISJOINT_INTERVAL;
  CART_EQ;
  DE_MORGAN_THM;
  DIMINDEX_2;
  FORALL_2;
  IN_INTERVAL;
  INTERVAL_NE_EMPTY;
  MESON []
    (parse_term
       "(?i. 1 <= i /\\ i <= 2 /\\ P i) <=>\n      ~(!i. 1 <= i /\\ i <= 2 ==> ~P i)")]),6,5,12,10,14,17,22,21,27,26,25,24,30,284,283,282,281,318,317,316,315,314,313,312,311,310,309,308,307,306,305,304,303,302,301,300,299,298,297,296,295,294,293,292,291,290,289,288,287,286,329;
                      (!k1 k2.
                           k1 IN D /\ k2 IN D /\ ~(k1 = k2)
                           ==> interior k1 INTER interior k2 = {})
                      ==> F [331]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (exec_tactic "let iterm n =\n  match n with\n  | 1 -> parse_term \"interval[x1:real^2,x1 + e1 % vec 1]\"\n  | 2 -> parse_term \"interval[x2:real^2,x2 + e2 % vec 1]\"\n  | 3 -> parse_term \"interval[x3:real^2,x3 + e3 % vec 1]\"\n  | 4 -> parse_term \"interval[x4:real^2,x4 + e4 % vec 1]\" in\nlet itspec (m::n::[]) = SPECL [iterm m; iterm n] in\nDISCH_THEN\n  (fun t -> MAP_EVERY ((o) MP_TAC (C itspec t)) [[1; 2]; [1; 4]; [2; 4]])"),6,5,12,10,14,17,22,21,27,26,25,24,30,284,283,282,281,318,317,316,315,314,313,312,311,310,309,308,307,306,305,304,303,302,301,300,299,298,297,296,295,294,293,292,291,290,289,288,287,286,330;
                      ~(FINITE D /\
                        (!k.
                             k IN D
                             ==> k SUBSET UNIONS D /\
                                 ~(k = {}) /\
                                 (?a b. k = closed_interval [a,b])) /\
                        (!k1 k2.
                             k1 IN D /\ k2 IN D /\ ~(k1 = k2)
                             ==> interior k1 INTER interior k2 = {}) /\
                        (!k. k IN D ==> cube k) /\
                        pairwise
                        (\k k'.
                             ~(interval_length k = interval_length k'))
                        D) [332]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) ((o) MP_TAC (el 2)) CONJUNCTS)),6,5,12,10,14,17,22,21,27,26,25,24,30,284,283,282,281,318,317,316,315,314,313,312,311,310,309,308,307,306,305,304,303,302,301,300,299,298,297,296,295,294,293,292,291,290,289,288,287,286,331;
                      D division_of UNIONS D /\
                      (!k. k IN D ==> cube k) /\
                      pairwise
                      (\k k'.
                           ~(interval_length k = interval_length k'))
                      D
                      ==> F [333]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [division_of; GSYM CONJ_ASSOC]),6,5,12,10,14,17,22,21,27,26,25,24,30,284,283,282,281,318,317,316,315,314,313,312,311,310,309,308,307,306,305,304,303,302,301,300,299,298,297,296,295,294,293,292,291,290,289,288,287,286,332;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [cube_dissection]))),6,5,12,10,14,17,22,21,27,26,25,24,30,284,283,282,281,318,317,316,315,314,313,312,311,310,309,308,307,306,305,304,303,302,301,300,299,298,297,296,295,294,293,292,291,290,289,288,287,286,333;
                    ~((?x1 e1.
                           real_lt d e1 /\
                           real_lt (real_of_num 0) e1 /\
                           closed_interval
                           [x1,vector_add x1 (e1 % vec 1)] IN
                           D /\
                           real_le (a$1) (x1$1) /\
                           real_add (x1$1) e1 = u$1 /\
                           real_le (a$2) (x1$2) /\
                           real_le (real_add (x1$2) e1) (b$2) /\
                           (real_le (x1$1) (u$1) /\
                            real_le (u$1) (real_add (x1$1) e1)) /\
                           real_le (x1$2)
                           (real_add (u$2)
                           (real_div d (real_of_num 2))) /\
                           real_le
                           (real_add (u$2)
                           (real_div d (real_of_num 2)))
                           (real_add (x1$2) e1)) /\
                      (?x2 e2.
                           real_lt d e2 /\
                           real_lt (real_of_num 0) e2 /\
                           closed_interval
                           [x2,vector_add x2 (e2 % vec 1)] IN
                           D /\
                           real_le (a$1) (x2$1) /\
                           real_le (real_add (x2$1) e2) (b$1) /\
                           real_le (a$2) (x2$2) /\
                           real_add (x2$2) e2 = u$2 /\
                           (real_le (x2$1)
                            (real_add (u$1)
                            (real_div d (real_of_num 2))) /\
                            real_le
                            (real_add (u$1)
                            (real_div d (real_of_num 2)))
                            (real_add (x2$1) e2)) /\
                           real_le (x2$2) (u$2) /\
                           real_le (u$2) (real_add (x2$2) e2)) /\
                      (?x4 e4.
                           real_lt d e4 /\
                           real_lt (real_of_num 0) e4 /\
                           closed_interval
                           [x4,vector_add x4 (e4 % vec 1)] IN
                           D /\
                           real_le (a$1) (x4$1) /\
                           real_le (real_add (x4$1) e4) (b$1) /\
                           x4$2 = real_add (u$2) d /\
                           real_le (real_add (x4$2) e4) (b$2) /\
                           (real_le (x4$1)
                            (real_add (u$1)
                            (real_div d (real_of_num 2))) /\
                            real_le
                            (real_add (u$1)
                            (real_div d (real_of_num 2)))
                            (real_add (x4$1) e4)) /\
                           real_le (x4$2) (real_add (u$2) d) /\
                           real_le (real_add (u$2) d)
                           (real_add (x4$2) e4))) [334]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,12,10,14,17,22,21,27,26,25,24,30,284,283,282,281,285;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,12,10,14,17,22,21,27,26,25,24,30,284,283,282,281,334;
                  real_add (u$2) d = b$2
                  ==> u$2 = a$2
                  ==> ~(real_add (u$1) d = b$1)
                  ==> ~(u$1 = a$1)
                  ==> (~(u$1 = a$1)
                       ==> (?x1 e1.
                                real_lt d e1 /\
                                real_lt (real_of_num 0) e1 /\
                                closed_interval
                                [x1,vector_add x1 (e1 % vec 1)] IN
                                D /\
                                real_le (a$1) (x1$1) /\
                                real_add (x1$1) e1 = u$1 /\
                                real_le (a$2) (x1$2) /\
                                real_le (real_add (x1$2) e1) (b$2) /\
                                (real_le (x1$1) (u$1) /\
                                 real_le (u$1) (real_add (x1$1) e1)) /\
                                real_le (x1$2)
                                (real_add (u$2)
                                (real_div d (real_of_num 2))) /\
                                real_le
                                (real_add (u$2)
                                (real_div d (real_of_num 2)))
                                (real_add (x1$2) e1))) /\
                      (~(u$2 = a$2)
                       ==> (?x2 e2.
                                real_lt d e2 /\
                                real_lt (real_of_num 0) e2 /\
                                closed_interval
                                [x2,vector_add x2 (e2 % vec 1)] IN
                                D /\
                                real_le (a$1) (x2$1) /\
                                real_le (real_add (x2$1) e2) (b$1) /\
                                real_le (a$2) (x2$2) /\
                                real_add (x2$2) e2 = u$2 /\
                                (real_le (x2$1)
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2))) /\
                                 real_le
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2)))
                                 (real_add (x2$1) e2)) /\
                                real_le (x2$2) (u$2) /\
                                real_le (u$2) (real_add (x2$2) e2))) /\
                      (~(real_add (u$1) d = b$1)
                       ==> (?x3 e3.
                                real_lt d e3 /\
                                real_lt (real_of_num 0) e3 /\
                                closed_interval
                                [x3,vector_add x3 (e3 % vec 1)] IN
                                D /\
                                x3$1 = real_add (u$1) d /\
                                real_le (real_add (x3$1) e3) (b$1) /\
                                real_le (a$2) (x3$2) /\
                                real_le (real_add (x3$2) e3) (b$2) /\
                                (real_le (x3$1) (real_add (u$1) d) /\
                                 real_le (real_add (u$1) d)
                                 (real_add (x3$1) e3)) /\
                                real_le (x3$2)
                                (real_add (u$2)
                                (real_div d (real_of_num 2))) /\
                                real_le
                                (real_add (u$2)
                                (real_div d (real_of_num 2)))
                                (real_add (x3$2) e3))) /\
                      (~(real_add (u$2) d = b$2)
                       ==> (?x4 e4.
                                real_lt d e4 /\
                                real_lt (real_of_num 0) e4 /\
                                closed_interval
                                [x4,vector_add x4 (e4 % vec 1)] IN
                                D /\
                                real_le (a$1) (x4$1) /\
                                real_le (real_add (x4$1) e4) (b$1) /\
                                x4$2 = real_add (u$2) d /\
                                real_le (real_add (x4$2) e4) (b$2) /\
                                (real_le (x4$1)
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2))) /\
                                 real_le
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2)))
                                 (real_add (x4$1) e4)) /\
                                real_le (x4$2) (real_add (u$2) d) /\
                                real_le (real_add (u$2) d)
                                (real_add (x4$2) e4)))
                  ==> u$1 = a$1 /\
                      u$2 = a$2 /\
                      real_add (u$1) d = b$1 /\
                      real_add (u$2) d = b$2 \/
                      ~(u$1 = a$1) /\
                      ~(real_add (u$1) d = b$1) /\
                      ~(u$2 = a$2) /\
                      ~(real_add (u$2) d = b$2) [335]
                  proof
                    assume real_add (u$2) d = b$2 [336];
                    assume u$2 = a$2 [337];
                    assume ~(real_add (u$1) d = b$1) [338];
                    assume ~(u$1 = a$1) [339];
                    ~((?x1 e1.
                           real_lt d e1 /\
                           real_lt (real_of_num 0) e1 /\
                           closed_interval
                           [x1,vector_add x1 (e1 % vec 1)] IN
                           D /\
                           real_le (a$1) (x1$1) /\
                           real_add (x1$1) e1 = u$1 /\
                           real_le (a$2) (x1$2) /\
                           real_le (real_add (x1$2) e1) (b$2) /\
                           (real_le (x1$1) (u$1) /\
                            real_le (u$1) (real_add (x1$1) e1)) /\
                           real_le (x1$2)
                           (real_add (a$2)
                           (real_div d (real_of_num 2))) /\
                           real_le
                           (real_add (a$2)
                           (real_div d (real_of_num 2)))
                           (real_add (x1$2) e1)) /\
                      (?x3 e3.
                           real_lt d e3 /\
                           real_lt (real_of_num 0) e3 /\
                           closed_interval
                           [x3,vector_add x3 (e3 % vec 1)] IN
                           D /\
                           x3$1 = real_add (u$1) d /\
                           real_le (real_add (x3$1) e3) (b$1) /\
                           real_le (a$2) (x3$2) /\
                           real_le (real_add (x3$2) e3) (b$2) /\
                           (real_le (x3$1) (real_add (u$1) d) /\
                            real_le (real_add (u$1) d)
                            (real_add (x3$1) e3)) /\
                           real_le (x3$2)
                           (real_add (a$2)
                           (real_div d (real_of_num 2))) /\
                           real_le
                           (real_add (a$2)
                           (real_div d (real_of_num 2)))
                           (real_add (x3$2) e3))) [340]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (TRY ASM_REAL_ARITH_TAC),6,5,12,10,14,17,22,21,27,26,25,24,30,339,338,337,336;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,12,10,14,17,22,21,27,26,25,24,30,339,338,337,336,340;
                  ~(real_add (u$2) d = b$2)
                  ==> u$2 = a$2
                  ==> ~(real_add (u$1) d = b$1)
                  ==> ~(u$1 = a$1)
                  ==> (~(u$1 = a$1)
                       ==> (?x1 e1.
                                real_lt d e1 /\
                                real_lt (real_of_num 0) e1 /\
                                closed_interval
                                [x1,vector_add x1 (e1 % vec 1)] IN
                                D /\
                                real_le (a$1) (x1$1) /\
                                real_add (x1$1) e1 = u$1 /\
                                real_le (a$2) (x1$2) /\
                                real_le (real_add (x1$2) e1) (b$2) /\
                                (real_le (x1$1) (u$1) /\
                                 real_le (u$1) (real_add (x1$1) e1)) /\
                                real_le (x1$2)
                                (real_add (u$2)
                                (real_div d (real_of_num 2))) /\
                                real_le
                                (real_add (u$2)
                                (real_div d (real_of_num 2)))
                                (real_add (x1$2) e1))) /\
                      (~(u$2 = a$2)
                       ==> (?x2 e2.
                                real_lt d e2 /\
                                real_lt (real_of_num 0) e2 /\
                                closed_interval
                                [x2,vector_add x2 (e2 % vec 1)] IN
                                D /\
                                real_le (a$1) (x2$1) /\
                                real_le (real_add (x2$1) e2) (b$1) /\
                                real_le (a$2) (x2$2) /\
                                real_add (x2$2) e2 = u$2 /\
                                (real_le (x2$1)
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2))) /\
                                 real_le
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2)))
                                 (real_add (x2$1) e2)) /\
                                real_le (x2$2) (u$2) /\
                                real_le (u$2) (real_add (x2$2) e2))) /\
                      (~(real_add (u$1) d = b$1)
                       ==> (?x3 e3.
                                real_lt d e3 /\
                                real_lt (real_of_num 0) e3 /\
                                closed_interval
                                [x3,vector_add x3 (e3 % vec 1)] IN
                                D /\
                                x3$1 = real_add (u$1) d /\
                                real_le (real_add (x3$1) e3) (b$1) /\
                                real_le (a$2) (x3$2) /\
                                real_le (real_add (x3$2) e3) (b$2) /\
                                (real_le (x3$1) (real_add (u$1) d) /\
                                 real_le (real_add (u$1) d)
                                 (real_add (x3$1) e3)) /\
                                real_le (x3$2)
                                (real_add (u$2)
                                (real_div d (real_of_num 2))) /\
                                real_le
                                (real_add (u$2)
                                (real_div d (real_of_num 2)))
                                (real_add (x3$2) e3))) /\
                      (~(real_add (u$2) d = b$2)
                       ==> (?x4 e4.
                                real_lt d e4 /\
                                real_lt (real_of_num 0) e4 /\
                                closed_interval
                                [x4,vector_add x4 (e4 % vec 1)] IN
                                D /\
                                real_le (a$1) (x4$1) /\
                                real_le (real_add (x4$1) e4) (b$1) /\
                                x4$2 = real_add (u$2) d /\
                                real_le (real_add (x4$2) e4) (b$2) /\
                                (real_le (x4$1)
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2))) /\
                                 real_le
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2)))
                                 (real_add (x4$1) e4)) /\
                                real_le (x4$2) (real_add (u$2) d) /\
                                real_le (real_add (u$2) d)
                                (real_add (x4$2) e4)))
                  ==> u$1 = a$1 /\
                      u$2 = a$2 /\
                      real_add (u$1) d = b$1 /\
                      real_add (u$2) d = b$2 \/
                      ~(u$1 = a$1) /\
                      ~(real_add (u$1) d = b$1) /\
                      ~(u$2 = a$2) /\
                      ~(real_add (u$2) d = b$2) [341]
                  proof
                    assume ~(real_add (u$2) d = b$2) [342];
                    assume u$2 = a$2 [343];
                    assume ~(real_add (u$1) d = b$1) [344];
                    assume ~(u$1 = a$1) [345];
                    !x4 x3 x1 e4 e3 e1.
                        real_le (real_add (a$2) d) (real_add (x4$2) e4)
                        ==> real_le (x4$2) (real_add (a$2) d)
                        ==> real_le
                            (real_add (u$1)
                            (real_div d (real_of_num 2)))
                            (real_add (x4$1) e4)
                        ==> real_le (x4$1)
                            (real_add (u$1)
                            (real_div d (real_of_num 2)))
                        ==> real_le (real_add (x4$2) e4) (b$2)
                        ==> x4$2 = real_add (a$2) d
                        ==> real_le (real_add (x4$1) e4) (b$1)
                        ==> real_le (a$1) (x4$1)
                        ==> closed_interval
                            [x4,vector_add x4 (e4 % vec 1)] IN
                            D
                        ==> real_lt (real_of_num 0) e4
                        ==> real_lt d e4
                        ==> real_le
                            (real_add (a$2)
                            (real_div d (real_of_num 2)))
                            (real_add (x3$2) e3)
                        ==> real_le (x3$2)
                            (real_add (a$2)
                            (real_div d (real_of_num 2)))
                        ==> real_le (real_add (u$1) d)
                            (real_add (x3$1) e3)
                        ==> real_le (x3$1) (real_add (u$1) d)
                        ==> real_le (real_add (x3$2) e3) (b$2)
                        ==> real_le (a$2) (x3$2)
                        ==> real_le (real_add (x3$1) e3) (b$1)
                        ==> x3$1 = real_add (u$1) d
                        ==> closed_interval
                            [x3,vector_add x3 (e3 % vec 1)] IN
                            D
                        ==> real_lt (real_of_num 0) e3
                        ==> real_lt d e3
                        ==> real_le
                            (real_add (a$2)
                            (real_div d (real_of_num 2)))
                            (real_add (x1$2) e1)
                        ==> real_le (x1$2)
                            (real_add (a$2)
                            (real_div d (real_of_num 2)))
                        ==> real_le (u$1) (real_add (x1$1) e1)
                        ==> real_le (x1$1) (u$1)
                        ==> real_le (real_add (x1$2) e1) (b$2)
                        ==> real_le (a$2) (x1$2)
                        ==> real_add (x1$1) e1 = u$1
                        ==> real_le (a$1) (x1$1)
                        ==> closed_interval
                            [x1,vector_add x1 (e1 % vec 1)] IN
                            D
                        ==> real_lt (real_of_num 0) e1
                        ==> real_lt d e1
                        ==> F [346]
                    proof
                      let x4 x3 x1 be real^2;
                      let e4 e3 e1 be real;
                      assume real_le (real_add (a$2) d)
                             (real_add (x4$2) e4) [347];
                      assume real_le (x4$2) (real_add (a$2) d) [348];
                      assume real_le
                             (real_add (u$1)
                             (real_div d (real_of_num 2)))
                             (real_add (x4$1) e4) [349];
                      assume real_le (x4$1)
                             (real_add (u$1)
                             (real_div d (real_of_num 2))) [350];
                      assume real_le (real_add (x4$2) e4) (b$2) [351];
                      assume x4$2 = real_add (a$2) d [352];
                      assume real_le (real_add (x4$1) e4) (b$1) [353];
                      assume real_le (a$1) (x4$1) [354];
                      assume closed_interval
                             [x4,vector_add x4 (e4 % vec 1)] IN
                             D [355];
                      assume real_lt (real_of_num 0) e4 [356];
                      assume real_lt d e4 [357];
                      assume real_le
                             (real_add (a$2)
                             (real_div d (real_of_num 2)))
                             (real_add (x3$2) e3) [358];
                      assume real_le (x3$2)
                             (real_add (a$2)
                             (real_div d (real_of_num 2))) [359];
                      assume real_le (real_add (u$1) d)
                             (real_add (x3$1) e3) [360];
                      assume real_le (x3$1) (real_add (u$1) d) [361];
                      assume real_le (real_add (x3$2) e3) (b$2) [362];
                      assume real_le (a$2) (x3$2) [363];
                      assume real_le (real_add (x3$1) e3) (b$1) [364];
                      assume x3$1 = real_add (u$1) d [365];
                      assume closed_interval
                             [x3,vector_add x3 (e3 % vec 1)] IN
                             D [366];
                      assume real_lt (real_of_num 0) e3 [367];
                      assume real_lt d e3 [368];
                      assume real_le
                             (real_add (a$2)
                             (real_div d (real_of_num 2)))
                             (real_add (x1$2) e1) [369];
                      assume real_le (x1$2)
                             (real_add (a$2)
                             (real_div d (real_of_num 2))) [370];
                      assume real_le (u$1) (real_add (x1$1) e1) [371];
                      assume real_le (x1$1) (u$1) [372];
                      assume real_le (real_add (x1$2) e1) (b$2) [373];
                      assume real_le (a$2) (x1$2) [374];
                      assume real_add (x1$1) e1 = u$1 [375];
                      assume real_le (a$1) (x1$1) [376];
                      assume closed_interval
                             [x1,vector_add x1 (e1 % vec 1)] IN
                             D [377];
                      assume real_lt (real_of_num 0) e1 [378];
                      assume real_lt d e1 [379];
                      real_le (real_add (real_add (u$1) d) e3) (x4$1)
                      ==> ~((real_le (x1$2) (real_add (x1$2) e1) \/
                             real_le (x4$1) (real_add (x4$1) e4)) /\
                            ((~(x1$1 = x4$1) \/
                              ~(x1$2 = real_add (a$2) d)) \/
                             ~(u$1 = real_add (x4$1) e4) \/
                             ~(real_add (x1$2) e1 =
                               real_add (real_add (a$2) d) e4))
                            ==> (real_le (u$1) (x4$1) \/
                                 real_le (real_add (x4$1) e4) (x1$1)) \/
                                real_le (real_add (x1$2) e1)
                                (real_add (a$2) d) \/
                                real_le
                                (real_add (real_add (a$2) d) e4)
                                (x1$2)) [380]
                      proof
                        assume real_le (real_add (real_add (u$1) d) e3)
                               (x4$1) [381];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),6,5,12,10,14,17,22,21,27,26,25,24,30,345,344,343,342,379,378,377,376,375,374,373,372,371,370,369,368,367,366,365,364,363,362,361,360,359,358,357,356,355,354,353,352,351,350,349,348,347,381;
                      real_le (real_add (x4$1) e4) (real_add (u$1) d)
                      ==> ~((real_le (x1$2) (real_add (x1$2) e1) \/
                             real_le (x4$1) (real_add (x4$1) e4)) /\
                            ((~(x1$1 = x4$1) \/
                              ~(x1$2 = real_add (a$2) d)) \/
                             ~(u$1 = real_add (x4$1) e4) \/
                             ~(real_add (x1$2) e1 =
                               real_add (real_add (a$2) d) e4))
                            ==> (real_le (u$1) (x4$1) \/
                                 real_le (real_add (x4$1) e4) (x1$1)) \/
                                real_le (real_add (x1$2) e1)
                                (real_add (a$2) d) \/
                                real_le
                                (real_add (real_add (a$2) d) e4)
                                (x1$2)) [382]
                      proof
                        assume real_le (real_add (x4$1) e4)
                               (real_add (u$1) d) [383];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),6,5,12,10,14,17,22,21,27,26,25,24,30,345,344,343,342,379,378,377,376,375,374,373,372,371,370,369,368,367,366,365,364,363,362,361,360,359,358,357,356,355,354,353,352,351,350,349,348,347,383;
                      real_le (real_add (x3$2) e3) (real_add (a$2) d)
                      ==> ~((real_le (x1$2) (real_add (x1$2) e1) \/
                             real_le (x4$1) (real_add (x4$1) e4)) /\
                            ((~(x1$1 = x4$1) \/
                              ~(x1$2 = real_add (a$2) d)) \/
                             ~(u$1 = real_add (x4$1) e4) \/
                             ~(real_add (x1$2) e1 =
                               real_add (real_add (a$2) d) e4))
                            ==> (real_le (u$1) (x4$1) \/
                                 real_le (real_add (x4$1) e4) (x1$1)) \/
                                real_le (real_add (x1$2) e1)
                                (real_add (a$2) d) \/
                                real_le
                                (real_add (real_add (a$2) d) e4)
                                (x1$2)) [384]
                      proof
                        assume real_le (real_add (x3$2) e3)
                               (real_add (a$2) d) [385];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),6,5,12,10,14,17,22,21,27,26,25,24,30,345,344,343,342,379,378,377,376,375,374,373,372,371,370,369,368,367,366,365,364,363,362,361,360,359,358,357,356,355,354,353,352,351,350,349,348,347,385;
                      real_le (real_add (real_add (a$2) d) e4) (x3$2)
                      ==> ~((real_le (x1$2) (real_add (x1$2) e1) \/
                             real_le (x4$1) (real_add (x4$1) e4)) /\
                            ((~(x1$1 = x4$1) \/
                              ~(x1$2 = real_add (a$2) d)) \/
                             ~(u$1 = real_add (x4$1) e4) \/
                             ~(real_add (x1$2) e1 =
                               real_add (real_add (a$2) d) e4))
                            ==> (real_le (u$1) (x4$1) \/
                                 real_le (real_add (x4$1) e4) (x1$1)) \/
                                real_le (real_add (x1$2) e1)
                                (real_add (a$2) d) \/
                                real_le
                                (real_add (real_add (a$2) d) e4)
                                (x1$2)) [386]
                      proof
                        assume real_le (real_add (real_add (a$2) d) e4)
                               (x3$2) [387];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),6,5,12,10,14,17,22,21,27,26,25,24,30,345,344,343,342,379,378,377,376,375,374,373,372,371,370,369,368,367,366,365,364,363,362,361,360,359,358,357,356,355,354,353,352,351,350,349,348,347,387;
                      ((real_le (x3$2) (real_add (x3$2) e3) \/
                        real_le (x4$1) (real_add (x4$1) e4)) /\
                       ((~(real_add (u$1) d = x4$1) \/
                         ~(x3$2 = real_add (a$2) d)) \/
                        ~(real_add (real_add (u$1) d) e3 =
                          real_add (x4$1) e4) \/
                        ~(real_add (x3$2) e3 =
                          real_add (real_add (a$2) d) e4))
                       ==> (real_le (real_add (real_add (u$1) d) e3)
                            (x4$1) \/
                            real_le (real_add (x4$1) e4)
                            (real_add (u$1) d)) \/
                           real_le (real_add (x3$2) e3)
                           (real_add (a$2) d) \/
                           real_le (real_add (real_add (a$2) d) e4)
                           (x3$2))
                      ==> ~((real_le (x1$2) (real_add (x1$2) e1) \/
                             real_le (x4$1) (real_add (x4$1) e4)) /\
                            ((~(x1$1 = x4$1) \/
                              ~(x1$2 = real_add (a$2) d)) \/
                             ~(u$1 = real_add (x4$1) e4) \/
                             ~(real_add (x1$2) e1 =
                               real_add (real_add (a$2) d) e4))
                            ==> (real_le (u$1) (x4$1) \/
                                 real_le (real_add (x4$1) e4) (x1$1)) \/
                                real_le (real_add (x1$2) e1)
                                (real_add (a$2) d) \/
                                real_le
                                (real_add (real_add (a$2) d) e4)
                                (x1$2)) [388]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 4 (REPEAT (thenl_ ANTS_TAC [ASM_REAL_ARITH_TAC; STRIP_TAC])),6,5,12,10,14,17,22,21,27,26,25,24,30,345,344,343,342,379,378,377,376,375,374,373,372,371,370,369,368,367,366,365,364,363,362,361,360,359,358,357,356,355,354,353,352,351,350,349,348,347,380,382,384,386;
                      ((real_le (real_add (u$1) d) (real_add (x3$1) e3) /\
                        real_le (x3$2) (real_add (x3$2) e3) \/
                        real_le (x4$1) (real_add (x4$1) e4) /\
                        real_le (real_add (a$2) d) (real_add (x4$2) e4)) /\
                       ((~(real_add (u$1) d = x4$1) \/
                         ~(x3$2 = real_add (a$2) d)) \/
                        ~(real_add (x3$1) e3 = real_add (x4$1) e4) \/
                        ~(real_add (x3$2) e3 = real_add (x4$2) e4))
                       ==> (real_le (real_add (x3$1) e3)
                            (real_add (u$1) d) \/
                            real_le (real_add (x4$1) e4) (x4$1) \/
                            real_le (real_add (x3$1) e3) (x4$1) \/
                            real_le (real_add (x4$1) e4)
                            (real_add (u$1) d)) \/
                           real_le (real_add (x3$2) e3) (x3$2) \/
                           real_le (real_add (x4$2) e4)
                           (real_add (a$2) d) \/
                           real_le (real_add (x3$2) e3)
                           (real_add (a$2) d) \/
                           real_le (real_add (x4$2) e4) (x3$2))
                      ==> ((real_le (x1$1) (real_add (x1$1) e1) /\
                            real_le (x1$2) (real_add (x1$2) e1) \/
                            real_le (x4$1) (real_add (x4$1) e4) /\
                            real_le (real_add (a$2) d)
                            (real_add (x4$2) e4)) /\
                           ((~(x1$1 = x4$1) \/
                             ~(x1$2 = real_add (a$2) d)) \/
                            ~(real_add (x1$1) e1 = real_add (x4$1) e4) \/
                            ~(real_add (x1$2) e1 = real_add (x4$2) e4))
                           ==> (real_le (real_add (x1$1) e1) (x1$1) \/
                                real_le (real_add (x4$1) e4) (x4$1) \/
                                real_le (real_add (x1$1) e1) (x4$1) \/
                                real_le (real_add (x4$1) e4) (x1$1)) \/
                               real_le (real_add (x1$2) e1) (x1$2) \/
                               real_le (real_add (x4$2) e4)
                               (real_add (a$2) d) \/
                               real_le (real_add (x1$2) e1)
                               (real_add (a$2) d) \/
                               real_le (real_add (x4$2) e4) (x1$2))
                      ==> ~((real_le (x1$1) (real_add (x1$1) e1) /\
                             real_le (x1$2) (real_add (x1$2) e1) \/
                             real_le (real_add (u$1) d)
                             (real_add (x3$1) e3) /\
                             real_le (x3$2) (real_add (x3$2) e3)) /\
                            ((~(x1$1 = real_add (u$1) d) \/
                              ~(x1$2 = x3$2)) \/
                             ~(real_add (x1$1) e1 = real_add (x3$1) e3) \/
                             ~(real_add (x1$2) e1 = real_add (x3$2) e3))
                            ==> (real_le (real_add (x1$1) e1) (x1$1) \/
                                 real_le (real_add (x3$1) e3)
                                 (real_add (u$1) d) \/
                                 real_le (real_add (x1$1) e1)
                                 (real_add (u$1) d) \/
                                 real_le (real_add (x3$1) e3) (x1$1)) \/
                                real_le (real_add (x1$2) e1) (x1$2) \/
                                real_le (real_add (x3$2) e3) (x3$2) \/
                                real_le (real_add (x1$2) e1) (x3$2) \/
                                real_le (real_add (x3$2) e3) (x1$2)) [389]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_ARITH (parse_term "a + e:real <= a <=> ~(&0 < e)")]),6,5,12,10,14,17,22,21,27,26,25,24,30,345,344,343,342,379,378,377,376,375,374,373,372,371,370,369,368,367,366,365,364,363,362,361,360,359,358,357,356,355,354,353,352,351,350,349,348,347,388;
                      ((real_le (real_add (u$1) d)
                        (vector_add x3 (e3 % vec 1)$1) /\
                        real_le (x3$2) (vector_add x3 (e3 % vec 1)$2) \/
                        real_le (x4$1) (vector_add x4 (e4 % vec 1)$1) /\
                        real_le (real_add (a$2) d)
                        (vector_add x4 (e4 % vec 1)$2)) /\
                       ((~(real_add (u$1) d = x4$1) \/
                         ~(x3$2 = real_add (a$2) d)) \/
                        ~(vector_add x3 (e3 % vec 1)$1 =
                          vector_add x4 (e4 % vec 1)$1) \/
                        ~(vector_add x3 (e3 % vec 1)$2 =
                          vector_add x4 (e4 % vec 1)$2))
                       ==> (real_le (vector_add x3 (e3 % vec 1)$1)
                            (real_add (u$1) d) \/
                            real_le (vector_add x4 (e4 % vec 1)$1)
                            (x4$1) \/
                            real_le (vector_add x3 (e3 % vec 1)$1)
                            (x4$1) \/
                            real_le (vector_add x4 (e4 % vec 1)$1)
                            (real_add (u$1) d)) \/
                           real_le (vector_add x3 (e3 % vec 1)$2)
                           (x3$2) \/
                           real_le (vector_add x4 (e4 % vec 1)$2)
                           (real_add (a$2) d) \/
                           real_le (vector_add x3 (e3 % vec 1)$2)
                           (real_add (a$2) d) \/
                           real_le (vector_add x4 (e4 % vec 1)$2)
                           (x3$2))
                      ==> ((real_le (x1$1)
                            (vector_add x1 (e1 % vec 1)$1) /\
                            real_le (x1$2)
                            (vector_add x1 (e1 % vec 1)$2) \/
                            real_le (x4$1)
                            (vector_add x4 (e4 % vec 1)$1) /\
                            real_le (real_add (a$2) d)
                            (vector_add x4 (e4 % vec 1)$2)) /\
                           ((~(x1$1 = x4$1) \/
                             ~(x1$2 = real_add (a$2) d)) \/
                            ~(vector_add x1 (e1 % vec 1)$1 =
                              vector_add x4 (e4 % vec 1)$1) \/
                            ~(vector_add x1 (e1 % vec 1)$2 =
                              vector_add x4 (e4 % vec 1)$2))
                           ==> (real_le (vector_add x1 (e1 % vec 1)$1)
                                (x1$1) \/
                                real_le (vector_add x4 (e4 % vec 1)$1)
                                (x4$1) \/
                                real_le (vector_add x1 (e1 % vec 1)$1)
                                (x4$1) \/
                                real_le (vector_add x4 (e4 % vec 1)$1)
                                (x1$1)) \/
                               real_le (vector_add x1 (e1 % vec 1)$2)
                               (x1$2) \/
                               real_le (vector_add x4 (e4 % vec 1)$2)
                               (real_add (a$2) d) \/
                               real_le (vector_add x1 (e1 % vec 1)$2)
                               (real_add (a$2) d) \/
                               real_le (vector_add x4 (e4 % vec 1)$2)
                               (x1$2))
                      ==> ~((real_le (x1$1)
                             (vector_add x1 (e1 % vec 1)$1) /\
                             real_le (x1$2)
                             (vector_add x1 (e1 % vec 1)$2) \/
                             real_le (real_add (u$1) d)
                             (vector_add x3 (e3 % vec 1)$1) /\
                             real_le (x3$2)
                             (vector_add x3 (e3 % vec 1)$2)) /\
                            ((~(x1$1 = real_add (u$1) d) \/
                              ~(x1$2 = x3$2)) \/
                             ~(vector_add x1 (e1 % vec 1)$1 =
                               vector_add x3 (e3 % vec 1)$1) \/
                             ~(vector_add x1 (e1 % vec 1)$2 =
                               vector_add x3 (e3 % vec 1)$2))
                            ==> (real_le (vector_add x1 (e1 % vec 1)$1)
                                 (x1$1) \/
                                 real_le (vector_add x3 (e3 % vec 1)$1)
                                 (real_add (u$1) d) \/
                                 real_le (vector_add x1 (e1 % vec 1)$1)
                                 (real_add (u$1) d) \/
                                 real_le (vector_add x3 (e3 % vec 1)$1)
                                 (x1$1)) \/
                                real_le (vector_add x1 (e1 % vec 1)$2)
                                (x1$2) \/
                                real_le (vector_add x3 (e3 % vec 1)$2)
                                (x3$2) \/
                                real_le (vector_add x1 (e1 % vec 1)$2)
                                (x3$2) \/
                                real_le (vector_add x3 (e3 % vec 1)$2)
                                (x1$2)) [390]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [VECTOR_ADD_COMPONENT;
  VECTOR_MUL_COMPONENT;
  VECTOR_2;
  VEC_COMPONENT;
  REAL_MUL_RID;
  DE_MORGAN_THM;
  INTERVAL_NE_EMPTY]),6,5,12,10,14,17,22,21,27,26,25,24,30,345,344,343,342,379,378,377,376,375,374,373,372,371,370,369,368,367,366,365,364,363,362,361,360,359,358,357,356,355,354,353,352,351,350,349,348,347,389;
                      (closed_interval [x3,vector_add x3 (e3 % vec 1)] IN
                       D /\
                       closed_interval [x4,vector_add x4 (e4 % vec 1)] IN
                       D /\
                       ~(closed_interval
                         [x3,vector_add x3 (e3 % vec 1)] =
                         closed_interval
                         [x4,vector_add x4 (e4 % vec 1)])
                       ==> interior
                           (closed_interval
                           [x3,vector_add x3 (e3 % vec 1)]) INTER
                           interior
                           (closed_interval
                           [x4,vector_add x4 (e4 % vec 1)]) =
                           {})
                      ==> (closed_interval
                           [x1,vector_add x1 (e1 % vec 1)] IN
                           D /\
                           closed_interval
                           [x4,vector_add x4 (e4 % vec 1)] IN
                           D /\
                           ~(closed_interval
                             [x1,vector_add x1 (e1 % vec 1)] =
                             closed_interval
                             [x4,vector_add x4 (e4 % vec 1)])
                           ==> interior
                               (closed_interval
                               [x1,vector_add x1 (e1 % vec 1)]) INTER
                               interior
                               (closed_interval
                               [x4,vector_add x4 (e4 % vec 1)]) =
                               {})
                      ==> (closed_interval
                           [x1,vector_add x1 (e1 % vec 1)] IN
                           D /\
                           closed_interval
                           [x3,vector_add x3 (e3 % vec 1)] IN
                           D /\
                           ~(closed_interval
                             [x1,vector_add x1 (e1 % vec 1)] =
                             closed_interval
                             [x3,vector_add x3 (e3 % vec 1)])
                           ==> interior
                               (closed_interval
                               [x1,vector_add x1 (e1 % vec 1)]) INTER
                               interior
                               (closed_interval
                               [x3,vector_add x3 (e3 % vec 1)]) =
                               {})
                      ==> F [391]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [EQ_INTERVAL;
  INTERIOR_INTERVAL;
  DISJOINT_INTERVAL;
  CART_EQ;
  DE_MORGAN_THM;
  DIMINDEX_2;
  FORALL_2;
  IN_INTERVAL;
  INTERVAL_NE_EMPTY;
  MESON []
    (parse_term
       "(?i. 1 <= i /\\ i <= 2 /\\ P i) <=>\n      ~(!i. 1 <= i /\\ i <= 2 ==> ~P i)")]),6,5,12,10,14,17,22,21,27,26,25,24,30,345,344,343,342,379,378,377,376,375,374,373,372,371,370,369,368,367,366,365,364,363,362,361,360,359,358,357,356,355,354,353,352,351,350,349,348,347,390;
                      (!k1 k2.
                           k1 IN D /\ k2 IN D /\ ~(k1 = k2)
                           ==> interior k1 INTER interior k2 = {})
                      ==> F [392]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (exec_tactic "let iterm n =\n  match n with\n  | 1 -> parse_term \"interval[x1:real^2,x1 + e1 % vec 1]\"\n  | 2 -> parse_term \"interval[x2:real^2,x2 + e2 % vec 1]\"\n  | 3 -> parse_term \"interval[x3:real^2,x3 + e3 % vec 1]\"\n  | 4 -> parse_term \"interval[x4:real^2,x4 + e4 % vec 1]\" in\nlet itspec (m::n::[]) = SPECL [iterm m; iterm n] in\nDISCH_THEN\n  (fun t -> MAP_EVERY ((o) MP_TAC (C itspec t)) [[1; 3]; [1; 4]; [3; 4]])"),6,5,12,10,14,17,22,21,27,26,25,24,30,345,344,343,342,379,378,377,376,375,374,373,372,371,370,369,368,367,366,365,364,363,362,361,360,359,358,357,356,355,354,353,352,351,350,349,348,347,391;
                      ~(FINITE D /\
                        (!k.
                             k IN D
                             ==> k SUBSET UNIONS D /\
                                 ~(k = {}) /\
                                 (?a b. k = closed_interval [a,b])) /\
                        (!k1 k2.
                             k1 IN D /\ k2 IN D /\ ~(k1 = k2)
                             ==> interior k1 INTER interior k2 = {}) /\
                        (!k. k IN D ==> cube k) /\
                        pairwise
                        (\k k'.
                             ~(interval_length k = interval_length k'))
                        D) [393]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) ((o) MP_TAC (el 2)) CONJUNCTS)),6,5,12,10,14,17,22,21,27,26,25,24,30,345,344,343,342,379,378,377,376,375,374,373,372,371,370,369,368,367,366,365,364,363,362,361,360,359,358,357,356,355,354,353,352,351,350,349,348,347,392;
                      D division_of UNIONS D /\
                      (!k. k IN D ==> cube k) /\
                      pairwise
                      (\k k'.
                           ~(interval_length k = interval_length k'))
                      D
                      ==> F [394]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [division_of; GSYM CONJ_ASSOC]),6,5,12,10,14,17,22,21,27,26,25,24,30,345,344,343,342,379,378,377,376,375,374,373,372,371,370,369,368,367,366,365,364,363,362,361,360,359,358,357,356,355,354,353,352,351,350,349,348,347,393;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [cube_dissection]))),6,5,12,10,14,17,22,21,27,26,25,24,30,345,344,343,342,379,378,377,376,375,374,373,372,371,370,369,368,367,366,365,364,363,362,361,360,359,358,357,356,355,354,353,352,351,350,349,348,347,394;
                    ~((?x1 e1.
                           real_lt d e1 /\
                           real_lt (real_of_num 0) e1 /\
                           closed_interval
                           [x1,vector_add x1 (e1 % vec 1)] IN
                           D /\
                           real_le (a$1) (x1$1) /\
                           real_add (x1$1) e1 = u$1 /\
                           real_le (a$2) (x1$2) /\
                           real_le (real_add (x1$2) e1) (b$2) /\
                           (real_le (x1$1) (u$1) /\
                            real_le (u$1) (real_add (x1$1) e1)) /\
                           real_le (x1$2)
                           (real_add (a$2)
                           (real_div d (real_of_num 2))) /\
                           real_le
                           (real_add (a$2)
                           (real_div d (real_of_num 2)))
                           (real_add (x1$2) e1)) /\
                      (?x3 e3.
                           real_lt d e3 /\
                           real_lt (real_of_num 0) e3 /\
                           closed_interval
                           [x3,vector_add x3 (e3 % vec 1)] IN
                           D /\
                           x3$1 = real_add (u$1) d /\
                           real_le (real_add (x3$1) e3) (b$1) /\
                           real_le (a$2) (x3$2) /\
                           real_le (real_add (x3$2) e3) (b$2) /\
                           (real_le (x3$1) (real_add (u$1) d) /\
                            real_le (real_add (u$1) d)
                            (real_add (x3$1) e3)) /\
                           real_le (x3$2)
                           (real_add (a$2)
                           (real_div d (real_of_num 2))) /\
                           real_le
                           (real_add (a$2)
                           (real_div d (real_of_num 2)))
                           (real_add (x3$2) e3)) /\
                      (?x4 e4.
                           real_lt d e4 /\
                           real_lt (real_of_num 0) e4 /\
                           closed_interval
                           [x4,vector_add x4 (e4 % vec 1)] IN
                           D /\
                           real_le (a$1) (x4$1) /\
                           real_le (real_add (x4$1) e4) (b$1) /\
                           x4$2 = real_add (a$2) d /\
                           real_le (real_add (x4$2) e4) (b$2) /\
                           (real_le (x4$1)
                            (real_add (u$1)
                            (real_div d (real_of_num 2))) /\
                            real_le
                            (real_add (u$1)
                            (real_div d (real_of_num 2)))
                            (real_add (x4$1) e4)) /\
                           real_le (x4$2) (real_add (a$2) d) /\
                           real_le (real_add (a$2) d)
                           (real_add (x4$2) e4))) [395]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,12,10,14,17,22,21,27,26,25,24,30,345,344,343,342,346;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,12,10,14,17,22,21,27,26,25,24,30,345,344,343,342,395;
                  real_add (u$2) d = b$2
                  ==> ~(u$2 = a$2)
                  ==> ~(real_add (u$1) d = b$1)
                  ==> ~(u$1 = a$1)
                  ==> (~(u$1 = a$1)
                       ==> (?x1 e1.
                                real_lt d e1 /\
                                real_lt (real_of_num 0) e1 /\
                                closed_interval
                                [x1,vector_add x1 (e1 % vec 1)] IN
                                D /\
                                real_le (a$1) (x1$1) /\
                                real_add (x1$1) e1 = u$1 /\
                                real_le (a$2) (x1$2) /\
                                real_le (real_add (x1$2) e1) (b$2) /\
                                (real_le (x1$1) (u$1) /\
                                 real_le (u$1) (real_add (x1$1) e1)) /\
                                real_le (x1$2)
                                (real_add (u$2)
                                (real_div d (real_of_num 2))) /\
                                real_le
                                (real_add (u$2)
                                (real_div d (real_of_num 2)))
                                (real_add (x1$2) e1))) /\
                      (~(u$2 = a$2)
                       ==> (?x2 e2.
                                real_lt d e2 /\
                                real_lt (real_of_num 0) e2 /\
                                closed_interval
                                [x2,vector_add x2 (e2 % vec 1)] IN
                                D /\
                                real_le (a$1) (x2$1) /\
                                real_le (real_add (x2$1) e2) (b$1) /\
                                real_le (a$2) (x2$2) /\
                                real_add (x2$2) e2 = u$2 /\
                                (real_le (x2$1)
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2))) /\
                                 real_le
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2)))
                                 (real_add (x2$1) e2)) /\
                                real_le (x2$2) (u$2) /\
                                real_le (u$2) (real_add (x2$2) e2))) /\
                      (~(real_add (u$1) d = b$1)
                       ==> (?x3 e3.
                                real_lt d e3 /\
                                real_lt (real_of_num 0) e3 /\
                                closed_interval
                                [x3,vector_add x3 (e3 % vec 1)] IN
                                D /\
                                x3$1 = real_add (u$1) d /\
                                real_le (real_add (x3$1) e3) (b$1) /\
                                real_le (a$2) (x3$2) /\
                                real_le (real_add (x3$2) e3) (b$2) /\
                                (real_le (x3$1) (real_add (u$1) d) /\
                                 real_le (real_add (u$1) d)
                                 (real_add (x3$1) e3)) /\
                                real_le (x3$2)
                                (real_add (u$2)
                                (real_div d (real_of_num 2))) /\
                                real_le
                                (real_add (u$2)
                                (real_div d (real_of_num 2)))
                                (real_add (x3$2) e3))) /\
                      (~(real_add (u$2) d = b$2)
                       ==> (?x4 e4.
                                real_lt d e4 /\
                                real_lt (real_of_num 0) e4 /\
                                closed_interval
                                [x4,vector_add x4 (e4 % vec 1)] IN
                                D /\
                                real_le (a$1) (x4$1) /\
                                real_le (real_add (x4$1) e4) (b$1) /\
                                x4$2 = real_add (u$2) d /\
                                real_le (real_add (x4$2) e4) (b$2) /\
                                (real_le (x4$1)
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2))) /\
                                 real_le
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2)))
                                 (real_add (x4$1) e4)) /\
                                real_le (x4$2) (real_add (u$2) d) /\
                                real_le (real_add (u$2) d)
                                (real_add (x4$2) e4)))
                  ==> u$1 = a$1 /\
                      u$2 = a$2 /\
                      real_add (u$1) d = b$1 /\
                      real_add (u$2) d = b$2 \/
                      ~(u$1 = a$1) /\
                      ~(real_add (u$1) d = b$1) /\
                      ~(u$2 = a$2) /\
                      ~(real_add (u$2) d = b$2) [396]
                  proof
                    assume real_add (u$2) d = b$2 [397];
                    assume ~(u$2 = a$2) [398];
                    assume ~(real_add (u$1) d = b$1) [399];
                    assume ~(u$1 = a$1) [400];
                    !x3 x2 x1 e3 e2 e1.
                        real_le
                        (real_add (u$2) (real_div d (real_of_num 2)))
                        (real_add (x3$2) e3)
                        ==> real_le (x3$2)
                            (real_add (u$2)
                            (real_div d (real_of_num 2)))
                        ==> real_le (real_add (u$1) d)
                            (real_add (x3$1) e3)
                        ==> real_le (x3$1) (real_add (u$1) d)
                        ==> real_le (real_add (x3$2) e3) (b$2)
                        ==> real_le (a$2) (x3$2)
                        ==> real_le (real_add (x3$1) e3) (b$1)
                        ==> x3$1 = real_add (u$1) d
                        ==> closed_interval
                            [x3,vector_add x3 (e3 % vec 1)] IN
                            D
                        ==> real_lt (real_of_num 0) e3
                        ==> real_lt d e3
                        ==> real_le (u$2) (real_add (x2$2) e2)
                        ==> real_le (x2$2) (u$2)
                        ==> real_le
                            (real_add (u$1)
                            (real_div d (real_of_num 2)))
                            (real_add (x2$1) e2)
                        ==> real_le (x2$1)
                            (real_add (u$1)
                            (real_div d (real_of_num 2)))
                        ==> real_add (x2$2) e2 = u$2
                        ==> real_le (a$2) (x2$2)
                        ==> real_le (real_add (x2$1) e2) (b$1)
                        ==> real_le (a$1) (x2$1)
                        ==> closed_interval
                            [x2,vector_add x2 (e2 % vec 1)] IN
                            D
                        ==> real_lt (real_of_num 0) e2
                        ==> real_lt d e2
                        ==> real_le
                            (real_add (u$2)
                            (real_div d (real_of_num 2)))
                            (real_add (x1$2) e1)
                        ==> real_le (x1$2)
                            (real_add (u$2)
                            (real_div d (real_of_num 2)))
                        ==> real_le (u$1) (real_add (x1$1) e1)
                        ==> real_le (x1$1) (u$1)
                        ==> real_le (real_add (x1$2) e1) (b$2)
                        ==> real_le (a$2) (x1$2)
                        ==> real_add (x1$1) e1 = u$1
                        ==> real_le (a$1) (x1$1)
                        ==> closed_interval
                            [x1,vector_add x1 (e1 % vec 1)] IN
                            D
                        ==> real_lt (real_of_num 0) e1
                        ==> real_lt d e1
                        ==> F [401]
                    proof
                      let x3 x2 x1 be real^2;
                      let e3 e2 e1 be real;
                      assume real_le
                             (real_add (u$2)
                             (real_div d (real_of_num 2)))
                             (real_add (x3$2) e3) [402];
                      assume real_le (x3$2)
                             (real_add (u$2)
                             (real_div d (real_of_num 2))) [403];
                      assume real_le (real_add (u$1) d)
                             (real_add (x3$1) e3) [404];
                      assume real_le (x3$1) (real_add (u$1) d) [405];
                      assume real_le (real_add (x3$2) e3) (b$2) [406];
                      assume real_le (a$2) (x3$2) [407];
                      assume real_le (real_add (x3$1) e3) (b$1) [408];
                      assume x3$1 = real_add (u$1) d [409];
                      assume closed_interval
                             [x3,vector_add x3 (e3 % vec 1)] IN
                             D [410];
                      assume real_lt (real_of_num 0) e3 [411];
                      assume real_lt d e3 [412];
                      assume real_le (u$2) (real_add (x2$2) e2) [413];
                      assume real_le (x2$2) (u$2) [414];
                      assume real_le
                             (real_add (u$1)
                             (real_div d (real_of_num 2)))
                             (real_add (x2$1) e2) [415];
                      assume real_le (x2$1)
                             (real_add (u$1)
                             (real_div d (real_of_num 2))) [416];
                      assume real_add (x2$2) e2 = u$2 [417];
                      assume real_le (a$2) (x2$2) [418];
                      assume real_le (real_add (x2$1) e2) (b$1) [419];
                      assume real_le (a$1) (x2$1) [420];
                      assume closed_interval
                             [x2,vector_add x2 (e2 % vec 1)] IN
                             D [421];
                      assume real_lt (real_of_num 0) e2 [422];
                      assume real_lt d e2 [423];
                      assume real_le
                             (real_add (u$2)
                             (real_div d (real_of_num 2)))
                             (real_add (x1$2) e1) [424];
                      assume real_le (x1$2)
                             (real_add (u$2)
                             (real_div d (real_of_num 2))) [425];
                      assume real_le (u$1) (real_add (x1$1) e1) [426];
                      assume real_le (x1$1) (u$1) [427];
                      assume real_le (real_add (x1$2) e1) (b$2) [428];
                      assume real_le (a$2) (x1$2) [429];
                      assume real_add (x1$1) e1 = u$1 [430];
                      assume real_le (a$1) (x1$1) [431];
                      assume closed_interval
                             [x1,vector_add x1 (e1 % vec 1)] IN
                             D [432];
                      assume real_lt (real_of_num 0) e1 [433];
                      assume real_lt d e1 [434];
                      real_le (real_add (x2$1) e2) (real_add (u$1) d)
                      ==> ~((real_le (x1$2) (real_add (x1$2) e1) \/
                             real_le (x2$1) (real_add (x2$1) e2)) /\
                            ((~(x1$1 = x2$1) \/ ~(x1$2 = x2$2)) \/
                             ~(u$1 = real_add (x2$1) e2) \/
                             ~(real_add (x1$2) e1 = u$2))
                            ==> (real_le (u$1) (x2$1) \/
                                 real_le (real_add (x2$1) e2) (x1$1)) \/
                                real_le (real_add (x1$2) e1) (x2$2) \/
                                real_le (u$2) (x1$2)) [435]
                      proof
                        assume real_le (real_add (x2$1) e2)
                               (real_add (u$1) d) [436];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),6,5,12,10,14,17,22,21,27,26,25,24,30,400,399,398,397,434,433,432,431,430,429,428,427,426,425,424,423,422,421,420,419,418,417,416,415,414,413,412,411,410,409,408,407,406,405,404,403,402,436;
                      real_le (real_add (real_add (u$1) d) e3) (x2$1)
                      ==> ~((real_le (x1$2) (real_add (x1$2) e1) \/
                             real_le (x2$1) (real_add (x2$1) e2)) /\
                            ((~(x1$1 = x2$1) \/ ~(x1$2 = x2$2)) \/
                             ~(u$1 = real_add (x2$1) e2) \/
                             ~(real_add (x1$2) e1 = u$2))
                            ==> (real_le (u$1) (x2$1) \/
                                 real_le (real_add (x2$1) e2) (x1$1)) \/
                                real_le (real_add (x1$2) e1) (x2$2) \/
                                real_le (u$2) (x1$2)) [437]
                      proof
                        assume real_le (real_add (real_add (u$1) d) e3)
                               (x2$1) [438];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),6,5,12,10,14,17,22,21,27,26,25,24,30,400,399,398,397,434,433,432,431,430,429,428,427,426,425,424,423,422,421,420,419,418,417,416,415,414,413,412,411,410,409,408,407,406,405,404,403,402,438;
                      real_le (u$2) (x3$2)
                      ==> ~((real_le (x1$2) (real_add (x1$2) e1) \/
                             real_le (x2$1) (real_add (x2$1) e2)) /\
                            ((~(x1$1 = x2$1) \/ ~(x1$2 = x2$2)) \/
                             ~(u$1 = real_add (x2$1) e2) \/
                             ~(real_add (x1$2) e1 = u$2))
                            ==> (real_le (u$1) (x2$1) \/
                                 real_le (real_add (x2$1) e2) (x1$1)) \/
                                real_le (real_add (x1$2) e1) (x2$2) \/
                                real_le (u$2) (x1$2)) [439]
                      proof
                        assume real_le (u$2) (x3$2) [440];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),6,5,12,10,14,17,22,21,27,26,25,24,30,400,399,398,397,434,433,432,431,430,429,428,427,426,425,424,423,422,421,420,419,418,417,416,415,414,413,412,411,410,409,408,407,406,405,404,403,402,440;
                      real_le (real_add (x3$2) e3) (x2$2)
                      ==> ~((real_le (x1$2) (real_add (x1$2) e1) \/
                             real_le (x2$1) (real_add (x2$1) e2)) /\
                            ((~(x1$1 = x2$1) \/ ~(x1$2 = x2$2)) \/
                             ~(u$1 = real_add (x2$1) e2) \/
                             ~(real_add (x1$2) e1 = u$2))
                            ==> (real_le (u$1) (x2$1) \/
                                 real_le (real_add (x2$1) e2) (x1$1)) \/
                                real_le (real_add (x1$2) e1) (x2$2) \/
                                real_le (u$2) (x1$2)) [441]
                      proof
                        assume real_le (real_add (x3$2) e3) (x2$2) [442];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),6,5,12,10,14,17,22,21,27,26,25,24,30,400,399,398,397,434,433,432,431,430,429,428,427,426,425,424,423,422,421,420,419,418,417,416,415,414,413,412,411,410,409,408,407,406,405,404,403,402,442;
                      ((real_le (x2$1) (real_add (x2$1) e2) \/
                        real_le (x3$2) (real_add (x3$2) e3)) /\
                       ((~(x2$1 = real_add (u$1) d) \/ ~(x2$2 = x3$2)) \/
                        ~(real_add (x2$1) e2 =
                          real_add (real_add (u$1) d) e3) \/
                        ~(u$2 = real_add (x3$2) e3))
                       ==> (real_le (real_add (x2$1) e2)
                            (real_add (u$1) d) \/
                            real_le (real_add (real_add (u$1) d) e3)
                            (x2$1)) \/
                           real_le (u$2) (x3$2) \/
                           real_le (real_add (x3$2) e3) (x2$2))
                      ==> ~((real_le (x1$2) (real_add (x1$2) e1) \/
                             real_le (x2$1) (real_add (x2$1) e2)) /\
                            ((~(x1$1 = x2$1) \/ ~(x1$2 = x2$2)) \/
                             ~(u$1 = real_add (x2$1) e2) \/
                             ~(real_add (x1$2) e1 = u$2))
                            ==> (real_le (u$1) (x2$1) \/
                                 real_le (real_add (x2$1) e2) (x1$1)) \/
                                real_le (real_add (x1$2) e1) (x2$2) \/
                                real_le (u$2) (x1$2)) [443]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 4 (REPEAT (thenl_ ANTS_TAC [ASM_REAL_ARITH_TAC; STRIP_TAC])),6,5,12,10,14,17,22,21,27,26,25,24,30,400,399,398,397,434,433,432,431,430,429,428,427,426,425,424,423,422,421,420,419,418,417,416,415,414,413,412,411,410,409,408,407,406,405,404,403,402,435,437,439,441;
                      ((real_le (x2$1) (real_add (x2$1) e2) /\
                        real_le (x2$2) (real_add (x2$2) e2) \/
                        real_le (real_add (u$1) d) (real_add (x3$1) e3) /\
                        real_le (x3$2) (real_add (x3$2) e3)) /\
                       ((~(x2$1 = real_add (u$1) d) \/ ~(x2$2 = x3$2)) \/
                        ~(real_add (x2$1) e2 = real_add (x3$1) e3) \/
                        ~(real_add (x2$2) e2 = real_add (x3$2) e3))
                       ==> (real_le (real_add (x2$1) e2) (x2$1) \/
                            real_le (real_add (x3$1) e3)
                            (real_add (u$1) d) \/
                            real_le (real_add (x2$1) e2)
                            (real_add (u$1) d) \/
                            real_le (real_add (x3$1) e3) (x2$1)) \/
                           real_le (real_add (x2$2) e2) (x2$2) \/
                           real_le (real_add (x3$2) e3) (x3$2) \/
                           real_le (real_add (x2$2) e2) (x3$2) \/
                           real_le (real_add (x3$2) e3) (x2$2))
                      ==> ((real_le (x1$1) (real_add (x1$1) e1) /\
                            real_le (x1$2) (real_add (x1$2) e1) \/
                            real_le (real_add (u$1) d)
                            (real_add (x3$1) e3) /\
                            real_le (x3$2) (real_add (x3$2) e3)) /\
                           ((~(x1$1 = real_add (u$1) d) \/
                             ~(x1$2 = x3$2)) \/
                            ~(real_add (x1$1) e1 = real_add (x3$1) e3) \/
                            ~(real_add (x1$2) e1 = real_add (x3$2) e3))
                           ==> (real_le (real_add (x1$1) e1) (x1$1) \/
                                real_le (real_add (x3$1) e3)
                                (real_add (u$1) d) \/
                                real_le (real_add (x1$1) e1)
                                (real_add (u$1) d) \/
                                real_le (real_add (x3$1) e3) (x1$1)) \/
                               real_le (real_add (x1$2) e1) (x1$2) \/
                               real_le (real_add (x3$2) e3) (x3$2) \/
                               real_le (real_add (x1$2) e1) (x3$2) \/
                               real_le (real_add (x3$2) e3) (x1$2))
                      ==> ~((real_le (x1$1) (real_add (x1$1) e1) /\
                             real_le (x1$2) (real_add (x1$2) e1) \/
                             real_le (x2$1) (real_add (x2$1) e2) /\
                             real_le (x2$2) (real_add (x2$2) e2)) /\
                            ((~(x1$1 = x2$1) \/ ~(x1$2 = x2$2)) \/
                             ~(real_add (x1$1) e1 = real_add (x2$1) e2) \/
                             ~(real_add (x1$2) e1 = real_add (x2$2) e2))
                            ==> (real_le (real_add (x1$1) e1) (x1$1) \/
                                 real_le (real_add (x2$1) e2) (x2$1) \/
                                 real_le (real_add (x1$1) e1) (x2$1) \/
                                 real_le (real_add (x2$1) e2) (x1$1)) \/
                                real_le (real_add (x1$2) e1) (x1$2) \/
                                real_le (real_add (x2$2) e2) (x2$2) \/
                                real_le (real_add (x1$2) e1) (x2$2) \/
                                real_le (real_add (x2$2) e2) (x1$2)) [444]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_ARITH (parse_term "a + e:real <= a <=> ~(&0 < e)")]),6,5,12,10,14,17,22,21,27,26,25,24,30,400,399,398,397,434,433,432,431,430,429,428,427,426,425,424,423,422,421,420,419,418,417,416,415,414,413,412,411,410,409,408,407,406,405,404,403,402,443;
                      ((real_le (x2$1) (vector_add x2 (e2 % vec 1)$1) /\
                        real_le (x2$2) (vector_add x2 (e2 % vec 1)$2) \/
                        real_le (real_add (u$1) d)
                        (vector_add x3 (e3 % vec 1)$1) /\
                        real_le (x3$2) (vector_add x3 (e3 % vec 1)$2)) /\
                       ((~(x2$1 = real_add (u$1) d) \/ ~(x2$2 = x3$2)) \/
                        ~(vector_add x2 (e2 % vec 1)$1 =
                          vector_add x3 (e3 % vec 1)$1) \/
                        ~(vector_add x2 (e2 % vec 1)$2 =
                          vector_add x3 (e3 % vec 1)$2))
                       ==> (real_le (vector_add x2 (e2 % vec 1)$1)
                            (x2$1) \/
                            real_le (vector_add x3 (e3 % vec 1)$1)
                            (real_add (u$1) d) \/
                            real_le (vector_add x2 (e2 % vec 1)$1)
                            (real_add (u$1) d) \/
                            real_le (vector_add x3 (e3 % vec 1)$1)
                            (x2$1)) \/
                           real_le (vector_add x2 (e2 % vec 1)$2)
                           (x2$2) \/
                           real_le (vector_add x3 (e3 % vec 1)$2)
                           (x3$2) \/
                           real_le (vector_add x2 (e2 % vec 1)$2)
                           (x3$2) \/
                           real_le (vector_add x3 (e3 % vec 1)$2)
                           (x2$2))
                      ==> ((real_le (x1$1)
                            (vector_add x1 (e1 % vec 1)$1) /\
                            real_le (x1$2)
                            (vector_add x1 (e1 % vec 1)$2) \/
                            real_le (real_add (u$1) d)
                            (vector_add x3 (e3 % vec 1)$1) /\
                            real_le (x3$2)
                            (vector_add x3 (e3 % vec 1)$2)) /\
                           ((~(x1$1 = real_add (u$1) d) \/
                             ~(x1$2 = x3$2)) \/
                            ~(vector_add x1 (e1 % vec 1)$1 =
                              vector_add x3 (e3 % vec 1)$1) \/
                            ~(vector_add x1 (e1 % vec 1)$2 =
                              vector_add x3 (e3 % vec 1)$2))
                           ==> (real_le (vector_add x1 (e1 % vec 1)$1)
                                (x1$1) \/
                                real_le (vector_add x3 (e3 % vec 1)$1)
                                (real_add (u$1) d) \/
                                real_le (vector_add x1 (e1 % vec 1)$1)
                                (real_add (u$1) d) \/
                                real_le (vector_add x3 (e3 % vec 1)$1)
                                (x1$1)) \/
                               real_le (vector_add x1 (e1 % vec 1)$2)
                               (x1$2) \/
                               real_le (vector_add x3 (e3 % vec 1)$2)
                               (x3$2) \/
                               real_le (vector_add x1 (e1 % vec 1)$2)
                               (x3$2) \/
                               real_le (vector_add x3 (e3 % vec 1)$2)
                               (x1$2))
                      ==> ~((real_le (x1$1)
                             (vector_add x1 (e1 % vec 1)$1) /\
                             real_le (x1$2)
                             (vector_add x1 (e1 % vec 1)$2) \/
                             real_le (x2$1)
                             (vector_add x2 (e2 % vec 1)$1) /\
                             real_le (x2$2)
                             (vector_add x2 (e2 % vec 1)$2)) /\
                            ((~(x1$1 = x2$1) \/ ~(x1$2 = x2$2)) \/
                             ~(vector_add x1 (e1 % vec 1)$1 =
                               vector_add x2 (e2 % vec 1)$1) \/
                             ~(vector_add x1 (e1 % vec 1)$2 =
                               vector_add x2 (e2 % vec 1)$2))
                            ==> (real_le (vector_add x1 (e1 % vec 1)$1)
                                 (x1$1) \/
                                 real_le (vector_add x2 (e2 % vec 1)$1)
                                 (x2$1) \/
                                 real_le (vector_add x1 (e1 % vec 1)$1)
                                 (x2$1) \/
                                 real_le (vector_add x2 (e2 % vec 1)$1)
                                 (x1$1)) \/
                                real_le (vector_add x1 (e1 % vec 1)$2)
                                (x1$2) \/
                                real_le (vector_add x2 (e2 % vec 1)$2)
                                (x2$2) \/
                                real_le (vector_add x1 (e1 % vec 1)$2)
                                (x2$2) \/
                                real_le (vector_add x2 (e2 % vec 1)$2)
                                (x1$2)) [445]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [VECTOR_ADD_COMPONENT;
  VECTOR_MUL_COMPONENT;
  VECTOR_2;
  VEC_COMPONENT;
  REAL_MUL_RID;
  DE_MORGAN_THM;
  INTERVAL_NE_EMPTY]),6,5,12,10,14,17,22,21,27,26,25,24,30,400,399,398,397,434,433,432,431,430,429,428,427,426,425,424,423,422,421,420,419,418,417,416,415,414,413,412,411,410,409,408,407,406,405,404,403,402,444;
                      (closed_interval [x2,vector_add x2 (e2 % vec 1)] IN
                       D /\
                       closed_interval [x3,vector_add x3 (e3 % vec 1)] IN
                       D /\
                       ~(closed_interval
                         [x2,vector_add x2 (e2 % vec 1)] =
                         closed_interval
                         [x3,vector_add x3 (e3 % vec 1)])
                       ==> interior
                           (closed_interval
                           [x2,vector_add x2 (e2 % vec 1)]) INTER
                           interior
                           (closed_interval
                           [x3,vector_add x3 (e3 % vec 1)]) =
                           {})
                      ==> (closed_interval
                           [x1,vector_add x1 (e1 % vec 1)] IN
                           D /\
                           closed_interval
                           [x3,vector_add x3 (e3 % vec 1)] IN
                           D /\
                           ~(closed_interval
                             [x1,vector_add x1 (e1 % vec 1)] =
                             closed_interval
                             [x3,vector_add x3 (e3 % vec 1)])
                           ==> interior
                               (closed_interval
                               [x1,vector_add x1 (e1 % vec 1)]) INTER
                               interior
                               (closed_interval
                               [x3,vector_add x3 (e3 % vec 1)]) =
                               {})
                      ==> (closed_interval
                           [x1,vector_add x1 (e1 % vec 1)] IN
                           D /\
                           closed_interval
                           [x2,vector_add x2 (e2 % vec 1)] IN
                           D /\
                           ~(closed_interval
                             [x1,vector_add x1 (e1 % vec 1)] =
                             closed_interval
                             [x2,vector_add x2 (e2 % vec 1)])
                           ==> interior
                               (closed_interval
                               [x1,vector_add x1 (e1 % vec 1)]) INTER
                               interior
                               (closed_interval
                               [x2,vector_add x2 (e2 % vec 1)]) =
                               {})
                      ==> F [446]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [EQ_INTERVAL;
  INTERIOR_INTERVAL;
  DISJOINT_INTERVAL;
  CART_EQ;
  DE_MORGAN_THM;
  DIMINDEX_2;
  FORALL_2;
  IN_INTERVAL;
  INTERVAL_NE_EMPTY;
  MESON []
    (parse_term
       "(?i. 1 <= i /\\ i <= 2 /\\ P i) <=>\n      ~(!i. 1 <= i /\\ i <= 2 ==> ~P i)")]),6,5,12,10,14,17,22,21,27,26,25,24,30,400,399,398,397,434,433,432,431,430,429,428,427,426,425,424,423,422,421,420,419,418,417,416,415,414,413,412,411,410,409,408,407,406,405,404,403,402,445;
                      (!k1 k2.
                           k1 IN D /\ k2 IN D /\ ~(k1 = k2)
                           ==> interior k1 INTER interior k2 = {})
                      ==> F [447]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (exec_tactic "let iterm n =\n  match n with\n  | 1 -> parse_term \"interval[x1:real^2,x1 + e1 % vec 1]\"\n  | 2 -> parse_term \"interval[x2:real^2,x2 + e2 % vec 1]\"\n  | 3 -> parse_term \"interval[x3:real^2,x3 + e3 % vec 1]\"\n  | 4 -> parse_term \"interval[x4:real^2,x4 + e4 % vec 1]\" in\nlet itspec (m::n::[]) = SPECL [iterm m; iterm n] in\nDISCH_THEN\n  (fun t -> MAP_EVERY ((o) MP_TAC (C itspec t)) [[1; 2]; [1; 3]; [2; 3]])"),6,5,12,10,14,17,22,21,27,26,25,24,30,400,399,398,397,434,433,432,431,430,429,428,427,426,425,424,423,422,421,420,419,418,417,416,415,414,413,412,411,410,409,408,407,406,405,404,403,402,446;
                      ~(FINITE D /\
                        (!k.
                             k IN D
                             ==> k SUBSET UNIONS D /\
                                 ~(k = {}) /\
                                 (?a b. k = closed_interval [a,b])) /\
                        (!k1 k2.
                             k1 IN D /\ k2 IN D /\ ~(k1 = k2)
                             ==> interior k1 INTER interior k2 = {}) /\
                        (!k. k IN D ==> cube k) /\
                        pairwise
                        (\k k'.
                             ~(interval_length k = interval_length k'))
                        D) [448]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) ((o) MP_TAC (el 2)) CONJUNCTS)),6,5,12,10,14,17,22,21,27,26,25,24,30,400,399,398,397,434,433,432,431,430,429,428,427,426,425,424,423,422,421,420,419,418,417,416,415,414,413,412,411,410,409,408,407,406,405,404,403,402,447;
                      D division_of UNIONS D /\
                      (!k. k IN D ==> cube k) /\
                      pairwise
                      (\k k'.
                           ~(interval_length k = interval_length k'))
                      D
                      ==> F [449]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [division_of; GSYM CONJ_ASSOC]),6,5,12,10,14,17,22,21,27,26,25,24,30,400,399,398,397,434,433,432,431,430,429,428,427,426,425,424,423,422,421,420,419,418,417,416,415,414,413,412,411,410,409,408,407,406,405,404,403,402,448;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [cube_dissection]))),6,5,12,10,14,17,22,21,27,26,25,24,30,400,399,398,397,434,433,432,431,430,429,428,427,426,425,424,423,422,421,420,419,418,417,416,415,414,413,412,411,410,409,408,407,406,405,404,403,402,449;
                    ~((?x1 e1.
                           real_lt d e1 /\
                           real_lt (real_of_num 0) e1 /\
                           closed_interval
                           [x1,vector_add x1 (e1 % vec 1)] IN
                           D /\
                           real_le (a$1) (x1$1) /\
                           real_add (x1$1) e1 = u$1 /\
                           real_le (a$2) (x1$2) /\
                           real_le (real_add (x1$2) e1) (b$2) /\
                           (real_le (x1$1) (u$1) /\
                            real_le (u$1) (real_add (x1$1) e1)) /\
                           real_le (x1$2)
                           (real_add (u$2)
                           (real_div d (real_of_num 2))) /\
                           real_le
                           (real_add (u$2)
                           (real_div d (real_of_num 2)))
                           (real_add (x1$2) e1)) /\
                      (?x2 e2.
                           real_lt d e2 /\
                           real_lt (real_of_num 0) e2 /\
                           closed_interval
                           [x2,vector_add x2 (e2 % vec 1)] IN
                           D /\
                           real_le (a$1) (x2$1) /\
                           real_le (real_add (x2$1) e2) (b$1) /\
                           real_le (a$2) (x2$2) /\
                           real_add (x2$2) e2 = u$2 /\
                           (real_le (x2$1)
                            (real_add (u$1)
                            (real_div d (real_of_num 2))) /\
                            real_le
                            (real_add (u$1)
                            (real_div d (real_of_num 2)))
                            (real_add (x2$1) e2)) /\
                           real_le (x2$2) (u$2) /\
                           real_le (u$2) (real_add (x2$2) e2)) /\
                      (?x3 e3.
                           real_lt d e3 /\
                           real_lt (real_of_num 0) e3 /\
                           closed_interval
                           [x3,vector_add x3 (e3 % vec 1)] IN
                           D /\
                           x3$1 = real_add (u$1) d /\
                           real_le (real_add (x3$1) e3) (b$1) /\
                           real_le (a$2) (x3$2) /\
                           real_le (real_add (x3$2) e3) (b$2) /\
                           (real_le (x3$1) (real_add (u$1) d) /\
                            real_le (real_add (u$1) d)
                            (real_add (x3$1) e3)) /\
                           real_le (x3$2)
                           (real_add (u$2)
                           (real_div d (real_of_num 2))) /\
                           real_le
                           (real_add (u$2)
                           (real_div d (real_of_num 2)))
                           (real_add (x3$2) e3))) [450]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,12,10,14,17,22,21,27,26,25,24,30,400,399,398,397,401;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,12,10,14,17,22,21,27,26,25,24,30,400,399,398,397,450;
                  ~(real_add (u$2) d = b$2)
                  ==> ~(u$2 = a$2)
                  ==> ~(real_add (u$1) d = b$1)
                  ==> ~(u$1 = a$1)
                  ==> (~(u$1 = a$1)
                       ==> (?x1 e1.
                                real_lt d e1 /\
                                real_lt (real_of_num 0) e1 /\
                                closed_interval
                                [x1,vector_add x1 (e1 % vec 1)] IN
                                D /\
                                real_le (a$1) (x1$1) /\
                                real_add (x1$1) e1 = u$1 /\
                                real_le (a$2) (x1$2) /\
                                real_le (real_add (x1$2) e1) (b$2) /\
                                (real_le (x1$1) (u$1) /\
                                 real_le (u$1) (real_add (x1$1) e1)) /\
                                real_le (x1$2)
                                (real_add (u$2)
                                (real_div d (real_of_num 2))) /\
                                real_le
                                (real_add (u$2)
                                (real_div d (real_of_num 2)))
                                (real_add (x1$2) e1))) /\
                      (~(u$2 = a$2)
                       ==> (?x2 e2.
                                real_lt d e2 /\
                                real_lt (real_of_num 0) e2 /\
                                closed_interval
                                [x2,vector_add x2 (e2 % vec 1)] IN
                                D /\
                                real_le (a$1) (x2$1) /\
                                real_le (real_add (x2$1) e2) (b$1) /\
                                real_le (a$2) (x2$2) /\
                                real_add (x2$2) e2 = u$2 /\
                                (real_le (x2$1)
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2))) /\
                                 real_le
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2)))
                                 (real_add (x2$1) e2)) /\
                                real_le (x2$2) (u$2) /\
                                real_le (u$2) (real_add (x2$2) e2))) /\
                      (~(real_add (u$1) d = b$1)
                       ==> (?x3 e3.
                                real_lt d e3 /\
                                real_lt (real_of_num 0) e3 /\
                                closed_interval
                                [x3,vector_add x3 (e3 % vec 1)] IN
                                D /\
                                x3$1 = real_add (u$1) d /\
                                real_le (real_add (x3$1) e3) (b$1) /\
                                real_le (a$2) (x3$2) /\
                                real_le (real_add (x3$2) e3) (b$2) /\
                                (real_le (x3$1) (real_add (u$1) d) /\
                                 real_le (real_add (u$1) d)
                                 (real_add (x3$1) e3)) /\
                                real_le (x3$2)
                                (real_add (u$2)
                                (real_div d (real_of_num 2))) /\
                                real_le
                                (real_add (u$2)
                                (real_div d (real_of_num 2)))
                                (real_add (x3$2) e3))) /\
                      (~(real_add (u$2) d = b$2)
                       ==> (?x4 e4.
                                real_lt d e4 /\
                                real_lt (real_of_num 0) e4 /\
                                closed_interval
                                [x4,vector_add x4 (e4 % vec 1)] IN
                                D /\
                                real_le (a$1) (x4$1) /\
                                real_le (real_add (x4$1) e4) (b$1) /\
                                x4$2 = real_add (u$2) d /\
                                real_le (real_add (x4$2) e4) (b$2) /\
                                (real_le (x4$1)
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2))) /\
                                 real_le
                                 (real_add (u$1)
                                 (real_div d (real_of_num 2)))
                                 (real_add (x4$1) e4)) /\
                                real_le (x4$2) (real_add (u$2) d) /\
                                real_le (real_add (u$2) d)
                                (real_add (x4$2) e4)))
                  ==> u$1 = a$1 /\
                      u$2 = a$2 /\
                      real_add (u$1) d = b$1 /\
                      real_add (u$2) d = b$2 \/
                      ~(u$1 = a$1) /\
                      ~(real_add (u$1) d = b$1) /\
                      ~(u$2 = a$2) /\
                      ~(real_add (u$2) d = b$2) [451]
                  proof
                    assume ~(real_add (u$2) d = b$2) [452];
                    assume ~(u$2 = a$2) [453];
                    assume ~(real_add (u$1) d = b$1) [454];
                    assume ~(u$1 = a$1) [455];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,12,10,14,17,22,21,27,26,25,24,30,455,454,453,452;
                  (~(u$1 = a$1)
                   ==> (?x1 e1.
                            real_lt d e1 /\
                            real_lt (real_of_num 0) e1 /\
                            closed_interval
                            [x1,vector_add x1 (e1 % vec 1)] IN
                            D /\
                            real_le (a$1) (x1$1) /\
                            real_add (x1$1) e1 = u$1 /\
                            real_le (a$2) (x1$2) /\
                            real_le (real_add (x1$2) e1) (b$2) /\
                            (real_le (x1$1) (u$1) /\
                             real_le (u$1) (real_add (x1$1) e1)) /\
                            real_le (x1$2)
                            (real_add (u$2)
                            (real_div d (real_of_num 2))) /\
                            real_le
                            (real_add (u$2)
                            (real_div d (real_of_num 2)))
                            (real_add (x1$2) e1))) /\
                  (~(u$2 = a$2)
                   ==> (?x2 e2.
                            real_lt d e2 /\
                            real_lt (real_of_num 0) e2 /\
                            closed_interval
                            [x2,vector_add x2 (e2 % vec 1)] IN
                            D /\
                            real_le (a$1) (x2$1) /\
                            real_le (real_add (x2$1) e2) (b$1) /\
                            real_le (a$2) (x2$2) /\
                            real_add (x2$2) e2 = u$2 /\
                            (real_le (x2$1)
                             (real_add (u$1)
                             (real_div d (real_of_num 2))) /\
                             real_le
                             (real_add (u$1)
                             (real_div d (real_of_num 2)))
                             (real_add (x2$1) e2)) /\
                            real_le (x2$2) (u$2) /\
                            real_le (u$2) (real_add (x2$2) e2))) /\
                  (~(real_add (u$1) d = b$1)
                   ==> (?x3 e3.
                            real_lt d e3 /\
                            real_lt (real_of_num 0) e3 /\
                            closed_interval
                            [x3,vector_add x3 (e3 % vec 1)] IN
                            D /\
                            x3$1 = real_add (u$1) d /\
                            real_le (real_add (x3$1) e3) (b$1) /\
                            real_le (a$2) (x3$2) /\
                            real_le (real_add (x3$2) e3) (b$2) /\
                            (real_le (x3$1) (real_add (u$1) d) /\
                             real_le (real_add (u$1) d)
                             (real_add (x3$1) e3)) /\
                            real_le (x3$2)
                            (real_add (u$2)
                            (real_div d (real_of_num 2))) /\
                            real_le
                            (real_add (u$2)
                            (real_div d (real_of_num 2)))
                            (real_add (x3$2) e3))) /\
                  (~(real_add (u$2) d = b$2)
                   ==> (?x4 e4.
                            real_lt d e4 /\
                            real_lt (real_of_num 0) e4 /\
                            closed_interval
                            [x4,vector_add x4 (e4 % vec 1)] IN
                            D /\
                            real_le (a$1) (x4$1) /\
                            real_le (real_add (x4$1) e4) (b$1) /\
                            x4$2 = real_add (u$2) d /\
                            real_le (real_add (x4$2) e4) (b$2) /\
                            (real_le (x4$1)
                             (real_add (u$1)
                             (real_div d (real_of_num 2))) /\
                             real_le
                             (real_add (u$1)
                             (real_div d (real_of_num 2)))
                             (real_add (x4$1) e4)) /\
                            real_le (x4$2) (real_add (u$2) d) /\
                            real_le (real_add (u$2) d)
                            (real_add (x4$2) e4)))
                  ==> u$1 = a$1 /\
                      u$2 = a$2 /\
                      real_add (u$1) d = b$1 /\
                      real_add (u$2) d = b$2 \/
                      ~(u$1 = a$1) /\
                      ~(real_add (u$1) d = b$1) /\
                      ~(u$2 = a$2) /\
                      ~(real_add (u$2) d = b$2) [456]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 16 (MAP_EVERY ASM_CASES_TAC
  [parse_term "(u:real^2)$1 = (a:real^2)$1";
  parse_term "(u:real^2)$1 + d = (b:real^2)$1";
  parse_term "(u:real^2)$2 = (a:real^2)$2";
  parse_term "(u:real^2)$2 + d = (b:real^2)$2"]),6,5,12,10,14,17,22,21,27,26,25,24,30,46,51,57,63,69,75,111,147,202,208,244,280,335,341,396,451;
                  (~(u$1 = a$1)
                   ==> (?x1 e1.
                            real_lt d e1 /\
                            real_lt (real_of_num 0) e1 /\
                            closed_interval
                            [x1,vector_add x1 (e1 % vec 1)] IN
                            D /\
                            real_le (a$1) (x1$1) /\
                            real_add (x1$1) e1 = u$1 /\
                            real_le (a$2) (x1$2) /\
                            real_le (real_add (x1$2) e1) (b$2) /\
                            vector
                            [u$1;
                             real_add (u$2)
                             (real_div d (real_of_num 2))] IN
                            closed_interval
                            [x1,vector_add x1 (e1 % vec 1)])) /\
                  (~(u$2 = a$2)
                   ==> (?x2 e2.
                            real_lt d e2 /\
                            real_lt (real_of_num 0) e2 /\
                            closed_interval
                            [x2,vector_add x2 (e2 % vec 1)] IN
                            D /\
                            real_le (a$1) (x2$1) /\
                            real_le (real_add (x2$1) e2) (b$1) /\
                            real_le (a$2) (x2$2) /\
                            real_add (x2$2) e2 = u$2 /\
                            vector
                            [real_add (u$1)
                             (real_div d (real_of_num 2)); u$2] IN
                            closed_interval
                            [x2,vector_add x2 (e2 % vec 1)])) /\
                  (~(vector_add u (d % vec 1)$1 = b$1)
                   ==> (?x3 e3.
                            real_lt d e3 /\
                            real_lt (real_of_num 0) e3 /\
                            closed_interval
                            [x3,vector_add x3 (e3 % vec 1)] IN
                            D /\
                            x3$1 = vector_add u (d % vec 1)$1 /\
                            real_le (real_add (x3$1) e3) (b$1) /\
                            real_le (a$2) (x3$2) /\
                            real_le (real_add (x3$2) e3) (b$2) /\
                            vector
                            [real_add (u$1) d;
                             real_add (u$2)
                             (real_div d (real_of_num 2))] IN
                            closed_interval
                            [x3,vector_add x3 (e3 % vec 1)])) /\
                  (~(vector_add u (d % vec 1)$2 = b$2)
                   ==> (?x4 e4.
                            real_lt d e4 /\
                            real_lt (real_of_num 0) e4 /\
                            closed_interval
                            [x4,vector_add x4 (e4 % vec 1)] IN
                            D /\
                            real_le (a$1) (x4$1) /\
                            real_le (real_add (x4$1) e4) (b$1) /\
                            x4$2 = vector_add u (d % vec 1)$2 /\
                            real_le (real_add (x4$2) e4) (b$2) /\
                            vector
                            [real_add (u$1)
                             (real_div d (real_of_num 2));
                             real_add (u$2) d] IN
                            closed_interval
                            [x4,vector_add x4 (e4 % vec 1)]))
                  ==> u$1 = a$1 /\
                      u$2 = a$2 /\
                      real_add (u$1) d = b$1 /\
                      real_add (u$2) d = b$2 \/
                      ~(u$1 = a$1) /\
                      ~(real_add (u$1) d = b$1) /\
                      ~(u$2 = a$2) /\
                      ~(real_add (u$2) d = b$2) [457] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [VECTOR_ADD_COMPONENT;
  VECTOR_MUL_COMPONENT;
  IN_INTERVAL;
  VECTOR_2;
  DIMINDEX_2;
  FORALL_2;
  VEC_COMPONENT;
  REAL_MUL_RID]),6,5,12,10,14,17,22,21,27,26,25,24,30,456;
                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(~((u:real^2)$1 = (a:real^2)$1)\n     ==> ?x1 e1. d < e1 /\\ &0 < e1 /\\\n                 interval[x1:real^2,x1 + e1 % vec 1] IN D /\\\n                 a$1 <= x1$1 /\\ x1$1 + e1 = u$1 /\\\n                 a$2 <= x1$2 /\\ x1$2 + e1 <= (b:real^2)$2 /\\\n                 vector[u$1; u$2 + d / &2] IN\n                 interval[x1:real^2,x1 + e1 % vec 1]) /\\\n    (~((u:real^2)$2 = (a:real^2)$2)\n     ==> ?x2 e2. d < e2 /\\ &0 < e2 /\\\n                 interval[x2:real^2,x2 + e2 % vec 1] IN D /\\\n                 a$1 <= x2$1 /\\ x2$1 + e2 <= (b:real^2)$1 /\\\n                 a$2 <= x2$2 /\\ x2$2 + e2 = u$2 /\\\n                 vector[u$1 + d / &2; u$2] IN\n                 interval[x2:real^2,x2 + e2 % vec 1]) /\\\n    (~((u + d % vec 1:real^2)$1 = (b:real^2)$1)\n     ==> ?x3 e3. d < e3 /\\ &0 < e3 /\\\n                 interval[x3:real^2,x3 + e3 % vec 1] IN D /\\\n                 x3$1 = (u + d % vec 1)$1 /\\ x3$1 + e3 <= b$1 /\\\n                 (a:real^2)$2 <= x3$2 /\\ x3$2 + e3 <= b$2 /\\\n                 vector[u$1 + d; u$2 + d / &2] IN\n                 interval[x3:real^2,x3 + e3 % vec 1]) /\\\n    (~((u + d % vec 1:real^2)$2 = (b:real^2)$2)\n     ==> ?x4 e4. d < e4 /\\ &0 < e4 /\\\n                 interval[x4:real^2,x4 + e4 % vec 1] IN D /\\\n                 (a:real^2)$1 <= x4$1 /\\ x4$1 + e4 <= b$1 /\\\n                 x4$2 = (u + d % vec 1)$2 /\\ x4$2 + e4 <= b$2 /\\\n                 vector[u$1 + d / &2; u$2 + d] IN\n                 interval[x4:real^2,x4 + e4 % vec 1])")
  MP_TAC),6,5,12,10,14,17,22,21,27,26,25,24,30,45,457;
                (!x.
                     x IN closed_interval [u,vector_add u (d % vec 1)]
                     ==> (!i.
                              1 <= i
                              ==> i <= 2
                              ==> real_lt (a$i) (x$i)
                              ==> real_lt (x$i) (b$i)
                              ==> x$i = u$i \/
                                  x$i = vector_add u (d % vec 1)$i
                              ==> (?j'.
                                       j' IN D /\
                                       ~(j' =
                                         closed_interval
                                         [u,vector_add u (d % vec 1)]) /\
                                       x IN j')))
                ==> (u$1 = a$1 /\ u$2 = a$2) /\
                    real_add (u$1) d = b$1 /\
                    real_add (u$2) d = b$2 \/
                    (~(u$1 = a$1) /\ ~(real_add (u$1) d = b$1)) /\
                    ~(u$2 = a$2) /\
                    ~(real_add (u$2) d = b$2) [458]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [RIGHT_IMP_FORALL_THM; IMP_IMP; GSYM CONJ_ASSOC]),6,5,12,10,14,17,22,21,27,26,25,24,29;
                (closed_interval [u,vector_add u (d % vec 1)] IN D
                 ==> (!x.
                          x IN
                          closed_interval [u,vector_add u (d % vec 1)]
                          ==> (!i.
                                   1 <= i
                                   ==> i <= 2
                                   ==> real_lt (a$i) (x$i)
                                   ==> real_lt (x$i) (b$i)
                                   ==> x$i = u$i \/
                                       x$i = vector_add u (d % vec 1)$i
                                   ==> (?j'.
                                            j' IN D /\
                                            ~(j' =
                                              closed_interval
                                              [u,
                                               vector_add u (d % vec 1)]) /\
                                            x IN j'))))
                ==> (u$1 = a$1 /\ u$2 = a$2) /\
                    real_add (u$1) d = b$1 /\
                    real_add (u$2) d = b$2 \/
                    (~(u$1 = a$1) /\ ~(real_add (u$1) d = b$1)) /\
                    ~(u$2 = a$2) /\
                    ~(real_add (u$2) d = b$2) [459]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,12,10,14,17,22,21,27,26,25,24,458;
                (D division_of closed_interval [a,b]
                 ==> closed_interval [u,vector_add u (d % vec 1)] IN D
                 ==> (!x.
                          x IN
                          closed_interval [u,vector_add u (d % vec 1)]
                          ==> (!i.
                                   1 <= i
                                   ==> i <= 2
                                   ==> real_lt (a$i) (x$i)
                                   ==> real_lt (x$i) (b$i)
                                   ==> x$i = u$i \/
                                       x$i = vector_add u (d % vec 1)$i
                                   ==> (?j'.
                                            j' IN D /\
                                            ~(j' =
                                              closed_interval
                                              [u,
                                               vector_add u (d % vec 1)]) /\
                                            x IN j'))))
                ==> (u$1 = a$1 /\ u$2 = a$2) /\
                    real_add (u$1) d = b$1 /\
                    real_add (u$2) d = b$2 \/
                    (~(u$1 = a$1) /\ ~(real_add (u$1) d = b$1)) /\
                    ~(u$2 = a$2) /\
                    ~(real_add (u$2) d = b$2) [460]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),6,5,12,10,14,17,22,21,27,26,25,24,28,459;
                (!x i.
                     D division_of closed_interval [a,b] /\
                     closed_interval [u,vector_add u (d % vec 1)] IN D /\
                     x IN closed_interval [u,vector_add u (d % vec 1)] /\
                     1 <= i /\
                     i <= dimindex (:2) /\
                     real_lt (a$i) (x$i) /\
                     real_lt (x$i) (b$i) /\
                     (x$i = u$i \/ x$i = vector_add u (d % vec 1)$i)
                     ==> (?j'.
                              j' IN D /\
                              ~(j' =
                                closed_interval
                                [u,vector_add u (d % vec 1)]) /\
                              x IN j'))
                ==> (u$1 = a$1 /\ u$2 = a$2) /\
                    real_add (u$1) d = b$1 /\
                    real_add (u$2) d = b$2 \/
                    (~(u$1 = a$1) /\ ~(real_add (u$1) d = b$1)) /\
                    ~(u$2 = a$2) /\
                    ~(real_add (u$2) d = b$2) [461]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM; DIMINDEX_2]),6,5,12,10,14,17,22,21,27,26,25,24,460;
                (u$1 = a$1 /\ u$2 = a$2) /\
                real_add (u$1) d = b$1 /\
                real_add (u$2) d = b$2 \/
                (~(u$1 = a$1) /\ ~(real_add (u$1) d = b$1)) /\
                ~(u$2 = a$2) /\
                ~(real_add (u$2) d = b$2) [462]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "D:(real^2->bool)->bool";
     parse_term "a:real^2";
     parse_term "b:real^2";
     parse_term "u:real^2";
     parse_term "u + d % vec 1:real^2"] POINT_IN_MULTIPLE_DIVISION_OF)),6,5,12,10,14,17,22,21,27,26,25,24,461;
                (u$1 = a$1 /\ u$2 = a$2) /\
                real_add (u$1) d = b$1 /\
                real_add (u$2) d = b$2 \/
                (~(a$1 = u$1) /\ ~(real_add (u$1) d = b$1)) /\
                ~(a$2 = u$2) /\
                ~(real_add (u$2) d = b$2) [463] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) ((o) ((o) RAND_CONV BINOP_CONV) LAND_CONV) RAND_CONV)
  [EQ_SYM_EQ]),6,5,12,10,14,17,22,21,27,26,25,24,462;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,12,10,14,17,22,21,27,26,25,24,463;
              (real_le (a$1) (u$1) /\ real_le (real_add (u$1) d) (b$1)) /\
              real_le (a$2) (u$2) /\
              real_le (real_add (u$2) d) (b$2)
              ==> (u$1 = a$1 /\ u$2 = a$2) /\
                  real_add (u$1) d = b$1 /\
                  real_add (u$2) d = b$2 \/
                  ((real_le (a$1) (u$1) /\ ~(a$1 = u$1)) /\
                   real_le (real_add (u$1) d) (b$1) /\
                   ~(real_add (u$1) d = b$1)) /\
                  (real_le (a$2) (u$2) /\ ~(a$2 = u$2)) /\
                  real_le (real_add (u$2) d) (b$2) /\
                  ~(real_add (u$2) d = b$2) [464]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,12,10,14,17,22,21,23;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_LT_LE]),6,5,12,10,14,17,22,21,464;
            real_le (u$1) (real_add (u$1) d) /\
            real_le (u$2) (real_add (u$2) d)
            ==> (real_le (u$1) (real_add (u$1) d) /\
                 real_le (u$2) (real_add (u$2) d)
                 ==> (real_le (a$1) (u$1) /\
                      real_le (real_add (u$1) d) (b$1)) /\
                     real_le (a$2) (u$2) /\
                     real_le (real_add (u$2) d) (b$2))
            ==> (u$1 = a$1 /\ u$2 = a$2) /\
                real_add (u$1) d = b$1 /\
                real_add (u$2) d = b$2 \/
                (real_le (u$1) (real_add (u$1) d) /\
                 real_le (u$2) (real_add (u$2) d)
                 ==> (real_lt (a$1) (u$1) /\
                      real_lt (real_add (u$1) d) (b$1)) /\
                     real_lt (a$2) (u$2) /\
                     real_lt (real_add (u$2) d) (b$2)) [465]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,12,10,14,17,20;
            ~(closed_interval [u,vector_add u (d % vec 1)] = {})
            ==> (real_le (u$1) (vector_add u (d % vec 1)$1) /\
                 real_le (u$2) (vector_add u (d % vec 1)$2)
                 ==> (real_le (a$1) (u$1) /\
                      real_le (vector_add u (d % vec 1)$1) (b$1)) /\
                     real_le (a$2) (u$2) /\
                     real_le (vector_add u (d % vec 1)$2) (b$2))
            ==> (u$1 = a$1 /\ u$2 = a$2) /\
                vector_add u (d % vec 1)$1 = b$1 /\
                vector_add u (d % vec 1)$2 = b$2 \/
                (real_le (u$1) (vector_add u (d % vec 1)$1) /\
                 real_le (u$2) (vector_add u (d % vec 1)$2)
                 ==> (real_lt (a$1) (u$1) /\
                      real_lt (vector_add u (d % vec 1)$1) (b$1)) /\
                     real_lt (a$2) (u$2) /\
                     real_lt (vector_add u (d % vec 1)$2) (b$2)) [466] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [INTERVAL_NE_EMPTY;
  DIMINDEX_2;
  FORALL_2;
  VECTOR_ADD_COMPONENT;
  VECTOR_MUL_COMPONENT;
  VEC_COMPONENT;
  REAL_MUL_RID]),6,5,12,10,14,17,465;
            (real_le (u$1) (vector_add u (d % vec 1)$1) /\
             real_le (u$2) (vector_add u (d % vec 1)$2)
             ==> (real_le (a$1) (u$1) /\
                  real_le (vector_add u (d % vec 1)$1) (b$1)) /\
                 real_le (a$2) (u$2) /\
                 real_le (vector_add u (d % vec 1)$2) (b$2))
            ==> (u$1 = a$1 /\ u$2 = a$2) /\
                vector_add u (d % vec 1)$1 = b$1 /\
                vector_add u (d % vec 1)$2 = b$2 \/
                (real_le (u$1) (vector_add u (d % vec 1)$1) /\
                 real_le (u$2) (vector_add u (d % vec 1)$2)
                 ==> (real_lt (a$1) (u$1) /\
                      real_lt (vector_add u (d % vec 1)$1) (b$1)) /\
                     real_lt (a$2) (u$2) /\
                     real_lt (vector_add u (d % vec 1)$2) (b$2)) [467]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(interval[u:real^2,u + d % vec 1] = {})")),6,5,12,10,14,18,17,466;
            closed_interval [u,vector_add u (d % vec 1)] SUBSET
            closed_interval [a,b]
            ==> (u$1 = a$1 /\ u$2 = a$2) /\
                vector_add u (d % vec 1)$1 = b$1 /\
                vector_add u (d % vec 1)$2 = b$2 \/
                (real_le (u$1) (vector_add u (d % vec 1)$1) /\
                 real_le (u$2) (vector_add u (d % vec 1)$2)
                 ==> (real_lt (a$1) (u$1) /\
                      real_lt (vector_add u (d % vec 1)$1) (b$1)) /\
                     real_lt (a$2) (u$2) /\
                     real_lt (vector_add u (d % vec 1)$2) (b$2)) [468]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [SUBSET_INTERVAL; DIMINDEX_2; FORALL_2]),6,5,12,10,14,18,17,467;
            (u$1 = a$1 /\ u$2 = a$2) /\
            vector_add u (d % vec 1)$1 = b$1 /\
            vector_add u (d % vec 1)$2 = b$2 \/
            (real_le (u$1) (vector_add u (d % vec 1)$1) /\
             real_le (u$2) (vector_add u (d % vec 1)$2)
             ==> (real_lt (a$1) (u$1) /\
                  real_lt (vector_add u (d % vec 1)$1) (b$1)) /\
                 real_lt (a$2) (u$2) /\
                 real_lt (vector_add u (d % vec 1)$2) (b$2)) [469]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "interval[u:real^2,u + d % vec 1] SUBSET interval[a,b]") MP_TAC),6,5,12,10,14,18,17,19,468;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [EQ_INTERVAL; SUBSET_INTERVAL; CART_EQ; DIMINDEX_2; FORALL_2]),6,5,12,10,14,18,17,469;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "~(interval[u:real^2,u + d % vec 1] = {}) /\\ ~(interval[a:real^2,b] = {})")
  STRIP_ASSUME_TAC),6,5,12,10,14,15,16;
        (!j'.
             j' IN D /\
             ~(j' = closed_interval [u,vector_add u (d % vec 1)])
             ==> real_lt
                 (interval_length
                 (closed_interval [u,vector_add u (d % vec 1)]))
                 (interval_length j'))
        ==> closed_interval [u,vector_add u (d % vec 1)] =
            closed_interval [a,b] \/
            closed_interval [u,vector_add u (d % vec 1)] SUBSET
            open_interval (a,b) [470]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [INTERVAL_LENGTH_CUBE; REAL_ARITH (parse_term "&0 < d ==> max d (&0) = d")]),6,5,12,10,13;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (check ((o) is_forall concl)))),6,5,12,11,10,470;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)),6,5,4,3,9;
    !a' d.
    real_lt (real_of_num 0) d /\
    j = closed_interval [a',vector_add a' (d % vec 1)]
    ==> j = closed_interval [a,b] \/ j SUBSET open_interval (a,b) [471]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "u:real^2"; parse_term "d:real"]),6,5,4,3,8;
    cube j ==> j = closed_interval [a,b] \/ j SUBSET open_interval (a,b) [472]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [cube; LEFT_IMP_EXISTS_THM]),6,5,4,3,471;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "cube(j:real^2->bool)") MP_TAC),6,5,4,3,7,472;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* Minimum element of a finite set with pairwise distinct f-values *)
let FINITE_PAIRWISE_MINIMUM = Miz3_inline.prove
 (`!(f:A->real) s.
    FINITE s /\ ~(s = {}) /\ pairwise (\x y. ~(f x = f y)) s
    ==> ?x. x IN s /\ !y. y IN s /\ ~(y = x) ==> f x < f y`,
  ("@binding:100/cubedissection.ml:310:4:FINITE_PAIRWISE_MINIMUM:0", {miz|!(f:A->real) s. (FINITE s /\ ~(s = {}) /\ pairwise (\x y. ~(f x = f y)) s
==> (exists x. x IN s /\ (forall y. y IN s /\ ~(y = x) ==> f x < f y)))
proof
  let f be A->real;
  let s be A->bool;
  assume FINITE s /\ ~(s = {}) /\ pairwise (\x y. ~(f x = f y)) s [hyp];
  now [sufficient3]
    let b be real;
    assume b IN IMAGE f s [hyp2];
    assume forall x. x IN IMAGE f s ==> b <= x [hyp3];
    thus exists x. x IN s /\ (forall y. y IN s /\ ~(y = x) ==> f x < f y)
    proof
      exists x0. x0 IN s /\ f x0 = b [first] by ASM_MESON_TAC [IN_IMAGE], hyp, hyp2, hyp3;
      now [second]
        let x0 be A;
        assume x0 IN s [hyp4];
        assume f x0 = b [hyp5];
        thus exists x. x IN s /\ (forall y. y IN s /\ ~(y = x) ==> f x < f y)
        proof
          take x0;
          forall y. y IN s /\ ~(y = x0) ==> b < f y [sufficient4]
          proof
            let y be A;
            assume y IN s /\ ~(y = x0) [hyp6];
            b <= f y /\ ~(b = f y) [sufficient5]
            proof
              thus b <= f y
              proof
                b <= f y [first2]
                proof
                  exists x. f y = f x /\ x IN s [sufficient9]
                  proof
                    take y;
                  qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp4, hyp5, hyp6;
                  f y IN IMAGE f s [sufficient8] by REWRITE_TAC [IN_IMAGE], sufficient9;
                qed by FIRST_X_ASSUM MATCH_MP_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient8;
                b <= f y ==> b <= f y [second2] by ASM_REAL_ARITH_TAC;
              qed by SUBGOAL_THEN `b <= (f:A->real) y` MP_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, first2, second2;
              thus ~(b = f y)
              proof
                (forall x y. x IN s /\ y IN s /\ ~(x = y) ==> ~(f x = f y))
                ==> ~(b = f y) [sufficient7] by (DISCH_THEN ((o) MP_TAC (SPECL [`x0:A`; `y:A`])) THEN ASM_REWRITE_TAC []), hyp, hyp2, hyp3, hyp4, hyp5, hyp6;
                pairwise (\x y. ~(f x = f y)) s ==> ~(b = f y) [sufficient6] by REWRITE_TAC [pairwise], sufficient7;
              qed by MATCH_MP_TAC, sufficient6, hyp;
            end;
          qed by MATCH_MP_TAC (REAL_ARITH `x <= y /\ ~(x = y) ==> x < y`), sufficient5;
        qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, sufficient4;
      end;
    qed by SUBGOAL_THEN `?x0:A. x0 IN s /\ (f:A->real) x0 = b`
      STRIP_ASSUME_TAC, hyp, hyp2, hyp3, first, second;
  end;
  (exists b. b IN IMAGE f s /\ (forall x. x IN IMAGE f s ==> b <= x))
  ==> (exists x. x IN s /\ (forall y. y IN s /\ ~(y = x) ==> f x < f y)) [sufficient2] by DISCH_THEN (X_CHOOSE_THEN `b:real` STRIP_ASSUME_TAC), hyp, sufficient3;
  (FINITE (IMAGE f s) /\ ~(IMAGE f s = {})
   ==> (exists b.
            b IN IMAGE f s /\ (forall x. x IN IMAGE f s ==> b <= x)))
  ==> (exists x. x IN s /\ (forall y. y IN s /\ ~(y = x) ==> f x < f y)) [sufficient] by ASM_SIMP_TAC [FINITE_IMAGE; IMAGE_EQ_EMPTY], hyp, sufficient2;
qed by MP_TAC (ISPEC `IMAGE (f:A->real) s` INF_FINITE_LEMMA), hyp, sufficient;
|miz}));;

(* =================================================================== *)
(* Valley-based proof of cube dissection impossibility                 *)
(* Following the infinite descent approach of Brooks/Smith/Stone/Tutte *)
(* =================================================================== *)

(* A valley for a dissection D is a cube v whose "top face" is        *)
(* properly covered by cubes from D. The cubes sitting on v have      *)
(* their footprint within v's and are strictly smaller than v.        *)

let valley = new_definition
 `valley (D:(real^3->bool)->bool) (v:real^3->bool) <=>
    cube v /\
    (!z:real^3. z$1 = interval_upperbound (v:real^3->bool) $ 1 /\
                interval_lowerbound (v:real^3->bool) $ 2 < z$2 /\
                z$2 < interval_upperbound (v:real^3->bool) $ 2 /\
                interval_lowerbound (v:real^3->bool) $ 3 < z$3 /\
                z$3 < interval_upperbound (v:real^3->bool) $ 3
                ==> ?k. k IN D /\ z IN k /\
                        interval_lowerbound k $ 1 =
                        interval_upperbound (v:real^3->bool) $ 1) /\
    (!k. k IN D /\
         interval_lowerbound k $ 1 = interval_upperbound (v:real^3->bool) $ 1 /\
         (?z:real^3. z IN k /\
              interval_lowerbound (v:real^3->bool) $ 2 < z$2 /\
              z$2 < interval_upperbound (v:real^3->bool) $ 2 /\
              interval_lowerbound (v:real^3->bool) $ 3 < z$3 /\
              z$3 < interval_upperbound (v:real^3->bool) $ 3)
         ==> interval_lowerbound (v:real^3->bool) $ 2 <= interval_lowerbound k $ 2 /\
             interval_upperbound k $ 2 <= interval_upperbound (v:real^3->bool) $ 2 /\
             interval_lowerbound (v:real^3->bool) $ 3 <= interval_lowerbound k $ 3 /\
             interval_upperbound k $ 3 <= interval_upperbound (v:real^3->bool) $ 3) /\
    (!k. k IN D /\
         interval_lowerbound k $ 1 = interval_upperbound (v:real^3->bool) $ 1 /\
         (?z:real^3. z IN k /\
              interval_lowerbound (v:real^3->bool) $ 2 < z$2 /\
              z$2 < interval_upperbound (v:real^3->bool) $ 2 /\
              interval_lowerbound (v:real^3->bool) $ 3 < z$3 /\
              z$3 < interval_upperbound (v:real^3->bool) $ 3)
         ==> interval_length k < interval_length v)`;;

(* The initial valley: the bottom face of [a,b] is a valley.         *)
(* More precisely, the cube shifted down below [a,b] is a valley.    *)

let DIVISION_WHOLE_IS_SINGLETON = Miz3_inline.prove
 (`!D (a:real^3) b.
    D division_of interval[a,b] /\
    (!k:real^3->bool. k IN D ==> cube k) /\
    interval[a,b] IN D
    ==> D = {interval[a,b]}`,
  ("@binding:100/cubedissection.ml:374:4:DIVISION_WHOLE_IS_SINGLETON:0", {miz|!(D:(real^3->bool)->bool) a b. (D division_of interval [a,b] /\
(forall k. k IN D ==> cube k) /\
interval [a,b] IN D
==> D = {interval [a,b]})
proof
  let D be (real^3->bool)->bool;
  let a b be real^3;
  assume D division_of interval [a,b] /\
  (forall k. k IN D ==> cube k) /\
  interval [a,b] IN D [hyp];
  now [sufficient3]
    let j be real^3->bool;
    thus (j IN D <=> j = interval [a,b])
    proof
      now [forward]
        assume j IN D [hyp2];
        thus (j = interval [a,b])
        proof
          cases;
          suppose (j = interval [a,b]) [case_hyp];
          qed by ASM_REWRITE_TAC [], case_hyp;
          suppose ~(j = interval [a,b]) [case_hyp2];
            interior j = {} [first]
            proof
              interior j SUBSET interior (interval [a,b]) [fact]
              proof
                (j SUBSET interval [a,b]) [sufficient5] by ASM_MESON_TAC [division_of], hyp, hyp2, case_hyp2;
              qed by MATCH_MP_TAC SUBSET_INTERIOR, sufficient5;
              interior j INTER interior (interval [a,b]) = {} [fact2] by (MESON_ASSUME_TAC [division_of]
                `interior(j:real^3->bool) INTER interior(interval[a:real^3,b]) = {}` THEN FIRST_ASSUM ACCEPT_TAC), hyp, hyp2, case_hyp2, fact;
            qed by ASM SET_TAC [], hyp, hyp2, case_hyp2, fact, fact2;
            interior j = {} ==> false [second] by ASM_MESON_TAC [CUBE_IMP_NONEMPTY_INTERIOR], hyp, hyp2, case_hyp2;
            false [sufficient4] by SUBGOAL_THEN `interior(j:real^3->bool) = {}` MP_TAC, hyp, hyp2, case_hyp2, first, second;
          qed by ASM_REWRITE_TAC [], hyp, hyp2, case_hyp2, sufficient4;
        end;
      end;
      j = interval [a,b] ==> j IN D [backward] by DISCH_THEN SUBST1_TAC, hyp;
    qed by EQ_TAC, forward, backward;
  end;
  (forall x. x IN D <=> x = interval [a,b]) [sufficient2] by X_GEN_TAC `j:real^3->bool`, hyp, sufficient3;
  forall x. x IN D <=> x IN {interval [a,b]} [sufficient] by REWRITE_TAC [IN_SING], sufficient2;
qed by GEN_REWRITE_TAC I [EXTENSION], hyp, sufficient;
|miz}));;

let VALLEY_INITIAL = Miz3_inline.prove
 (`!D (a:real^3) d.
    &0 < d /\
    cube_dissection D /\
    UNIONS D = interval[a, a + d % vec 1] /\
    ~(D = {interval[a, a + d % vec 1]})
    ==> valley D (interval[a - d % basis 1, a - d % basis 1 + d % vec 1])`,
  ("@binding:100/cubedissection.ml:393:4:VALLEY_INITIAL:0", {miz|!D a d.
    real_lt (real_of_num 0) d /\
    cube_dissection D /\
    UNIONS D = closed_interval [a,vector_add a (d % vec 1)] /\
    ~(D = {closed_interval [a,vector_add a (d % vec 1)]})
    ==> valley D
        (closed_interval
        [vector_sub a (d % basis 1),
         vector_add (vector_sub a (d % basis 1)) (d % vec 1)]) [1]
proof
  let D be (real^3->bool)->bool;
  let a be real^3;
  let d be real;
  ~(D = {closed_interval [a,vector_add a (d % vec 1)]})
  ==> UNIONS D = closed_interval [a,vector_add a (d % vec 1)]
  ==> cube_dissection D
  ==> real_lt (real_of_num 0) d
  ==> valley D
      (closed_interval
      [vector_sub a (d % basis 1),
       vector_add (vector_sub a (d % basis 1)) (d % vec 1)]) [2]
  proof
    assume ~(D = {closed_interval [a,vector_add a (d % vec 1)]}) [3];
    assume (UNIONS D = closed_interval [a,vector_add a (d % vec 1)]) [4];
    assume cube_dissection D [5];
    assume real_lt (real_of_num 0) d [6];
    D division_of closed_interval [a,vector_add a (d % vec 1)]
    ==> cube
    (closed_interval
    [vector_sub a (d % basis 1),
    vector_add (vector_sub a (d % basis 1)) (d % vec 1)]) /\
    (!z.
    z$1 =
    interval_upperbound
    (closed_interval
    [vector_sub a (d % basis 1),
    vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
    1 /\
    real_lt
    (interval_lowerbound
    (closed_interval
    [vector_sub a (d % basis 1),
     vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
    2)
    (z$2) /\
    real_lt (z$2)
    (interval_upperbound
    (closed_interval
    [vector_sub a (d % basis 1),
     vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
    2) /\
    real_lt
    (interval_lowerbound
    (closed_interval
    [vector_sub a (d % basis 1),
     vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
    3)
    (z$3) /\
    real_lt (z$3)
    (interval_upperbound
    (closed_interval
    [vector_sub a (d % basis 1),
     vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
    3)
    ==> (?k.
            k IN D /\
            z IN k /\
            interval_lowerbound k$1 =
            interval_upperbound
            (closed_interval
            [vector_sub a (d % basis 1),
             vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
            1)) /\
    (!k.
    k IN D /\
    interval_lowerbound k$1 =
    interval_upperbound
    (closed_interval
    [vector_sub a (d % basis 1),
    vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
    1 /\
    (?z.
        z IN k /\
        real_lt
        (interval_lowerbound
         (closed_interval
         [vector_sub a (d % basis 1),
          vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
         2)
        (z$2) /\
        real_lt (z$2)
        (interval_upperbound
         (closed_interval
         [vector_sub a (d % basis 1),
          vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
         2) /\
        real_lt
        (interval_lowerbound
         (closed_interval
         [vector_sub a (d % basis 1),
          vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
         3)
        (z$3) /\
        real_lt (z$3)
        (interval_upperbound
         (closed_interval
         [vector_sub a (d % basis 1),
          vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
         3))
    ==> real_le
       (interval_lowerbound
        (closed_interval
        [vector_sub a (d % basis 1),
         vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
        2)
       (interval_lowerbound k$2) /\
       real_le (interval_upperbound k$2)
       (interval_upperbound
        (closed_interval
        [vector_sub a (d % basis 1),
         vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
        2) /\
       real_le
       (interval_lowerbound
        (closed_interval
        [vector_sub a (d % basis 1),
         vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
        3)
       (interval_lowerbound k$3) /\
       real_le (interval_upperbound k$3)
       (interval_upperbound
        (closed_interval
        [vector_sub a (d % basis 1),
         vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
        3)) /\
    (!k.
    k IN D /\
    interval_lowerbound k$1 =
    interval_upperbound
    (closed_interval
    [vector_sub a (d % basis 1),
    vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
    1 /\
    (?z.
        z IN k /\
        real_lt
        (interval_lowerbound
         (closed_interval
         [vector_sub a (d % basis 1),
          vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
         2)
        (z$2) /\
        real_lt (z$2)
        (interval_upperbound
         (closed_interval
         [vector_sub a (d % basis 1),
          vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
         2) /\
        real_lt
        (interval_lowerbound
         (closed_interval
         [vector_sub a (d % basis 1),
          vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
         3)
        (z$3) /\
        real_lt (z$3)
        (interval_upperbound
         (closed_interval
         [vector_sub a (d % basis 1),
          vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
         3))
    ==> real_lt (interval_length k)
       (interval_length
       (closed_interval
       [vector_sub a (d % basis 1),
        vector_add (vector_sub a (d % basis 1)) (d % vec 1)]))) [7]
    proof
      assume (D division_of closed_interval [a,vector_add a (d % vec 1)]) [8];
      real_le (real_sub (a$1) (real_mul d ((basis :num->real^3) 1$1)))
      (real_add
       (real_sub (a$1) (real_mul d ((basis :num->real^3) 1$1)))
      (real_mul d (real_of_num 1))) /\
      real_le (real_sub (a$2) (real_mul d ((basis :num->real^3) 1$2)))
      (real_add
       (real_sub (a$2) (real_mul d ((basis :num->real^3) 1$2)))
      (real_mul d (real_of_num 1))) /\
      real_le (real_sub (a$3) (real_mul d ((basis :num->real^3) 1$3)))
      (real_add
       (real_sub (a$3) (real_mul d ((basis :num->real^3) 1$3)))
      (real_mul d (real_of_num 1))) [9]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),6,5,4,3,8;
      real_le (vector_sub a (d % basis 1)$1)
      (vector_add (vector_sub a (d % basis 1)) (d % vec 1)$1) /\
      real_le (vector_sub a (d % basis 1)$2)
      (vector_add (vector_sub a (d % basis 1)) (d % vec 1)$2) /\
      real_le (vector_sub a (d % basis 1)$3)
      (vector_add (vector_sub a (d % basis 1)) (d % vec 1)$3) [10] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SIMP_TAC
  [VECTOR_SUB_COMPONENT;
  VECTOR_ADD_COMPONENT;
  VECTOR_MUL_COMPONENT;
  VEC_COMPONENT;
  BASIS_COMPONENT;
  DIMINDEX_3]),6,5,4,3,8,9;
      !i.
          1 <= i /\ i <= dimindex (:3)
          ==> real_le (vector_sub a (d % basis 1)$i)
              (vector_add (vector_sub a (d % basis 1)) (d % vec 1)$i) [11]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [DIMINDEX_3; FORALL_3]),6,5,4,3,8,10;
      (!i.
           1 <= i /\ i <= dimindex (:3)
           ==> real_le (vector_sub a (d % basis 1)$i)
               (vector_add (vector_sub a (d % basis 1)) (d % vec 1)$i))
      ==> cube
          (closed_interval
          [vector_sub a (d % basis 1),
           vector_add (vector_sub a (d % basis 1)) (d % vec 1)]) /\
          (!z.
               z$1 =
               interval_upperbound
               (closed_interval
               [vector_sub a (d % basis 1),
                vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
               1 /\
               real_lt
               (interval_lowerbound
                (closed_interval
                [vector_sub a (d % basis 1),
                 vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
                2)
               (z$2) /\
               real_lt (z$2)
               (interval_upperbound
                (closed_interval
                [vector_sub a (d % basis 1),
                 vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
                2) /\
               real_lt
               (interval_lowerbound
                (closed_interval
                [vector_sub a (d % basis 1),
                 vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
                3)
               (z$3) /\
               real_lt (z$3)
               (interval_upperbound
                (closed_interval
                [vector_sub a (d % basis 1),
                 vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
                3)
               ==> (?k.
                        k IN D /\
                        z IN k /\
                        interval_lowerbound k$1 =
                        interval_upperbound
                        (closed_interval
                        [vector_sub a (d % basis 1),
                         vector_add (vector_sub a (d % basis 1))
                         (d % vec 1)])$
                        1)) /\
          (!k.
               k IN D /\
               interval_lowerbound k$1 =
               interval_upperbound
               (closed_interval
               [vector_sub a (d % basis 1),
                vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
               1 /\
               (?z.
                    z IN k /\
                    real_lt
                    (interval_lowerbound
                     (closed_interval
                     [vector_sub a (d % basis 1),
                      vector_add (vector_sub a (d % basis 1))
                      (d % vec 1)])$
                     2)
                    (z$2) /\
                    real_lt (z$2)
                    (interval_upperbound
                     (closed_interval
                     [vector_sub a (d % basis 1),
                      vector_add (vector_sub a (d % basis 1))
                      (d % vec 1)])$
                     2) /\
                    real_lt
                    (interval_lowerbound
                     (closed_interval
                     [vector_sub a (d % basis 1),
                      vector_add (vector_sub a (d % basis 1))
                      (d % vec 1)])$
                     3)
                    (z$3) /\
                    real_lt (z$3)
                    (interval_upperbound
                     (closed_interval
                     [vector_sub a (d % basis 1),
                      vector_add (vector_sub a (d % basis 1))
                      (d % vec 1)])$
                     3))
               ==> real_le
                   (interval_lowerbound
                    (closed_interval
                    [vector_sub a (d % basis 1),
                     vector_add (vector_sub a (d % basis 1))
                     (d % vec 1)])$
                    2)
                   (interval_lowerbound k$2) /\
                   real_le (interval_upperbound k$2)
                   (interval_upperbound
                    (closed_interval
                    [vector_sub a (d % basis 1),
                     vector_add (vector_sub a (d % basis 1))
                     (d % vec 1)])$
                    2) /\
                   real_le
                   (interval_lowerbound
                    (closed_interval
                    [vector_sub a (d % basis 1),
                     vector_add (vector_sub a (d % basis 1))
                     (d % vec 1)])$
                    3)
                   (interval_lowerbound k$3) /\
                   real_le (interval_upperbound k$3)
                   (interval_upperbound
                    (closed_interval
                    [vector_sub a (d % basis 1),
                     vector_add (vector_sub a (d % basis 1))
                     (d % vec 1)])$
                    3)) /\
          (!k.
               k IN D /\
               interval_lowerbound k$1 =
               interval_upperbound
               (closed_interval
               [vector_sub a (d % basis 1),
                vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
               1 /\
               (?z.
                    z IN k /\
                    real_lt
                    (interval_lowerbound
                     (closed_interval
                     [vector_sub a (d % basis 1),
                      vector_add (vector_sub a (d % basis 1))
                      (d % vec 1)])$
                     2)
                    (z$2) /\
                    real_lt (z$2)
                    (interval_upperbound
                     (closed_interval
                     [vector_sub a (d % basis 1),
                      vector_add (vector_sub a (d % basis 1))
                      (d % vec 1)])$
                     2) /\
                    real_lt
                    (interval_lowerbound
                     (closed_interval
                     [vector_sub a (d % basis 1),
                      vector_add (vector_sub a (d % basis 1))
                      (d % vec 1)])$
                     3)
                    (z$3) /\
                    real_lt (z$3)
                    (interval_upperbound
                     (closed_interval
                     [vector_sub a (d % basis 1),
                      vector_add (vector_sub a (d % basis 1))
                      (d % vec 1)])$
                     3))
               ==> real_lt (interval_length k)
                   (interval_length
                   (closed_interval
                   [vector_sub a (d % basis 1),
                    vector_add (vector_sub a (d % basis 1)) (d % vec 1)]))) [12]
      proof
        assume !i.
                   1 <= i /\ i <= dimindex (:3)
                   ==> real_le (vector_sub a (d % basis 1)$i)
                       (vector_add (vector_sub a (d % basis 1))
                        (d % vec 1)$
                        i) [13];
        real_add (real_sub (a$1) (real_mul d (real_of_num 1)))
        (real_mul d (real_of_num 1)) =
        a$1 /\
        real_sub (a$2) (real_mul d (real_of_num 0)) = a$2 /\
        real_add (real_sub (a$2) (real_mul d (real_of_num 0)))
        (real_mul d (real_of_num 1)) =
        real_add (a$2) d /\
        real_sub (a$3) (real_mul d (real_of_num 0)) = a$3 /\
        real_add (real_sub (a$3) (real_mul d (real_of_num 0)))
        (real_mul d (real_of_num 1)) =
        real_add (a$3) d /\
        real_max d (real_of_num 0) = d [14]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),6,5,4,3,8,13;
        real_add (real_sub (a$1) (real_mul d (real_of_num 1)))
        (real_mul d (real_of_num 1)) =
        a$1 /\
        real_sub (a$2) (real_mul d (real_of_num 0)) = a$2 /\
        real_add (real_sub (a$2) (real_mul d (real_of_num 0)))
        (real_mul d (real_of_num 1)) =
        real_add (a$2) d /\
        real_sub (a$3) (real_mul d (real_of_num 0)) = a$3 /\
        real_add (real_sub (a$3) (real_mul d (real_of_num 0)))
        (real_mul d (real_of_num 1)) =
        real_add (a$3) d /\
        interval_length
        (closed_interval
        [vector_sub a (d % basis 1),
         vector_add (vector_sub a (d % basis 1)) (d % vec 1)]) =
        d [15]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INTERVAL_LENGTH_CUBE]),6,5,4,3,8,13,14;
        real_add (real_sub (a$1) (real_mul d (real_of_num 1)))
        (real_mul d (real_of_num 1)) =
        a$1 /\
        real_sub (a$2)
        (real_mul d
        (if 2 = 1 then (real_of_num 1) else (real_of_num 0))) =
        a$2 /\
        real_add
        (real_sub (a$2)
        (real_mul d
        (if 2 = 1 then (real_of_num 1) else (real_of_num 0))))
        (real_mul d (real_of_num 1)) =
        real_add (a$2) d /\
        real_sub (a$3)
        (real_mul d
        (if 3 = 1 then (real_of_num 1) else (real_of_num 0))) =
        a$3 /\
        real_add
        (real_sub (a$3)
        (real_mul d
        (if 3 = 1 then (real_of_num 1) else (real_of_num 0))))
        (real_mul d (real_of_num 1)) =
        real_add (a$3) d /\
        interval_length
        (closed_interval
        [vector_sub a (d % basis 1),
         vector_add (vector_sub a (d % basis 1)) (d % vec 1)]) =
        d [16]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (CONV_TAC NUM_REDUCE_CONV),6,5,4,3,8,13,15;
        vector_add (vector_sub a (d % basis 1)) (d % vec 1)$1 = a$1 /\
        vector_sub a (d % basis 1)$2 = a$2 /\
        vector_add (vector_sub a (d % basis 1)) (d % vec 1)$2 =
        real_add (a$2) d /\
        vector_sub a (d % basis 1)$3 = a$3 /\
        vector_add (vector_sub a (d % basis 1)) (d % vec 1)$3 =
        real_add (a$3) d /\
        interval_length
        (closed_interval
        [vector_sub a (d % basis 1),
         vector_add (vector_sub a (d % basis 1)) (d % vec 1)]) =
        d [17] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SIMP_TAC
  [VECTOR_SUB_COMPONENT;
  VECTOR_ADD_COMPONENT;
  VECTOR_MUL_COMPONENT;
  VEC_COMPONENT;
  BASIS_COMPONENT;
  DIMINDEX_3;
  ARITH_RULE (parse_term "1 <= 1");
  ARITH_RULE (parse_term "1 <= 2");
  ARITH_RULE (parse_term "1 <= 3");
  ARITH_RULE (parse_term "2 <= 3");
  ARITH_RULE (parse_term "3 <= 3")]),6,5,4,3,8,13,16;
        interval_upperbound
        (closed_interval
        [vector_sub a (d % basis 1),
         vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
        1 =
        a$1 /\
        interval_lowerbound
        (closed_interval
        [vector_sub a (d % basis 1),
         vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
        2 =
        a$2 /\
        interval_upperbound
        (closed_interval
        [vector_sub a (d % basis 1),
         vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
        2 =
        real_add (a$2) d /\
        interval_lowerbound
        (closed_interval
        [vector_sub a (d % basis 1),
         vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
        3 =
        a$3 /\
        interval_upperbound
        (closed_interval
        [vector_sub a (d % basis 1),
         vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
        3 =
        real_add (a$3) d /\
        interval_length
        (closed_interval
        [vector_sub a (d % basis 1),
         vector_add (vector_sub a (d % basis 1)) (d % vec 1)]) =
        d [18]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [INTERVAL_UPPERBOUND; INTERVAL_LOWERBOUND]),6,5,4,3,8,13,17;
        interval_length
        (closed_interval
        [vector_sub a (d % basis 1),
         vector_add (vector_sub a (d % basis 1)) (d % vec 1)]) =
        d
        ==> interval_upperbound
            (closed_interval
            [vector_sub a (d % basis 1),
             vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
            3 =
            real_add (a$3) d
        ==> interval_lowerbound
            (closed_interval
            [vector_sub a (d % basis 1),
             vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
            3 =
            a$3
        ==> interval_upperbound
            (closed_interval
            [vector_sub a (d % basis 1),
             vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
            2 =
            real_add (a$2) d
        ==> interval_lowerbound
            (closed_interval
            [vector_sub a (d % basis 1),
             vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
            2 =
            a$2
        ==> interval_upperbound
            (closed_interval
            [vector_sub a (d % basis 1),
             vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
            1 =
            a$1
        ==> cube
            (closed_interval
            [vector_sub a (d % basis 1),
             vector_add (vector_sub a (d % basis 1)) (d % vec 1)]) /\
            (!z.
                 z$1 =
                 interval_upperbound
                 (closed_interval
                 [vector_sub a (d % basis 1),
                  vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
                 1 /\
                 real_lt
                 (interval_lowerbound
                  (closed_interval
                  [vector_sub a (d % basis 1),
                   vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
                  2)
                 (z$2) /\
                 real_lt (z$2)
                 (interval_upperbound
                  (closed_interval
                  [vector_sub a (d % basis 1),
                   vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
                  2) /\
                 real_lt
                 (interval_lowerbound
                  (closed_interval
                  [vector_sub a (d % basis 1),
                   vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
                  3)
                 (z$3) /\
                 real_lt (z$3)
                 (interval_upperbound
                  (closed_interval
                  [vector_sub a (d % basis 1),
                   vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
                  3)
                 ==> (?k.
                          k IN D /\
                          z IN k /\
                          interval_lowerbound k$1 =
                          interval_upperbound
                          (closed_interval
                          [vector_sub a (d % basis 1),
                           vector_add (vector_sub a (d % basis 1))
                           (d % vec 1)])$
                          1)) /\
            (!k.
                 k IN D /\
                 interval_lowerbound k$1 =
                 interval_upperbound
                 (closed_interval
                 [vector_sub a (d % basis 1),
                  vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
                 1 /\
                 (?z.
                      z IN k /\
                      real_lt
                      (interval_lowerbound
                       (closed_interval
                       [vector_sub a (d % basis 1),
                        vector_add (vector_sub a (d % basis 1))
                        (d % vec 1)])$
                       2)
                      (z$2) /\
                      real_lt (z$2)
                      (interval_upperbound
                       (closed_interval
                       [vector_sub a (d % basis 1),
                        vector_add (vector_sub a (d % basis 1))
                        (d % vec 1)])$
                       2) /\
                      real_lt
                      (interval_lowerbound
                       (closed_interval
                       [vector_sub a (d % basis 1),
                        vector_add (vector_sub a (d % basis 1))
                        (d % vec 1)])$
                       3)
                      (z$3) /\
                      real_lt (z$3)
                      (interval_upperbound
                       (closed_interval
                       [vector_sub a (d % basis 1),
                        vector_add (vector_sub a (d % basis 1))
                        (d % vec 1)])$
                       3))
                 ==> real_le
                     (interval_lowerbound
                      (closed_interval
                      [vector_sub a (d % basis 1),
                       vector_add (vector_sub a (d % basis 1))
                       (d % vec 1)])$
                      2)
                     (interval_lowerbound k$2) /\
                     real_le (interval_upperbound k$2)
                     (interval_upperbound
                      (closed_interval
                      [vector_sub a (d % basis 1),
                       vector_add (vector_sub a (d % basis 1))
                       (d % vec 1)])$
                      2) /\
                     real_le
                     (interval_lowerbound
                      (closed_interval
                      [vector_sub a (d % basis 1),
                       vector_add (vector_sub a (d % basis 1))
                       (d % vec 1)])$
                      3)
                     (interval_lowerbound k$3) /\
                     real_le (interval_upperbound k$3)
                     (interval_upperbound
                      (closed_interval
                      [vector_sub a (d % basis 1),
                       vector_add (vector_sub a (d % basis 1))
                       (d % vec 1)])$
                      3)) /\
            (!k.
                 k IN D /\
                 interval_lowerbound k$1 =
                 interval_upperbound
                 (closed_interval
                 [vector_sub a (d % basis 1),
                  vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
                 1 /\
                 (?z.
                      z IN k /\
                      real_lt
                      (interval_lowerbound
                       (closed_interval
                       [vector_sub a (d % basis 1),
                        vector_add (vector_sub a (d % basis 1))
                        (d % vec 1)])$
                       2)
                      (z$2) /\
                      real_lt (z$2)
                      (interval_upperbound
                       (closed_interval
                       [vector_sub a (d % basis 1),
                        vector_add (vector_sub a (d % basis 1))
                        (d % vec 1)])$
                       2) /\
                      real_lt
                      (interval_lowerbound
                       (closed_interval
                       [vector_sub a (d % basis 1),
                        vector_add (vector_sub a (d % basis 1))
                        (d % vec 1)])$
                       3)
                      (z$3) /\
                      real_lt (z$3)
                      (interval_upperbound
                       (closed_interval
                       [vector_sub a (d % basis 1),
                        vector_add (vector_sub a (d % basis 1))
                        (d % vec 1)])$
                       3))
                 ==> real_lt (interval_length k)
                     (interval_length
                     (closed_interval
                     [vector_sub a (d % basis 1),
                      vector_add (vector_sub a (d % basis 1))
                      (d % vec 1)]))) [19]
        proof
          assume interval_length
                 (closed_interval
                 [vector_sub a (d % basis 1),
                  vector_add (vector_sub a (d % basis 1)) (d % vec 1)]) =
                 d [20];
          assume interval_upperbound
                 (closed_interval
                 [vector_sub a (d % basis 1),
                  vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
                 3 =
                 real_add (a$3) d [21];
          assume interval_lowerbound
                 (closed_interval
                 [vector_sub a (d % basis 1),
                  vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
                 3 =
                 a$3 [22];
          assume interval_upperbound
                 (closed_interval
                 [vector_sub a (d % basis 1),
                  vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
                 2 =
                 real_add (a$2) d [23];
          assume interval_lowerbound
                 (closed_interval
                 [vector_sub a (d % basis 1),
                  vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
                 2 =
                 a$2 [24];
          assume interval_upperbound
                 (closed_interval
                 [vector_sub a (d % basis 1),
                  vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
                 1 =
                 a$1 [25];
          (real_lt (real_of_num 0) d /\
          closed_interval
          [vector_sub a (d % basis 1),
           vector_add (vector_sub a (d % basis 1)) (d % vec 1)] =
          closed_interval
          [vector_sub a (d % basis 1),
           vector_add (vector_sub a (d % basis 1)) (d % vec 1)]) [26]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3,8,13,25,24,23,22,21,20;
          (?a' d'.
              real_lt (real_of_num 0) d' /\
              closed_interval
              [vector_sub a (d % basis 1),
               vector_add (vector_sub a (d % basis 1)) (d % vec 1)] =
              closed_interval [a',vector_add a' (d' % vec 1)]) [27]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "a - d % basis 1:real^3"; parse_term "d:real"]),6,5,4,3,8,13,25,24,23,22,21,20,26;
          cube
          (closed_interval
          [vector_sub a (d % basis 1),
           vector_add (vector_sub a (d % basis 1)) (d % vec 1)]) [28]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [cube]),6,5,4,3,8,13,25,24,23,22,21,20,27;
          !z.
              z$1 = a$1 /\
              real_lt (a$2) (z$2) /\
              real_lt (z$2) (real_add (a$2) d) /\
              real_lt (a$3) (z$3) /\
              real_lt (z$3) (real_add (a$3) d)
              ==> (?k.
                       k IN D /\
                       z IN k /\
                       interval_lowerbound k$1 = a$1) [29]
          proof
            let z be real^3;
            real_lt (z$3) (real_add (a$3) d)
            ==> real_lt (a$3) (z$3)
            ==> real_lt (z$2) (real_add (a$2) d)
            ==> real_lt (a$2) (z$2)
            ==> z$1 = a$1
            ==> (?k. k IN D /\ z IN k /\ interval_lowerbound k$1 = a$1) [30]
            proof
              assume real_lt (z$3) (real_add (a$3) d) [31];
              assume real_lt (a$3) (z$3) [32];
              assume real_lt (z$2) (real_add (a$2) d) [33];
              assume real_lt (a$2) (z$2) [34];
              assume z$1 = a$1 [35];
              (real_le (a$1) (z$1) /\
               real_le (z$1)
               (real_add (a$1) (real_mul d (real_of_num 1)))) /\
              (real_le (a$2) (z$2) /\
               real_le (z$2)
               (real_add (a$2) (real_mul d (real_of_num 1)))) /\
              real_le (a$3) (z$3) /\
              real_le (z$3)
              (real_add (a$3) (real_mul d (real_of_num 1))) [36]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),6,5,4,3,8,13,25,24,23,22,21,20,35,34,33,32,31;
              (real_le (a$1) (z$1) /\
               real_le (z$1) (vector_add a (d % vec 1)$1)) /\
              (real_le (a$2) (z$2) /\
               real_le (z$2) (vector_add a (d % vec 1)$2)) /\
              real_le (a$3) (z$3) /\
              real_le (z$3) (vector_add a (d % vec 1)$3) [37]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; VEC_COMPONENT]),6,5,4,3,8,13,25,24,23,22,21,20,35,34,33,32,31,36;
              (z IN closed_interval [a,vector_add a (d % vec 1)]) [38]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_INTERVAL; DIMINDEX_3; FORALL_3]),6,5,4,3,8,13,25,24,23,22,21,20,35,34,33,32,31,37;
              z IN closed_interval [a,vector_add a (d % vec 1)]
              ==> (?k.
                       k IN D /\
                       z IN k /\
                       interval_lowerbound k$1 = a$1) [39]
              proof
                assume (z IN
                       closed_interval [a,vector_add a (d % vec 1)]) [40];
                z IN UNIONS D [41]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),6,5,4,3,8,13,25,24,23,22,21,20,35,34,33,32,31,40;
                ?k. k IN D /\ z IN k [42]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM IN_UNIONS]),6,5,4,3,8,13,25,24,23,22,21,20,35,34,33,32,31,40,41;
                !k.
                    z IN k
                    ==> k IN D
                    ==> (?k.
                             k IN D /\
                             z IN k /\
                             interval_lowerbound k$1 = a$1) [43]
                proof
                  let k be real^3->bool;
                  assume z IN k [44];
                  assume k IN D [45];
                  k SUBSET closed_interval [a,vector_add a (d % vec 1)] /\
                  ~(k = {}) /\
                  (?u v. k = closed_interval [u,v]) [46]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [division_of]),6,5,4,3,8,13,25,24,23,22,21,20,35,34,33,32,31,40,45,44;
                  !u v.
                      k = closed_interval [u,v]
                      ==> ~(k = {})
                      ==> k SUBSET
                          closed_interval [a,vector_add a (d % vec 1)]
                      ==> interval_lowerbound k$1 = a$1 [47]
                  proof
                    let u v be real^3;
                    assume (k = closed_interval [u,v]) [48];
                    assume ~(k = {}) [49];
                    assume (k SUBSET
                           closed_interval [a,vector_add a (d % vec 1)]) [50];
                    ~(closed_interval [u,v] = {})
                    ==> interval_lowerbound k$1 = a$1 [51]
                    proof
                      assume ~(closed_interval [u,v] = {}) [52];
                      interval_lowerbound k = u [53]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [INTERVAL_LOWERBOUND_NONEMPTY]),6,5,4,3,8,13,25,24,23,22,21,20,35,34,33,32,31,40,45,44,50,49,48,52;
                      !i.
                          1 <= i /\ i <= dimindex (:3)
                          ==> real_le (u$i) (u$i) /\
                              real_le (u$i) (v$i) [54]
                      proof
                        let i be num;
                        1 <= i /\ i <= dimindex (:3)
                        ==> real_le (u$i) (u$i) /\ real_le (u$i) (v$i) [55]
                        proof
                          assume 1 <= i /\ i <= dimindex (:3) [56];
                          real_le (u$i) (u$i) [57]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),6,5,4,3,8,13,25,24,23,22,21,20,35,34,33,32,31,40,45,44,50,49,48,52,56;
                          (!i.
                               1 <= i /\ i <= dimindex (:3)
                               ==> real_le (u$i) (v$i))
                          ==> real_le (u$i) (v$i) [58]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,3,8,13,25,24,23,22,21,20,35,34,33,32,31,40,45,44,50,49,48,56;
                          ~(closed_interval [u,v] = {})
                          ==> real_le (u$i) (v$i) [59]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INTERVAL_NE_EMPTY]),6,5,4,3,8,13,25,24,23,22,21,20,35,34,33,32,31,40,45,44,50,49,48,56,58;
                          real_le (u$i) (v$i) [60]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(interval[u:real^3,v] = {})")),6,5,4,3,8,13,25,24,23,22,21,20,35,34,33,32,31,40,45,44,50,49,48,52,56,59;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,8,13,25,24,23,22,21,20,35,34,33,32,31,40,45,44,50,49,48,52,56,57,60;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),6,5,4,3,8,13,25,24,23,22,21,20,35,34,33,32,31,40,45,44,50,49,48,52,55;
                      (u IN closed_interval [u,v]) [61]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_INTERVAL]),6,5,4,3,8,13,25,24,23,22,21,20,35,34,33,32,31,40,45,44,50,49,48,52,54;
                      (u IN closed_interval [u,v]
                      ==> u IN
                          closed_interval [a,vector_add a (d % vec 1)]) [62]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),6,5,4,3,8,13,25,24,23,22,21,20,35,34,33,32,31,40,45,44,50,49,48,52;
                      (u IN closed_interval [a,vector_add a (d % vec 1)]) [63]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(u:real^3) IN interval[u:real^3, v]") MP_TAC),6,5,4,3,8,13,25,24,23,22,21,20,35,34,33,32,31,40,45,44,50,49,48,52,61,62;
                      u IN closed_interval [a,vector_add a (d % vec 1)]
                      ==> u$1 = a$1 [64]
                      proof
                        assume (u IN
                               closed_interval
                               [a,vector_add a (d % vec 1)]) [65];
                        (real_le (u$1) (a$1) /\ real_le (a$1) (v$1)) /\
                        (real_le (u$2) (z$2) /\ real_le (z$2) (v$2)) /\
                        real_le (u$3) (z$3) /\
                        real_le (z$3) (v$3)
                        ==> real_le (u$1) (a$1) [66]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),6,5,4,3,8,13,25,24,23,22,21,20,35,34,33,32,31,40,45,50,49,48,52,65;
                        z IN k ==> real_le (u$1) (z$1) [67]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_INTERVAL; DIMINDEX_3; FORALL_3]),6,5,4,3,8,13,25,24,23,22,21,20,35,34,33,32,31,40,45,50,49,48,52,65,66;
                        real_le (u$1) (z$1) [68]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "(z:real^3) IN (k:real^3->bool)")),6,5,4,3,8,13,25,24,23,22,21,20,35,34,33,32,31,40,45,44,50,49,48,52,65,67;
                        real_le (u$1) (z$1) ==> u$1 = a$1 [69]
                        proof
                          assume real_le (u$1) (z$1) [70];
                          (real_le (a$1) (u$1) /\
                           real_le (u$1) (vector_add a (d % vec 1)$1)) /\
                          (real_le (a$2) (u$2) /\
                           real_le (u$2) (vector_add a (d % vec 1)$2)) /\
                          real_le (a$3) (u$3) /\
                          real_le (u$3) (vector_add a (d % vec 1)$3)
                          ==> real_le (a$1) (u$1) [71]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC [VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; VEC_COMPONENT]),6,5,4,3,8,13,25,24,23,22,21,20,35,34,33,32,31,40,45,44,50,49,48,52,70;
                          u IN
                          closed_interval [a,vector_add a (d % vec 1)]
                          ==> real_le (a$1) (u$1) [72]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_INTERVAL; DIMINDEX_3; FORALL_3]),6,5,4,3,8,13,25,24,23,22,21,20,35,34,33,32,31,40,45,44,50,49,48,52,70,71;
                          real_le (a$1) (u$1) [73]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "(u:real^3) IN interval[a:real^3, a + d % vec 1]")),6,5,4,3,8,13,25,24,23,22,21,20,35,34,33,32,31,40,45,44,50,49,48,52,65,70,72;
                          real_le (a$1) (u$1) ==> u$1 = a$1 [74]
                          proof
                            assume real_le (a$1) (u$1) [75];
                          qed
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),6,5,4,3,8,13,25,24,23,22,21,20,35,34,33,32,31,40,45,44,50,49,48,52,65,70,75;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(a:real^3)$1 <= (u:real^3)$1") ASSUME_TAC),6,5,4,3,8,13,25,24,23,22,21,20,35,34,33,32,31,40,45,44,50,49,48,52,65,70,73,74;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(u:real^3)$1 <= (z:real^3)$1") ASSUME_TAC),6,5,4,3,8,13,25,24,23,22,21,20,35,34,33,32,31,40,45,44,50,49,48,52,65,68,69;
                      u$1 = a$1 [76]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(u:real^3) IN interval[a:real^3, a + d % vec 1]")
  ASSUME_TAC),6,5,4,3,8,13,25,24,23,22,21,20,35,34,33,32,31,40,45,44,50,49,48,52,63,64;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "interval_lowerbound(k:real^3->bool) = (u:real^3)")
  (fun th -> REWRITE_TAC [th])),6,5,4,3,8,13,25,24,23,22,21,20,35,34,33,32,31,40,45,44,50,49,48,52,53,76;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MESON_ASSUME_TAC [] (parse_term "~(interval[u:real^3,v] = {})")),6,5,4,3,8,13,25,24,23,22,21,20,35,34,33,32,31,40,45,44,50,49,48,51;
                  interval_lowerbound k$1 = a$1 [77]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(k:real^3->bool) SUBSET interval[a:real^3, a + d % vec 1] /\\\n       ~(k = {}) /\\ (?u v:real^3. k = interval[u,v])")
  STRIP_ASSUME_TAC),6,5,4,3,8,13,25,24,23,22,21,20,35,34,33,32,31,40,45,44,46,47;
                  k IN D /\ z IN k /\ interval_lowerbound k$1 = a$1 [78]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,8,13,25,24,23,22,21,20,35,34,33,32,31,40,45,44,77;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "k:real^3->bool")),6,5,4,3,8,13,25,24,23,22,21,20,35,34,33,32,31,40,45,44,78;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?k:real^3->bool. k IN D /\\ (z:real^3) IN k")
  STRIP_ASSUME_TAC),6,5,4,3,8,13,25,24,23,22,21,20,35,34,33,32,31,40,42,43;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(z:real^3) IN interval[a:real^3, a + d % vec 1]")
  ASSUME_TAC),6,5,4,3,8,13,25,24,23,22,21,20,35,34,33,32,31,38,39;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,3,8,13,25,24,23,22,21,20,30;
          !k.
              k IN D /\
              interval_lowerbound k$1 = a$1 /\
              (?z.
                   z IN k /\
                   real_lt (a$2) (z$2) /\
                   real_lt (z$2) (real_add (a$2) d) /\
                   real_lt (a$3) (z$3) /\
                   real_lt (z$3) (real_add (a$3) d))
              ==> real_le (a$2) (interval_lowerbound k$2) /\
                  real_le (interval_upperbound k$2) (real_add (a$2) d) /\
                  real_le (a$3) (interval_lowerbound k$3) /\
                  real_le (interval_upperbound k$3) (real_add (a$3) d) [79]
          proof
            let k be real^3->bool;
            !z.
                real_lt (z$3) (real_add (a$3) d)
                ==> real_lt (a$3) (z$3)
                ==> real_lt (z$2) (real_add (a$2) d)
                ==> real_lt (a$2) (z$2)
                ==> z IN k
                ==> interval_lowerbound k$1 = a$1
                ==> k IN D
                ==> real_le (a$2) (interval_lowerbound k$2) /\
                    real_le (interval_upperbound k$2)
                    (real_add (a$2) d) /\
                    real_le (a$3) (interval_lowerbound k$3) /\
                    real_le (interval_upperbound k$3)
                    (real_add (a$3) d) [80]
            proof
              let z be real^3;
              assume real_lt (z$3) (real_add (a$3) d) [81];
              assume real_lt (a$3) (z$3) [82];
              assume real_lt (z$2) (real_add (a$2) d) [83];
              assume real_lt (a$2) (z$2) [84];
              assume z IN k [85];
              assume interval_lowerbound k$1 = a$1 [86];
              assume k IN D [87];
              k SUBSET closed_interval [a,vector_add a (d % vec 1)]
              ==> real_le (a$2) (interval_lowerbound k$2) /\
                  real_le (interval_upperbound k$2) (real_add (a$2) d) /\
                  real_le (a$3) (interval_lowerbound k$3) /\
                  real_le (interval_upperbound k$3) (real_add (a$3) d) [88]
              proof
                assume (k SUBSET
                       closed_interval [a,vector_add a (d % vec 1)]) [89];
                (?c e.
                    real_lt (real_of_num 0) e /\
                    k = closed_interval [c,vector_add c (e % vec 1)]) [90]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [cube_dissection; cube]),6,5,4,3,8,13,25,24,23,22,21,20,87,86,85,84,83,82,81,89;
                !c e.
                    k = closed_interval [c,vector_add c (e % vec 1)]
                    ==> real_lt (real_of_num 0) e
                    ==> real_le (a$2) (interval_lowerbound k$2) /\
                        real_le (interval_upperbound k$2)
                        (real_add (a$2) d) /\
                        real_le (a$3) (interval_lowerbound k$3) /\
                        real_le (interval_upperbound k$3)
                        (real_add (a$3) d) [91]
                proof
                  let c be real^3;
                  let e be real;
                  assume (k =
                         closed_interval [c,vector_add c (e % vec 1)]) [92];
                  assume real_lt (real_of_num 0) e [93];
                  interval_lowerbound k = c /\
                  interval_upperbound k = vector_add c (e % vec 1) [94]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (CUBE_BOUNDS_TAC),6,5,4,3,8,13,25,24,23,22,21,20,87,86,85,84,83,82,81,89,93,92;
                  interval_upperbound k = vector_add c (e % vec 1)
                  ==> interval_lowerbound k = c
                  ==> real_le (a$2) (interval_lowerbound k$2) /\
                      real_le (interval_upperbound k$2)
                      (real_add (a$2) d) /\
                      real_le (a$3) (interval_lowerbound k$3) /\
                      real_le (interval_upperbound k$3)
                      (real_add (a$3) d) [95]
                  proof
                    assume interval_upperbound k =
                           vector_add c (e % vec 1) [96];
                    assume interval_lowerbound k = c [97];
                    (real_le (c$1)
                     (real_add (c$1) (real_mul e (real_of_num 1))) /\
                     real_le (c$2)
                     (real_add (c$2) (real_mul e (real_of_num 1))) /\
                     real_le (c$3)
                     (real_add (c$3) (real_mul e (real_of_num 1)))
                     ==> (real_le (a$1) (c$1) /\
                          real_le
                          (real_add (c$1) (real_mul e (real_of_num 1)))
                          (real_add (a$1) (real_mul d (real_of_num 1)))) /\
                         (real_le (a$2) (c$2) /\
                          real_le
                          (real_add (c$2) (real_mul e (real_of_num 1)))
                          (real_add (a$2) (real_mul d (real_of_num 1)))) /\
                         real_le (a$3) (c$3) /\
                         real_le
                         (real_add (c$3) (real_mul e (real_of_num 1)))
                         (real_add (a$3) (real_mul d (real_of_num 1))))
                    ==> real_le (a$2) (c$2) /\
                        real_le
                        (real_add (c$2) (real_mul e (real_of_num 1)))
                        (real_add (a$2) d) /\
                        real_le (a$3) (c$3) /\
                        real_le
                        (real_add (c$3) (real_mul e (real_of_num 1)))
                        (real_add (a$3) d) [98]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),6,5,4,3,8,13,25,24,23,22,21,20,87,86,85,84,83,82,81,93,92,97,96;
                    (real_le (c$1) (vector_add c (e % vec 1)$1) /\
                     real_le (c$2) (vector_add c (e % vec 1)$2) /\
                     real_le (c$3) (vector_add c (e % vec 1)$3)
                     ==> (real_le (a$1) (c$1) /\
                          real_le (vector_add c (e % vec 1)$1)
                          (vector_add a (d % vec 1)$1)) /\
                         (real_le (a$2) (c$2) /\
                          real_le (vector_add c (e % vec 1)$2)
                          (vector_add a (d % vec 1)$2)) /\
                         real_le (a$3) (c$3) /\
                         real_le (vector_add c (e % vec 1)$3)
                         (vector_add a (d % vec 1)$3))
                    ==> real_le (a$2) (c$2) /\
                        real_le (vector_add c (e % vec 1)$2)
                        (real_add (a$2) d) /\
                        real_le (a$3) (c$3) /\
                        real_le (vector_add c (e % vec 1)$3)
                        (real_add (a$3) d) [99]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; VEC_COMPONENT]),6,5,4,3,8,13,25,24,23,22,21,20,87,86,85,84,83,82,81,93,92,97,96,98;
                    k SUBSET
                    closed_interval [a,vector_add a (d % vec 1)]
                    ==> real_le (a$2) (c$2) /\
                        real_le (vector_add c (e % vec 1)$2)
                        (real_add (a$2) d) /\
                        real_le (a$3) (c$3) /\
                        real_le (vector_add c (e % vec 1)$3)
                        (real_add (a$3) d) [100]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [SUBSET_INTERVAL; INTERVAL_NE_EMPTY; DIMINDEX_3; FORALL_3]),6,5,4,3,8,13,25,24,23,22,21,20,87,86,85,84,83,82,81,93,92,97,96,99;
                    real_le (a$2) (c$2) /\
                    real_le (vector_add c (e % vec 1)$2)
                    (real_add (a$2) d) /\
                    real_le (a$3) (c$3) /\
                    real_le (vector_add c (e % vec 1)$3)
                    (real_add (a$3) d) [101]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term "(k:real^3->bool) SUBSET interval[a:real^3, a + d % vec 1]")),6,5,4,3,8,13,25,24,23,22,21,20,87,86,85,84,83,82,81,89,93,92,97,96,100;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,8,13,25,24,23,22,21,20,87,86,85,84,83,82,81,89,93,92,97,96,101;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "interval_lowerbound(k:real^3->bool) = (c:real^3) /\\\n       interval_upperbound(k:real^3->bool) = c + e % vec 1:real^3")
  STRIP_ASSUME_TAC),6,5,4,3,8,13,25,24,23,22,21,20,87,86,85,84,83,82,81,89,93,92,94,95;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "?c:real^3 e. &0 < e /\\ k = interval[c, c + e % vec 1]")
  STRIP_ASSUME_TAC),6,5,4,3,8,13,25,24,23,22,21,20,87,86,85,84,83,82,81,89,90,91;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MESON_ASSUME_TAC [division_of]
  (parse_term "(k:real^3->bool) SUBSET interval[a:real^3, a + d % vec 1]")),6,5,4,3,8,13,25,24,23,22,21,20,87,86,85,84,83,82,81,88;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,3,8,13,25,24,23,22,21,20,80;
          !k.
              k IN D /\
              interval_lowerbound k$1 = a$1 /\
              (?z.
                   z IN k /\
                   real_lt (a$2) (z$2) /\
                   real_lt (z$2) (real_add (a$2) d) /\
                   real_lt (a$3) (z$3) /\
                   real_lt (z$3) (real_add (a$3) d))
              ==> real_lt (interval_length k) d [102]
          proof
            let k be real^3->bool;
            !z.
                real_lt (z$3) (real_add (a$3) d)
                ==> real_lt (a$3) (z$3)
                ==> real_lt (z$2) (real_add (a$2) d)
                ==> real_lt (a$2) (z$2)
                ==> z IN k
                ==> interval_lowerbound k$1 = a$1
                ==> k IN D
                ==> real_lt (interval_length k) d [103]
            proof
              let z be real^3;
              assume real_lt (z$3) (real_add (a$3) d) [104];
              assume real_lt (a$3) (z$3) [105];
              assume real_lt (z$2) (real_add (a$2) d) [106];
              assume real_lt (a$2) (z$2) [107];
              assume z IN k [108];
              assume interval_lowerbound k$1 = a$1 [109];
              assume k IN D [110];
              k SUBSET closed_interval [a,vector_add a (d % vec 1)]
              ==> real_lt (interval_length k) d [111]
              proof
                assume (k SUBSET
                       closed_interval [a,vector_add a (d % vec 1)]) [112];
                (?c e.
                    real_lt (real_of_num 0) e /\
                    k = closed_interval [c,vector_add c (e % vec 1)]) [113]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [cube_dissection; cube]),6,5,4,3,8,13,25,24,23,22,21,20,110,109,108,107,106,105,104,112;
                !c e.
                    k = closed_interval [c,vector_add c (e % vec 1)]
                    ==> real_lt (real_of_num 0) e
                    ==> real_lt (interval_length k) d [114]
                proof
                  let c be real^3;
                  let e be real;
                  assume (k =
                         closed_interval [c,vector_add c (e % vec 1)]) [115];
                  assume real_lt (real_of_num 0) e [116];
                  interval_length k = e [117]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [INTERVAL_LENGTH_CUBE_POS]),6,5,4,3,8,13,25,24,23,22,21,20,110,109,108,107,106,105,104,112,116,115;
                  (real_le (c$1)
                   (real_add (c$1) (real_mul e (real_of_num 1))) /\
                   real_le (c$2)
                   (real_add (c$2) (real_mul e (real_of_num 1))) /\
                   real_le (c$3)
                   (real_add (c$3) (real_mul e (real_of_num 1)))
                   ==> (real_le (a$1) (c$1) /\
                        real_le
                        (real_add (c$1) (real_mul e (real_of_num 1)))
                        (real_add (a$1) (real_mul d (real_of_num 1)))) /\
                       (real_le (a$2) (c$2) /\
                        real_le
                        (real_add (c$2) (real_mul e (real_of_num 1)))
                        (real_add (a$2) (real_mul d (real_of_num 1)))) /\
                       real_le (a$3) (c$3) /\
                       real_le
                       (real_add (c$3) (real_mul e (real_of_num 1)))
                       (real_add (a$3) (real_mul d (real_of_num 1))))
                  ==> real_le e d [118]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),6,5,4,3,8,13,25,24,23,22,21,20,110,109,108,107,106,105,104,116,115;
                  (real_le (c$1) (vector_add c (e % vec 1)$1) /\
                   real_le (c$2) (vector_add c (e % vec 1)$2) /\
                   real_le (c$3) (vector_add c (e % vec 1)$3)
                   ==> (real_le (a$1) (c$1) /\
                        real_le (vector_add c (e % vec 1)$1)
                        (vector_add a (d % vec 1)$1)) /\
                       (real_le (a$2) (c$2) /\
                        real_le (vector_add c (e % vec 1)$2)
                        (vector_add a (d % vec 1)$2)) /\
                       real_le (a$3) (c$3) /\
                       real_le (vector_add c (e % vec 1)$3)
                       (vector_add a (d % vec 1)$3))
                  ==> real_le e d [119]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; VEC_COMPONENT]),6,5,4,3,8,13,25,24,23,22,21,20,110,109,108,107,106,105,104,116,115,118;
                  k SUBSET closed_interval [a,vector_add a (d % vec 1)]
                  ==> real_le e d [120]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [SUBSET_INTERVAL; INTERVAL_NE_EMPTY; DIMINDEX_3; FORALL_3]),6,5,4,3,8,13,25,24,23,22,21,20,110,109,108,107,106,105,104,116,115,119;
                  real_le e d [121]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term "(k:real^3->bool) SUBSET interval[a:real^3, a + d % vec 1]")),6,5,4,3,8,13,25,24,23,22,21,20,110,109,108,107,106,105,104,112,116,115,120;
                  real_le e d ==> real_lt e d [122]
                  proof
                    assume real_le e d [123];
                    e = d ==> real_lt e d [124]
                    proof
                      assume e = d [125];
                      (real_le (c$1)
                       (real_add (c$1) (real_mul d (real_of_num 1))) /\
                       real_le (c$2)
                       (real_add (c$2) (real_mul d (real_of_num 1))) /\
                       real_le (c$3)
                       (real_add (c$3) (real_mul d (real_of_num 1)))
                       ==> (real_le (a$1) (c$1) /\
                            real_le
                            (real_add (c$1)
                            (real_mul d (real_of_num 1)))
                            (real_add (a$1)
                            (real_mul d (real_of_num 1)))) /\
                           (real_le (a$2) (c$2) /\
                            real_le
                            (real_add (c$2)
                            (real_mul d (real_of_num 1)))
                            (real_add (a$2)
                            (real_mul d (real_of_num 1)))) /\
                           real_le (a$3) (c$3) /\
                           real_le
                           (real_add (c$3)
                           (real_mul d (real_of_num 1)))
                           (real_add (a$3)
                           (real_mul d (real_of_num 1))))
                      ==> c$1 = a$1 /\ c$2 = a$2 /\ c$3 = a$3 [126]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),6,5,4,3,8,13,25,24,23,22,21,20,110,109,108,107,106,105,104,116,115,123,125;
                      (real_le (c$1) (vector_add c (d % vec 1)$1) /\
                       real_le (c$2) (vector_add c (d % vec 1)$2) /\
                       real_le (c$3) (vector_add c (d % vec 1)$3)
                       ==> (real_le (a$1) (c$1) /\
                            real_le (vector_add c (d % vec 1)$1)
                            (vector_add a (d % vec 1)$1)) /\
                           (real_le (a$2) (c$2) /\
                            real_le (vector_add c (d % vec 1)$2)
                            (vector_add a (d % vec 1)$2)) /\
                           real_le (a$3) (c$3) /\
                           real_le (vector_add c (d % vec 1)$3)
                           (vector_add a (d % vec 1)$3))
                      ==> c$1 = a$1 /\ c$2 = a$2 /\ c$3 = a$3 [127]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; VEC_COMPONENT]),6,5,4,3,8,13,25,24,23,22,21,20,110,109,108,107,106,105,104,116,115,123,125,126;
                      k SUBSET
                      closed_interval [a,vector_add a (d % vec 1)]
                      ==> c$1 = a$1 /\ c$2 = a$2 /\ c$3 = a$3 [128]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [SUBSET_INTERVAL; INTERVAL_NE_EMPTY; DIMINDEX_3; FORALL_3]),6,5,4,3,8,13,25,24,23,22,21,20,110,109,108,107,106,105,104,116,115,123,125,127;
                      c$1 = a$1 /\ c$2 = a$2 /\ c$3 = a$3 [129]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term "(k:real^3->bool) SUBSET interval[a:real^3, a + d % vec 1]")),6,5,4,3,8,13,25,24,23,22,21,20,110,109,108,107,106,105,104,112,116,115,123,125,128;
                      c = a [130]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CART_EQ; DIMINDEX_3; FORALL_3]),6,5,4,3,8,13,25,24,23,22,21,20,110,109,108,107,106,105,104,112,116,115,123,125,129;
                      c = a ==> real_lt e d [131]
                      proof
                        assume c = a [132];
                        (k =
                        closed_interval [a,vector_add a (d % vec 1)]) [133]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3,8,13,25,24,23,22,21,20,110,109,108,107,106,105,104,112,116,115,123,125,132;
                        k =
                        closed_interval [a,vector_add a (d % vec 1)]
                        ==> real_lt e d [134]
                        proof
                          assume (k =
                                 closed_interval
                                 [a,vector_add a (d % vec 1)]) [135];
                          D division_of
                          closed_interval [a,vector_add a (d % vec 1)] /\
                          (!k. k IN D ==> cube k) /\
                          closed_interval [a,vector_add a (d % vec 1)] IN
                          D [136]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [cube_dissection]),6,5,4,3,8,13,25,24,23,22,21,20,110,109,108,107,106,105,104,112,116,115,123,125,132,135;
                          D =
                          {closed_interval [a,vector_add a (d % vec 1)]} [137]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIVISION_WHOLE_IS_SINGLETON),6,5,4,3,8,13,25,24,23,22,21,20,110,109,108,107,106,105,104,112,116,115,123,125,132,135,136;
                          D =
                          {closed_interval [a,vector_add a (d % vec 1)]}
                          ==> real_lt e d [138]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,3,8,13,25,24,23,22,21,20,110,109,108,107,106,105,104,112,116,115,123,125,132,135;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "D = {interval[a:real^3, a + d % vec 1]}") MP_TAC),6,5,4,3,8,13,25,24,23,22,21,20,110,109,108,107,106,105,104,112,116,115,123,125,132,135,137,138;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "k = interval[a:real^3, a + d % vec 1]") ASSUME_TAC),6,5,4,3,8,13,25,24,23,22,21,20,110,109,108,107,106,105,104,112,116,115,123,125,132,133,134;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "c:real^3 = a") ASSUME_TAC),6,5,4,3,8,13,25,24,23,22,21,20,110,109,108,107,106,105,104,112,116,115,123,125,130,131;
                    ~(e = d) ==> real_lt e d [139]
                    proof
                      assume ~(e = d) [140];
                    qed
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),6,5,4,3,8,13,25,24,23,22,21,20,110,109,108,107,106,105,104,112,116,115,123,140;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "e:real = d")),6,5,4,3,8,13,25,24,23,22,21,20,110,109,108,107,106,105,104,112,116,115,123,124,139;
                  real_lt e d [141]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "e <= d") ASSUME_TAC),6,5,4,3,8,13,25,24,23,22,21,20,110,109,108,107,106,105,104,112,116,115,121,122;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "interval_length(k:real^3->bool) = e")
  (fun th -> REWRITE_TAC [th])),6,5,4,3,8,13,25,24,23,22,21,20,110,109,108,107,106,105,104,112,116,115,117,141;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "?c:real^3 e. &0 < e /\\ k = interval[c, c + e % vec 1]")
  STRIP_ASSUME_TAC),6,5,4,3,8,13,25,24,23,22,21,20,110,109,108,107,106,105,104,112,113,114;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MESON_ASSUME_TAC [division_of]
  (parse_term "(k:real^3->bool) SUBSET interval[a:real^3, a + d % vec 1]")),6,5,4,3,8,13,25,24,23,22,21,20,110,109,108,107,106,105,104,111;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,3,8,13,25,24,23,22,21,20,103;
          cube
          (closed_interval
          [vector_sub a (d % basis 1),
           vector_add (vector_sub a (d % basis 1)) (d % vec 1)]) /\
          (!z.
               z$1 = a$1 /\
               real_lt (a$2) (z$2) /\
               real_lt (z$2) (real_add (a$2) d) /\
               real_lt (a$3) (z$3) /\
               real_lt (z$3) (real_add (a$3) d)
               ==> (?k.
                        k IN D /\
                        z IN k /\
                        interval_lowerbound k$1 = a$1)) /\
          (!k.
               k IN D /\
               interval_lowerbound k$1 = a$1 /\
               (?z.
                    z IN k /\
                    real_lt (a$2) (z$2) /\
                    real_lt (z$2) (real_add (a$2) d) /\
                    real_lt (a$3) (z$3) /\
                    real_lt (z$3) (real_add (a$3) d))
               ==> real_le (a$2) (interval_lowerbound k$2) /\
                   real_le (interval_upperbound k$2) (real_add (a$2) d) /\
                   real_le (a$3) (interval_lowerbound k$3) /\
                   real_le (interval_upperbound k$3) (real_add (a$3) d)) /\
          (!k.
               k IN D /\
               interval_lowerbound k$1 = a$1 /\
               (?z.
                    z IN k /\
                    real_lt (a$2) (z$2) /\
                    real_lt (z$2) (real_add (a$2) d) /\
                    real_lt (a$3) (z$3) /\
                    real_lt (z$3) (real_add (a$3) d))
               ==> real_lt (interval_length k) d) [142]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 4 (REPEAT CONJ_TAC),6,5,4,3,8,13,25,24,23,22,21,20,28,29,79,102;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,8,13,25,24,23,22,21,20,142;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "interval_upperbound(interval[a - d % basis 1:real^3,\n                                   a - d % basis 1 + d % vec 1]) $1 =\n     (a:real^3)$1 /\\\n     interval_lowerbound(interval[a - d % basis 1:real^3,\n                                   a - d % basis 1 + d % vec 1]) $2 =\n     a$2 /\\\n     interval_upperbound(interval[a - d % basis 1:real^3,\n                                   a - d % basis 1 + d % vec 1]) $2 =\n     a$2 + d /\\\n     interval_lowerbound(interval[a - d % basis 1:real^3,\n                                   a - d % basis 1 + d % vec 1]) $3 =\n     a$3 /\\\n     interval_upperbound(interval[a - d % basis 1:real^3,\n                                   a - d % basis 1 + d % vec 1]) $3 =\n     a$3 + d /\\\n     interval_length(interval[a - d % basis 1:real^3,\n                               a - d % basis 1 + d % vec 1]) = d")
  STRIP_ASSUME_TAC),6,5,4,3,8,13,18,19;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!i. 1 <= i /\\ i <= dimindex(:3)\n         ==> (a - d % basis 1:real^3)$i <=\n             (a - d % basis 1 + d % vec 1:real^3)$i")
  ASSUME_TAC),6,5,4,3,8,11,12;
    cube
    (closed_interval
    [vector_sub a (d % basis 1),
    vector_add (vector_sub a (d % basis 1)) (d % vec 1)]) /\
    (!z.
    z$1 =
    interval_upperbound
    (closed_interval
    [vector_sub a (d % basis 1),
    vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
    1 /\
    real_lt
    (interval_lowerbound
    (closed_interval
    [vector_sub a (d % basis 1),
    vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
    2)
    (z$2) /\
    real_lt (z$2)
    (interval_upperbound
    (closed_interval
    [vector_sub a (d % basis 1),
    vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
    2) /\
    real_lt
    (interval_lowerbound
    (closed_interval
    [vector_sub a (d % basis 1),
    vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
    3)
    (z$3) /\
    real_lt (z$3)
    (interval_upperbound
    (closed_interval
    [vector_sub a (d % basis 1),
    vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
    3)
    ==> (?k.
        k IN D /\
        z IN k /\
        interval_lowerbound k$1 =
        interval_upperbound
        (closed_interval
        [vector_sub a (d % basis 1),
         vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
        1)) /\
    (!k.
    k IN D /\
    interval_lowerbound k$1 =
    interval_upperbound
    (closed_interval
    [vector_sub a (d % basis 1),
    vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
    1 /\
    (?z.
    z IN k /\
    real_lt
    (interval_lowerbound
     (closed_interval
     [vector_sub a (d % basis 1),
      vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
     2)
    (z$2) /\
    real_lt (z$2)
    (interval_upperbound
     (closed_interval
     [vector_sub a (d % basis 1),
      vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
     2) /\
    real_lt
    (interval_lowerbound
     (closed_interval
     [vector_sub a (d % basis 1),
      vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
     3)
    (z$3) /\
    real_lt (z$3)
    (interval_upperbound
     (closed_interval
     [vector_sub a (d % basis 1),
      vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
     3))
    ==> real_le
    (interval_lowerbound
    (closed_interval
    [vector_sub a (d % basis 1),
     vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
    2)
    (interval_lowerbound k$2) /\
    real_le (interval_upperbound k$2)
    (interval_upperbound
    (closed_interval
    [vector_sub a (d % basis 1),
     vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
    2) /\
    real_le
    (interval_lowerbound
    (closed_interval
    [vector_sub a (d % basis 1),
     vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
    3)
    (interval_lowerbound k$3) /\
    real_le (interval_upperbound k$3)
    (interval_upperbound
    (closed_interval
    [vector_sub a (d % basis 1),
     vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
    3)) /\
    (!k.
    k IN D /\
    interval_lowerbound k$1 =
    interval_upperbound
    (closed_interval
    [vector_sub a (d % basis 1),
    vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
    1 /\
    (?z.
    z IN k /\
    real_lt
    (interval_lowerbound
     (closed_interval
     [vector_sub a (d % basis 1),
      vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
     2)
    (z$2) /\
    real_lt (z$2)
    (interval_upperbound
     (closed_interval
     [vector_sub a (d % basis 1),
      vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
     2) /\
    real_lt
    (interval_lowerbound
     (closed_interval
     [vector_sub a (d % basis 1),
      vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
     3)
    (z$3) /\
    real_lt (z$3)
    (interval_upperbound
     (closed_interval
     [vector_sub a (d % basis 1),
      vector_add (vector_sub a (d % basis 1)) (d % vec 1)])$
     3))
    ==> real_lt (interval_length k)
    (interval_length
    (closed_interval
    [vector_sub a (d % basis 1),
    vector_add (vector_sub a (d % basis 1)) (d % vec 1)]))) [143]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MESON_ASSUME_TAC [cube_dissection]
  (parse_term "D division_of interval[a:real^3, a + d % vec 1]")),6,5,4,3,7;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [valley]),6,5,4,3,143;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

(* If x is on k's face at coordinate 1 (x$1 = upperbound k$1) with    *)
(* interior y,z in k, and j is a different element of a division       *)
(* containing x, then j starts exactly at k's upper x-bound.           *)

let DIVISION_FACE_LOWERBOUND = Miz3_inline.prove
 (`!D (k:real^3->bool) j (x:real^3).
    D division_of UNIONS D /\
    ~(interior k = {}) /\ ~(interior j = {}) /\
    k IN D /\ j IN D /\ ~(j = k) /\
    x IN k /\ x IN j /\
    x$1 = interval_upperbound k $ 1 /\
    interval_lowerbound k $ 2 < x$2 /\
    x$2 < interval_upperbound k $ 2 /\
    interval_lowerbound k $ 3 < x$3 /\
    x$3 < interval_upperbound k $ 3
    ==> interval_lowerbound j $ 1 = interval_upperbound k $ 1`,
  ("@binding:100/cubedissection.ml:526:4:DIVISION_FACE_LOWERBOUND:0", {miz|!(D:(real^3->bool)->bool) k j x. (D division_of UNIONS D /\
~(interior k = {}) /\
~(interior j = {}) /\
k IN D /\
j IN D /\
~(j = k) /\
x IN k /\
x IN j /\
x$1 = interval_upperbound k$1 /\
interval_lowerbound k$2 < x$2 /\
x$2 < interval_upperbound k$2 /\
interval_lowerbound k$3 < x$3 /\
x$3 < interval_upperbound k$3
==> interval_lowerbound j$1 = interval_upperbound k$1)
proof
  let D be (real^3->bool)->bool;
  let k j be real^3->bool;
  let x be real^3;
  assume D division_of UNIONS D /\
  ~(interior k = {}) /\
  ~(interior j = {}) /\
  k IN D /\
  j IN D /\
  ~(j = k) /\
  x IN k /\
  x IN j /\
  x$1 = interval_upperbound k$1 /\
  interval_lowerbound k$2 < x$2 /\
  x$2 < interval_upperbound k$2 /\
  interval_lowerbound k$3 < x$3 /\
  x$3 < interval_upperbound k$3 [hyp];
  D division_of UNIONS D [part] by MESON_TAC, hyp;
  ~(interior k = {}) [part2] by MESON_TAC, hyp;
  ~(interior j = {}) [part3] by MESON_TAC, hyp;
  k IN D [part4] by MESON_TAC, hyp;
  j IN D [part5] by MESON_TAC, hyp;
  ~(j = k) [part6] by MESON_TAC, hyp;
  x IN k [part7] by MESON_TAC, hyp;
  x IN j [part8] by MESON_TAC, hyp;
  x$1 = interval_upperbound k$1 [part9] by MESON_TAC, hyp;
  interval_lowerbound k$2 < x$2 [part10] by MESON_TAC, hyp;
  x$2 < interval_upperbound k$2 [part11] by MESON_TAC, hyp;
  interval_lowerbound k$3 < x$3 [part12] by MESON_TAC, hyp;
  x$3 < interval_upperbound k$3 [part13] by MESON_TAC, hyp;
  exists u v. k = interval [u,v] /\ ~(interval [u,v] = {}) [first] by ASM_MESON_TAC [division_of], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13;
  now [second]
    let u v be real^3;
    assume (k = interval [u,v]) [hyp2];
    assume ~(interval [u,v] = {}) [hyp3];
    thus interval_lowerbound j$1 = interval_upperbound k$1
    proof
      exists p q. j = interval [p,q] /\ ~(interval [p,q] = {}) [first2] by ASM_MESON_TAC [division_of], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, hyp2, hyp3;
      now [second2]
        let p q be real^3;
        assume (j = interval [p,q]) [hyp4];
        assume ~(interval [p,q] = {}) [hyp5];
        thus interval_lowerbound j$1 = interval_upperbound k$1
        proof
          interval_lowerbound k = u /\
          interval_upperbound k = v /\
          interval_lowerbound j = p /\
          interval_upperbound j = q [first3] by ASM_SIMP_TAC [INTERVAL_LOWERBOUND_NONEMPTY; INTERVAL_UPPERBOUND_NONEMPTY], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, hyp2, hyp3, hyp4, hyp5;
          now [second3]
            assume interval_lowerbound k = u [hyp6];
            assume interval_upperbound k = v [hyp7];
            assume interval_lowerbound j = p [hyp8];
            assume interval_upperbound j = q [hyp9];
            thus interval_lowerbound j$1 = interval_upperbound k$1
            proof
              interior k INTER interior j = {} [first4] by ASM_MESON_TAC [division_of], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9;
              interior k INTER interior j = {} ==> p$1 = v$1 [second4]
              proof
                x$3 < v$3
                ==> u$3 < x$3
                ==> x$2 < v$2
                ==> u$2 < x$2
                ==> x$1 = v$1
                ==> (p$1 <= x$1 /\ x$1 <= q$1) /\
                    (p$2 <= x$2 /\ x$2 <= q$2) /\
                    p$3 <= x$3 /\
                    x$3 <= q$3
                ==> p$1 < q$1 /\ p$2 < q$2 /\ p$3 < q$3
                ==> u$1 < v$1 /\ u$2 < v$2 /\ u$3 < v$3
                ==> ~(~(v$1 <= u$1 \/ q$1 <= p$1 \/ v$1 <= p$1 \/ q$1 <= u$1) /\
                      ~(v$2 <= u$2 \/ q$2 <= p$2 \/ v$2 <= p$2 \/ q$2 <= u$2) /\
                      ~(v$3 <= u$3 \/ q$3 <= p$3 \/ v$3 <= p$3 \/ q$3 <= u$3))
                ==> p$1 = v$1 [sufficient3] by REAL_ARITH_TAC, part, part4, part5, part6, part7, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9;
                x$3 < interval_upperbound k$3
                ==> interval_lowerbound k$3 < x$3
                ==> x$2 < interval_upperbound k$2
                ==> interval_lowerbound k$2 < x$2
                ==> x$1 = interval_upperbound k$1
                ==> x IN j
                ==> ~(interior j = {})
                ==> ~(interior k = {})
                ==> interior k INTER interior j = {}
                ==> p$1 = v$1 [sufficient2] by ASM_REWRITE_TAC
                  [INTERIOR_INTERVAL;
                  INTERVAL_NE_EMPTY;
                  IN_INTERVAL;
                  DISJOINT_INTERVAL;
                  DIMINDEX_3;
                  MESON []
                    `(?i. 1 <= i /\ i <= 3 /\ P i) <=>
                     ~(!i. 1 <= i /\ i <= 3 ==> ~P i)`;
                  FORALL_3], part, part4, part5, part6, part7, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, sufficient3;
              qed by MAP_EVERY UNDISCH_TAC
                [`~(interior(k:real^3->bool) = {})`;
                `~(interior(j:real^3->bool) = {})`;
                `(x:real^3) IN (j:real^3->bool)`;
                `(x:real^3)$1 = interval_upperbound (k:real^3->bool) $ 1`;
                `interval_lowerbound (k:real^3->bool) $ 2 < (x:real^3)$2`;
                `(x:real^3)$2 < interval_upperbound (k:real^3->bool) $ 2`;
                `interval_lowerbound (k:real^3->bool) $ 3 < (x:real^3)$3`;
                `(x:real^3)$3 < interval_upperbound (k:real^3->bool) $ 3`], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, sufficient2;
              p$1 = v$1 [sufficient] by SUBGOAL_THEN
                `interior(k:real^3->bool) INTER interior(j:real^3->bool) = {}`
                MP_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, first4, second4;
            qed by ASM_REWRITE_TAC [], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, sufficient;
          end;
        qed by SUBGOAL_THEN
          `interval_lowerbound k = (u:real^3) /\
             interval_upperbound k = (v:real^3) /\
             interval_lowerbound j = (p:real^3) /\
             interval_upperbound j = (q:real^3)`
          STRIP_ASSUME_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, hyp2, hyp3, hyp4, hyp5, first3, second3;
      end;
    qed by SUBGOAL_THEN
      `?p q:real^3. j = interval[p,q] /\ ~(interval[p,q] = {})`
      STRIP_ASSUME_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, hyp2, hyp3, first2, second2;
  end;
qed by SUBGOAL_THEN
  `?u v:real^3. k = interval[u,v] /\ ~(interval[u,v] = {})`
  STRIP_ASSUME_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, first, second;
|miz}));;

(* Shared setup for pairs of elements from the 2D face-projection set E. *)
(* Expands e1,e2 from E, gets 3D preimages m1,m2, proves m1!=m2,        *)
(* extracts cube forms and interval bounds.                            *)
let E_PAIR_PREIMAGE_TAC =
  UNDISCH_TAC `(e1:real^2->bool) IN E` THEN
  EXPAND_TAC "E" THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `m1:real^3->bool` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `(e2:real^2->bool) IN E` THEN
  EXPAND_TAC "E" THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `m2:real^3->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(m1:real^3->bool = m2)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(e1:real^2->bool = e2)` THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(?c1:real^3 s1. &0 < s1 /\ m1 = interval[c1, c1 + s1 % vec 1]) /\
     (?c2:real^3 s2. &0 < s2 /\ m2 = interval[c2, c2 + s2 % vec 1])` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN ASM_MESON_TAC[cube_dissection; cube]; ALL_TAC] THEN
  SUBGOAL_THEN `interval_lowerbound m1 = c1:real^3 /\
     interval_upperbound m1 = c1 + s1 % vec 1:real^3 /\
     interval_lowerbound m2 = c2:real^3 /\
     interval_upperbound m2 = c2 + s2 % vec 1:real^3` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN CUBE_BOUNDS_TAC; ALL_TAC];;

(* The smallest cube on v's face is strictly in v's y,z interior,      *)
(* not touching v's face boundary. This is essential for the wall      *)
(* argument: it ensures wall cubes exist on all sides of k.            *)
(* Proof uses 2D projection onto v's face + SQUARE_DISSECTION_NONEDGE *)

let VALLEY_FACE_INTERIOR = prove
 (`!D (a:real^3) d (v:real^3->bool) k.
    &0 < d /\
    cube_dissection D /\
    UNIONS D = interval[a, a + d % vec 1] /\
    valley D v /\
    k IN D /\
    interval_lowerbound k $ 1 = interval_upperbound (v:real^3->bool) $ 1 /\
    (?z:real^3. z IN k /\
         interval_lowerbound (v:real^3->bool) $ 2 < z$2 /\ z$2 < interval_upperbound (v:real^3->bool) $ 2 /\
         interval_lowerbound (v:real^3->bool) $ 3 < z$3 /\ z$3 < interval_upperbound (v:real^3->bool) $ 3) /\
    (!j'. j' IN D /\ ~(j' = k) /\
          interval_lowerbound j' $ 1 = interval_upperbound (v:real^3->bool) $ 1 /\
          (?z:real^3. z IN j' /\
               interval_lowerbound (v:real^3->bool) $ 2 < z$2 /\
               z$2 < interval_upperbound (v:real^3->bool) $ 2 /\
               interval_lowerbound (v:real^3->bool) $ 3 < z$3 /\
               z$3 < interval_upperbound (v:real^3->bool) $ 3)
          ==> interval_length k < interval_length j')
    ==> interval_lowerbound (v:real^3->bool) $ 2 < interval_lowerbound k $ 2 /\
        interval_upperbound k $ 2 < interval_upperbound (v:real^3->bool) $ 2 /\
        interval_lowerbound (v:real^3->bool) $ 3 < interval_lowerbound k $ 3 /\
        interval_upperbound k $ 3 < interval_upperbound (v:real^3->bool) $ 3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (* Setup: extract valley properties *)
  FIRST_ASSUM(fun th ->
    let th' = GEN_REWRITE_RULE I [valley] th in
    LABEL_TAC "vcub" (CONJUNCT1 th') THEN
    LABEL_TAC "vcov" (CONJUNCT1(CONJUNCT2 th')) THEN
    LABEL_TAC "vcont" (CONJUNCT1(CONJUNCT2(CONJUNCT2 th'))) THEN
    LABEL_TAC "vsz" (CONJUNCT2(CONJUNCT2(CONJUNCT2 th')))) THEN
  MESON_ASSUME_TAC [cube_dissection] `(D:(real^3->bool)->bool) division_of UNIONS D` THEN
  MESON_ASSUME_TAC [division_of] `FINITE(D:(real^3->bool)->bool)` THEN
  MESON_ASSUME_TAC [cube_dissection] `cube(k:real^3->bool)` THEN
  SUBGOAL_THEN `?cv:real^3 sv. &0 < sv /\ v = interval[cv, cv + sv % vec 1]`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[valley; cube]; ALL_TAC] THEN
  SUBGOAL_THEN `?ck:real^3 sk. &0 < sk /\ k = interval[ck, ck + sk % vec 1]`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[cube]; ALL_TAC] THEN
  SUBGOAL_THEN `(interval_lowerbound(v:real^3->bool) = cv /\
      interval_upperbound v = cv + sv % vec 1:real^3) /\
     (interval_lowerbound(k:real^3->bool) = ck /\
      interval_upperbound k = ck + sk % vec 1:real^3)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN CUBE_BOUNDS_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
              VEC_COMPONENT; REAL_MUL_RID] THEN
  (* Goal: cv$2 < ck$2 /\ ck$2+sk < cv$2+sv /\
           cv$3 < ck$3 /\ ck$3+sk < cv$3+sv *)
  (* Establish the face condition: ck$1 = cv$1 + sv *)
  SUBGOAL_THEN `(ck:real^3)$1 = (cv:real^3)$1 + sv` ASSUME_TAC THENL
   [UNDISCH_TAC `interval_lowerbound(k:real^3->bool) $ 1 =
                 interval_upperbound(v:real^3->bool) $ 1` THEN
    ASM_REWRITE_TAC[VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
                    VEC_COMPONENT; REAL_MUL_RID]; ALL_TAC] THEN
  (* Weak containment from valley *)
  SUBGOAL_THEN `(cv:real^3)$2 <= (ck:real^3)$2 /\ ck$2 + sk <= cv$2 + sv /\
     cv$3 <= ck$3 /\ ck$3 + sk <= cv$3 + sv` STRIP_ASSUME_TAC THENL
   [USE_THEN "vcont" (MP_TAC o SPEC `k:real^3->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
                    VEC_COMPONENT; REAL_MUL_RID]; ALL_TAC] THEN
  (* sk < sv from valley size *)
  SUBGOAL_THEN `sk < sv` ASSUME_TAC THENL
   [USE_THEN "vsz" (MP_TAC o SPEC `k:real^3->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[INTERVAL_LENGTH_CUBE_POS]; ALL_TAC] THEN
  (* Now use the 2D projection approach via SQUARE_DISSECTION_NONEDGE *)
  (* Construct a 2D cube_dissection from the face cubes *)
  ABBREV_TAC
    `E = IMAGE (\m:real^3->bool.
       interval[vector[(interval_lowerbound m)$2;
                       (interval_lowerbound m)$3]:real^2,
                vector[(interval_upperbound m)$2;
                       (interval_upperbound m)$3]])
       {m | m IN D /\
            interval_lowerbound m $ 1 = (cv:real^3)$1 + sv /\
            (?z:real^3. z IN m /\
                 cv$2 < z$2 /\ z$2 < cv$2 + sv /\
                 cv$3 < z$3 /\ z$3 < cv$3 + sv)}` THEN ABBREV_TAC
    `face_sq = interval[vector[(cv:real^3)$2; cv$3]:real^2,
                         vector[cv$2 + sv; cv$3 + sv]]` THEN ABBREV_TAC
    `proj_k = interval[vector[(ck:real^3)$2; ck$3]:real^2,
                        vector[ck$2 + sk; ck$3 + sk]]` THEN
  (* Key claim: E is a cube_dissection with UNIONS E = face_sq,
     proj_k IN E, and proj_k is smallest *)
  SUBGOAL_THEN `cube_dissection (E:(real^2->bool)->bool) /\
     UNIONS E = (face_sq:real^2->bool) /\
     (proj_k:real^2->bool) IN E /\
     (!e:real^2->bool. e IN E /\ ~(e = proj_k)
          ==> interval_length proj_k < interval_length e)`
    STRIP_ASSUME_TAC THENL [(* Prove the 4-conjunct claim about E *)
    (* First, rewrite z-hypothesis into cv/sv form *)
    SUBGOAL_THEN `?z:real^3. z IN k /\ (cv:real^3)$2 < z$2 /\ z$2 < cv$2 + sv /\
                  cv$3 < z$3 /\ z$3 < cv$3 + sv` (LABEL_TAC "zk_cv") THENL
     [EXISTS_TAC `z:real^3` THEN ASM_REWRITE_TAC[] THEN MAP_EVERY UNDISCH_TAC
       [`interval_lowerbound(v:real^3->bool) $ 2 < (z:real^3)$2`;
        `(z:real^3)$2 < interval_upperbound(v:real^3->bool) $ 2`;
        `interval_lowerbound(v:real^3->bool) $ 3 < (z:real^3)$3`;
        `(z:real^3)$3 < interval_upperbound(v:real^3->bool) $ 3`] THEN
      ASM_REWRITE_TAC[VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
                       VEC_COMPONENT; REAL_MUL_RID] THEN
      REAL_ARITH_TAC; ALL_TAC] THEN
    (* Conjunct 3: proj_k IN E *)
    SUBGOAL_THEN `(proj_k:real^2->bool) IN E` ASSUME_TAC THENL
     [EXPAND_TAC "E" THEN EXPAND_TAC "proj_k" THEN
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EXISTS_TAC `k:real^3->bool` THEN
      ASM_REWRITE_TAC[VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
                       VEC_COMPONENT; REAL_MUL_RID]; ALL_TAC] THEN
    (* FINITE E *)
    SUBGOAL_THEN `FINITE(E:(real^2->bool)->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "E" THEN MATCH_MP_TAC FINITE_IMAGE THEN
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `D:(real^3->bool)->bool` THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[]; ALL_TAC] THEN
    (* Conjunct 1: cube_dissection E *)
    (* Step A: All elements of E are cube *)
    SUBGOAL_THEN `!e:real^2->bool. e IN E ==> cube e`
      (LABEL_TAC "ecub") THENL [X_GEN_TAC `ea:real^2->bool` THEN
      EXPAND_TAC "E" THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `ma:real^3->bool` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `?cma:real^3 sma. &0 < sma /\ ma = interval[cma, cma + sma % vec 1]`
        STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[cube_dissection; cube]; ALL_TAC] THEN
      SUBGOAL_THEN `interval_lowerbound(ma:real^3->bool) = cma /\
         interval_upperbound ma = cma + sma % vec 1:real^3` STRIP_ASSUME_TAC THENL
       [CUBE_BOUNDS_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
                       VEC_COMPONENT; REAL_MUL_RID; cube] THEN
      EXISTS_TAC `vector[(cma:real^3)$2; cma$3]:real^2` THEN
      EXISTS_TAC `sma:real` THEN ASM_REWRITE_TAC[VECTOR2_CUBE]; ALL_TAC] THEN
    (* Step B: Disjoint interiors *)
    SUBGOAL_THEN `!e1 e2:real^2->bool. e1 IN E /\ e2 IN E /\ ~(e1 = e2)
       ==> interior e1 INTER interior e2 = {}` (LABEL_TAC "edisj") THENL
     [MAP_EVERY X_GEN_TAC [`e1:real^2->bool`; `e2:real^2->bool`] THEN
      STRIP_TAC THEN E_PAIR_PREIMAGE_TAC THEN
      MESON_ASSUME_TAC [] `(c1:real^3)$1 = (c2:real^3)$1` THEN
      MESON_ASSUME_TAC [cube_dissection; division_of]
        `interior(m1:real^3->bool) INTER interior m2 = {}` THEN
      MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o
        GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
      REWRITE_TAC[IN_INTER] THEN
      DISCH_THEN(X_CHOOSE_THEN `y:real^2` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `vector[(c1:real^3)$1 + min s1 s2 / &2;
                (y:real^2)$1; y$2]:real^3 IN interior m1 /\
         vector[(c1:real^3)$1 + min s1 s2 / &2;
                (y:real^2)$1; y$2]:real^3 IN interior m2`
        STRIP_ASSUME_TAC THENL
       [ASM_REWRITE_TAC[INTERIOR_CLOSED_INTERVAL; IN_INTERVAL;
          DIMINDEX_3; FORALL_3; VECTOR_3;
          VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
          VEC_COMPONENT; REAL_MUL_RID] THEN
        UNDISCH_TAC `(y:real^2) IN interior(e1:real^2->bool)` THEN
        UNDISCH_TAC `(y:real^2) IN interior(e2:real^2->bool)` THEN
        ASM_REWRITE_TAC[INTERIOR_CLOSED_INTERVAL; IN_INTERVAL;
          DIMINDEX_2; FORALL_2; VECTOR_2;
          VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
          VEC_COMPONENT; REAL_MUL_RID] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC `interior(m1:real^3->bool) INTER interior m2 = {}` THEN
      ASM SET_TAC[]; ALL_TAC] THEN
    (* Step C: Pairwise distinct interval_lengths *)
    SUBGOAL_THEN `pairwise (\k k':real^2->bool.
         ~(interval_length k = interval_length k')) E` (LABEL_TAC "epw") THENL
     [REWRITE_TAC[pairwise] THEN
      MAP_EVERY X_GEN_TAC [`e1:real^2->bool`; `e2:real^2->bool`] THEN
      STRIP_TAC THEN E_PAIR_PREIMAGE_TAC THEN
      SUBGOAL_THEN `interval_length(e1:real^2->bool) = s1 /\
         interval_length(e2:real^2->bool) = s2` STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN
        ASM_REWRITE_TAC[VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
                         VEC_COMPONENT; REAL_MUL_RID; VECTOR2_CUBE] THEN
        ASM_SIMP_TAC[INTERVAL_LENGTH_CUBE_POS]; ALL_TAC] THEN
      SUBGOAL_THEN `~(interval_length(m1:real^3->bool) = interval_length(m2:real^3->bool))`
        MP_TAC THENL [ASM_MESON_TAC[cube_dissection; pairwise]; ALL_TAC] THEN
      ASM_SIMP_TAC[INTERVAL_LENGTH_CUBE_POS]; ALL_TAC] THEN
    (* Assemble cube_dissection *)
    SUBGOAL_THEN `cube_dissection(E:(real^2->bool)->bool)` ASSUME_TAC THENL
     [REWRITE_TAC[cube_dissection; division_of] THEN
      REPEAT CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `ef:real^2->bool` THEN DISCH_TAC THEN
        REPEAT CONJ_TAC THENL [ASM SET_TAC[];
          ASM_MESON_TAC[CUBE_IMP_NONEMPTY];
          ASM_MESON_TAC[cube]];
        USE_THEN "edisj" ACCEPT_TAC;
        USE_THEN "ecub" ACCEPT_TAC;
        USE_THEN "epw" ACCEPT_TAC]; ALL_TAC] THEN
    (* Conjunct 2: UNIONS E = face_sq *)
    SUBGOAL_THEN
      `UNIONS(E:(real^2->bool)->bool) = (face_sq:real^2->bool)` ASSUME_TAC THENL
     [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
       [(* UNIONS E ⊆ face_sq *)
        REWRITE_TAC[SUBSET; IN_UNIONS] THEN X_GEN_TAC `p:real^2` THEN
        DISCH_THEN(X_CHOOSE_THEN `ep:real^2->bool` STRIP_ASSUME_TAC) THEN
        UNDISCH_TAC `(ep:real^2->bool) IN E` THEN
        EXPAND_TAC "E" THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
        DISCH_THEN(X_CHOOSE_THEN `mp:real^3->bool` STRIP_ASSUME_TAC) THEN
        (* Valley containment for mp *)
        SUBGOAL_THEN `(cv:real^3)$2 <= interval_lowerbound(mp:real^3->bool)$2 /\
           interval_upperbound(mp:real^3->bool)$2 <= cv$2 + sv /\
           cv$3 <= interval_lowerbound(mp:real^3->bool)$3 /\
           interval_upperbound(mp:real^3->bool)$3 <= cv$3 + sv` STRIP_ASSUME_TAC THENL
         [USE_THEN "vcont" (MP_TAC o SPEC `mp:real^3->bool`) THEN
          ANTS_TAC THENL
           [ASM_REWRITE_TAC[VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
                           VEC_COMPONENT; REAL_MUL_RID] THEN
            ASM_MESON_TAC[]; ALL_TAC] THEN
          ASM_REWRITE_TAC[VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
                          VEC_COMPONENT; REAL_MUL_RID]; ALL_TAC] THEN
        UNDISCH_TAC `(p:real^2) IN ep` THEN ASM_REWRITE_TAC[] THEN
        EXPAND_TAC "face_sq" THEN
        REWRITE_TAC[IN_INTERVAL; DIMINDEX_2; FORALL_2; VECTOR_2] THEN
        REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
        (* face_sq ⊆ UNIONS E via closure argument *)
        SUBGOAL_THEN `closed(UNIONS(E:(real^2->bool)->bool))` ASSUME_TAC THENL
         [MATCH_MP_TAC CLOSED_UNIONS THEN ASM_REWRITE_TAC[] THEN
          X_GEN_TAC `ef:real^2->bool` THEN DISCH_TAC THEN
          ASM_MESON_TAC[cube_dissection; cube; CLOSED_INTERVAL];
          ALL_TAC] THEN
        SUBGOAL_THEN `interval(vector[(cv:real^3)$2;cv$3]:real^2,
                    vector[cv$2 + sv;cv$3 + sv]) SUBSET
           UNIONS(E:(real^2->bool)->bool)`
          ASSUME_TAC THENL
         [REWRITE_TAC[SUBSET; IN_INTERVAL; DIMINDEX_2; FORALL_2;
                       VECTOR_2] THEN X_GEN_TAC `y:real^2` THEN STRIP_TAC THEN
          SUBGOAL_THEN `?mp2:real^3->bool. mp2 IN D /\
              vector[(cv:real^3)$1 + sv;(y:real^2)$1;y$2]:real^3 IN mp2 /\
              interval_lowerbound mp2$1 = interval_upperbound(v:real^3->bool)$1`
            (X_CHOOSE_THEN `mp2:real^3->bool` STRIP_ASSUME_TAC) THENL
           [USE_THEN "vcov"
              (MATCH_MP_TAC o SPEC
                `vector[(cv:real^3)$1 + sv;(y:real^2)$1;y$2]:real^3`) THEN
            ASM_REWRITE_TAC[VECTOR_3; VECTOR_ADD_COMPONENT;
              VECTOR_MUL_COMPONENT; VEC_COMPONENT; REAL_MUL_RID]; ALL_TAC] THEN
          REWRITE_TAC[IN_UNIONS] THEN EXISTS_TAC
            `interval[vector[(interval_lowerbound(mp2:real^3->bool))$2;
                              (interval_lowerbound mp2)$3]:real^2,
                      vector[(interval_upperbound mp2)$2;
                              (interval_upperbound mp2)$3]]` THEN
          CONJ_TAC THENL
           [EXPAND_TAC "E" THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
            EXISTS_TAC `mp2:real^3->bool` THEN
            ASM_REWRITE_TAC[VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
              VEC_COMPONENT; REAL_MUL_RID] THEN EXISTS_TAC
              `vector[(cv:real^3)$1+sv;(y:real^2)$1;y$2]:real^3` THEN
            ASM_REWRITE_TAC[VECTOR_3]; ALL_TAC] THEN
          (* y IN proj(mp2) via cube form *)
          SUBGOAL_THEN `?cmp2:real^3 smp2.
               &0 < smp2 /\ mp2 = interval[cmp2, cmp2 + smp2 % vec 1]`
            STRIP_ASSUME_TAC THENL
           [ASM_MESON_TAC[cube_dissection; cube]; ALL_TAC] THEN
          SUBGOAL_THEN `interval_lowerbound mp2 = cmp2:real^3 /\
             interval_upperbound mp2 = cmp2 + smp2 % vec 1:real^3`
            STRIP_ASSUME_TAC THENL [CUBE_BOUNDS_TAC; ALL_TAC] THEN
          UNDISCH_TAC
            `vector[(cv:real^3)$1+sv;(y:real^2)$1;y$2]:real^3 IN mp2` THEN
          ASM_REWRITE_TAC[IN_INTERVAL; DIMINDEX_3; FORALL_3; DIMINDEX_2;
            FORALL_2; VECTOR_3; VECTOR_2;
            VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
            VEC_COMPONENT; REAL_MUL_RID] THEN MESON_TAC[]; ALL_TAC] THEN
        (* Now: closed(UNIONS E), open interval ⊆ UNIONS E *)
        EXPAND_TAC "face_sq" THEN
        SUBGOAL_THEN `~(interval(vector[(cv:real^3)$2;cv$3]:real^2,
                       vector[cv$2 + sv;cv$3 + sv]) = {})`
          ASSUME_TAC THENL
         [REWRITE_TAC[INTERVAL_NE_EMPTY; DIMINDEX_2; FORALL_2; VECTOR_2] THEN
          UNDISCH_TAC `&0 < sv` THEN REAL_ARITH_TAC; ALL_TAC] THEN
        SUBGOAL_THEN `interval[vector[(cv:real^3)$2;cv$3]:real^2,
                     vector[cv$2 + sv;cv$3 + sv]] =
           closure(interval(vector[(cv:real^3)$2;cv$3]:real^2,
                             vector[cv$2 + sv;cv$3 + sv]))`
          SUBST1_TAC THENL
         [MATCH_MP_TAC(GSYM CLOSURE_OPEN_INTERVAL) THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        MATCH_MP_TAC CLOSURE_MINIMAL THEN ASM_REWRITE_TAC[]]; ALL_TAC] THEN
    (* Conjunct 4: minimality *)
    SUBGOAL_THEN `!e:real^2->bool. e IN E /\ ~(e = proj_k)
          ==> interval_length proj_k < interval_length e` ASSUME_TAC THENL
     [X_GEN_TAC `e0:real^2->bool` THEN STRIP_TAC THEN
      (* Unfold e0 IN E to get preimage m1 *)
      UNDISCH_TAC `(e0:real^2->bool) IN E` THEN EXPAND_TAC "E" THEN
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `m1:real^3->bool` STRIP_ASSUME_TAC) THEN
      (* m1 is cube, get m1 = interval[cm1, cm1 + sm1 % vec 1] *)
      SUBGOAL_THEN `?cm1:real^3 sm1. &0 < sm1 /\ m1 = interval[cm1, cm1 + sm1 % vec 1]`
        STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[cube_dissection; cube]; ALL_TAC] THEN
      (* m1 != k: if m1 = k then e0 = proj_k, contradiction *)
      SUBGOAL_THEN `~(m1:real^3->bool = k)` ASSUME_TAC THENL
       [DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC `~(e0:real^2->bool = proj_k)` THEN
        ASM_REWRITE_TAC[VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
                        VEC_COMPONENT; REAL_MUL_RID]; ALL_TAC] THEN
      SUBGOAL_THEN `interval_length(k:real^3->bool) < interval_length(m1:real^3->bool)`
        ASSUME_TAC THENL [FIRST_ASSUM(fun th ->
          if is_forall(concl th) then
            let v,_ = dest_forall(concl th) in
            if fst(dest_var v) = "j'" then
              MP_TAC(SPEC `m1:real^3->bool` th)
            else failwith ""
          else failwith "") THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
                          VEC_COMPONENT; REAL_MUL_RID] THEN ASM_MESON_TAC[];
          REWRITE_TAC[]]; ALL_TAC] THEN
      (* interval_length k = sk, interval_length m1 = sm1 *)
      SUBGOAL_THEN `interval_length(k:real^3->bool) = sk /\
                    interval_length(m1:real^3->bool) = sm1`
        STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN ASM_SIMP_TAC[INTERVAL_LENGTH_CUBE_POS]; ALL_TAC] THEN
      (* interval_length proj_k = sk *)
      SUBGOAL_THEN `interval_length(proj_k:real^2->bool) = sk`
        ASSUME_TAC THENL
       [EXPAND_TAC "proj_k" THEN REWRITE_TAC[VECTOR2_CUBE] THEN
        ASM_SIMP_TAC[INTERVAL_LENGTH_CUBE_POS]; ALL_TAC] THEN
      (* interval_length e0 = sm1 *)
      SUBGOAL_THEN `interval_length(e0:real^2->bool) = sm1`
        ASSUME_TAC THENL
       [SUBGOAL_THEN `interval_lowerbound(m1:real^3->bool) = cm1 /\
           interval_upperbound m1 = cm1 + sm1 % vec 1:real^3` STRIP_ASSUME_TAC THENL
         [CUBE_BOUNDS_TAC; ALL_TAC] THEN
        ASM_REWRITE_TAC[VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
                         VEC_COMPONENT; REAL_MUL_RID; VECTOR2_CUBE] THEN
        ASM_SIMP_TAC[INTERVAL_LENGTH_CUBE_POS]; ALL_TAC] THEN
      ASM_REAL_ARITH_TAC; ALL_TAC] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`E:(real^2->bool)->bool`;
                  `vector[(cv:real^3)$2; cv$3]:real^2`;
                  `vector[(cv:real^3)$2 + sv; cv$3 + sv]:real^2`;
                  `proj_k:real^2->bool`]
    SQUARE_DISSECTION_NONEDGE) THEN
  ANTS_TAC THENL [EXPAND_TAC "face_sq" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN DISJ_CASES_TAC THENL
   [(* proj_k = face_sq: contradiction since sk < sv *)
    (* First establish nonemptiness for EQ_INTERVAL simplification *)
    SUBGOAL_THEN `~(interval[vector[(ck:real^3)$2;ck$3]:real^2,
                  vector[ck$2 + sk;ck$3 + sk]] = {}) /\
       ~(interval[vector[(cv:real^3)$2;cv$3]:real^2,
                  vector[cv$2 + sv;cv$3 + sv]] = {})` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[INTERVAL_NE_EMPTY; DIMINDEX_2; FORALL_2; VECTOR_2] THEN
      ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    (* Derive the concrete interval equality by transitivity *)
    SUBGOAL_THEN `interval[vector[(ck:real^3)$2;ck$3]:real^2,
                vector[ck$2 + sk;ck$3 + sk]] =
       interval[vector[(cv:real^3)$2;cv$3]:real^2,
                vector[cv$2 + sv;cv$3 + sv]]` MP_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    (* EQ_INTERVAL + nonemptiness gives endpoint equality,
       CART_EQ decomposes to components, yielding sk = sv *)
    ASM_REWRITE_TAC[EQ_INTERVAL; CART_EQ; DIMINDEX_2; FORALL_2;
                    VECTOR_2] THEN ASM_REAL_ARITH_TAC;
    (* proj_k SUBSET interior(face_sq) *)
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    EXPAND_TAC "proj_k" THEN EXPAND_TAC "face_sq" THEN
    REWRITE_TAC[INTERIOR_INTERVAL; IN_INTERVAL; DIMINDEX_2; FORALL_2;
                VECTOR_2; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
                VEC_COMPONENT; REAL_MUL_RID; INTERVAL_NE_EMPTY] THEN
    DISCH_THEN(fun th ->
      MP_TAC(SPEC `vector[(ck:real^3)$2; ck$3]:real^2` th) THEN
      MP_TAC(SPEC `vector[(ck:real^3)$2 + sk; ck$3 + sk]:real^2` th)) THEN
    REWRITE_TAC[VECTOR_2] THEN ASM_REAL_ARITH_TAC]);;

(* Helper: a nonempty open real interval minus a finite set is nonempty *)
let REAL_OPEN_INTERVAL_AVOID_FINITE = Miz3_inline.prove
 (`!s a b. FINITE s /\ a < b ==> ?x:real. a < x /\ x < b /\ ~(x IN s)`,
  ("@binding:100/cubedissection.ml:951:4:REAL_OPEN_INTERVAL_AVOID_FINITE:0", {miz|forall s a b.
    FINITE s /\ a < b ==> (exists x. a < x /\ x < b /\ ~(x IN s))
proof
  let s be real->bool;
  let a b be real;
  assume FINITE s /\ a < b [hyp];
  INFINITE ({x | a < x /\ x < b} DIFF s) [first]
  proof
    INFINITE {x | a < x /\ x < b} /\ FINITE s [sufficient] by (ASM_REWRITE_TAC [INFINITE; FINITE_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC), hyp;
  qed by MATCH_MP_TAC INFINITE_DIFF_FINITE, sufficient;
  INFINITE ({x | a < x /\ x < b} DIFF s)
  ==> (exists x. a < x /\ x < b /\ ~(x IN s)) [second]
  proof
    ~({x | a < x /\ x < b} DIFF s = {})
    ==> (exists x. a < x /\ x < b /\ ~(x IN s)) [sufficient2] by (REWRITE_TAC [GSYM MEMBER_NOT_EMPTY; IN_DIFF; IN_ELIM_THM] THEN MESON_TAC []), hyp;
  qed by DISCH_THEN ((o) MP_TAC (MATCH_MP INFINITE_NONEMPTY)), hyp, sufficient2;
qed by SUBGOAL_THEN `INFINITE({x:real | a < x /\ x < b} DIFF s)`
  MP_TAC, hyp, first, second;
|miz}));;

(* Containment: if k is the smallest on v's face, and j starts at k's  *)
(* right face with a point in k's y,z interior, and m is an adjacent   *)
(* cube on v's face forming a "wall", then j fits inside k.            *)

(* Get a real w2 (resp. w3) in an open interval (lo,hi) avoiding all  *)
(* cube lowerbound/upperbound values in dimension 2 (resp. 3).       *)
let AVOID_DIM2_TAC lo hi =
  SUBGOAL_THEN (mk_binop `(<):real->real->bool` lo hi) ASSUME_TAC THENL
   [REWRITE_TAC[REAL_MAX_LT; REAL_LT_MIN] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`IMAGE (\k':real^3->bool. interval_lowerbound k' $ 2) D UNION
    IMAGE (\k':real^3->bool. interval_upperbound k' $ 2) D`; lo; hi]
   REAL_OPEN_INTERVAL_AVOID_FINITE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w2:real` STRIP_ASSUME_TAC);;

let AVOID_DIM3_TAC lo hi =
  SUBGOAL_THEN (mk_binop `(<):real->real->bool` lo hi) ASSUME_TAC THENL
   [REWRITE_TAC[REAL_MAX_LT; REAL_LT_MIN] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`IMAGE (\k':real^3->bool. interval_lowerbound k' $ 3) D UNION
    IMAGE (\k':real^3->bool. interval_upperbound k' $ 3) D`; lo; hi]
   REAL_OPEN_INTERVAL_AVOID_FINITE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w3:real` STRIP_ASSUME_TAC);;

(* Common tactic for the 4 bound branches of VALLEY_DESCENT_CONTAINMENT *)
(* Given: valley v, witness vector[ub v$1; w2; w3] in face,
   w2/w3 avoiding cube boundaries, various bounds on w2/w3 *)
(* Proves: contradiction via interior overlap with j *)
let BOUND_COMMON_TAC =
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [valley]) THEN DISCH_THEN(MP_TAC o SPEC
    `vector[interval_upperbound (v:real^3->bool) $ 1; w2; w3]:real^3`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[VECTOR_3]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:real^3->bool` STRIP_ASSUME_TAC) THEN
  (* m != k: the witness point is outside k by choice of w2 or w3 *)
  SUBGOAL_THEN `~(m = k:real^3->bool)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC
      `(vector[interval_upperbound (v:real^3->bool) $ 1; w2; w3]:real^3) IN
        (k:real^3->bool)` THEN
    ASM_REWRITE_TAC[IN_INTERVAL; DIMINDEX_3; FORALL_3;
                VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
                VEC_COMPONENT; REAL_MUL_RID; VECTOR_3] THEN
    ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  (* m cube *)
  MESON_ASSUME_TAC [cube_dissection] `cube(m:real^3->bool)` THEN
  SUBGOAL_THEN `?cm:real^3 sm. &0 < sm /\ m = interval[cm, cm + sm % vec 1]`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[cube]; ALL_TAC] THEN
  SUBGOAL_THEN `(cm + sm % vec 1:real^3)$2 = cm$2 + sm /\
     (cm + sm % vec 1:real^3)$3 = cm$3 + sm` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
                VEC_COMPONENT; REAL_MUL_RID]; ALL_TAC] THEN
  SUBGOAL_THEN `interval_lowerbound m = (cm:real^3) /\
     interval_upperbound m = cm + sm % vec 1:real^3` STRIP_ASSUME_TAC THENL
   [CUBE_BOUNDS_TAC; ALL_TAC] THEN
  (* interval_length k < interval_length m *)
  SUBGOAL_THEN `interval_length (k:real^3->bool) < interval_length (m:real^3->bool)`
    ASSUME_TAC THENL [SUBGOAL_THEN
      `m IN D /\ ~(m = k:real^3->bool) /\
       interval_lowerbound (m:real^3->bool) $ 1 =
         interval_upperbound (v:real^3->bool) $ 1 /\
       (?zz:real^3. zz IN m /\
         interval_lowerbound (v:real^3->bool) $ 2 < zz$2 /\
         zz$2 < interval_upperbound (v:real^3->bool) $ 2 /\
         interval_lowerbound (v:real^3->bool) $ 3 < zz$3 /\
         zz$3 < interval_upperbound (v:real^3->bool) $ 3)`
      MP_TAC THENL [ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `vector[interval_upperbound (v:real^3->bool) $ 1;
                w2; w3]:real^3` THEN ASM_REWRITE_TAC[VECTOR_3]; ALL_TAC] THEN
    ASM_MESON_TAC[]; ALL_TAC] THEN
  (* sk < sm *)
  SUBGOAL_THEN `sk < sm` ASSUME_TAC THENL [UNDISCH_TAC
      `interval_length (k:real^3->bool) < interval_length (m:real^3->bool)` THEN
    ASM_SIMP_TAC[INTERVAL_LENGTH_CUBE_POS]; ALL_TAC] THEN
  (* m != j *)
  SUBGOAL_THEN `~(m = j:real^3->bool)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    SUBGOAL_THEN `(cj:real^3)$1 = interval_upperbound (v:real^3->bool) $ 1` MP_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  (* Strict bounds: wpt in m's open interior *)
  SUBGOAL_THEN `interval_lowerbound (m:real^3->bool) $ 2 IN
       IMAGE (\k':real^3->bool. interval_lowerbound k' $ 2) D /\
     interval_upperbound (m:real^3->bool) $ 2 IN
       IMAGE (\k':real^3->bool. interval_upperbound k' $ 2) D /\
     interval_lowerbound (m:real^3->bool) $ 3 IN
       IMAGE (\k':real^3->bool. interval_lowerbound k' $ 3) D /\
     interval_upperbound (m:real^3->bool) $ 3 IN
       IMAGE (\k':real^3->bool. interval_upperbound k' $ 3) D`
    STRIP_ASSUME_TAC THENL [REPEAT CONJ_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `m:real^3->bool` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(w2 = interval_lowerbound (m:real^3->bool) $ 2) /\
     ~(w2 = interval_upperbound (m:real^3->bool) $ 2) /\
     ~(w3 = interval_lowerbound (m:real^3->bool) $ 3) /\
     ~(w3 = interval_upperbound (m:real^3->bool) $ 3)`
    STRIP_ASSUME_TAC THENL [REPEAT CONJ_TAC THEN DISCH_TAC THEN
    ASM_MESON_TAC[IN_IMAGE; IN_UNION]; ALL_TAC] THEN
  SUBGOAL_THEN `(cm:real^3)$2 < w2 /\ w2 < cm$2 + sm /\
     cm$3 < w3 /\ w3 < cm$3 + sm` STRIP_ASSUME_TAC THENL
   [(* Non-strict from membership, then avoidance makes strict *)
    SUBGOAL_THEN `(cm:real^3)$2 <= w2 /\ w2 <= cm$2 + sm /\
       cm$3 <= w3 /\ w3 <= cm$3 + sm` STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `(vector[interval_upperbound (v:real^3->bool) $ 1;
           w2; w3]:real^3) IN interval[cm:real^3, cm + sm % vec 1]`
        MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[IN_INTERVAL; DIMINDEX_3; FORALL_3;
                  VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
                  VEC_COMPONENT; REAL_MUL_RID; VECTOR_3] THEN
      REAL_ARITH_TAC; ALL_TAC] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `x <= y /\ ~(x = y) ==> x < y`) THEN
    CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  (* Interior overlap: interior(m) ∩ interior(j) != {} *)
  SUBGOAL_THEN `~(interior (m:real^3->bool) INTER interior j = {})`
    MP_TAC THENL [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_INTER] THEN
    ASM_REWRITE_TAC[INTERIOR_INTERVAL] THEN
    MESON_ASSUME_TAC [] `(cm:real^3)$1 = (ck:real^3)$1` THEN
    EXISTS_TAC `vector[(ck:real^3)$1 + sk + (min (sm - sk) sj) / &2;
              w2; w3]:real^3` THEN
    REWRITE_TAC[IN_INTERVAL; DIMINDEX_3; FORALL_3;
                VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
                VEC_COMPONENT; REAL_MUL_RID; VECTOR_3] THEN
    ASM_REAL_ARITH_TAC; ALL_TAC] THEN DISCH_TAC THEN
  UNDISCH_TAC `(D:(real^3->bool)->bool) division_of UNIONS D` THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2 o
    REWRITE_RULE[division_of]) THEN
  DISCH_THEN(MP_TAC o SPECL [`m:real^3->bool`; `j:real^3->bool`]) THEN
  ASM_REWRITE_TAC[];;

let VALLEY_DESCENT_CONTAINMENT = Miz3_inline.prove
 (`!D (a:real^3) d (v:real^3->bool) k j.
    &0 < d /\
    cube_dissection D /\
    UNIONS D = interval[a, a + d % vec 1] /\
    valley D v /\
    k IN D /\
    interval_lowerbound k $ 1 = interval_upperbound (v:real^3->bool) $ 1 /\
    (?z:real^3. z IN k /\
         interval_lowerbound (v:real^3->bool) $ 2 < z$2 /\ z$2 < interval_upperbound (v:real^3->bool) $ 2 /\
         interval_lowerbound (v:real^3->bool) $ 3 < z$3 /\ z$3 < interval_upperbound (v:real^3->bool) $ 3) /\
    (!j'. j' IN D /\ ~(j' = k) /\
          interval_lowerbound j' $ 1 = interval_upperbound (v:real^3->bool) $ 1 /\
          (?z:real^3. z IN j' /\
               interval_lowerbound (v:real^3->bool) $ 2 < z$2 /\
               z$2 < interval_upperbound (v:real^3->bool) $ 2 /\
               interval_lowerbound (v:real^3->bool) $ 3 < z$3 /\
               z$3 < interval_upperbound (v:real^3->bool) $ 3)
          ==> interval_length k < interval_length j') /\
    j IN D /\
    interval_lowerbound j $ 1 = interval_upperbound k $ 1 /\
    (?z:real^3. z IN j /\
         interval_lowerbound k $ 2 < z$2 /\ z$2 < interval_upperbound k $ 2 /\
         interval_lowerbound k $ 3 < z$3 /\ z$3 < interval_upperbound k $ 3)
    ==> interval_lowerbound k $ 2 <= interval_lowerbound j $ 2 /\
        interval_upperbound j $ 2 <= interval_upperbound k $ 2 /\
        interval_lowerbound k $ 3 <= interval_lowerbound j $ 3 /\
        interval_upperbound j $ 3 <= interval_upperbound k $ 3`,
  ("@binding:100/cubedissection.ml:1085:4:VALLEY_DESCENT_CONTAINMENT:0", {miz|!D a d v k j.
    real_lt (real_of_num 0) d /\
    cube_dissection D /\
    UNIONS D = closed_interval [a,vector_add a (d % vec 1)] /\
    valley D v /\
    k IN D /\
    interval_lowerbound k$1 = interval_upperbound v$1 /\
    (?z.
         z IN k /\
         real_lt (interval_lowerbound v$2) (z$2) /\
         real_lt (z$2) (interval_upperbound v$2) /\
         real_lt (interval_lowerbound v$3) (z$3) /\
         real_lt (z$3) (interval_upperbound v$3)) /\
    (!j'.
         j' IN D /\
         ~(j' = k) /\
         interval_lowerbound j'$1 = interval_upperbound v$1 /\
         (?z.
              z IN j' /\
              real_lt (interval_lowerbound v$2) (z$2) /\
              real_lt (z$2) (interval_upperbound v$2) /\
              real_lt (interval_lowerbound v$3) (z$3) /\
              real_lt (z$3) (interval_upperbound v$3))
         ==> real_lt (interval_length k) (interval_length j')) /\
    j IN D /\
    interval_lowerbound j$1 = interval_upperbound k$1 /\
    (?z.
         z IN j /\
         real_lt (interval_lowerbound k$2) (z$2) /\
         real_lt (z$2) (interval_upperbound k$2) /\
         real_lt (interval_lowerbound k$3) (z$3) /\
         real_lt (z$3) (interval_upperbound k$3))
    ==> real_le (interval_lowerbound k$2) (interval_lowerbound j$2) /\
        real_le (interval_upperbound j$2) (interval_upperbound k$2) /\
        real_le (interval_lowerbound k$3) (interval_lowerbound j$3) /\
        real_le (interval_upperbound j$3) (interval_upperbound k$3) [1]
proof
  !a d v j k D.
      real_lt (real_of_num 0) d /\
      cube_dissection D /\
      UNIONS D = closed_interval [a,vector_add a (d % vec 1)] /\
      valley D v /\
      k IN D /\
      interval_lowerbound k$1 = interval_upperbound v$1 /\
      (?z.
           z IN k /\
           real_lt (interval_lowerbound v$2) (z$2) /\
           real_lt (z$2) (interval_upperbound v$2) /\
           real_lt (interval_lowerbound v$3) (z$3) /\
           real_lt (z$3) (interval_upperbound v$3)) /\
      (!j'.
           j' IN D /\
           ~(j' = k) /\
           interval_lowerbound j'$1 = interval_upperbound v$1 /\
           (?z.
                z IN j' /\
                real_lt (interval_lowerbound v$2) (z$2) /\
                real_lt (z$2) (interval_upperbound v$2) /\
                real_lt (interval_lowerbound v$3) (z$3) /\
                real_lt (z$3) (interval_upperbound v$3))
           ==> real_lt (interval_length k) (interval_length j')) /\
      j IN D /\
      interval_lowerbound j$1 = interval_upperbound k$1 /\
      (?z.
           z IN j /\
           real_lt (interval_lowerbound k$2) (z$2) /\
           real_lt (z$2) (interval_upperbound k$2) /\
           real_lt (interval_lowerbound k$3) (z$3) /\
           real_lt (z$3) (interval_upperbound k$3))
      ==> real_le (interval_lowerbound k$2) (interval_lowerbound j$2) /\
          real_le (interval_upperbound j$2) (interval_upperbound k$2) /\
          real_le (interval_lowerbound k$3) (interval_lowerbound j$3) /\
          real_le (interval_upperbound j$3) (interval_upperbound k$3) [2]
  proof
    let a be real^3;
    let d be real;
    let v j k be real^3->bool;
    let D be (real^3->bool)->bool;
    !z' z.
    real_lt (z'$3) (interval_upperbound k$3)
    ==> real_lt (interval_lowerbound k$3) (z'$3)
    ==> real_lt (z'$2) (interval_upperbound k$2)
    ==> real_lt (interval_lowerbound k$2) (z'$2)
    ==> z' IN j
    ==> interval_lowerbound j$1 = interval_upperbound k$1
    ==> j IN D
    ==> (!j'.
       j' IN D /\
       ~(j' = k) /\
       interval_lowerbound j'$1 = interval_upperbound v$1 /\
       (?z.
            z IN j' /\
            real_lt (interval_lowerbound v$2) (z$2) /\
            real_lt (z$2) (interval_upperbound v$2) /\
            real_lt (interval_lowerbound v$3) (z$3) /\
            real_lt (z$3) (interval_upperbound v$3))
       ==> real_lt (interval_length k) (interval_length j'))
    ==> real_lt (z$3) (interval_upperbound v$3)
    ==> real_lt (interval_lowerbound v$3) (z$3)
    ==> real_lt (z$2) (interval_upperbound v$2)
    ==> real_lt (interval_lowerbound v$2) (z$2)
    ==> z IN k
    ==> interval_lowerbound k$1 = interval_upperbound v$1
    ==> k IN D
    ==> valley D v
    ==> UNIONS D = closed_interval [a,vector_add a (d % vec 1)]
    ==> cube_dissection D
    ==> real_lt (real_of_num 0) d
    ==> real_le (interval_lowerbound k$2) (interval_lowerbound j$2) /\
    real_le (interval_upperbound j$2) (interval_upperbound k$2) /\
    real_le (interval_lowerbound k$3) (interval_lowerbound j$3) /\
    real_le (interval_upperbound j$3) (interval_upperbound k$3) [3]
    proof
      let z' z be real^3;
      assume real_lt (z'$3) (interval_upperbound k$3) [4];
      assume real_lt (interval_lowerbound k$3) (z'$3) [5];
      assume real_lt (z'$2) (interval_upperbound k$2) [6];
      assume real_lt (interval_lowerbound k$2) (z'$2) [7];
      assume z' IN j [8];
      assume interval_lowerbound j$1 = interval_upperbound k$1 [9];
      assume j IN D [10];
      assume !j'.
                 j' IN D /\
                 ~(j' = k) /\
                 interval_lowerbound j'$1 = interval_upperbound v$1 /\
                 (?z.
                      z IN j' /\
                      real_lt (interval_lowerbound v$2) (z$2) /\
                      real_lt (z$2) (interval_upperbound v$2) /\
                      real_lt (interval_lowerbound v$3) (z$3) /\
                      real_lt (z$3) (interval_upperbound v$3))
                 ==> real_lt (interval_length k) (interval_length j') [11];
      assume real_lt (z$3) (interval_upperbound v$3) [12];
      assume real_lt (interval_lowerbound v$3) (z$3) [13];
      assume real_lt (z$2) (interval_upperbound v$2) [14];
      assume real_lt (interval_lowerbound v$2) (z$2) [15];
      assume z IN k [16];
      assume interval_lowerbound k$1 = interval_upperbound v$1 [17];
      assume k IN D [18];
      assume valley D v [19];
      assume (UNIONS D = closed_interval [a,vector_add a (d % vec 1)]) [20];
      assume cube_dissection D [21];
      assume real_lt (real_of_num 0) d [22];
      ?z.
          z IN k /\
          real_lt (interval_lowerbound v$2) (z$2) /\
          real_lt (z$2) (interval_upperbound v$2) /\
          real_lt (interval_lowerbound v$3) (z$3) /\
          real_lt (z$3) (interval_upperbound v$3) [23]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4;
      real_lt (real_of_num 0) d /\
      cube_dissection D /\
      UNIONS D = closed_interval [a,vector_add a (d % vec 1)] /\
      valley D v /\
      k IN D /\
      interval_lowerbound k$1 = interval_upperbound v$1 /\
      (?z.
           z IN k /\
           real_lt (interval_lowerbound v$2) (z$2) /\
           real_lt (z$2) (interval_upperbound v$2) /\
           real_lt (interval_lowerbound v$3) (z$3) /\
           real_lt (z$3) (interval_upperbound v$3)) /\
      (!j'.
           j' IN D /\
           ~(j' = k) /\
           interval_lowerbound j'$1 = interval_upperbound v$1 /\
           (?z.
                z IN j' /\
                real_lt (interval_lowerbound v$2) (z$2) /\
                real_lt (z$2) (interval_upperbound v$2) /\
                real_lt (interval_lowerbound v$3) (z$3) /\
                real_lt (z$3) (interval_upperbound v$3))
           ==> real_lt (interval_length k) (interval_length j')) [24]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,23;
      real_lt (interval_upperbound k$3) (interval_upperbound v$3)
      ==> real_lt (interval_lowerbound v$3) (interval_lowerbound k$3)
      ==> real_lt (interval_upperbound k$2) (interval_upperbound v$2)
      ==> real_lt (interval_lowerbound v$2) (interval_lowerbound k$2)
      ==> real_le (interval_lowerbound k$2) (interval_lowerbound j$2) /\
          real_le (interval_upperbound j$2) (interval_upperbound k$2) /\
          real_le (interval_lowerbound k$3) (interval_lowerbound j$3) /\
          real_le (interval_upperbound j$3) (interval_upperbound k$3) [25]
      proof
        assume real_lt (interval_upperbound k$3)
               (interval_upperbound v$3) [26];
        assume real_lt (interval_lowerbound v$3)
               (interval_lowerbound k$3) [27];
        assume real_lt (interval_upperbound k$2)
               (interval_upperbound v$2) [28];
        assume real_lt (interval_lowerbound v$2)
               (interval_lowerbound k$2) [29];
        D division_of UNIONS D
        ==> real_le (interval_lowerbound k$2) (interval_lowerbound j$2) /\
            real_le (interval_upperbound j$2) (interval_upperbound k$2) /\
            real_le (interval_lowerbound k$3) (interval_lowerbound j$3) /\
            real_le (interval_upperbound j$3) (interval_upperbound k$3) [30]
        proof
          assume D division_of UNIONS D [31];
          FINITE D
          ==> real_le (interval_lowerbound k$2)
              (interval_lowerbound j$2) /\
              real_le (interval_upperbound j$2)
              (interval_upperbound k$2) /\
              real_le (interval_lowerbound k$3)
              (interval_lowerbound j$3) /\
              real_le (interval_upperbound j$3)
              (interval_upperbound k$3) [32]
          proof
            assume FINITE D [33];
            cube k
            ==> real_le (interval_lowerbound k$2)
                (interval_lowerbound j$2) /\
                real_le (interval_upperbound j$2)
                (interval_upperbound k$2) /\
                real_le (interval_lowerbound k$3)
                (interval_lowerbound j$3) /\
                real_le (interval_upperbound j$3)
                (interval_upperbound k$3) [34]
            proof
              assume cube k [35];
              cube j
              ==> real_le (interval_lowerbound k$2)
                  (interval_lowerbound j$2) /\
                  real_le (interval_upperbound j$2)
                  (interval_upperbound k$2) /\
                  real_le (interval_lowerbound k$3)
                  (interval_lowerbound j$3) /\
                  real_le (interval_upperbound j$3)
                  (interval_upperbound k$3) [36]
              proof
                assume cube j [37];
                (?ck sk.
                    real_lt (real_of_num 0) sk /\
                    k = closed_interval [ck,vector_add ck (sk % vec 1)]) [38]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [cube]),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37;
                !ck sk.
                    k = closed_interval [ck,vector_add ck (sk % vec 1)]
                    ==> real_lt (real_of_num 0) sk
                    ==> real_le (interval_lowerbound k$2)
                        (interval_lowerbound j$2) /\
                        real_le (interval_upperbound j$2)
                        (interval_upperbound k$2) /\
                        real_le (interval_lowerbound k$3)
                        (interval_lowerbound j$3) /\
                        real_le (interval_upperbound j$3)
                        (interval_upperbound k$3) [39]
                proof
                  let ck be real^3;
                  let sk be real;
                  assume (k =
                         closed_interval
                         [ck,vector_add ck (sk % vec 1)]) [40];
                  assume real_lt (real_of_num 0) sk [41];
                  (?cj sj.
                      real_lt (real_of_num 0) sj /\
                      j =
                      closed_interval [cj,vector_add cj (sj % vec 1)]) [42]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [cube]),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40;
                  !cj sj.
                      j =
                      closed_interval [cj,vector_add cj (sj % vec 1)]
                      ==> real_lt (real_of_num 0) sj
                      ==> real_le (interval_lowerbound k$2)
                          (interval_lowerbound j$2) /\
                          real_le (interval_upperbound j$2)
                          (interval_upperbound k$2) /\
                          real_le (interval_lowerbound k$3)
                          (interval_lowerbound j$3) /\
                          real_le (interval_upperbound j$3)
                          (interval_upperbound k$3) [43]
                  proof
                    let cj be real^3;
                    let sj be real;
                    assume (j =
                           closed_interval
                           [cj,vector_add cj (sj % vec 1)]) [44];
                    assume real_lt (real_of_num 0) sj [45];
                    interval_lowerbound k = ck /\
                    interval_upperbound k = vector_add ck (sk % vec 1) [46]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (CUBE_BOUNDS_TAC),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44;
                    interval_lowerbound j = cj /\
                    interval_upperbound j = vector_add cj (sj % vec 1) [47]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (CUBE_BOUNDS_TAC),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44;
                    (interval_lowerbound k = ck /\
                     interval_upperbound k = vector_add ck (sk % vec 1)) /\
                    interval_lowerbound j = cj /\
                    interval_upperbound j = vector_add cj (sj % vec 1) [48]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,46,47;
                    interval_upperbound j = vector_add cj (sj % vec 1)
                    ==> interval_lowerbound j = cj
                    ==> interval_upperbound k =
                        vector_add ck (sk % vec 1)
                    ==> interval_lowerbound k = ck
                    ==> real_le (interval_lowerbound k$2)
                        (interval_lowerbound j$2) /\
                        real_le (interval_upperbound j$2)
                        (interval_upperbound k$2) /\
                        real_le (interval_lowerbound k$3)
                        (interval_lowerbound j$3) /\
                        real_le (interval_upperbound j$3)
                        (interval_upperbound k$3) [49]
                    proof
                      assume interval_upperbound j =
                             vector_add cj (sj % vec 1) [50];
                      assume interval_lowerbound j = cj [51];
                      assume interval_upperbound k =
                             vector_add ck (sk % vec 1) [52];
                      assume interval_lowerbound k = ck [53];
                      vector_add ck (sk % vec 1)$1 = real_add (ck$1) sk /\
                      vector_add ck (sk % vec 1)$2 = real_add (ck$2) sk /\
                      vector_add ck (sk % vec 1)$3 = real_add (ck$3) sk /\
                      vector_add cj (sj % vec 1)$1 = real_add (cj$1) sj /\
                      vector_add cj (sj % vec 1)$2 = real_add (cj$2) sj /\
                      vector_add cj (sj % vec 1)$3 = real_add (cj$3) sj [54]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC
  [VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; VEC_COMPONENT; REAL_MUL_RID]),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50;
                      vector_add cj (sj % vec 1)$3 = real_add (cj$3) sj
                      ==> vector_add cj (sj % vec 1)$2 =
                          real_add (cj$2) sj
                      ==> vector_add cj (sj % vec 1)$1 =
                          real_add (cj$1) sj
                      ==> vector_add ck (sk % vec 1)$3 =
                          real_add (ck$3) sk
                      ==> vector_add ck (sk % vec 1)$2 =
                          real_add (ck$2) sk
                      ==> vector_add ck (sk % vec 1)$1 =
                          real_add (ck$1) sk
                      ==> real_le (ck$2) (cj$2) /\
                          real_le (real_add (cj$2) sj)
                          (real_add (ck$2) sk) /\
                          real_le (ck$3) (cj$3) /\
                          real_le (real_add (cj$3) sj)
                          (real_add (ck$3) sk) [55]
                      proof
                        assume vector_add cj (sj % vec 1)$3 =
                               real_add (cj$3) sj [56];
                        assume vector_add cj (sj % vec 1)$2 =
                               real_add (cj$2) sj [57];
                        assume vector_add cj (sj % vec 1)$1 =
                               real_add (cj$1) sj [58];
                        assume vector_add ck (sk % vec 1)$3 =
                               real_add (ck$3) sk [59];
                        assume vector_add ck (sk % vec 1)$2 =
                               real_add (ck$2) sk [60];
                        assume vector_add ck (sk % vec 1)$1 =
                               real_add (ck$1) sk [61];
                        cj$1 = real_add (ck$1) sk
                        ==> real_le (ck$2) (cj$2) /\
                            real_le (real_add (cj$2) sj)
                            (real_add (ck$2) sk) /\
                            real_le (ck$3) (cj$3) /\
                            real_le (real_add (cj$3) sj)
                            (real_add (ck$3) sk) [62]
                        proof
                          assume cj$1 = real_add (ck$1) sk [63];
                          ck$1 = interval_upperbound v$1
                          ==> real_le (ck$2) (cj$2) /\
                              real_le (real_add (cj$2) sj)
                              (real_add (ck$2) sk) /\
                              real_le (ck$3) (cj$3) /\
                              real_le (real_add (cj$3) sj)
                              (real_add (ck$3) sk) [64]
                          proof
                            assume ck$1 = interval_upperbound v$1 [65];
                            interval_lowerbound k$2 = ck$2 /\
                            interval_lowerbound k$3 = ck$3 /\
                            interval_upperbound k$2 =
                            real_add (ck$2) sk /\
                            interval_upperbound k$3 =
                            real_add (ck$3) sk [66]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC
  [VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; VEC_COMPONENT; REAL_MUL_RID]),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,61,60,59,58,57,56,63,65;
                            interval_upperbound k$3 =
                            real_add (ck$3) sk
                            ==> interval_upperbound k$2 =
                                real_add (ck$2) sk
                            ==> interval_lowerbound k$3 = ck$3
                            ==> interval_lowerbound k$2 = ck$2
                            ==> real_le (ck$2) (cj$2) /\
                                real_le (real_add (cj$2) sj)
                                (real_add (ck$2) sk) /\
                                real_le (ck$3) (cj$3) /\
                                real_le (real_add (cj$3) sj)
                                (real_add (ck$3) sk) [67]
                            proof
                              assume interval_upperbound k$3 =
                                     real_add (ck$3) sk [68];
                              assume interval_upperbound k$2 =
                                     real_add (ck$2) sk [69];
                              assume interval_lowerbound k$3 = ck$3 [70];
                              assume interval_lowerbound k$2 = ck$2 [71];
                              real_lt (interval_lowerbound v$2) (ck$2) /\
                              real_lt (real_add (ck$2) sk)
                              (interval_upperbound v$2) /\
                              real_lt (interval_lowerbound v$3) (ck$3) /\
                              real_lt (real_add (ck$3) sk)
                              (interval_upperbound v$3) [72]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,61,60,59,58,57,56,63,65,71,70,69,68;
                              real_lt (ck$2) (z'$2) /\
                              real_lt (z'$2) (real_add (ck$2) sk) /\
                              real_lt (ck$3) (z'$3) /\
                              real_lt (z'$3) (real_add (ck$3) sk) [73]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,61,60,59,58,57,56,63,65,71,70,69,68;
                              (real_lt (interval_lowerbound v$2) (ck$2) /\
                               real_lt (real_add (ck$2) sk)
                               (interval_upperbound v$2) /\
                               real_lt (interval_lowerbound v$3) (ck$3) /\
                               real_lt (real_add (ck$3) sk)
                               (interval_upperbound v$3)) /\
                              real_lt (ck$2) (z'$2) /\
                              real_lt (z'$2) (real_add (ck$2) sk) /\
                              real_lt (ck$3) (z'$3) /\
                              real_lt (z'$3) (real_add (ck$3) sk) [74]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,61,60,59,58,57,56,63,65,71,70,69,68,72,73;
                              real_lt (z'$3) (real_add (ck$3) sk)
                              ==> real_lt (ck$3) (z'$3)
                              ==> real_lt (z'$2) (real_add (ck$2) sk)
                              ==> real_lt (ck$2) (z'$2)
                              ==> real_lt (real_add (ck$3) sk)
                                  (interval_upperbound v$3)
                              ==> real_lt (interval_lowerbound v$3)
                                  (ck$3)
                              ==> real_lt (real_add (ck$2) sk)
                                  (interval_upperbound v$2)
                              ==> real_lt (interval_lowerbound v$2)
                                  (ck$2)
                              ==> real_le (ck$2) (cj$2) /\
                                  real_le (real_add (cj$2) sj)
                                  (real_add (ck$2) sk) /\
                                  real_le (ck$3) (cj$3) /\
                                  real_le (real_add (cj$3) sj)
                                  (real_add (ck$3) sk) [75]
                              proof
                                assume real_lt (z'$3)
                                       (real_add (ck$3) sk) [76];
                                assume real_lt (ck$3) (z'$3) [77];
                                assume real_lt (z'$2)
                                       (real_add (ck$2) sk) [78];
                                assume real_lt (ck$2) (z'$2) [79];
                                assume real_lt (real_add (ck$3) sk)
                                       (interval_upperbound v$3) [80];
                                assume real_lt
                                       (interval_lowerbound v$3)
                                       (ck$3) [81];
                                assume real_lt (real_add (ck$2) sk)
                                       (interval_upperbound v$2) [82];
                                assume real_lt
                                       (interval_lowerbound v$2)
                                       (ck$2) [83];
                                (z' IN
                                closed_interval
                                [cj,vector_add cj (sj % vec 1)]) [84]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,61,60,59,58,57,56,63,65,71,70,69,68,83,82,81,80,79,78,77,76;
                                z' IN
                                closed_interval
                                [cj,vector_add cj (sj % vec 1)]
                                ==> real_le (ck$2) (cj$2) /\
                                    real_le (real_add (cj$2) sj)
                                    (real_add (ck$2) sk) /\
                                    real_le (ck$3) (cj$3) /\
                                    real_le (real_add (cj$3) sj)
                                    (real_add (ck$3) sk) [85]
                                proof
                                  assume (z' IN
                                         closed_interval
                                         [cj,vector_add cj (sj % vec 1)]) [86];
                                  (real_le (cj$1) (z'$1) /\
                                   real_le (z'$1) (real_add (cj$1) sj)) /\
                                  (real_le (cj$2) (z'$2) /\
                                   real_le (z'$2) (real_add (cj$2) sj)) /\
                                  real_le (cj$3) (z'$3) /\
                                  real_le (z'$3) (real_add (cj$3) sj)
                                  ==> real_le (cj$2) (z'$2) /\
                                      real_le (z'$2)
                                      (real_add (cj$2) sj) /\
                                      real_le (cj$3) (z'$3) /\
                                      real_le (z'$3)
                                      (real_add (cj$3) sj) [87]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,61,60,59,58,57,56,63,65,71,70,69,68,83,82,81,80,79,78,77,76;
                                  (!i.
                                       1 <= i /\ i <= dimindex (:3)
                                       ==> real_le (cj$i) (z'$i) /\
                                           real_le (z'$i)
                                           (vector_add cj (sj % vec 1)$
                                            i))
                                  ==> real_le (cj$2) (z'$2) /\
                                      real_le (z'$2)
                                      (real_add (cj$2) sj) /\
                                      real_le (cj$3) (z'$3) /\
                                      real_le (z'$3)
                                      (real_add (cj$3) sj) [88]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [DIMINDEX_3;
  FORALL_3;
  VECTOR_ADD_COMPONENT;
  VECTOR_MUL_COMPONENT;
  VEC_COMPONENT;
  REAL_MUL_RID]),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,61,60,59,58,57,56,63,65,71,70,69,68,83,82,81,80,79,78,77,76,87;
                                  real_le (cj$2) (z'$2) /\
                                  real_le (z'$2) (real_add (cj$2) sj) /\
                                  real_le (cj$3) (z'$3) /\
                                  real_le (z'$3) (real_add (cj$3) sj) [89]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [IN_INTERVAL]))),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,61,60,59,58,57,56,63,65,71,70,69,68,83,82,81,80,79,78,77,76,86,88;
                                  real_le (z'$3) (real_add (cj$3) sj)
                                  ==> real_le (cj$3) (z'$3)
                                  ==> real_le (z'$2)
                                      (real_add (cj$2) sj)
                                  ==> real_le (cj$2) (z'$2)
                                  ==> real_le (ck$2) (cj$2) /\
                                      real_le (real_add (cj$2) sj)
                                      (real_add (ck$2) sk) /\
                                      real_le (ck$3) (cj$3) /\
                                      real_le (real_add (cj$3) sj)
                                      (real_add (ck$3) sk) [90]
                                  proof
                                    assume real_le (z'$3)
                                           (real_add (cj$3) sj) [91];
                                    assume real_le (cj$3) (z'$3) [92];
                                    assume real_le (z'$2)
                                           (real_add (cj$2) sj) [93];
                                    assume real_le (cj$2) (z'$2) [94];
                                    FINITE
                                    (IMAGE
                                     (\k'. interval_lowerbound k'$2)
                                    D) [95]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FINITE_IMAGE),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,61,60,59,58,57,56,63,65,71,70,69,68,83,82,81,80,79,78,77,76,86,94,93,92,91,33;
                                    FINITE
                                    (IMAGE
                                     (\k'. interval_upperbound k'$2)
                                    D) [96]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FINITE_IMAGE),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,61,60,59,58,57,56,63,65,71,70,69,68,83,82,81,80,79,78,77,76,86,94,93,92,91,33;
                                    FINITE
                                    (IMAGE
                                     (\k'. interval_lowerbound k'$2)
                                    D) /\
                                    FINITE
                                    (IMAGE
                                     (\k'. interval_upperbound k'$2)
                                    D) [97]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,61,60,59,58,57,56,63,65,71,70,69,68,83,82,81,80,79,78,77,76,86,94,93,92,91,95,96;
                                    FINITE
                                    (IMAGE
                                     (\k'. interval_lowerbound k'$2)
                                     D UNION
                                     IMAGE
                                     (\k'. interval_upperbound k'$2)
                                     D) [98]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FINITE_UNION]),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,61,60,59,58,57,56,63,65,71,70,69,68,83,82,81,80,79,78,77,76,86,94,93,92,91,97;
                                    FINITE
                                    (IMAGE
                                     (\k'. interval_lowerbound k'$3)
                                    D) [99]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FINITE_IMAGE),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,61,60,59,58,57,56,63,65,71,70,69,68,83,82,81,80,79,78,77,76,86,94,93,92,91,33;
                                    FINITE
                                    (IMAGE
                                     (\k'. interval_upperbound k'$3)
                                    D) [100]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FINITE_IMAGE),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,61,60,59,58,57,56,63,65,71,70,69,68,83,82,81,80,79,78,77,76,86,94,93,92,91,33;
                                    FINITE
                                    (IMAGE
                                     (\k'. interval_lowerbound k'$3)
                                    D) /\
                                    FINITE
                                    (IMAGE
                                     (\k'. interval_upperbound k'$3)
                                    D) [101]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,61,60,59,58,57,56,63,65,71,70,69,68,83,82,81,80,79,78,77,76,86,94,93,92,91,99,100;
                                    FINITE
                                    (IMAGE
                                     (\k'. interval_lowerbound k'$3)
                                     D UNION
                                     IMAGE
                                     (\k'. interval_upperbound k'$3)
                                     D) [102]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FINITE_UNION]),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,61,60,59,58,57,56,63,65,71,70,69,68,83,82,81,80,79,78,77,76,86,94,93,92,91,101;
                                    FINITE
                                    (IMAGE
                                     (\k'. interval_lowerbound k'$2)
                                     D UNION
                                     IMAGE
                                     (\k'. interval_upperbound k'$2)
                                     D) /\
                                    FINITE
                                    (IMAGE
                                     (\k'. interval_lowerbound k'$3)
                                     D UNION
                                     IMAGE
                                     (\k'. interval_upperbound k'$3)
                                     D) [103]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,61,60,59,58,57,56,63,65,71,70,69,68,83,82,81,80,79,78,77,76,86,94,93,92,91,98,102;
                                    FINITE
                                    (IMAGE
                                     (\k'. interval_lowerbound k'$3)
                                     D UNION
                                     IMAGE
                                     (\k'. interval_upperbound k'$3)
                                     D)
                                    ==> FINITE
                                        (IMAGE
                                         (\k'.
                                              interval_lowerbound k'$2)
                                         D UNION
                                         IMAGE
                                         (\k'.
                                              interval_upperbound k'$2)
                                         D)
                                    ==> real_le (ck$2) (cj$2) /\
                                        real_le (real_add (cj$2) sj)
                                        (real_add (ck$2) sk) /\
                                        real_le (ck$3) (cj$3) /\
                                        real_le (real_add (cj$3) sj)
                                        (real_add (ck$3) sk) [104]
                                    proof
                                      assume FINITE
                                             (IMAGE
                                              (\k'.
                                                   interval_lowerbound
                                                   k'$
                                                   3)
                                              D UNION
                                              IMAGE
                                              (\k'.
                                                   interval_upperbound
                                                   k'$
                                                   3)
                                              D) [105];
                                      assume FINITE
                                             (IMAGE
                                              (\k'.
                                                   interval_lowerbound
                                                   k'$
                                                   2)
                                              D UNION
                                              IMAGE
                                              (\k'.
                                                   interval_upperbound
                                                   k'$
                                                   2)
                                              D) [106];
                                      pairwise
                                      (\k k'.
                                           ~(interval_length k =
                                             interval_length k'))
                                      D [107]
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [cube_dissection]),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,61,60,59,58,57,56,63,65,71,70,69,68,83,82,81,80,79,78,77,76,86,94,93,92,91,106,105;
                                      pairwise
                                      (\k k'.
                                           ~(interval_length k =
                                             interval_length k'))
                                      D
                                      ==> real_le (ck$2) (cj$2) /\
                                          real_le (real_add (cj$2) sj)
                                          (real_add (ck$2) sk) /\
                                          real_le (ck$3) (cj$3) /\
                                          real_le (real_add (cj$3) sj)
                                          (real_add (ck$3) sk) [108]
                                      proof
                                        assume pairwise
                                               (\k k'.
                                                    ~(interval_length k =
                                                      interval_length
                                                      k'))
                                               D [109];
                                        real_lt (cj$2) (ck$2) ==> F [110]
                                        proof
                                          assume real_lt (cj$2) (ck$2) [111];
                                          !w3.
                                              ~(w3 IN
                                                IMAGE
                                                (\k'.
                                                     interval_lowerbound
                                                     k'$
                                                     3)
                                                D UNION
                                                IMAGE
                                                (\k'.
                                                     interval_upperbound
                                                     k'$
                                                     3)
                                                D)
                                              ==> real_lt w3
                                                  (real_min
                                                   (interval_upperbound
                                                    v$
                                                    3)
                                                  (real_add (cj$3) sj))
                                              ==> real_lt
                                                  (real_max
                                                   (interval_lowerbound
                                                    v$
                                                    3)
                                                  (cj$3))
                                                  w3
                                              ==> real_lt
                                                  (real_max
                                                   (interval_lowerbound
                                                    v$
                                                    3)
                                                  (cj$3))
                                                  (real_min
                                                   (interval_upperbound
                                                    v$
                                                    3)
                                                  (real_add (cj$3) sj))
                                              ==> F [112]
                                          proof
                                            let w3 be real;
                                            assume ~(w3 IN
                                                     IMAGE
                                                     (\k'.
                                                          interval_lowerbound
                                                          k'$
                                                          3)
                                                     D UNION
                                                     IMAGE
                                                     (\k'.
                                                          interval_upperbound
                                                          k'$
                                                          3)
                                                     D) [113];
                                            assume real_lt w3
                                                   (real_min
                                                    (interval_upperbound
                                                     v$
                                                     3)
                                                   (real_add (cj$3) sj)) [114];
                                            assume real_lt
                                                   (real_max
                                                    (interval_lowerbound
                                                     v$
                                                     3)
                                                   (cj$3))
                                                   w3 [115];
                                            assume real_lt
                                                   (real_max
                                                    (interval_lowerbound
                                                     v$
                                                     3)
                                                   (cj$3))
                                                   (real_min
                                                    (interval_upperbound
                                                     v$
                                                     3)
                                                   (real_add (cj$3) sj)) [116];
                                            !w2.
                                                ~(w2 IN
                                                  IMAGE
                                                  (\k'.
                                                       interval_lowerbound
                                                       k'$
                                                       2)
                                                  D UNION
                                                  IMAGE
                                                  (\k'.
                                                       interval_upperbound
                                                       k'$
                                                       2)
                                                  D)
                                                ==> real_lt w2 (ck$2)
                                                ==> real_lt
                                                    (real_max
                                                     (interval_lowerbound
                                                      v$
                                                      2)
                                                    (cj$2))
                                                    w2
                                                ==> real_lt
                                                    (real_max
                                                     (interval_lowerbound
                                                      v$
                                                      2)
                                                    (cj$2))
                                                    (ck$2)
                                                ==> F [117]
                                            proof
                                              let w2 be real;
                                              assume ~(w2 IN
                                                       IMAGE
                                                       (\k'.
                                                            interval_lowerbound
                                                            k'$
                                                            2)
                                                       D UNION
                                                       IMAGE
                                                       (\k'.
                                                            interval_upperbound
                                                            k'$
                                                            2)
                                                       D) [118];
                                              assume real_lt w2 (ck$2) [119];
                                              assume real_lt
                                                     (real_max
                                                      (interval_lowerbound
                                                       v$
                                                       2)
                                                     (cj$2))
                                                     w2 [120];
                                              assume real_lt
                                                     (real_max
                                                      (interval_lowerbound
                                                       v$
                                                       2)
                                                     (cj$2))
                                                     (ck$2) [121];
                                              real_lt
                                              (interval_lowerbound v$2)
                                              w2 /\
                                              real_lt (cj$2) w2 /\
                                              real_lt
                                              (interval_lowerbound v$3)
                                              w3 /\
                                              real_lt (cj$3) w3 /\
                                              real_lt w3
                                              (interval_upperbound v$3) /\
                                              real_lt w3
                                              (real_add (cj$3) sj) /\
                                              real_lt w2
                                              (interval_upperbound v$2) [122]
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,61,60,59,58,57,56,63,65,71,70,69,68,83,82,81,80,79,78,77,76,86,94,93,92,91,106,105,109,111,116,115,114,113,121,120,119,118;
                                              real_lt w2
                                              (interval_upperbound v$2)
                                              ==> real_lt w3
                                                  (real_add (cj$3) sj)
                                              ==> real_lt w3
                                                  (interval_upperbound
                                                   v$
                                                   3)
                                              ==> real_lt (cj$3) w3
                                              ==> real_lt
                                                  (interval_lowerbound
                                                   v$
                                                   3)
                                                  w3
                                              ==> real_lt (cj$2) w2
                                              ==> real_lt
                                                  (interval_lowerbound
                                                   v$
                                                   2)
                                                  w2
                                              ==> F [123]
                                              proof
                                                assume real_lt w2
                                                       (interval_upperbound
                                                        v$
                                                        2) [124];
                                                assume real_lt w3
                                                       (real_add (cj$3)
                                                       sj) [125];
                                                assume real_lt w3
                                                       (interval_upperbound
                                                        v$
                                                        3) [126];
                                                assume real_lt (cj$3)
                                                       w3 [127];
                                                assume real_lt
                                                       (interval_lowerbound
                                                        v$
                                                        3)
                                                       w3 [128];
                                                assume real_lt (cj$2)
                                                       w2 [129];
                                                assume real_lt
                                                       (interval_lowerbound
                                                        v$
                                                        2)
                                                       w2 [130];
                                              qed
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (BOUND_COMMON_TAC),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,61,60,59,58,57,56,63,65,71,70,69,68,83,82,81,80,79,78,77,76,86,94,93,92,91,106,105,109,111,116,115,114,113,121,120,119,118,130,129,128,127,126,125,124;
                                            qed
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "interval_lowerbound (v:real^3->bool) $ 2 < w2 /\\ (cj:real^3)$2 < w2 /\\\n       interval_lowerbound (v:real^3->bool) $ 3 < w3 /\\ cj$3 < w3 /\\\n       w3 < interval_upperbound (v:real^3->bool) $ 3 /\\ w3 < cj$3 + sj /\\\n       w2 < interval_upperbound (v:real^3->bool) $ 2")
  STRIP_ASSUME_TAC),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,61,60,59,58,57,56,63,65,71,70,69,68,83,82,81,80,79,78,77,76,86,94,93,92,91,106,105,109,111,116,115,114,113,121,120,119,118,122,123;
                                          qed
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AVOID_DIM2_TAC
  (parse_term
     "max (interval_lowerbound (v:real^3->bool) $ 2) ((cj:real^3)$2)")
  (parse_term "(ck:real^3)$2")),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,61,60,59,58,57,56,63,65,71,70,69,68,83,82,81,80,79,78,77,76,86,94,93,92,91,106,105,109,111,116,115,114,113,117;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AVOID_DIM3_TAC
  (parse_term
     "max (interval_lowerbound (v:real^3->bool) $ 3) ((cj:real^3)$3)")
  (parse_term
     "min (interval_upperbound (v:real^3->bool) $ 3) ((cj:real^3)$3 + sj)")),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,61,60,59,58,57,56,63,65,71,70,69,68,83,82,81,80,79,78,77,76,86,94,93,92,91,106,105,109,111,112;
                                        ~real_lt (cj$2) (ck$2) [131]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,61,60,59,58,57,56,63,65,71,70,69,68,83,82,81,80,79,78,77,76,86,94,93,92,91,106,105,109,110;
                                        real_le (ck$2) (cj$2) [132]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_NOT_LT]),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,61,60,59,58,57,56,63,65,71,70,69,68,83,82,81,80,79,78,77,76,86,94,93,92,91,106,105,109,131;
                                        real_lt (real_add (ck$2) sk)
                                        (real_add (cj$2) sj)
                                        ==> F [133]
                                        proof
                                          assume real_lt
                                                 (real_add (ck$2) sk)
                                                 (real_add (cj$2) sj) [134];
                                          !w3.
                                              ~(w3 IN
                                                IMAGE
                                                (\k'.
                                                     interval_lowerbound
                                                     k'$
                                                     3)
                                                D UNION
                                                IMAGE
                                                (\k'.
                                                     interval_upperbound
                                                     k'$
                                                     3)
                                                D)
                                              ==> real_lt w3
                                                  (real_min
                                                   (interval_upperbound
                                                    v$
                                                    3)
                                                  (real_add (cj$3) sj))
                                              ==> real_lt
                                                  (real_max
                                                   (interval_lowerbound
                                                    v$
                                                    3)
                                                  (cj$3))
                                                  w3
                                              ==> real_lt
                                                  (real_max
                                                   (interval_lowerbound
                                                    v$
                                                    3)
                                                  (cj$3))
                                                  (real_min
                                                   (interval_upperbound
                                                    v$
                                                    3)
                                                  (real_add (cj$3) sj))
                                              ==> F [135]
                                          proof
                                            let w3 be real;
                                            assume ~(w3 IN
                                                     IMAGE
                                                     (\k'.
                                                          interval_lowerbound
                                                          k'$
                                                          3)
                                                     D UNION
                                                     IMAGE
                                                     (\k'.
                                                          interval_upperbound
                                                          k'$
                                                          3)
                                                     D) [136];
                                            assume real_lt w3
                                                   (real_min
                                                    (interval_upperbound
                                                     v$
                                                     3)
                                                   (real_add (cj$3) sj)) [137];
                                            assume real_lt
                                                   (real_max
                                                    (interval_lowerbound
                                                     v$
                                                     3)
                                                   (cj$3))
                                                   w3 [138];
                                            assume real_lt
                                                   (real_max
                                                    (interval_lowerbound
                                                     v$
                                                     3)
                                                   (cj$3))
                                                   (real_min
                                                    (interval_upperbound
                                                     v$
                                                     3)
                                                   (real_add (cj$3) sj)) [139];
                                            !w2.
                                                ~(w2 IN
                                                  IMAGE
                                                  (\k'.
                                                       interval_lowerbound
                                                       k'$
                                                       2)
                                                  D UNION
                                                  IMAGE
                                                  (\k'.
                                                       interval_upperbound
                                                       k'$
                                                       2)
                                                  D)
                                                ==> real_lt w2
                                                    (real_min
                                                     (interval_upperbound
                                                      v$
                                                      2)
                                                    (real_add (cj$2)
                                                    sj))
                                                ==> real_lt
                                                    (real_add (ck$2)
                                                    sk)
                                                    w2
                                                ==> real_lt
                                                    (real_add (ck$2)
                                                    sk)
                                                    (real_min
                                                     (interval_upperbound
                                                      v$
                                                      2)
                                                    (real_add (cj$2)
                                                    sj))
                                                ==> F [140]
                                            proof
                                              let w2 be real;
                                              assume ~(w2 IN
                                                       IMAGE
                                                       (\k'.
                                                            interval_lowerbound
                                                            k'$
                                                            2)
                                                       D UNION
                                                       IMAGE
                                                       (\k'.
                                                            interval_upperbound
                                                            k'$
                                                            2)
                                                       D) [141];
                                              assume real_lt w2
                                                     (real_min
                                                      (interval_upperbound
                                                       v$
                                                       2)
                                                     (real_add (cj$2)
                                                     sj)) [142];
                                              assume real_lt
                                                     (real_add (ck$2)
                                                     sk)
                                                     w2 [143];
                                              assume real_lt
                                                     (real_add (ck$2)
                                                     sk)
                                                     (real_min
                                                      (interval_upperbound
                                                       v$
                                                       2)
                                                     (real_add (cj$2)
                                                     sj)) [144];
                                              real_lt
                                              (interval_lowerbound v$2)
                                              w2 /\
                                              real_lt w2
                                              (real_add (cj$2) sj) /\
                                              real_lt w2
                                              (interval_upperbound v$2) /\
                                              real_lt
                                              (interval_lowerbound v$3)
                                              w3 /\
                                              real_lt (cj$3) w3 /\
                                              real_lt w3
                                              (interval_upperbound v$3) /\
                                              real_lt w3
                                              (real_add (cj$3) sj) [145]
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,61,60,59,58,57,56,63,65,71,70,69,68,83,82,81,80,79,78,77,76,86,94,93,92,91,106,105,109,134,139,138,137,136,144,143,142,141;
                                              real_lt w3
                                              (real_add (cj$3) sj)
                                              ==> real_lt w3
                                                  (interval_upperbound
                                                   v$
                                                   3)
                                              ==> real_lt (cj$3) w3
                                              ==> real_lt
                                                  (interval_lowerbound
                                                   v$
                                                   3)
                                                  w3
                                              ==> real_lt w2
                                                  (interval_upperbound
                                                   v$
                                                   2)
                                              ==> real_lt w2
                                                  (real_add (cj$2) sj)
                                              ==> real_lt
                                                  (interval_lowerbound
                                                   v$
                                                   2)
                                                  w2
                                              ==> F [146]
                                              proof
                                                assume real_lt w3
                                                       (real_add (cj$3)
                                                       sj) [147];
                                                assume real_lt w3
                                                       (interval_upperbound
                                                        v$
                                                        3) [148];
                                                assume real_lt (cj$3)
                                                       w3 [149];
                                                assume real_lt
                                                       (interval_lowerbound
                                                        v$
                                                        3)
                                                       w3 [150];
                                                assume real_lt w2
                                                       (interval_upperbound
                                                        v$
                                                        2) [151];
                                                assume real_lt w2
                                                       (real_add (cj$2)
                                                       sj) [152];
                                                assume real_lt
                                                       (interval_lowerbound
                                                        v$
                                                        2)
                                                       w2 [153];
                                              qed
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (BOUND_COMMON_TAC),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,61,60,59,58,57,56,63,65,71,70,69,68,83,82,81,80,79,78,77,76,86,94,93,92,91,106,105,109,134,139,138,137,136,144,143,142,141,153,152,151,150,149,148,147;
                                            qed
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "interval_lowerbound (v:real^3->bool) $ 2 < w2 /\\\n       w2 < (cj:real^3)$2 + sj /\\\n       w2 < interval_upperbound (v:real^3->bool) $ 2 /\\\n       interval_lowerbound (v:real^3->bool) $ 3 < w3 /\\ cj$3 < w3 /\\\n       w3 < interval_upperbound (v:real^3->bool) $ 3 /\\ w3 < cj$3 + sj")
  STRIP_ASSUME_TAC),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,61,60,59,58,57,56,63,65,71,70,69,68,83,82,81,80,79,78,77,76,86,94,93,92,91,106,105,109,134,139,138,137,136,144,143,142,141,145,146;
                                          qed
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AVOID_DIM2_TAC (parse_term "(ck:real^3)$2 + sk")
  (parse_term
     "min (interval_upperbound (v:real^3->bool) $ 2) ((cj:real^3)$2 + sj)")),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,61,60,59,58,57,56,63,65,71,70,69,68,83,82,81,80,79,78,77,76,86,94,93,92,91,106,105,109,134,139,138,137,136,140;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AVOID_DIM3_TAC
  (parse_term
     "max (interval_lowerbound (v:real^3->bool) $ 3) ((cj:real^3)$3)")
  (parse_term
     "min (interval_upperbound (v:real^3->bool) $ 3) ((cj:real^3)$3 + sj)")),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,61,60,59,58,57,56,63,65,71,70,69,68,83,82,81,80,79,78,77,76,86,94,93,92,91,106,105,109,134,135;
                                        ~real_lt (real_add (ck$2) sk)
                                         (real_add (cj$2) sj) [154]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,61,60,59,58,57,56,63,65,71,70,69,68,83,82,81,80,79,78,77,76,86,94,93,92,91,106,105,109,133;
                                        real_le (real_add (cj$2) sj)
                                        (real_add (ck$2) sk) [155]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_NOT_LT]),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,61,60,59,58,57,56,63,65,71,70,69,68,83,82,81,80,79,78,77,76,86,94,93,92,91,106,105,109,154;
                                        real_lt (cj$3) (ck$3) ==> F [156]
                                        proof
                                          assume real_lt (cj$3) (ck$3) [157];
                                          !w2.
                                              ~(w2 IN
                                                IMAGE
                                                (\k'.
                                                     interval_lowerbound
                                                     k'$
                                                     2)
                                                D UNION
                                                IMAGE
                                                (\k'.
                                                     interval_upperbound
                                                     k'$
                                                     2)
                                                D)
                                              ==> real_lt w2
                                                  (real_min
                                                   (interval_upperbound
                                                    v$
                                                    2)
                                                  (real_add (cj$2) sj))
                                              ==> real_lt
                                                  (real_max
                                                   (interval_lowerbound
                                                    v$
                                                    2)
                                                  (cj$2))
                                                  w2
                                              ==> real_lt
                                                  (real_max
                                                   (interval_lowerbound
                                                    v$
                                                    2)
                                                  (cj$2))
                                                  (real_min
                                                   (interval_upperbound
                                                    v$
                                                    2)
                                                  (real_add (cj$2) sj))
                                              ==> F [158]
                                          proof
                                            let w2 be real;
                                            assume ~(w2 IN
                                                     IMAGE
                                                     (\k'.
                                                          interval_lowerbound
                                                          k'$
                                                          2)
                                                     D UNION
                                                     IMAGE
                                                     (\k'.
                                                          interval_upperbound
                                                          k'$
                                                          2)
                                                     D) [159];
                                            assume real_lt w2
                                                   (real_min
                                                    (interval_upperbound
                                                     v$
                                                     2)
                                                   (real_add (cj$2) sj)) [160];
                                            assume real_lt
                                                   (real_max
                                                    (interval_lowerbound
                                                     v$
                                                     2)
                                                   (cj$2))
                                                   w2 [161];
                                            assume real_lt
                                                   (real_max
                                                    (interval_lowerbound
                                                     v$
                                                     2)
                                                   (cj$2))
                                                   (real_min
                                                    (interval_upperbound
                                                     v$
                                                     2)
                                                   (real_add (cj$2) sj)) [162];
                                            !w3.
                                                ~(w3 IN
                                                  IMAGE
                                                  (\k'.
                                                       interval_lowerbound
                                                       k'$
                                                       3)
                                                  D UNION
                                                  IMAGE
                                                  (\k'.
                                                       interval_upperbound
                                                       k'$
                                                       3)
                                                  D)
                                                ==> real_lt w3 (ck$3)
                                                ==> real_lt
                                                    (real_max
                                                     (interval_lowerbound
                                                      v$
                                                      3)
                                                    (cj$3))
                                                    w3
                                                ==> real_lt
                                                    (real_max
                                                     (interval_lowerbound
                                                      v$
                                                      3)
                                                    (cj$3))
                                                    (ck$3)
                                                ==> F [163]
                                            proof
                                              let w3 be real;
                                              assume ~(w3 IN
                                                       IMAGE
                                                       (\k'.
                                                            interval_lowerbound
                                                            k'$
                                                            3)
                                                       D UNION
                                                       IMAGE
                                                       (\k'.
                                                            interval_upperbound
                                                            k'$
                                                            3)
                                                       D) [164];
                                              assume real_lt w3 (ck$3) [165];
                                              assume real_lt
                                                     (real_max
                                                      (interval_lowerbound
                                                       v$
                                                       3)
                                                     (cj$3))
                                                     w3 [166];
                                              assume real_lt
                                                     (real_max
                                                      (interval_lowerbound
                                                       v$
                                                       3)
                                                     (cj$3))
                                                     (ck$3) [167];
                                              real_lt
                                              (interval_lowerbound v$2)
                                              w2 /\
                                              real_lt (cj$2) w2 /\
                                              real_lt w2
                                              (interval_upperbound v$2) /\
                                              real_lt w2
                                              (real_add (cj$2) sj) /\
                                              real_lt
                                              (interval_lowerbound v$3)
                                              w3 /\
                                              real_lt (cj$3) w3 /\
                                              real_lt w3
                                              (interval_upperbound v$3) [168]
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,61,60,59,58,57,56,63,65,71,70,69,68,83,82,81,80,79,78,77,76,86,94,93,92,91,106,105,109,157,162,161,160,159,167,166,165,164;
                                              real_lt w3
                                              (interval_upperbound v$3)
                                              ==> real_lt (cj$3) w3
                                              ==> real_lt
                                                  (interval_lowerbound
                                                   v$
                                                   3)
                                                  w3
                                              ==> real_lt w2
                                                  (real_add (cj$2) sj)
                                              ==> real_lt w2
                                                  (interval_upperbound
                                                   v$
                                                   2)
                                              ==> real_lt (cj$2) w2
                                              ==> real_lt
                                                  (interval_lowerbound
                                                   v$
                                                   2)
                                                  w2
                                              ==> F [169]
                                              proof
                                                assume real_lt w3
                                                       (interval_upperbound
                                                        v$
                                                        3) [170];
                                                assume real_lt (cj$3)
                                                       w3 [171];
                                                assume real_lt
                                                       (interval_lowerbound
                                                        v$
                                                        3)
                                                       w3 [172];
                                                assume real_lt w2
                                                       (real_add (cj$2)
                                                       sj) [173];
                                                assume real_lt w2
                                                       (interval_upperbound
                                                        v$
                                                        2) [174];
                                                assume real_lt (cj$2)
                                                       w2 [175];
                                                assume real_lt
                                                       (interval_lowerbound
                                                        v$
                                                        2)
                                                       w2 [176];
                                              qed
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (BOUND_COMMON_TAC),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,61,60,59,58,57,56,63,65,71,70,69,68,83,82,81,80,79,78,77,76,86,94,93,92,91,106,105,109,157,162,161,160,159,167,166,165,164,176,175,174,173,172,171,170;
                                            qed
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "interval_lowerbound (v:real^3->bool) $ 2 < w2 /\\ (cj:real^3)$2 < w2 /\\\n       w2 < interval_upperbound (v:real^3->bool) $ 2 /\\ w2 < cj$2 + sj /\\\n       interval_lowerbound (v:real^3->bool) $ 3 < w3 /\\ cj$3 < w3 /\\\n       w3 < interval_upperbound (v:real^3->bool) $ 3")
  STRIP_ASSUME_TAC),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,61,60,59,58,57,56,63,65,71,70,69,68,83,82,81,80,79,78,77,76,86,94,93,92,91,106,105,109,157,162,161,160,159,167,166,165,164,168,169;
                                          qed
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AVOID_DIM3_TAC
  (parse_term
     "max (interval_lowerbound (v:real^3->bool) $ 3) ((cj:real^3)$3)")
  (parse_term "(ck:real^3)$3")),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,61,60,59,58,57,56,63,65,71,70,69,68,83,82,81,80,79,78,77,76,86,94,93,92,91,106,105,109,157,162,161,160,159,163;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AVOID_DIM2_TAC
  (parse_term
     "max (interval_lowerbound (v:real^3->bool) $ 2) ((cj:real^3)$2)")
  (parse_term
     "min (interval_upperbound (v:real^3->bool) $ 2) ((cj:real^3)$2 + sj)")),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,61,60,59,58,57,56,63,65,71,70,69,68,83,82,81,80,79,78,77,76,86,94,93,92,91,106,105,109,157,158;
                                        ~real_lt (cj$3) (ck$3) [177]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,61,60,59,58,57,56,63,65,71,70,69,68,83,82,81,80,79,78,77,76,86,94,93,92,91,106,105,109,156;
                                        real_le (ck$3) (cj$3) [178]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_NOT_LT]),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,61,60,59,58,57,56,63,65,71,70,69,68,83,82,81,80,79,78,77,76,86,94,93,92,91,106,105,109,177;
                                        real_lt (real_add (ck$3) sk)
                                        (real_add (cj$3) sj)
                                        ==> F [179]
                                        proof
                                          assume real_lt
                                                 (real_add (ck$3) sk)
                                                 (real_add (cj$3) sj) [180];
                                          !w2.
                                              ~(w2 IN
                                                IMAGE
                                                (\k'.
                                                     interval_lowerbound
                                                     k'$
                                                     2)
                                                D UNION
                                                IMAGE
                                                (\k'.
                                                     interval_upperbound
                                                     k'$
                                                     2)
                                                D)
                                              ==> real_lt w2
                                                  (real_min
                                                   (interval_upperbound
                                                    v$
                                                    2)
                                                  (real_add (cj$2) sj))
                                              ==> real_lt
                                                  (real_max
                                                   (interval_lowerbound
                                                    v$
                                                    2)
                                                  (cj$2))
                                                  w2
                                              ==> real_lt
                                                  (real_max
                                                   (interval_lowerbound
                                                    v$
                                                    2)
                                                  (cj$2))
                                                  (real_min
                                                   (interval_upperbound
                                                    v$
                                                    2)
                                                  (real_add (cj$2) sj))
                                              ==> F [181]
                                          proof
                                            let w2 be real;
                                            assume ~(w2 IN
                                                     IMAGE
                                                     (\k'.
                                                          interval_lowerbound
                                                          k'$
                                                          2)
                                                     D UNION
                                                     IMAGE
                                                     (\k'.
                                                          interval_upperbound
                                                          k'$
                                                          2)
                                                     D) [182];
                                            assume real_lt w2
                                                   (real_min
                                                    (interval_upperbound
                                                     v$
                                                     2)
                                                   (real_add (cj$2) sj)) [183];
                                            assume real_lt
                                                   (real_max
                                                    (interval_lowerbound
                                                     v$
                                                     2)
                                                   (cj$2))
                                                   w2 [184];
                                            assume real_lt
                                                   (real_max
                                                    (interval_lowerbound
                                                     v$
                                                     2)
                                                   (cj$2))
                                                   (real_min
                                                    (interval_upperbound
                                                     v$
                                                     2)
                                                   (real_add (cj$2) sj)) [185];
                                            !w3.
                                                ~(w3 IN
                                                  IMAGE
                                                  (\k'.
                                                       interval_lowerbound
                                                       k'$
                                                       3)
                                                  D UNION
                                                  IMAGE
                                                  (\k'.
                                                       interval_upperbound
                                                       k'$
                                                       3)
                                                  D)
                                                ==> real_lt w3
                                                    (real_min
                                                     (interval_upperbound
                                                      v$
                                                      3)
                                                    (real_add (cj$3)
                                                    sj))
                                                ==> real_lt
                                                    (real_add (ck$3)
                                                    sk)
                                                    w3
                                                ==> real_lt
                                                    (real_add (ck$3)
                                                    sk)
                                                    (real_min
                                                     (interval_upperbound
                                                      v$
                                                      3)
                                                    (real_add (cj$3)
                                                    sj))
                                                ==> F [186]
                                            proof
                                              let w3 be real;
                                              assume ~(w3 IN
                                                       IMAGE
                                                       (\k'.
                                                            interval_lowerbound
                                                            k'$
                                                            3)
                                                       D UNION
                                                       IMAGE
                                                       (\k'.
                                                            interval_upperbound
                                                            k'$
                                                            3)
                                                       D) [187];
                                              assume real_lt w3
                                                     (real_min
                                                      (interval_upperbound
                                                       v$
                                                       3)
                                                     (real_add (cj$3)
                                                     sj)) [188];
                                              assume real_lt
                                                     (real_add (ck$3)
                                                     sk)
                                                     w3 [189];
                                              assume real_lt
                                                     (real_add (ck$3)
                                                     sk)
                                                     (real_min
                                                      (interval_upperbound
                                                       v$
                                                       3)
                                                     (real_add (cj$3)
                                                     sj)) [190];
                                              real_lt
                                              (interval_lowerbound v$2)
                                              w2 /\
                                              real_lt (cj$2) w2 /\
                                              real_lt w2
                                              (interval_upperbound v$2) /\
                                              real_lt w2
                                              (real_add (cj$2) sj) /\
                                              real_lt
                                              (interval_lowerbound v$3)
                                              w3 /\
                                              real_lt w3
                                              (real_add (cj$3) sj) /\
                                              real_lt w3
                                              (interval_upperbound v$3) [191]
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,61,60,59,58,57,56,63,65,71,70,69,68,83,82,81,80,79,78,77,76,86,94,93,92,91,106,105,109,180,185,184,183,182,190,189,188,187;
                                              real_lt w3
                                              (interval_upperbound v$3)
                                              ==> real_lt w3
                                                  (real_add (cj$3) sj)
                                              ==> real_lt
                                                  (interval_lowerbound
                                                   v$
                                                   3)
                                                  w3
                                              ==> real_lt w2
                                                  (real_add (cj$2) sj)
                                              ==> real_lt w2
                                                  (interval_upperbound
                                                   v$
                                                   2)
                                              ==> real_lt (cj$2) w2
                                              ==> real_lt
                                                  (interval_lowerbound
                                                   v$
                                                   2)
                                                  w2
                                              ==> F [192]
                                              proof
                                                assume real_lt w3
                                                       (interval_upperbound
                                                        v$
                                                        3) [193];
                                                assume real_lt w3
                                                       (real_add (cj$3)
                                                       sj) [194];
                                                assume real_lt
                                                       (interval_lowerbound
                                                        v$
                                                        3)
                                                       w3 [195];
                                                assume real_lt w2
                                                       (real_add (cj$2)
                                                       sj) [196];
                                                assume real_lt w2
                                                       (interval_upperbound
                                                        v$
                                                        2) [197];
                                                assume real_lt (cj$2)
                                                       w2 [198];
                                                assume real_lt
                                                       (interval_lowerbound
                                                        v$
                                                        2)
                                                       w2 [199];
                                              qed
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (BOUND_COMMON_TAC),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,61,60,59,58,57,56,63,65,71,70,69,68,83,82,81,80,79,78,77,76,86,94,93,92,91,106,105,109,180,185,184,183,182,190,189,188,187,199,198,197,196,195,194,193;
                                            qed
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "interval_lowerbound (v:real^3->bool) $ 2 < w2 /\\ (cj:real^3)$2 < w2 /\\\n       w2 < interval_upperbound (v:real^3->bool) $ 2 /\\ w2 < cj$2 + sj /\\\n       interval_lowerbound (v:real^3->bool) $ 3 < w3 /\\\n       w3 < (cj:real^3)$3 + sj /\\\n       w3 < interval_upperbound (v:real^3->bool) $ 3")
  STRIP_ASSUME_TAC),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,61,60,59,58,57,56,63,65,71,70,69,68,83,82,81,80,79,78,77,76,86,94,93,92,91,106,105,109,180,185,184,183,182,190,189,188,187,191,192;
                                          qed
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AVOID_DIM3_TAC (parse_term "(ck:real^3)$3 + sk")
  (parse_term
     "min (interval_upperbound (v:real^3->bool) $ 3) ((cj:real^3)$3 + sj)")),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,61,60,59,58,57,56,63,65,71,70,69,68,83,82,81,80,79,78,77,76,86,94,93,92,91,106,105,109,180,185,184,183,182,186;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AVOID_DIM2_TAC
  (parse_term
     "max (interval_lowerbound (v:real^3->bool) $ 2) ((cj:real^3)$2)")
  (parse_term
     "min (interval_upperbound (v:real^3->bool) $ 2) ((cj:real^3)$2 + sj)")),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,61,60,59,58,57,56,63,65,71,70,69,68,83,82,81,80,79,78,77,76,86,94,93,92,91,106,105,109,180,181;
                                        ~real_lt (real_add (ck$3) sk)
                                         (real_add (cj$3) sj) [200]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,61,60,59,58,57,56,63,65,71,70,69,68,83,82,81,80,79,78,77,76,86,94,93,92,91,106,105,109,179;
                                        real_le (real_add (cj$3) sj)
                                        (real_add (ck$3) sk) [201]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_NOT_LT]),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,61,60,59,58,57,56,63,65,71,70,69,68,83,82,81,80,79,78,77,76,86,94,93,92,91,106,105,109,200;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 4 (REPEAT CONJ_TAC),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,61,60,59,58,57,56,63,65,71,70,69,68,83,82,81,80,79,78,77,76,86,94,93,92,91,106,105,109,132,155,178,201;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "pairwise (\\k:real^3->bool k'. ~(interval_length k = interval_length k')) D")
  ASSUME_TAC),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,61,60,59,58,57,56,63,65,71,70,69,68,83,82,81,80,79,78,77,76,86,94,93,92,91,106,105,107,108;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "FINITE(IMAGE (\\k':real^3->bool. interval_lowerbound k' $ 2) D UNION\n            IMAGE (\\k':real^3->bool. interval_upperbound k' $ 2) D) /\\\n     FINITE(IMAGE (\\k':real^3->bool. interval_lowerbound k' $ 3) D UNION\n            IMAGE (\\k':real^3->bool. interval_upperbound k' $ 3) D)")
  STRIP_ASSUME_TAC),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,61,60,59,58,57,56,63,65,71,70,69,68,83,82,81,80,79,78,77,76,86,94,93,92,91,103,104;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(cj:real^3)$2 <= (z':real^3)$2 /\\ z'$2 <= cj$2 + sj /\\\n     cj$3 <= z'$3 /\\ z'$3 <= cj$3 + sj")
  STRIP_ASSUME_TAC),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,61,60,59,58,57,56,63,65,71,70,69,68,83,82,81,80,79,78,77,76,86,89,90;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "(z':real^3) IN interval[cj:real^3, cj + sj % vec 1]")
  ASSUME_TAC),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,61,60,59,58,57,56,63,65,71,70,69,68,83,82,81,80,79,78,77,76,84,85;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(interval_lowerbound (v:real^3->bool) $ 2 < (ck:real^3)$2 /\\\n     ck$2 + sk < interval_upperbound (v:real^3->bool) $ 2 /\\\n     interval_lowerbound (v:real^3->bool) $ 3 < ck$3 /\\\n     ck$3 + sk < interval_upperbound (v:real^3->bool) $ 3) /\\\n     (ck$2 < (z':real^3)$2 /\\ z'$2 < ck$2 + sk /\\\n      ck$3 < z'$3 /\\ z'$3 < ck$3 + sk)")
  STRIP_ASSUME_TAC),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,61,60,59,58,57,56,63,65,71,70,69,68,74,75;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "interval_lowerbound (k:real^3->bool) $ 2 = (ck:real^3)$2 /\\\n     interval_lowerbound k $ 3 = ck$3 /\\\n     interval_upperbound k $ 2 = ck$2 + sk /\\\n     interval_upperbound k $ 3 = ck$3 + sk")
  STRIP_ASSUME_TAC),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,61,60,59,58,57,56,63,65,66,67;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MESON_ASSUME_TAC []
  (parse_term "(ck:real^3)$1 = interval_upperbound (v:real^3->bool) $ 1")),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,61,60,59,58,57,56,63,64;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MESON_ASSUME_TAC [] (parse_term "(cj:real^3)$1 = (ck:real^3)$1 + sk")),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,61,60,59,58,57,56,62;
                      real_le (ck$2) (cj$2) /\
                      real_le (real_add (cj$2) sj) (real_add (ck$2) sk) /\
                      real_le (ck$3) (cj$3) /\
                      real_le (real_add (cj$3) sj) (real_add (ck$3) sk) [202]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(ck + sk % vec 1:real^3)$1 = ck$1 + sk /\\\n     (ck + sk % vec 1:real^3)$2 = ck$2 + sk /\\\n     (ck + sk % vec 1:real^3)$3 = ck$3 + sk /\\\n     (cj + sj % vec 1:real^3)$1 = cj$1 + sj /\\\n     (cj + sj % vec 1:real^3)$2 = cj$2 + sj /\\\n     (cj + sj % vec 1:real^3)$3 = cj$3 + sj")
  STRIP_ASSUME_TAC),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,54,55;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; VEC_COMPONENT; REAL_MUL_RID]),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,53,52,51,50,202;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(interval_lowerbound k = (ck:real^3) /\\\n      interval_upperbound k = ck + sk % vec 1:real^3) /\\\n     (interval_lowerbound j = (cj:real^3) /\\\n      interval_upperbound j = cj + sj % vec 1:real^3)")
  STRIP_ASSUME_TAC),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,45,44,48,49;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "?cj:real^3 sj. &0 < sj /\\ j = interval[cj, cj + sj % vec 1]")
  STRIP_ASSUME_TAC),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,41,40,42,43;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "?ck:real^3 sk. &0 < sk /\\ k = interval[ck, ck + sk % vec 1]")
  STRIP_ASSUME_TAC),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,37,38,39;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MESON_ASSUME_TAC [cube_dissection] (parse_term "cube(j:real^3->bool)")),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,35,36;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MESON_ASSUME_TAC [cube_dissection] (parse_term "cube(k:real^3->bool)")),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,33,34;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MESON_ASSUME_TAC [division_of] (parse_term "FINITE(D:(real^3->bool)->bool)")),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,31,32;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MESON_ASSUME_TAC [cube_dissection]
  (parse_term "(D:(real^3->bool)->bool) division_of UNIONS D")),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,29,28,27,26,30;
      real_lt (interval_lowerbound v$2) (interval_lowerbound k$2) /\
      real_lt (interval_upperbound k$2) (interval_upperbound v$2) /\
      real_lt (interval_lowerbound v$3) (interval_lowerbound k$3) /\
      real_lt (interval_upperbound k$3) (interval_upperbound v$3)
      ==> real_le (interval_lowerbound k$2) (interval_lowerbound j$2) /\
          real_le (interval_upperbound j$2) (interval_upperbound k$2) /\
          real_le (interval_lowerbound k$3) (interval_lowerbound j$3) /\
          real_le (interval_upperbound j$3) (interval_upperbound k$3) [203]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,25;
      (real_lt (real_of_num 0) d /\
       cube_dissection D /\
       UNIONS D = closed_interval [a,vector_add a (d % vec 1)] /\
       valley D v /\
       k IN D /\
       interval_lowerbound k$1 = interval_upperbound v$1 /\
       (?z.
            z IN k /\
            real_lt (interval_lowerbound v$2) (z$2) /\
            real_lt (z$2) (interval_upperbound v$2) /\
            real_lt (interval_lowerbound v$3) (z$3) /\
            real_lt (z$3) (interval_upperbound v$3)) /\
       (!j'.
            j' IN D /\
            ~(j' = k) /\
            interval_lowerbound j'$1 = interval_upperbound v$1 /\
            (?z.
                 z IN j' /\
                 real_lt (interval_lowerbound v$2) (z$2) /\
                 real_lt (z$2) (interval_upperbound v$2) /\
                 real_lt (interval_lowerbound v$3) (z$3) /\
                 real_lt (z$3) (interval_upperbound v$3))
            ==> real_lt (interval_length k) (interval_length j'))
       ==> real_lt (interval_lowerbound v$2) (interval_lowerbound k$2) /\
           real_lt (interval_upperbound k$2) (interval_upperbound v$2) /\
           real_lt (interval_lowerbound v$3) (interval_lowerbound k$3) /\
           real_lt (interval_upperbound k$3) (interval_upperbound v$3))
      ==> real_le (interval_lowerbound k$2) (interval_lowerbound j$2) /\
          real_le (interval_upperbound j$2) (interval_upperbound k$2) /\
          real_le (interval_lowerbound k$3) (interval_lowerbound j$3) /\
          real_le (interval_upperbound j$3) (interval_upperbound k$3) [204]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,24,203;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "D:(real^3->bool)->bool";
     parse_term "a:real^3";
     parse_term "d:real";
     parse_term "v:real^3->bool";
     parse_term "k:real^3->bool"] VALLEY_FACE_INTERIOR)),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,204;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* The smallest face cube has a neighbor: there must be another cube on v's face
   that is distinct from k and also overlaps v's interior in dims 2,3 *)

let VALLEY_FACE_EXISTS_ANOTHER = Miz3_inline.prove
 (`!D (a:real^3) d (v:real^3->bool) (k:real^3->bool).
     &0 < d /\
     cube_dissection D /\
     UNIONS D = interval[a, a + d % vec 1] /\
     valley D v /\
     k IN D /\
     interval_lowerbound k $ 1 = interval_upperbound (v:real^3->bool) $ 1 /\
     (?z. z IN k /\
          interval_lowerbound (v:real^3->bool) $ 2 < z$2 /\
          z$2 < interval_upperbound (v:real^3->bool) $ 2 /\
          interval_lowerbound (v:real^3->bool) $ 3 < z$3 /\
          z$3 < interval_upperbound (v:real^3->bool) $ 3) /\
     (!j'. j' IN D /\ ~(j' = k) /\
           interval_lowerbound j' $ 1 = interval_upperbound (v:real^3->bool) $ 1 /\
           (?z. z IN j' /\
                interval_lowerbound (v:real^3->bool) $ 2 < z$2 /\
                z$2 < interval_upperbound (v:real^3->bool) $ 2 /\
                interval_lowerbound (v:real^3->bool) $ 3 < z$3 /\
                z$3 < interval_upperbound (v:real^3->bool) $ 3)
           ==> interval_length k < interval_length j')
     ==> ?j0. j0 IN D /\ ~(j0 = k) /\
              interval_lowerbound j0 $ 1 = interval_upperbound (v:real^3->bool) $ 1 /\
              (?z'. z' IN j0 /\
                    interval_lowerbound (v:real^3->bool) $ 2 < z'$2 /\
                    z'$2 < interval_upperbound (v:real^3->bool) $ 2 /\
                    interval_lowerbound (v:real^3->bool) $ 3 < z'$3 /\
                    z'$3 < interval_upperbound (v:real^3->bool) $ 3)`,
  ("@binding:100/cubedissection.ml:1242:4:VALLEY_FACE_EXISTS_ANOTHER:0", {miz|!D a d v k. (&0 < d /\
cube_dissection D /\
UNIONS D = interval [a,a + d % vec 1] /\
valley D v /\
k IN D /\
interval_lowerbound k$1 = interval_upperbound v$1 /\
(exists z.
     z IN k /\
     interval_lowerbound v$2 < z$2 /\
     z$2 < interval_upperbound v$2 /\
     interval_lowerbound v$3 < z$3 /\
     z$3 < interval_upperbound v$3) /\
(forall j'.
     j' IN D /\
     ~(j' = k) /\
     interval_lowerbound j'$1 = interval_upperbound v$1 /\
     (exists z.
          z IN j' /\
          interval_lowerbound v$2 < z$2 /\
          z$2 < interval_upperbound v$2 /\
          interval_lowerbound v$3 < z$3 /\
          z$3 < interval_upperbound v$3)
     ==> interval_length k < interval_length j')
==> (exists j0.
         j0 IN D /\
         ~(j0 = k) /\
         interval_lowerbound j0$1 = interval_upperbound v$1 /\
         (exists z'.
              z' IN j0 /\
              interval_lowerbound v$2 < z'$2 /\
              z'$2 < interval_upperbound v$2 /\
              interval_lowerbound v$3 < z'$3 /\
              z'$3 < interval_upperbound v$3)))
proof
  let D be (real^3->bool)->bool;
  let a be real^3;
  let d be real;
  let v k be real^3->bool;
  now [sufficient]
    let z be real^3;
    assume &0 < d [hyp];
    assume cube_dissection D [hyp2];
    assume (UNIONS D = interval [a,a + d % vec 1]) [hyp3];
    assume valley D v [hyp4];
    assume k IN D [hyp5];
    assume interval_lowerbound k$1 = interval_upperbound v$1 [hyp6];
    assume z IN k [hyp7];
    assume interval_lowerbound v$2 < z$2 [hyp8];
    assume z$2 < interval_upperbound v$2 [hyp9];
    assume interval_lowerbound v$3 < z$3 [hyp10];
    assume z$3 < interval_upperbound v$3 [hyp11];
    assume forall j'.
        j' IN D /\
        ~(j' = k) /\
        interval_lowerbound j'$1 = interval_upperbound v$1 /\
        (exists z.
             z IN j' /\
             interval_lowerbound v$2 < z$2 /\
             z$2 < interval_upperbound v$2 /\
             interval_lowerbound v$3 < z$3 /\
             z$3 < interval_upperbound v$3)
        ==> interval_length k < interval_length j' [hyp12];
    thus exists j0.
        j0 IN D /\
        ~(j0 = k) /\
        interval_lowerbound j0$1 = interval_upperbound v$1 /\
        (exists z'.
             z' IN j0 /\
             interval_lowerbound v$2 < z'$2 /\
             z'$2 < interval_upperbound v$2 /\
             interval_lowerbound v$3 < z'$3 /\
             z'$3 < interval_upperbound v$3)
    proof
      interval_lowerbound v$2 < interval_lowerbound k$2 /\
      interval_upperbound k$2 < interval_upperbound v$2 /\
      interval_lowerbound v$3 < interval_lowerbound k$3 /\
      interval_upperbound k$3 < interval_upperbound v$3 [first]
      proof
        (&0 < d /\
         cube_dissection D /\
         UNIONS D = interval [a,a + d % vec 1] /\
         valley D v /\
         k IN D /\
         interval_lowerbound k$1 = interval_upperbound v$1 /\
         (exists z.
              z IN k /\
              interval_lowerbound v$2 < z$2 /\
              z$2 < interval_upperbound v$2 /\
              interval_lowerbound v$3 < z$3 /\
              z$3 < interval_upperbound v$3) /\
         (forall j'.
              j' IN D /\
              ~(j' = k) /\
              interval_lowerbound j'$1 = interval_upperbound v$1 /\
              (exists z.
                   z IN j' /\
                   interval_lowerbound v$2 < z$2 /\
                   z$2 < interval_upperbound v$2 /\
                   interval_lowerbound v$3 < z$3 /\
                   z$3 < interval_upperbound v$3)
              ==> interval_length k < interval_length j')
         ==> interval_lowerbound v$2 < interval_lowerbound k$2 /\
             interval_upperbound k$2 < interval_upperbound v$2 /\
             interval_lowerbound v$3 < interval_lowerbound k$3 /\
             interval_upperbound k$3 < interval_upperbound v$3)
        ==> interval_lowerbound v$2 < interval_lowerbound k$2 /\
            interval_upperbound k$2 < interval_upperbound v$2 /\
            interval_lowerbound v$3 < interval_lowerbound k$3 /\
            interval_upperbound k$3 < interval_upperbound v$3 [sufficient2] by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC []), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, hyp11, hyp12;
      qed by MP_TAC
        (ISPECL
           [`D:(real^3->bool)->bool`;
           `a:real^3`;
           `d:real`;
           `v:real^3->bool`;
           `k:real^3->bool`] VALLEY_FACE_INTERIOR), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, hyp11, hyp12, sufficient2;
      now [second]
        assume interval_lowerbound v$2 < interval_lowerbound k$2 [hyp13];
        assume interval_upperbound k$2 < interval_upperbound v$2 [hyp14];
        assume interval_lowerbound v$3 < interval_lowerbound k$3 [hyp15];
        assume interval_upperbound k$3 < interval_upperbound v$3 [hyp16];
        thus exists j0.
            j0 IN D /\
            ~(j0 = k) /\
            interval_lowerbound j0$1 = interval_upperbound v$1 /\
            (exists z'.
                 z' IN j0 /\
                 interval_lowerbound v$2 < z'$2 /\
                 z'$2 < interval_upperbound v$2 /\
                 interval_lowerbound v$3 < z'$3 /\
                 z'$3 < interval_upperbound v$3)
        proof
          (exists ck sk. &0 < sk /\ k = interval [ck,ck + sk % vec 1]) [first2] by ASM_MESON_TAC [cube_dissection; cube], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16;
          now [second2]
            let ck be real^3;
            let sk be real;
            assume &0 < sk [hyp17];
            assume (k = interval [ck,ck + sk % vec 1]) [hyp18];
            thus exists j0.
                j0 IN D /\
                ~(j0 = k) /\
                interval_lowerbound j0$1 = interval_upperbound v$1 /\
                (exists z'.
                     z' IN j0 /\
                     interval_lowerbound v$2 < z'$2 /\
                     z'$2 < interval_upperbound v$2 /\
                     interval_lowerbound v$3 < z'$3 /\
                     z'$3 < interval_upperbound v$3)
            proof
              interval_lowerbound k = ck /\ interval_upperbound k = ck + sk % vec 1 [first3] by CUBE_BOUNDS_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, hyp17, hyp18;
              now [second3]
                assume interval_lowerbound k = ck [hyp19];
                assume interval_upperbound k = ck + sk % vec 1 [hyp20];
                thus exists j0.
                    j0 IN D /\
                    ~(j0 = k) /\
                    interval_lowerbound j0$1 = interval_upperbound v$1 /\
                    (exists z'.
                         z' IN j0 /\
                         interval_lowerbound v$2 < z'$2 /\
                         z'$2 < interval_upperbound v$2 /\
                         interval_lowerbound v$3 < z'$3 /\
                         z'$3 < interval_upperbound v$3)
                proof
                  now [sufficient3]
                    let zw be real^3;
                    assume vector
                    [interval_upperbound v$1; (interval_lowerbound v$2 + ck$2) / &2;
                     (interval_lowerbound v$3 + ck$3) / &2] =
                    zw [hyp21];
                    thus exists j0.
                        j0 IN D /\
                        ~(j0 = k) /\
                        interval_lowerbound j0$1 = interval_upperbound v$1 /\
                        (exists z'.
                             z' IN j0 /\
                             interval_lowerbound v$2 < z'$2 /\
                             z'$2 < interval_upperbound v$2 /\
                             interval_lowerbound v$3 < z'$3 /\
                             z'$3 < interval_upperbound v$3)
                    proof
                      ~(zw IN k) [fact]
                      proof
                        interval_lowerbound v$2 < interval_lowerbound k$2
                        ==> ~((ck$1 <= interval_upperbound v$1 /\
                               interval_upperbound v$1 <= ck$1 + sk) /\
                              (ck$2 <= (interval_lowerbound v$2 + ck$2) / &2 /\
                               (interval_lowerbound v$2 + ck$2) / &2 <= ck$2 + sk) /\
                              ck$3 <= (interval_lowerbound v$3 + ck$3) / &2 /\
                              (interval_lowerbound v$3 + ck$3) / &2 <= ck$3 + sk) [sufficient14] by (ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, hyp11, hyp12, hyp14, hyp15, hyp16, hyp17, hyp18, hyp19, hyp20, hyp21;
                        ~((ck$1 <= interval_upperbound v$1 /\
                           interval_upperbound v$1 <= ck$1 + sk) /\
                          (ck$2 <= (interval_lowerbound v$2 + ck$2) / &2 /\
                           (interval_lowerbound v$2 + ck$2) / &2 <= ck$2 + sk) /\
                          ck$3 <= (interval_lowerbound v$3 + ck$3) / &2 /\
                          (interval_lowerbound v$3 + ck$3) / &2 <= ck$3 + sk) [sufficient13] by MATCH_MP_TAC, sufficient14, hyp13;
                        ~((ck$1 <=
                           (vector :(real)list->real^3)
                           [interval_upperbound v$1; (interval_lowerbound v$2 + ck$2) / &2;
                            (interval_lowerbound v$3 + ck$3) / &2]$
                           1 /\
                           (vector :(real)list->real^3)
                           [interval_upperbound v$1; (interval_lowerbound v$2 + ck$2) / &2;
                            (interval_lowerbound v$3 + ck$3) / &2]$
                           1 <=
                           ck$1 + sk) /\
                          (ck$2 <=
                           (vector :(real)list->real^3)
                           [interval_upperbound v$1; (interval_lowerbound v$2 + ck$2) / &2;
                            (interval_lowerbound v$3 + ck$3) / &2]$
                           2 /\
                           (vector :(real)list->real^3)
                           [interval_upperbound v$1; (interval_lowerbound v$2 + ck$2) / &2;
                            (interval_lowerbound v$3 + ck$3) / &2]$
                           2 <=
                           ck$2 + sk) /\
                          ck$3 <=
                          (vector :(real)list->real^3)
                          [interval_upperbound v$1; (interval_lowerbound v$2 + ck$2) / &2;
                           (interval_lowerbound v$3 + ck$3) / &2]$
                          3 /\
                          (vector :(real)list->real^3)
                          [interval_upperbound v$1; (interval_lowerbound v$2 + ck$2) / &2;
                           (interval_lowerbound v$3 + ck$3) / &2]$
                          3 <=
                          ck$3 + sk) [sufficient12] by REWRITE_TAC [VECTOR_3], sufficient13;
                        ~((ck$1 <= zw$1 /\ zw$1 <= ck$1 + sk) /\
                          (ck$2 <= zw$2 /\ zw$2 <= ck$2 + sk) /\
                          ck$3 <= zw$3 /\
                          zw$3 <= ck$3 + sk) [sufficient11] by EXPAND_TAC "zw", hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, hyp17, hyp18, hyp19, hyp20, hyp21, sufficient12;
                        ~(zw IN interval [ck,ck + sk % vec 1]) [sufficient10] by SIMP_TAC
                          [IN_INTERVAL;
                          DIMINDEX_3;
                          FORALL_3;
                          VECTOR_ADD_COMPONENT;
                          VECTOR_MUL_COMPONENT;
                          VEC_COMPONENT;
                          REAL_MUL_RID], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, hyp17, hyp18, hyp19, hyp20, hyp21, sufficient11;
                      qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, hyp17, hyp18, hyp19, hyp20, hyp21, sufficient10;
                      zw$1 = interval_upperbound v$1 /\
                      interval_lowerbound v$2 < zw$2 /\
                      zw$2 < interval_upperbound v$2 /\
                      interval_lowerbound v$3 < zw$3 /\
                      zw$3 < interval_upperbound v$3 [first4]
                      proof
                        interval_lowerbound v$2 < ck$2
                        ==> ck$2 + sk * (vec :num->real^3) 1$2 < interval_upperbound v$2
                        ==> interval_lowerbound v$3 < ck$3
                        ==> ck$3 + sk * (vec :num->real^3) 1$3 < interval_upperbound v$3
                        ==> &0 < sk
                        ==> interval_lowerbound v$2 < (interval_lowerbound v$2 + ck$2) / &2 /\
                            (interval_lowerbound v$2 + ck$2) / &2 < interval_upperbound v$2 /\
                            interval_lowerbound v$3 < (interval_lowerbound v$3 + ck$3) / &2 /\
                            (interval_lowerbound v$3 + ck$3) / &2 < interval_upperbound v$3 [sufficient7] by (SIMP_TAC [VEC_COMPONENT; DIMINDEX_3; ARITH; REAL_MUL_RID] THEN REAL_ARITH_TAC), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, hyp11, hyp12, hyp18, hyp19, hyp20, hyp21, fact;
                        interval_lowerbound v$2 < interval_lowerbound k$2
                        ==> interval_upperbound k$2 < interval_upperbound v$2
                        ==> interval_lowerbound v$3 < interval_lowerbound k$3
                        ==> interval_upperbound k$3 < interval_upperbound v$3
                        ==> &0 < sk
                        ==> interval_lowerbound v$2 < (interval_lowerbound v$2 + ck$2) / &2 /\
                            (interval_lowerbound v$2 + ck$2) / &2 < interval_upperbound v$2 /\
                            interval_lowerbound v$3 < (interval_lowerbound v$3 + ck$3) / &2 /\
                            (interval_lowerbound v$3 + ck$3) / &2 < interval_upperbound v$3 [sufficient6] by ASM_REWRITE_TAC [VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, hyp11, hyp12, hyp18, hyp19, hyp20, hyp21, fact, sufficient7;
                        interval_lowerbound v$2 < (interval_lowerbound v$2 + ck$2) / &2 /\
                        (interval_lowerbound v$2 + ck$2) / &2 < interval_upperbound v$2 /\
                        interval_lowerbound v$3 < (interval_lowerbound v$3 + ck$3) / &2 /\
                        (interval_lowerbound v$3 + ck$3) / &2 < interval_upperbound v$3 [sufficient5] by MAP_EVERY UNDISCH_TAC
                          [`&0 < sk`;
                          `interval_upperbound (k:real^3->bool) $ 3 <
                                interval_upperbound (v:real^3->bool) $ 3`;
                          `interval_lowerbound (v:real^3->bool) $ 3 <
                                interval_lowerbound (k:real^3->bool) $ 3`;
                          `interval_upperbound (k:real^3->bool) $ 2 <
                                interval_upperbound (v:real^3->bool) $ 2`;
                          `interval_lowerbound (v:real^3->bool) $ 2 <
                                interval_lowerbound (k:real^3->bool) $ 2`], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, hyp17, hyp18, hyp19, hyp20, hyp21, fact, sufficient6;
                        (vector :(real)list->real^3)
                        [interval_upperbound v$1; (interval_lowerbound v$2 + ck$2) / &2;
                         (interval_lowerbound v$3 + ck$3) / &2]$
                        1 =
                        interval_upperbound v$1 /\
                        interval_lowerbound v$2 <
                        (vector :(real)list->real^3)
                        [interval_upperbound v$1; (interval_lowerbound v$2 + ck$2) / &2;
                         (interval_lowerbound v$3 + ck$3) / &2]$
                        2 /\
                        (vector :(real)list->real^3)
                        [interval_upperbound v$1; (interval_lowerbound v$2 + ck$2) / &2;
                         (interval_lowerbound v$3 + ck$3) / &2]$
                        2 <
                        interval_upperbound v$2 /\
                        interval_lowerbound v$3 <
                        (vector :(real)list->real^3)
                        [interval_upperbound v$1; (interval_lowerbound v$2 + ck$2) / &2;
                         (interval_lowerbound v$3 + ck$3) / &2]$
                        3 /\
                        (vector :(real)list->real^3)
                        [interval_upperbound v$1; (interval_lowerbound v$2 + ck$2) / &2;
                         (interval_lowerbound v$3 + ck$3) / &2]$
                        3 <
                        interval_upperbound v$3 [sufficient4] by REWRITE_TAC [VECTOR_3], sufficient5;
                      qed by EXPAND_TAC "zw", hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, hyp17, hyp18, hyp19, hyp20, hyp21, fact, sufficient4;
                      now [second4]
                        assume zw$1 = interval_upperbound v$1 [hyp22];
                        assume interval_lowerbound v$2 < zw$2 [hyp23];
                        assume zw$2 < interval_upperbound v$2 [hyp24];
                        assume interval_lowerbound v$3 < zw$3 [hyp25];
                        assume zw$3 < interval_upperbound v$3 [hyp26];
                        thus exists j0.
                            j0 IN D /\
                            ~(j0 = k) /\
                            interval_lowerbound j0$1 = interval_upperbound v$1 /\
                            (exists z'.
                                 z' IN j0 /\
                                 interval_lowerbound v$2 < z'$2 /\
                                 z'$2 < interval_upperbound v$2 /\
                                 interval_lowerbound v$3 < z'$3 /\
                                 z'$3 < interval_upperbound v$3)
                        proof
                          exists j0.
                              j0 IN D /\
                              zw IN j0 /\
                              interval_lowerbound j0$1 = interval_upperbound v$1 [first5] by ASM_MESON_TAC [valley], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, hyp17, hyp18, hyp19, hyp20, hyp21, fact, hyp22, hyp23, hyp24, hyp25, hyp26;
                          now [second5]
                            let j0 be real^3->bool;
                            assume j0 IN D [hyp27];
                            assume zw IN j0 [hyp28];
                            assume interval_lowerbound j0$1 = interval_upperbound v$1 [hyp29];
                            thus exists j0.
                                j0 IN D /\
                                ~(j0 = k) /\
                                interval_lowerbound j0$1 = interval_upperbound v$1 /\
                                (exists z'.
                                     z' IN j0 /\
                                     interval_lowerbound v$2 < z'$2 /\
                                     z'$2 < interval_upperbound v$2 /\
                                     interval_lowerbound v$3 < z'$3 /\
                                     z'$3 < interval_upperbound v$3)
                            proof
                              ~(j0 = interval [ck,ck + sk % vec 1]) /\
                              (exists z'.
                                   z' IN j0 /\
                                   interval_lowerbound v$2 < z'$2 /\
                                   z'$2 < interval_upperbound v$2 /\
                                   interval_lowerbound v$3 < z'$3 /\
                                   z'$3 < interval_upperbound v$3) [sufficient9]
                              proof
                                thus ~(j0 = interval [ck,ck + sk % vec 1]) by ASM_MESON_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, hyp17, hyp18, hyp19, hyp20, hyp21, fact, hyp22, hyp23, hyp24, hyp25, hyp26, hyp27, hyp28, hyp29;
                                thus exists z'.
                                    z' IN j0 /\
                                    interval_lowerbound v$2 < z'$2 /\
                                    z'$2 < interval_upperbound v$2 /\
                                    interval_lowerbound v$3 < z'$3 /\
                                    z'$3 < interval_upperbound v$3
                                proof
                                  take zw;
                                qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, hyp17, hyp18, hyp19, hyp20, hyp21, fact, hyp22, hyp23, hyp24, hyp25, hyp26, hyp27, hyp28, hyp29;
                              end;
                              j0 IN D /\
                              ~(j0 = k) /\
                              interval_lowerbound j0$1 = interval_upperbound v$1 /\
                              (exists z'.
                                   z' IN j0 /\
                                   interval_lowerbound v$2 < z'$2 /\
                                   z'$2 < interval_upperbound v$2 /\
                                   interval_lowerbound v$3 < z'$3 /\
                                   z'$3 < interval_upperbound v$3) [sufficient8] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, hyp17, hyp18, hyp19, hyp20, hyp21, fact, hyp22, hyp23, hyp24, hyp25, hyp26, hyp27, hyp28, hyp29, sufficient9;
                            qed by EXISTS_TAC `j0:real^3->bool`, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, hyp17, hyp18, hyp19, hyp20, hyp21, fact, hyp22, hyp23, hyp24, hyp25, hyp26, hyp27, hyp28, hyp29, sufficient8;
                          end;
                        qed by SUBGOAL_THEN
                          `?j0:real^3->bool. j0 IN D /\ (zw:real^3) IN j0 /\
                             interval_lowerbound j0 $ 1 = interval_upperbound (v:real^3->bool) $ 1`
                          STRIP_ASSUME_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, hyp17, hyp18, hyp19, hyp20, hyp21, fact, hyp22, hyp23, hyp24, hyp25, hyp26, first5, second5;
                      end;
                    qed by SUBGOAL_THEN
                      `(zw:real^3)$1 = interval_upperbound (v:real^3->bool) $ 1 /\
                         interval_lowerbound (v:real^3->bool) $ 2 < zw$2 /\
                         zw$2 < interval_upperbound (v:real^3->bool) $ 2 /\
                         interval_lowerbound (v:real^3->bool) $ 3 < zw$3 /\
                         zw$3 < interval_upperbound (v:real^3->bool) $ 3`
                      STRIP_ASSUME_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, hyp17, hyp18, hyp19, hyp20, hyp21, fact, first4, second4;
                  end;
                qed by ABBREV_TAC
                  `zw = vector[interval_upperbound (v:real^3->bool) $ 1;
                     (interval_lowerbound (v:real^3->bool) $ 2 + (ck:real^3)$2) / &2;
                     (interval_lowerbound (v:real^3->bool) $ 3 + ck$3) / &2]:real^3`, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, hyp17, hyp18, hyp19, hyp20, sufficient3;
              end;
            qed by SUBGOAL_THEN
              `interval_lowerbound (k:real^3->bool) = (ck:real^3) /\
                 interval_upperbound k = ck + sk % vec 1:real^3`
              STRIP_ASSUME_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, hyp17, hyp18, first3, second3;
          end;
        qed by SUBGOAL_THEN
          `?ck:real^3 sk. &0 < sk /\ k = interval[ck, ck + sk % vec 1]`
          STRIP_ASSUME_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, first2, second2;
      end;
    qed by SUBGOAL_THEN
      `interval_lowerbound (v:real^3->bool) $ 2 <
           interval_lowerbound (k:real^3->bool) $ 2 /\
         interval_upperbound k $ 2 < interval_upperbound (v:real^3->bool) $ 2 /\
         interval_lowerbound (v:real^3->bool) $ 3 < interval_lowerbound k $ 3 /\
         interval_upperbound k $ 3 < interval_upperbound (v:real^3->bool) $ 3`
      STRIP_ASSUME_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, hyp11, hyp12, first, second;
  end;
qed by STRIP_TAC, sufficient;
|miz}));;

(* Key descent: any valley produces a smaller valley on an element of D *)

let VALLEY_DESCENT = Miz3_inline.prove
 (`!D (a:real^3) d (v:real^3->bool).
    &0 < d /\
    cube_dissection D /\
    UNIONS D = interval[a, a + d % vec 1] /\
    valley D v
    ==> ?k. k IN D /\ interval_length k < interval_length v /\
            valley D k`,
  ("@binding:100/cubedissection.ml:1333:4:VALLEY_DESCENT:0", {miz|!D a d v.
    real_lt (real_of_num 0) d /\
    cube_dissection D /\
    UNIONS D = closed_interval [a,vector_add a (d % vec 1)] /\
    valley D v
    ==> (?k.
             k IN D /\
             real_lt (interval_length k) (interval_length v) /\
             valley D k) [1]
proof
  !a d v D.
      real_lt (real_of_num 0) d /\
      cube_dissection D /\
      UNIONS D = closed_interval [a,vector_add a (d % vec 1)] /\
      valley D v
      ==> (?k.
               k IN D /\
               real_lt (interval_length k) (interval_length v) /\
               valley D k) [2]
  proof
    let a be real^3;
    let d be real;
    let v be real^3->bool;
    let D be (real^3->bool)->bool;
    valley D v
    ==> UNIONS D = closed_interval [a,vector_add a (d % vec 1)]
    ==> cube_dissection D
    ==> real_lt (real_of_num 0) d
    ==> (?k.
    k IN D /\
    real_lt (interval_length k) (interval_length v) /\
    valley D k) [3]
    proof
      assume valley D v [4];
      assume (UNIONS D = closed_interval [a,vector_add a (d % vec 1)]) [5];
      assume cube_dissection D [6];
      assume real_lt (real_of_num 0) d [7];
      D division_of UNIONS D
      ==> (?k.
               k IN D /\
               real_lt (interval_length k) (interval_length v) /\
               valley D k) [8]
      proof
        assume D division_of UNIONS D [9];
        FINITE D
        ==> (?k.
                 k IN D /\
                 real_lt (interval_length k) (interval_length v) /\
                 valley D k) [10]
        proof
          assume FINITE D [11];
          cube v
          ==> (?k.
                   k IN D /\
                   real_lt (interval_length k) (interval_length v) /\
                   valley D k) [12]
          proof
            assume cube v [13];
            !av dv.
                v = closed_interval [av,vector_add av (dv % vec 1)]
                ==> real_lt (real_of_num 0) dv
                ==> (?k0.
                         k0 IN D /\
                         interval_lowerbound k0$1 =
                         interval_upperbound v$1 /\
                         (?z.
                              z IN k0 /\
                              real_lt (interval_lowerbound v$2) (z$2) /\
                              real_lt (z$2) (interval_upperbound v$2) /\
                              real_lt (interval_lowerbound v$3) (z$3) /\
                              real_lt (z$3) (interval_upperbound v$3))) [14]
            proof
              let av be real^3;
              let dv be real;
              assume (v =
                     closed_interval [av,vector_add av (dv % vec 1)]) [15];
              assume real_lt (real_of_num 0) dv [16];
              ~(closed_interval [av,vector_add av (dv % vec 1)] = {}) [17]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [CUBE_IMP_NONEMPTY]),7,6,5,4,9,11,13,16,15;
              ~(closed_interval [av,vector_add av (dv % vec 1)] = {})
              ==> interval_upperbound v$1 = real_add (av$1) dv /\
                  interval_lowerbound v$2 = av$2 /\
                  interval_upperbound v$2 = real_add (av$2) dv /\
                  interval_lowerbound v$3 = av$3 /\
                  interval_upperbound v$3 = real_add (av$3) dv [18]
              proof
                assume ~(closed_interval
                         [av,vector_add av (dv % vec 1)] =
                         {}) [19];
                real_add (av$1) (real_mul dv (real_of_num 1)) =
                real_add (av$1) dv /\
                real_add (av$2) (real_mul dv (real_of_num 1)) =
                real_add (av$2) dv /\
                real_add (av$3) (real_mul dv (real_of_num 1)) =
                real_add (av$3) dv [20]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),7,6,5,4,9,11,13,16,15,19;
                interval_upperbound
                (closed_interval [av,vector_add av (dv % vec 1)])$
                1 =
                real_add (av$1) dv /\
                interval_lowerbound
                (closed_interval [av,vector_add av (dv % vec 1)])$
                2 =
                av$2 /\
                interval_upperbound
                (closed_interval [av,vector_add av (dv % vec 1)])$
                2 =
                real_add (av$2) dv /\
                interval_lowerbound
                (closed_interval [av,vector_add av (dv % vec 1)])$
                3 =
                av$3 /\
                interval_upperbound
                (closed_interval [av,vector_add av (dv % vec 1)])$
                3 =
                real_add (av$3) dv [21] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [INTERVAL_UPPERBOUND_NONEMPTY;
  INTERVAL_LOWERBOUND_NONEMPTY;
  VECTOR_ADD_COMPONENT;
  VECTOR_MUL_COMPONENT;
  VEC_COMPONENT]),7,6,5,4,9,11,13,16,15,19,20;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,5,4,9,11,13,16,15,19,21;
              interval_upperbound v$1 = real_add (av$1) dv /\
              interval_lowerbound v$2 = av$2 /\
              interval_upperbound v$2 = real_add (av$2) dv /\
              interval_lowerbound v$3 = av$3 /\
              interval_upperbound v$3 = real_add (av$3) dv [22] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(interval[av:real^3, av + dv % vec 1] = {})")
  ASSUME_TAC),7,6,5,4,9,11,13,16,15,17,18;
              interval_upperbound v$3 = real_add (av$3) dv
              ==> interval_lowerbound v$3 = av$3
              ==> interval_upperbound v$2 = real_add (av$2) dv
              ==> interval_lowerbound v$2 = av$2
              ==> interval_upperbound v$1 = real_add (av$1) dv
              ==> (?k0.
                       k0 IN D /\
                       interval_lowerbound k0$1 =
                       interval_upperbound v$1 /\
                       (?z.
                            z IN k0 /\
                            real_lt (interval_lowerbound v$2) (z$2) /\
                            real_lt (z$2) (interval_upperbound v$2) /\
                            real_lt (interval_lowerbound v$3) (z$3) /\
                            real_lt (z$3) (interval_upperbound v$3))) [23]
              proof
                assume interval_upperbound v$3 = real_add (av$3) dv [24];
                assume interval_lowerbound v$3 = av$3 [25];
                assume interval_upperbound v$2 = real_add (av$2) dv [26];
                assume interval_lowerbound v$2 = av$2 [27];
                assume interval_upperbound v$1 = real_add (av$1) dv [28];
                real_lt (av$2)
                (real_add (av$2) (real_div dv (real_of_num 2))) /\
                real_lt (real_add (av$2) (real_div dv (real_of_num 2)))
                (real_add (av$2) dv) /\
                real_lt (av$3)
                (real_add (av$3) (real_div dv (real_of_num 2))) /\
                real_lt (real_add (av$3) (real_div dv (real_of_num 2)))
                (real_add (av$3) dv) [29]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),7,6,5,4,9,11,13,16,15,28,27,26,25,24;
                !k1.
                    interval_lowerbound k1$1 = real_add (av$1) dv
                    ==> vector
                        [real_add (av$1) dv;
                         real_add (av$2) (real_div dv (real_of_num 2));
                         real_add (av$3) (real_div dv (real_of_num 2))] IN
                        k1
                    ==> k1 IN D
                    ==> (?k0.
                             k0 IN D /\
                             interval_lowerbound k0$1 =
                             real_add (av$1) dv /\
                             (?z.
                                  z IN k0 /\
                                  real_lt (av$2) (z$2) /\
                                  real_lt (z$2) (real_add (av$2) dv) /\
                                  real_lt (av$3) (z$3) /\
                                  real_lt (z$3) (real_add (av$3) dv))) [30]
                proof
                  let k1 be real^3->bool;
                  assume interval_lowerbound k1$1 = real_add (av$1) dv [31];
                  assume vector
                         [real_add (av$1) dv;
                          real_add (av$2) (real_div dv (real_of_num 2));
                          real_add (av$3) (real_div dv (real_of_num 2))] IN
                         k1 [32];
                  assume k1 IN D [33];
                  (vector :(real)list->real^3)
                  [real_add (av$1) dv;
                   real_add (av$2) (real_div dv (real_of_num 2));
                   real_add (av$3) (real_div dv (real_of_num 2))] IN
                  k1 /\
                  real_lt (av$2)
                  ((vector :(real)list->real^3)
                   [real_add (av$1) dv;
                    real_add (av$2) (real_div dv (real_of_num 2));
                    real_add (av$3) (real_div dv (real_of_num 2))]$
                   2) /\
                  real_lt
                  ((vector :(real)list->real^3)
                   [real_add (av$1) dv;
                    real_add (av$2) (real_div dv (real_of_num 2));
                    real_add (av$3) (real_div dv (real_of_num 2))]$
                   2)
                  (real_add (av$2) dv) /\
                  real_lt (av$3)
                  ((vector :(real)list->real^3)
                   [real_add (av$1) dv;
                    real_add (av$2) (real_div dv (real_of_num 2));
                    real_add (av$3) (real_div dv (real_of_num 2))]$
                   3) /\
                  real_lt
                  ((vector :(real)list->real^3)
                   [real_add (av$1) dv;
                    real_add (av$2) (real_div dv (real_of_num 2));
                    real_add (av$3) (real_div dv (real_of_num 2))]$
                   3)
                  (real_add (av$3) dv) [34]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [VECTOR_3]),7,6,5,4,9,11,13,16,15,28,27,26,25,24,33,32,31,29;
                  ?z.
                      z IN k1 /\
                      real_lt (av$2) (z$2) /\
                      real_lt (z$2) (real_add (av$2) dv) /\
                      real_lt (av$3) (z$3) /\
                      real_lt (z$3) (real_add (av$3) dv) [35]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "vector[(av:real^3)$1 + dv; av$2 + dv / &2; av$3 + dv / &2]:real^3")),7,6,5,4,9,11,13,16,15,28,27,26,25,24,33,32,31,34;
                  k1 IN D /\
                  interval_lowerbound k1$1 = real_add (av$1) dv /\
                  (?z.
                       z IN k1 /\
                       real_lt (av$2) (z$2) /\
                       real_lt (z$2) (real_add (av$2) dv) /\
                       real_lt (av$3) (z$3) /\
                       real_lt (z$3) (real_add (av$3) dv)) [36]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,5,4,9,11,13,16,15,28,27,26,25,24,33,32,31,35;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "k1:real^3->bool")),7,6,5,4,9,11,13,16,15,28,27,26,25,24,33,32,31,36;
                (?k.
                     k IN D /\
                     vector
                     [real_add (av$1) dv;
                      real_add (av$2) (real_div dv (real_of_num 2));
                      real_add (av$3) (real_div dv (real_of_num 2))] IN
                     k /\
                     interval_lowerbound k$1 = real_add (av$1) dv)
                ==> (?k0.
                         k0 IN D /\
                         interval_lowerbound k0$1 = real_add (av$1) dv /\
                         (?z.
                              z IN k0 /\
                              real_lt (av$2) (z$2) /\
                              real_lt (z$2) (real_add (av$2) dv) /\
                              real_lt (av$3) (z$3) /\
                              real_lt (z$3) (real_add (av$3) dv))) [37]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "k1:real^3->bool") STRIP_ASSUME_TAC)),7,6,5,4,9,11,13,16,15,28,27,26,25,24,30;
                (real_lt (av$2)
                 (real_add (av$2) (real_div dv (real_of_num 2))) /\
                 real_lt
                 (real_add (av$2) (real_div dv (real_of_num 2)))
                 (real_add (av$2) dv) /\
                 real_lt (av$3)
                 (real_add (av$3) (real_div dv (real_of_num 2))) /\
                 real_lt
                 (real_add (av$3) (real_div dv (real_of_num 2)))
                 (real_add (av$3) dv)
                 ==> (?k.
                          k IN D /\
                          vector
                          [real_add (av$1) dv;
                           real_add (av$2)
                           (real_div dv (real_of_num 2));
                           real_add (av$3)
                           (real_div dv (real_of_num 2))] IN
                          k /\
                          interval_lowerbound k$1 = real_add (av$1) dv))
                ==> (?k0.
                         k0 IN D /\
                         interval_lowerbound k0$1 = real_add (av$1) dv /\
                         (?z.
                              z IN k0 /\
                              real_lt (av$2) (z$2) /\
                              real_lt (z$2) (real_add (av$2) dv) /\
                              real_lt (av$3) (z$3) /\
                              real_lt (z$3) (real_add (av$3) dv))) [38]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),7,6,5,4,9,11,13,16,15,28,27,26,25,24,29,37;
                ((vector :(real)list->real^3)
                 [real_add (av$1) dv;
                  real_add (av$2) (real_div dv (real_of_num 2));
                  real_add (av$3) (real_div dv (real_of_num 2))]$
                 1 =
                 real_add (av$1) dv /\
                 real_lt (av$2)
                 ((vector :(real)list->real^3)
                  [real_add (av$1) dv;
                   real_add (av$2) (real_div dv (real_of_num 2));
                   real_add (av$3) (real_div dv (real_of_num 2))]$
                  2) /\
                 real_lt
                 ((vector :(real)list->real^3)
                  [real_add (av$1) dv;
                   real_add (av$2) (real_div dv (real_of_num 2));
                   real_add (av$3) (real_div dv (real_of_num 2))]$
                  2)
                 (real_add (av$2) dv) /\
                 real_lt (av$3)
                 ((vector :(real)list->real^3)
                  [real_add (av$1) dv;
                   real_add (av$2) (real_div dv (real_of_num 2));
                   real_add (av$3) (real_div dv (real_of_num 2))]$
                  3) /\
                 real_lt
                 ((vector :(real)list->real^3)
                  [real_add (av$1) dv;
                   real_add (av$2) (real_div dv (real_of_num 2));
                   real_add (av$3) (real_div dv (real_of_num 2))]$
                  3)
                 (real_add (av$3) dv)
                 ==> (?k.
                          k IN D /\
                          (vector :(real)list->real^3)
                          [real_add (av$1) dv;
                           real_add (av$2)
                           (real_div dv (real_of_num 2));
                           real_add (av$3)
                           (real_div dv (real_of_num 2))] IN
                          k /\
                          interval_lowerbound k$1 = real_add (av$1) dv))
                ==> (?k0.
                         k0 IN D /\
                         interval_lowerbound k0$1 = real_add (av$1) dv /\
                         (?z.
                              z IN k0 /\
                              real_lt (av$2) (z$2) /\
                              real_lt (z$2) (real_add (av$2) dv) /\
                              real_lt (av$3) (z$3) /\
                              real_lt (z$3) (real_add (av$3) dv))) [39]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [VECTOR_3]),7,6,5,4,9,11,13,16,15,28,27,26,25,24,38;
                (!z.
                     z$1 = real_add (av$1) dv /\
                     real_lt (av$2) (z$2) /\
                     real_lt (z$2) (real_add (av$2) dv) /\
                     real_lt (av$3) (z$3) /\
                     real_lt (z$3) (real_add (av$3) dv)
                     ==> (?k.
                              k IN D /\
                              z IN k /\
                              interval_lowerbound k$1 =
                              real_add (av$1) dv))
                ==> (?k0.
                         k0 IN D /\
                         interval_lowerbound k0$1 = real_add (av$1) dv /\
                         (?z.
                              z IN k0 /\
                              real_lt (av$2) (z$2) /\
                              real_lt (z$2) (real_add (av$2) dv) /\
                              real_lt (av$3) (z$3) /\
                              real_lt (z$3) (real_add (av$3) dv))) [40]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (SPEC
        (parse_term
           "vector[(av:real^3)$1 + dv; av$2 + dv / &2; av$3 + dv / &2]:real^3")))),7,6,5,4,9,11,13,16,15,28,27,26,25,24,39;
                (!z.
                     z$1 = interval_upperbound v$1 /\
                     real_lt (interval_lowerbound v$2) (z$2) /\
                     real_lt (z$2) (interval_upperbound v$2) /\
                     real_lt (interval_lowerbound v$3) (z$3) /\
                     real_lt (z$3) (interval_upperbound v$3)
                     ==> (?k.
                              k IN D /\
                              z IN k /\
                              interval_lowerbound k$1 =
                              interval_upperbound v$1))
                ==> (?k0.
                         k0 IN D /\
                         interval_lowerbound k0$1 = real_add (av$1) dv /\
                         (?z.
                              z IN k0 /\
                              real_lt (av$2) (z$2) /\
                              real_lt (z$2) (real_add (av$2) dv) /\
                              real_lt (av$3) (z$3) /\
                              real_lt (z$3) (real_add (av$3) dv))) [41]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,5,4,9,11,13,16,15,28,27,26,25,24,40;
                ?k0.
                    k0 IN D /\
                    interval_lowerbound k0$1 = real_add (av$1) dv /\
                    (?z.
                         z IN k0 /\
                         real_lt (av$2) (z$2) /\
                         real_lt (z$2) (real_add (av$2) dv) /\
                         real_lt (av$3) (z$3) /\
                         real_lt (z$3) (real_add (av$3) dv)) [42]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) ((o) ((o) MP_TAC CONJUNCT1) CONJUNCT2) (GEN_REWRITE_RULE I [valley]))),7,6,5,4,9,11,13,16,15,28,27,26,25,24,41;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,5,4,9,11,13,16,15,28,27,26,25,24,42;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "interval_upperbound (v:real^3->bool) $ 1 = (av:real^3)$1 + dv /\\\n       interval_lowerbound (v:real^3->bool) $ 2 = av$2 /\\\n       interval_upperbound (v:real^3->bool) $ 2 = av$2 + dv /\\\n       interval_lowerbound (v:real^3->bool) $ 3 = av$3 /\\\n       interval_upperbound (v:real^3->bool) $ 3 = av$3 + dv")
  STRIP_ASSUME_TAC),7,6,5,4,9,11,13,16,15,22,23;
            (?a d.
                 real_lt (real_of_num 0) d /\
                 v = closed_interval [a,vector_add a (d % vec 1)])
            ==> (?k0.
                     k0 IN D /\
                     interval_lowerbound k0$1 = interval_upperbound v$1 /\
                     (?z.
                          z IN k0 /\
                          real_lt (interval_lowerbound v$2) (z$2) /\
                          real_lt (z$2) (interval_upperbound v$2) /\
                          real_lt (interval_lowerbound v$3) (z$3) /\
                          real_lt (z$3) (interval_upperbound v$3))) [43]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "av:real^3")
     (X_CHOOSE_THEN (parse_term "dv:real") STRIP_ASSUME_TAC))),7,6,5,4,9,11,13,14;
            ?k0.
                k0 IN D /\
                interval_lowerbound k0$1 = interval_upperbound v$1 /\
                (?z.
                     z IN k0 /\
                     real_lt (interval_lowerbound v$2) (z$2) /\
                     real_lt (z$2) (interval_upperbound v$2) /\
                     real_lt (interval_lowerbound v$3) (z$3) /\
                     real_lt (z$3) (interval_upperbound v$3)) [44]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [cube]))),7,6,5,4,9,11,13,43;
            !z k0.
                real_lt (z$3) (interval_upperbound v$3)
                ==> real_lt (interval_lowerbound v$3) (z$3)
                ==> real_lt (z$2) (interval_upperbound v$2)
                ==> real_lt (interval_lowerbound v$2) (z$2)
                ==> z IN k0
                ==> interval_lowerbound k0$1 = interval_upperbound v$1
                ==> k0 IN D
                ==> (?k.
                         k IN D /\
                         real_lt (interval_length k)
                         (interval_length v) /\
                         valley D k) [45]
            proof
              let z be real^3;
              let k0 be real^3->bool;
              assume real_lt (z$3) (interval_upperbound v$3) [46];
              assume real_lt (interval_lowerbound v$3) (z$3) [47];
              assume real_lt (z$2) (interval_upperbound v$2) [48];
              assume real_lt (interval_lowerbound v$2) (z$2) [49];
              assume z IN k0 [50];
              assume interval_lowerbound k0$1 = interval_upperbound v$1 [51];
              assume k0 IN D [52];
              pairwise
              (\k k'. ~(interval_length k = interval_length k'))
              D
              ==> (?k.
                       k IN D /\
                       real_lt (interval_length k) (interval_length v) /\
                       valley D k) [53]
              proof
                assume pairwise
                       (\k k'.
                            ~(interval_length k = interval_length k'))
                       D [54];
                FINITE
                {k | k IN D /\
                     interval_lowerbound k$1 = interval_upperbound v$1 /\
                     (?z.
                          z IN k /\
                          real_lt (interval_lowerbound v$2) (z$2) /\
                          real_lt (z$2) (interval_upperbound v$2) /\
                          real_lt (interval_lowerbound v$3) (z$3) /\
                          real_lt (z$3) (interval_upperbound v$3))} [55]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FINITE_RESTRICT),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,11;
                z IN k0 /\
                real_lt (interval_lowerbound v$2) (z$2) /\
                real_lt (z$2) (interval_upperbound v$2) /\
                real_lt (interval_lowerbound v$3) (z$3) /\
                real_lt (z$3) (interval_upperbound v$3) [56]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54;
                ?z.
                    z IN k0 /\
                    real_lt (interval_lowerbound v$2) (z$2) /\
                    real_lt (z$2) (interval_upperbound v$2) /\
                    real_lt (interval_lowerbound v$3) (z$3) /\
                    real_lt (z$3) (interval_upperbound v$3) [57]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "z:real^3")),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,56;
                k0 IN D /\
                interval_lowerbound k0$1 = interval_upperbound v$1 /\
                (?z.
                     z IN k0 /\
                     real_lt (interval_lowerbound v$2) (z$2) /\
                     real_lt (z$2) (interval_upperbound v$2) /\
                     real_lt (interval_lowerbound v$3) (z$3) /\
                     real_lt (z$3) (interval_upperbound v$3)) [58]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,57;
                ?x.
                    x IN D /\
                    interval_lowerbound x$1 = interval_upperbound v$1 /\
                    (?z.
                         z IN x /\
                         real_lt (interval_lowerbound v$2) (z$2) /\
                         real_lt (z$2) (interval_upperbound v$2) /\
                         real_lt (interval_lowerbound v$3) (z$3) /\
                         real_lt (z$3) (interval_upperbound v$3)) [59]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "k0:real^3->bool")),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,58;
                ~({k | k IN D /\
                       interval_lowerbound k$1 =
                       interval_upperbound v$1 /\
                       (?z.
                            z IN k /\
                            real_lt (interval_lowerbound v$2) (z$2) /\
                            real_lt (z$2) (interval_upperbound v$2) /\
                            real_lt (interval_lowerbound v$3) (z$3) /\
                            real_lt (z$3) (interval_upperbound v$3))} =
                  {}) [60]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM]),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,59;
                {k | k IN D /\
                     interval_lowerbound k$1 = interval_upperbound v$1 /\
                     (?z.
                          z IN k /\
                          real_lt (interval_lowerbound v$2) (z$2) /\
                          real_lt (z$2) (interval_upperbound v$2) /\
                          real_lt (interval_lowerbound v$3) (z$3) /\
                          real_lt (z$3) (interval_upperbound v$3))} SUBSET
                D [61]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SET_TAC []),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54;
                pairwise
                (\x y. ~(interval_length x = interval_length y))
                D /\
                {k | k IN D /\
                     interval_lowerbound k$1 = interval_upperbound v$1 /\
                     (?z.
                          z IN k /\
                          real_lt (interval_lowerbound v$2) (z$2) /\
                          real_lt (z$2) (interval_upperbound v$2) /\
                          real_lt (interval_lowerbound v$3) (z$3) /\
                          real_lt (z$3) (interval_upperbound v$3))} SUBSET
                D [62]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,61;
                ?s.
                    pairwise
                    (\x y. ~(interval_length x = interval_length y))
                    s /\
                    {k | k IN D /\
                         interval_lowerbound k$1 =
                         interval_upperbound v$1 /\
                         (?z.
                              z IN k /\
                              real_lt (interval_lowerbound v$2) (z$2) /\
                              real_lt (z$2) (interval_upperbound v$2) /\
                              real_lt (interval_lowerbound v$3) (z$3) /\
                              real_lt (z$3) (interval_upperbound v$3))} SUBSET
                    s [63]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "D:(real^3->bool)->bool")),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,62;
                pairwise
                (\x y. ~(interval_length x = interval_length y))
                {k | k IN D /\
                     interval_lowerbound k$1 = interval_upperbound v$1 /\
                     (?z.
                          z IN k /\
                          real_lt (interval_lowerbound v$2) (z$2) /\
                          real_lt (z$2) (interval_upperbound v$2) /\
                          real_lt (interval_lowerbound v$3) (z$3) /\
                          real_lt (z$3) (interval_upperbound v$3))} [64]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PAIRWISE_MONO),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,63;
                FINITE
                {k | k IN D /\
                     interval_lowerbound k$1 = interval_upperbound v$1 /\
                     (?z.
                          z IN k /\
                          real_lt (interval_lowerbound v$2) (z$2) /\
                          real_lt (z$2) (interval_upperbound v$2) /\
                          real_lt (interval_lowerbound v$3) (z$3) /\
                          real_lt (z$3) (interval_upperbound v$3))} /\
                ~({k | k IN D /\
                       interval_lowerbound k$1 =
                       interval_upperbound v$1 /\
                       (?z.
                            z IN k /\
                            real_lt (interval_lowerbound v$2) (z$2) /\
                            real_lt (z$2) (interval_upperbound v$2) /\
                            real_lt (interval_lowerbound v$3) (z$3) /\
                            real_lt (z$3) (interval_upperbound v$3))} =
                  {}) /\
                pairwise
                (\x y. ~(interval_length x = interval_length y))
                {k | k IN D /\
                     interval_lowerbound k$1 = interval_upperbound v$1 /\
                     (?z.
                          z IN k /\
                          real_lt (interval_lowerbound v$2) (z$2) /\
                          real_lt (z$2) (interval_upperbound v$2) /\
                          real_lt (interval_lowerbound v$3) (z$3) /\
                          real_lt (z$3) (interval_upperbound v$3))} [65]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,55,60,64;
                !z' k.
                    (!y.
                         (y IN D /\
                          interval_lowerbound y$1 =
                          interval_upperbound v$1 /\
                          (?z.
                               z IN y /\
                               real_lt (interval_lowerbound v$2) (z$2) /\
                               real_lt (z$2) (interval_upperbound v$2) /\
                               real_lt (interval_lowerbound v$3) (z$3) /\
                               real_lt (z$3) (interval_upperbound v$3))) /\
                         ~(y = k)
                         ==> real_lt (interval_length k)
                             (interval_length y))
                    ==> real_lt (z'$3) (interval_upperbound v$3)
                    ==> real_lt (interval_lowerbound v$3) (z'$3)
                    ==> real_lt (z'$2) (interval_upperbound v$2)
                    ==> real_lt (interval_lowerbound v$2) (z'$2)
                    ==> z' IN k
                    ==> interval_lowerbound k$1 =
                        interval_upperbound v$1
                    ==> k IN D
                    ==> (?k.
                             k IN D /\
                             real_lt (interval_length k)
                             (interval_length v) /\
                             valley D k) [66]
                proof
                  let z' be real^3;
                  let k be real^3->bool;
                  assume !y.
                             (y IN D /\
                              interval_lowerbound y$1 =
                              interval_upperbound v$1 /\
                              (?z.
                                   z IN y /\
                                   real_lt (interval_lowerbound v$2)
                                   (z$2) /\
                                   real_lt (z$2)
                                   (interval_upperbound v$2) /\
                                   real_lt (interval_lowerbound v$3)
                                   (z$3) /\
                                   real_lt (z$3)
                                   (interval_upperbound v$3))) /\
                             ~(y = k)
                             ==> real_lt (interval_length k)
                                 (interval_length y) [67];
                  assume real_lt (z'$3) (interval_upperbound v$3) [68];
                  assume real_lt (interval_lowerbound v$3) (z'$3) [69];
                  assume real_lt (z'$2) (interval_upperbound v$2) [70];
                  assume real_lt (interval_lowerbound v$2) (z'$2) [71];
                  assume z' IN k [72];
                  assume interval_lowerbound k$1 =
                         interval_upperbound v$1 [73];
                  assume k IN D [74];
                  real_lt (interval_length k) (interval_length v) [75]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [valley]),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67;
                  real_lt (interval_length k) (interval_length v)
                  ==> (?k.
                           k IN D /\
                           real_lt (interval_length k)
                           (interval_length v) /\
                           valley D k) [76]
                  proof
                    assume real_lt (interval_length k)
                           (interval_length v) [77];
                    cube k
                    ==> cube k /\
                        (!z.
                             z$1 = interval_upperbound k$1 /\
                             real_lt (interval_lowerbound k$2) (z$2) /\
                             real_lt (z$2) (interval_upperbound k$2) /\
                             real_lt (interval_lowerbound k$3) (z$3) /\
                             real_lt (z$3) (interval_upperbound k$3)
                             ==> (?k'.
                                      k' IN D /\
                                      z IN k' /\
                                      interval_lowerbound k'$1 =
                                      interval_upperbound k$1)) /\
                        (!k'.
                             k' IN D /\
                             interval_lowerbound k'$1 =
                             interval_upperbound k$1 /\
                             (?z.
                                  z IN k' /\
                                  real_lt (interval_lowerbound k$2)
                                  (z$2) /\
                                  real_lt (z$2)
                                  (interval_upperbound k$2) /\
                                  real_lt (interval_lowerbound k$3)
                                  (z$3) /\
                                  real_lt (z$3)
                                  (interval_upperbound k$3))
                             ==> real_le (interval_lowerbound k$2)
                                 (interval_lowerbound k'$2) /\
                                 real_le (interval_upperbound k'$2)
                                 (interval_upperbound k$2) /\
                                 real_le (interval_lowerbound k$3)
                                 (interval_lowerbound k'$3) /\
                                 real_le (interval_upperbound k'$3)
                                 (interval_upperbound k$3)) /\
                        (!k'.
                             k' IN D /\
                             interval_lowerbound k'$1 =
                             interval_upperbound k$1 /\
                             (?z.
                                  z IN k' /\
                                  real_lt (interval_lowerbound k$2)
                                  (z$2) /\
                                  real_lt (z$2)
                                  (interval_upperbound k$2) /\
                                  real_lt (interval_lowerbound k$3)
                                  (z$3) /\
                                  real_lt (z$3)
                                  (interval_upperbound k$3))
                             ==> real_lt (interval_length k')
                                 (interval_length k)) [78]
                    proof
                      assume cube k [79];
                      !zc.
                          zc$1 = interval_upperbound k$1 /\
                          real_lt (interval_lowerbound k$2) (zc$2) /\
                          real_lt (zc$2) (interval_upperbound k$2) /\
                          real_lt (interval_lowerbound k$3) (zc$3) /\
                          real_lt (zc$3) (interval_upperbound k$3)
                          ==> (?k'.
                                   k' IN D /\
                                   zc IN k' /\
                                   interval_lowerbound k'$1 =
                                   interval_upperbound k$1) [80]
                      proof
                        let zc be real^3;
                        real_lt (zc$3) (interval_upperbound k$3)
                        ==> real_lt (interval_lowerbound k$3) (zc$3)
                        ==> real_lt (zc$2) (interval_upperbound k$2)
                        ==> real_lt (interval_lowerbound k$2) (zc$2)
                        ==> zc$1 = interval_upperbound k$1
                        ==> (?k'.
                                 k' IN D /\
                                 zc IN k' /\
                                 interval_lowerbound k'$1 =
                                 interval_upperbound k$1) [81]
                        proof
                          assume real_lt (zc$3)
                                 (interval_upperbound k$3) [82];
                          assume real_lt (interval_lowerbound k$3)
                                 (zc$3) [83];
                          assume real_lt (zc$2)
                                 (interval_upperbound k$2) [84];
                          assume real_lt (interval_lowerbound k$2)
                                 (zc$2) [85];
                          assume zc$1 = interval_upperbound k$1 [86];
                          (?ck sk.
                              real_lt (real_of_num 0) sk /\
                              k =
                              closed_interval
                              [ck,vector_add ck (sk % vec 1)]) [87]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [cube]),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,86,85,84,83,82;
                          !ck sk.
                              k =
                              closed_interval
                              [ck,vector_add ck (sk % vec 1)]
                              ==> real_lt (real_of_num 0) sk
                              ==> (?k'.
                                       k' IN D /\
                                       zc IN k' /\
                                       interval_lowerbound k'$1 =
                                       interval_upperbound k$1) [88]
                          proof
                            let ck be real^3;
                            let sk be real;
                            assume (k =
                                   closed_interval
                                   [ck,vector_add ck (sk % vec 1)]) [89];
                            assume real_lt (real_of_num 0) sk [90];
                            ~(k = {})
                            ==> (?k'.
                                     k' IN D /\
                                     zc IN k' /\
                                     interval_lowerbound k'$1 =
                                     interval_upperbound k$1) [91]
                            proof
                              assume ~(k = {}) [92];
                              ~(closed_interval
                                [ck,vector_add ck (sk % vec 1)] =
                                {})
                              ==> (?k'.
                                       k' IN D /\
                                       zc IN k' /\
                                       interval_lowerbound k'$1 =
                                       interval_upperbound k$1) [93]
                              proof
                                assume ~(closed_interval
                                         [ck,vector_add ck (sk % vec 1)] =
                                         {}) [94];
                                (k SUBSET
                                closed_interval
                                [a,vector_add a (d % vec 1)]) [95]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,86,85,84,83,82,90,89,92,94;
                                k SUBSET
                                closed_interval
                                [a,vector_add a (d % vec 1)]
                                ==> (?k'.
                                         k' IN D /\
                                         zc IN k' /\
                                         interval_lowerbound k'$1 =
                                         interval_upperbound k$1) [96]
                                proof
                                  assume (k SUBSET
                                         closed_interval
                                         [a,vector_add a (d % vec 1)]) [97];
                                  real_sub
                                  (interval_upperbound
                                   (closed_interval
                                   [ck,vector_add ck (sk % vec 1)])$
                                   1)
                                  (interval_upperbound v$1) =
                                  interval_length
                                  (closed_interval
                                  [ck,vector_add ck (sk % vec 1)])
                                  ==> interval_upperbound
                                      (closed_interval
                                      [ck,vector_add ck (sk % vec 1)])$
                                      1 =
                                      real_add
                                      (interval_upperbound v$1)
                                      (interval_length
                                      (closed_interval
                                      [ck,vector_add ck (sk % vec 1)])) [98]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,86,85,84,83,82,90,89,92,94,97;
                                  (cube k
                                   ==> real_sub
                                       (interval_upperbound k$1)
                                       (interval_lowerbound k$1) =
                                       interval_length k)
                                  ==> interval_upperbound k$1 =
                                      real_add
                                      (interval_lowerbound k$1)
                                      (interval_length k) [99]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,86,85,84,83,82,90,89,92,94,97,98;
                                  interval_upperbound k$1 =
                                  real_add (interval_lowerbound k$1)
                                  (interval_length k) [100]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL [parse_term "k:real^3->bool"; parse_term "1"]
     INTERVAL_LENGTH_CUBE_COMPONENT)),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,86,85,84,83,82,90,89,92,94,97,99;
                                  interval_upperbound k$1 =
                                  real_add (interval_lowerbound k$1)
                                  (interval_length k)
                                  ==> real_lt (interval_upperbound k$1)
                                      (vector_add a (d % vec 1)$1) [101]
                                  proof
                                    assume interval_upperbound k$1 =
                                           real_add
                                           (interval_lowerbound k$1)
                                           (interval_length k) [102];
                                    (?z.
                                         z IN
                                         closed_interval
                                         [ck,vector_add ck (sk % vec 1)] /\
                                         real_lt
                                         (interval_lowerbound v$2)
                                         (z$2) /\
                                         real_lt (z$2)
                                         (interval_upperbound v$2) /\
                                         real_lt
                                         (interval_lowerbound v$3)
                                         (z$3) /\
                                         real_lt (z$3)
                                         (interval_upperbound v$3)) /\
                                    (!j'.
                                         j' IN D /\
                                         ~(j' =
                                           closed_interval
                                           [ck,
                                            vector_add ck (sk % vec 1)]) /\
                                         interval_lowerbound j'$1 =
                                         interval_upperbound v$1 /\
                                         (?z.
                                              z IN j' /\
                                              real_lt
                                              (interval_lowerbound v$2)
                                              (z$2) /\
                                              real_lt (z$2)
                                              (interval_upperbound v$2) /\
                                              real_lt
                                              (interval_lowerbound v$3)
                                              (z$3) /\
                                              real_lt (z$3)
                                              (interval_upperbound v$3))
                                         ==> real_lt
                                             (interval_length
                                             (closed_interval
                                             [ck,
                                              vector_add ck
                                              (sk % vec 1)]))
                                             (interval_length j')) [103]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,86,85,84,83,82,90,89,92,94,97,102;
                                    real_lt (real_of_num 0) d /\
                                    cube_dissection D /\
                                    UNIONS D =
                                    closed_interval
                                    [a,vector_add a (d % vec 1)] /\
                                    valley D v /\
                                    k IN D /\
                                    interval_lowerbound k$1 =
                                    interval_upperbound v$1 /\
                                    (?z.
                                         z IN k /\
                                         real_lt
                                         (interval_lowerbound v$2)
                                         (z$2) /\
                                         real_lt (z$2)
                                         (interval_upperbound v$2) /\
                                         real_lt
                                         (interval_lowerbound v$3)
                                         (z$3) /\
                                         real_lt (z$3)
                                         (interval_upperbound v$3)) /\
                                    (!j'.
                                         j' IN D /\
                                         ~(j' = k) /\
                                         interval_lowerbound j'$1 =
                                         interval_upperbound v$1 /\
                                         (?z.
                                              z IN j' /\
                                              real_lt
                                              (interval_lowerbound v$2)
                                              (z$2) /\
                                              real_lt (z$2)
                                              (interval_upperbound v$2) /\
                                              real_lt
                                              (interval_lowerbound v$3)
                                              (z$3) /\
                                              real_lt (z$3)
                                              (interval_upperbound v$3))
                                         ==> real_lt
                                             (interval_length k)
                                             (interval_length j')) [104]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,86,85,84,83,82,90,89,92,94,97,102,103;
                                    !z'' j0.
                                        real_lt (z''$3)
                                        (interval_upperbound v$3)
                                        ==> real_lt
                                            (interval_lowerbound v$3)
                                            (z''$3)
                                        ==> real_lt (z''$2)
                                            (interval_upperbound v$2)
                                        ==> real_lt
                                            (interval_lowerbound v$2)
                                            (z''$2)
                                        ==> z'' IN j0
                                        ==> interval_lowerbound j0$1 =
                                            interval_upperbound v$1
                                        ==> ~(j0 = k)
                                        ==> j0 IN D
                                        ==> real_lt
                                            (interval_upperbound k$1)
                                            (vector_add a (d % vec 1)$
                                             1) [105]
                                    proof
                                      let z'' be real^3;
                                      let j0 be real^3->bool;
                                      assume real_lt (z''$3)
                                             (interval_upperbound v$3) [106];
                                      assume real_lt
                                             (interval_lowerbound v$3)
                                             (z''$3) [107];
                                      assume real_lt (z''$2)
                                             (interval_upperbound v$2) [108];
                                      assume real_lt
                                             (interval_lowerbound v$2)
                                             (z''$2) [109];
                                      assume z'' IN j0 [110];
                                      assume interval_lowerbound j0$1 =
                                             interval_upperbound v$1 [111];
                                      assume ~(j0 = k) [112];
                                      assume j0 IN D [113];
                                      real_lt (interval_length k)
                                      (interval_length j0) [114]
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,86,85,84,83,82,90,89,92,94,97,102,113,112,111,110,109,108,107,106;
                                      real_lt (interval_length k)
                                      (interval_length j0)
                                      ==> real_lt
                                          (interval_upperbound k$1)
                                          (vector_add a (d % vec 1)$1) [115]
                                      proof
                                        assume real_lt
                                               (interval_length k)
                                               (interval_length j0) [116];
                                        cube j0
                                        ==> real_lt
                                            (interval_upperbound k$1)
                                            (vector_add a (d % vec 1)$
                                             1) [117]
                                        proof
                                          assume cube j0 [118];
                                          real_sub
                                          (interval_upperbound j0$1)
                                          (interval_upperbound v$1) =
                                          interval_length j0
                                          ==> interval_upperbound j0$1 =
                                              real_add
                                              (interval_upperbound v$1)
                                              (interval_length j0) [119]
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,86,85,84,83,82,90,89,92,94,97,102,113,112,111,110,109,108,107,106,116,118;
                                          (cube j0
                                           ==> real_sub
                                               (interval_upperbound j0$
                                                1)
                                               (interval_lowerbound j0$
                                                1) =
                                               interval_length j0)
                                          ==> interval_upperbound j0$1 =
                                              real_add
                                              (interval_lowerbound j0$
                                               1)
                                              (interval_length j0) [120]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,86,85,84,83,82,90,89,92,94,97,102,113,112,111,110,109,108,107,106,116,118,119;
                                          interval_upperbound j0$1 =
                                          real_add
                                          (interval_lowerbound j0$1)
                                          (interval_length j0) [121]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL [parse_term "j0:real^3->bool"; parse_term "1"]
     INTERVAL_LENGTH_CUBE_COMPONENT)),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,86,85,84,83,82,90,89,92,94,97,102,113,112,111,110,109,108,107,106,116,118,120;
                                          interval_upperbound j0$1 =
                                          real_add
                                          (interval_lowerbound j0$1)
                                          (interval_length j0)
                                          ==> real_lt
                                              (interval_upperbound k$1)
                                              (vector_add a (d % vec 1)$
                                               1) [122]
                                          proof
                                            assume interval_upperbound
                                                   j0$
                                                   1 =
                                                   real_add
                                                   (interval_lowerbound
                                                    j0$
                                                    1)
                                                   (interval_length j0) [123];
                                            (j0 SUBSET
                                            closed_interval
                                            [a,vector_add a (d % vec 1)]) [124]
                                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,86,85,84,83,82,90,89,92,94,97,102,113,112,111,110,109,108,107,106,116,118,123;
                                            j0 SUBSET
                                            closed_interval
                                            [a,vector_add a (d % vec 1)]
                                            ==> real_lt
                                                (interval_upperbound k$
                                                 1)
                                                (vector_add a
                                                 (d % vec 1)$
                                                 1) [125]
                                            proof
                                              assume (j0 SUBSET
                                                     closed_interval
                                                     [a,
                                                      vector_add a
                                                      (d % vec 1)]) [126];
                                              ~(j0 = {})
                                              ==> real_lt
                                                  (interval_upperbound
                                                   k$
                                                   1)
                                                  (vector_add a
                                                   (d % vec 1)$
                                                   1) [127]
                                              proof
                                                assume ~(j0 = {}) [128];
                                                (?cj sj.
                                                    real_lt
                                                    (real_of_num 0)
                                                    sj /\
                                                    j0 =
                                                    closed_interval
                                                    [cj,
                                                     vector_add cj
                                                     (sj % vec 1)]) [129]
                                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [cube]),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,86,85,84,83,82,90,89,92,94,97,102,113,112,111,110,109,108,107,106,116,118,123,126,128;
                                                !cj sj.
                                                    j0 =
                                                    closed_interval
                                                    [cj,
                                                     vector_add cj
                                                     (sj % vec 1)]
                                                    ==> real_lt
                                                        (real_of_num 0)
                                                        sj
                                                    ==> real_le
                                                        (interval_upperbound
                                                         j0$
                                                         1)
                                                        (vector_add a
                                                         (d % vec 1)$
                                                         1) [130]
                                                proof
                                                  let cj be real^3;
                                                  let sj be real;
                                                  assume (j0 =
                                                         closed_interval
                                                         [cj,
                                                          vector_add cj
                                                          (sj % vec 1)]) [131];
                                                  assume real_lt
                                                         (real_of_num 0)
                                                         sj [132];
                                                  ~(closed_interval
                                                    [cj,
                                                     vector_add cj
                                                     (sj % vec 1)] =
                                                    {}) [133]
                                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,86,85,84,83,82,90,89,92,94,97,102,113,112,111,110,109,108,107,106,116,118,123,126,128,132,131;
                                                  ~(closed_interval
                                                    [cj,
                                                     vector_add cj
                                                     (sj % vec 1)] =
                                                    {})
                                                  ==> real_le
                                                      (interval_upperbound
                                                       j0$
                                                       1)
                                                      (vector_add a
                                                       (d % vec 1)$
                                                       1) [134]
                                                  proof
                                                    assume ~(closed_interval
                                                             [cj,
                                                              vector_add
                                                              cj
                                                              (sj %
                                                               vec 1)] =
                                                             {}) [135];
                                                    (real_le (cj$1)
                                                     (real_add (cj$1)
                                                     sj) /\
                                                     real_le
                                                     (real_add (cj$1)
                                                     sj)
                                                     (real_add (cj$1)
                                                     sj)) /\
                                                    (real_le (cj$2)
                                                     (real_add (cj$2)
                                                     sj) /\
                                                     real_le
                                                     (real_add (cj$2)
                                                     sj)
                                                     (real_add (cj$2)
                                                     sj)) /\
                                                    real_le (cj$3)
                                                    (real_add (cj$3)
                                                    sj) /\
                                                    real_le
                                                    (real_add (cj$3)
                                                    sj)
                                                    (real_add (cj$3)
                                                    sj) [136]
                                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,86,85,84,83,82,90,89,92,94,97,102,113,112,111,110,109,108,107,106,116,118,123,126,128,132,131,135;
                                                    interval_upperbound
                                                    j0 IN
                                                    j0 [137]
                                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [INTERVAL_UPPERBOUND_NONEMPTY;
  IN_INTERVAL;
  DIMINDEX_3;
  FORALL_3;
  VECTOR_ADD_COMPONENT;
  VECTOR_MUL_COMPONENT;
  VEC_COMPONENT;
  REAL_MUL_RID]),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,86,85,84,83,82,90,89,92,94,97,102,113,112,111,110,109,108,107,106,116,118,123,126,128,132,131,135,136;
                                                    interval_upperbound
                                                    j0 IN
                                                    j0
                                                    ==> real_le
                                                        (interval_upperbound
                                                         j0$
                                                         1)
                                                        (vector_add a
                                                         (d % vec 1)$
                                                         1) [138]
                                                    proof
                                                      assume interval_upperbound
                                                             j0 IN
                                                             j0 [139];
                                                      (interval_upperbound
                                                      j0 IN
                                                      closed_interval
                                                      [a,
                                                       vector_add a
                                                       (d % vec 1)]) [140]
                                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,86,85,84,83,82,90,89,92,94,97,102,113,112,111,110,109,108,107,106,116,118,123,126,128,132,131,135,139;
                                                      interval_upperbound
                                                      j0 IN
                                                      closed_interval
                                                      [a,
                                                       vector_add a
                                                       (d % vec 1)]
                                                      ==> real_le
                                                          (interval_upperbound
                                                           j0$
                                                           1)
                                                          (vector_add a
                                                           (d % vec 1)$
                                                           1) [141]
                                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC
  [IN_INTERVAL;
  DIMINDEX_3;
  FORALL_3;
  VECTOR_ADD_COMPONENT;
  VECTOR_MUL_COMPONENT;
  VEC_COMPONENT;
  REAL_MUL_RID]),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,86,85,84,83,82,90,89,92,94,97,102,113,112,111,110,109,108,107,106,116,118,123,126,128,132,131,135,139;
                                                    qed
                                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "interval_upperbound (j0:real^3->bool) IN interval[a:real^3, a + d % vec 1]")
  MP_TAC),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,86,85,84,83,82,90,89,92,94,97,102,113,112,111,110,109,108,107,106,116,118,123,126,128,132,131,135,139,140,141;
                                                  qed
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "interval_upperbound (j0:real^3->bool) IN j0")
  ASSUME_TAC),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,86,85,84,83,82,90,89,92,94,97,102,113,112,111,110,109,108,107,106,116,118,123,126,128,132,131,135,137,138;
                                                qed
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(interval[cj:real^3, cj + sj % vec 1] = {})")
  ASSUME_TAC),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,86,85,84,83,82,90,89,92,94,97,102,113,112,111,110,109,108,107,106,116,118,123,126,128,132,131,133,134;
                                                real_le
                                                (interval_upperbound j0$
                                                 1)
                                                (vector_add a
                                                 (d % vec 1)$
                                                 1) [142]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "?cj:real^3 sj. &0 < sj /\\ j0 = interval[cj, cj + sj % vec 1]")
  STRIP_ASSUME_TAC),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,86,85,84,83,82,90,89,92,94,97,102,113,112,111,110,109,108,107,106,116,118,123,126,128,129,130;
                                                real_le
                                                (interval_upperbound j0$
                                                 1)
                                                (vector_add a
                                                 (d % vec 1)$
                                                 1)
                                                ==> real_lt
                                                    (interval_upperbound
                                                     k$
                                                     1)
                                                    (vector_add a
                                                     (d % vec 1)$
                                                     1) [143]
                                                proof
                                                  assume real_le
                                                         (interval_upperbound
                                                          j0$
                                                          1)
                                                         (vector_add a
                                                          (d % vec 1)$
                                                          1) [144];
                                                qed
                                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,86,85,84,83,82,90,89,92,94,97,102,113,112,111,110,109,108,107,106,116,118,123,126,128,144;
                                              qed
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "interval_upperbound (j0:real^3->bool) $ 1 <= (a + d % vec 1:real^3) $ 1")
  ASSUME_TAC),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,86,85,84,83,82,90,89,92,94,97,102,113,112,111,110,109,108,107,106,116,118,123,126,128,142,143;
                                            qed
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MESON_ASSUME_TAC [CUBE_IMP_NONEMPTY] (parse_term "~(j0:real^3->bool = {})")),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,86,85,84,83,82,90,89,92,94,97,102,113,112,111,110,109,108,107,106,116,118,123,126,127;
                                          qed
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "(j0:real^3->bool) SUBSET interval[a:real^3, a + d % vec 1]")
  ASSUME_TAC),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,86,85,84,83,82,90,89,92,94,97,102,113,112,111,110,109,108,107,106,116,118,123,124,125;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "interval_upperbound (j0:real^3->bool) $ 1 = interval_lowerbound j0 $ 1 + interval_length j0")
  ASSUME_TAC),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,86,85,84,83,82,90,89,92,94,97,102,113,112,111,110,109,108,107,106,116,118,121,122;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MESON_ASSUME_TAC [cube_dissection] (parse_term "cube(j0:real^3->bool)")),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,86,85,84,83,82,90,89,92,94,97,102,113,112,111,110,109,108,107,106,116,117;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "interval_length (k:real^3->bool) < interval_length (j0:real^3->bool)")
  ASSUME_TAC),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,86,85,84,83,82,90,89,92,94,97,102,113,112,111,110,109,108,107,106,114,115;
                                    (?j0.
                                         j0 IN D /\
                                         ~(j0 = k) /\
                                         interval_lowerbound j0$1 =
                                         interval_upperbound v$1 /\
                                         (?z'.
                                              z' IN j0 /\
                                              real_lt
                                              (interval_lowerbound v$2)
                                              (z'$2) /\
                                              real_lt (z'$2)
                                              (interval_upperbound v$2) /\
                                              real_lt
                                              (interval_lowerbound v$3)
                                              (z'$3) /\
                                              real_lt (z'$3)
                                              (interval_upperbound v$3)))
                                    ==> real_lt
                                        (interval_upperbound k$1)
                                        (vector_add a (d % vec 1)$1) [145]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "j0:real^3->bool") STRIP_ASSUME_TAC)),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,86,85,84,83,82,90,89,92,94,97,102,105;
                                    (real_lt (real_of_num 0) d /\
                                     cube_dissection D /\
                                     UNIONS D =
                                     closed_interval
                                     [a,vector_add a (d % vec 1)] /\
                                     valley D v /\
                                     k IN D /\
                                     interval_lowerbound k$1 =
                                     interval_upperbound v$1 /\
                                     (?z.
                                          z IN k /\
                                          real_lt
                                          (interval_lowerbound v$2)
                                          (z$2) /\
                                          real_lt (z$2)
                                          (interval_upperbound v$2) /\
                                          real_lt
                                          (interval_lowerbound v$3)
                                          (z$3) /\
                                          real_lt (z$3)
                                          (interval_upperbound v$3)) /\
                                     (!j'.
                                          j' IN D /\
                                          ~(j' = k) /\
                                          interval_lowerbound j'$1 =
                                          interval_upperbound v$1 /\
                                          (?z.
                                               z IN j' /\
                                               real_lt
                                               (interval_lowerbound v$
                                                2)
                                               (z$2) /\
                                               real_lt (z$2)
                                               (interval_upperbound v$
                                                2) /\
                                               real_lt
                                               (interval_lowerbound v$
                                                3)
                                               (z$3) /\
                                               real_lt (z$3)
                                               (interval_upperbound v$
                                                3))
                                          ==> real_lt
                                              (interval_length k)
                                              (interval_length j'))
                                     ==> (?j0.
                                              j0 IN D /\
                                              ~(j0 = k) /\
                                              interval_lowerbound j0$1 =
                                              interval_upperbound v$1 /\
                                              (?z'.
                                                   z' IN j0 /\
                                                   real_lt
                                                   (interval_lowerbound
                                                    v$
                                                    2)
                                                   (z'$2) /\
                                                   real_lt (z'$2)
                                                   (interval_upperbound
                                                    v$
                                                    2) /\
                                                   real_lt
                                                   (interval_lowerbound
                                                    v$
                                                    3)
                                                   (z'$3) /\
                                                   real_lt (z'$3)
                                                   (interval_upperbound
                                                    v$
                                                    3))))
                                    ==> real_lt
                                        (interval_upperbound k$1)
                                        (vector_add a (d % vec 1)$1) [146]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,86,85,84,83,82,90,89,92,94,97,102,104,145;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "D:(real^3->bool)->bool";
     parse_term "a:real^3";
     parse_term "d:real";
     parse_term "v:real^3->bool";
     parse_term "k:real^3->bool"] VALLEY_FACE_EXISTS_ANOTHER)),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,86,85,84,83,82,90,89,92,94,97,102,146;
                                  real_lt (interval_upperbound k$1)
                                  (vector_add a (d % vec 1)$1) [147]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "interval_upperbound (k:real^3->bool) $ 1 = interval_lowerbound k $ 1 + interval_length k")
  ASSUME_TAC),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,86,85,84,83,82,90,89,92,94,97,100,101;
                                  real_lt (interval_upperbound k$1)
                                  (vector_add a (d % vec 1)$1)
                                  ==> (?k'.
                                           k' IN D /\
                                           zc IN k' /\
                                           interval_lowerbound k'$1 =
                                           interval_upperbound k$1) [148]
                                  proof
                                    assume real_lt
                                           (interval_upperbound k$1)
                                           (vector_add a (d % vec 1)$1) [149];
                                    real_lt (real_of_num 0) sk
                                    ==> real_lt (zc$3)
                                        (real_add (ck$3) sk)
                                    ==> real_lt (ck$3) (zc$3)
                                    ==> real_lt (zc$2)
                                        (real_add (ck$2) sk)
                                    ==> real_lt (ck$2) (zc$2)
                                    ==> zc$1 = real_add (ck$1) sk
                                    ==> (real_le (ck$1)
                                         (real_add (ck$1) sk) /\
                                         real_le (real_add (ck$1) sk)
                                         (real_add (ck$1) sk)) /\
                                        (real_le (ck$2) (zc$2) /\
                                         real_le (zc$2)
                                         (real_add (ck$2) sk)) /\
                                        real_le (ck$3) (zc$3) /\
                                        real_le (zc$3)
                                        (real_add (ck$3) sk) [150]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,89,92,94,97,149;
                                    real_lt (real_of_num 0) sk
                                    ==> real_lt (zc$3)
                                        (interval_upperbound k$3)
                                    ==> real_lt
                                        (interval_lowerbound k$3)
                                        (zc$3)
                                    ==> real_lt (zc$2)
                                        (interval_upperbound k$2)
                                    ==> real_lt
                                        (interval_lowerbound k$2)
                                        (zc$2)
                                    ==> zc$1 = interval_upperbound k$1
                                    ==> zc IN k [151]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [IN_INTERVAL;
  DIMINDEX_3;
  FORALL_3;
  VECTOR_ADD_COMPONENT;
  VECTOR_MUL_COMPONENT;
  VEC_COMPONENT;
  REAL_MUL_RID;
  INTERVAL_LOWERBOUND_NONEMPTY;
  INTERVAL_UPPERBOUND_NONEMPTY]),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,89,92,94,97,149,150;
                                    zc IN k [152]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC
  [parse_term "(zc:real^3)$1 = interval_upperbound (k:real^3->bool) $ 1";
  parse_term "interval_lowerbound (k:real^3->bool) $ 2 < (zc:real^3) $ 2";
  parse_term "(zc:real^3) $ 2 < interval_upperbound (k:real^3->bool) $ 2";
  parse_term "interval_lowerbound (k:real^3->bool) $ 3 < (zc:real^3) $ 3";
  parse_term "(zc:real^3) $ 3 < interval_upperbound (k:real^3->bool) $ 3";
  parse_term "&0 < sk"]),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,86,85,84,83,82,90,89,92,94,97,149,151;
                                    zc IN k
                                    ==> (?k'.
                                             k' IN D /\
                                             zc IN k' /\
                                             interval_lowerbound k'$1 =
                                             interval_upperbound k$1) [153]
                                    proof
                                      assume zc IN k [154];
                                      real_lt (real_of_num 0) sk
                                      ==> (real_le (ck$1)
                                           (real_add (ck$1) sk) /\
                                           real_le (ck$2)
                                           (real_add (ck$2) sk) /\
                                           real_le (ck$3)
                                           (real_add (ck$3) sk)
                                           ==> (real_le (a$1) (ck$1) /\
                                                real_le
                                                (real_add (ck$1) sk)
                                                (real_add (a$1) d)) /\
                                               (real_le (a$2) (ck$2) /\
                                                real_le
                                                (real_add (ck$2) sk)
                                                (real_add (a$2) d)) /\
                                               real_le (a$3) (ck$3) /\
                                               real_le
                                               (real_add (ck$3) sk)
                                               (real_add (a$3) d))
                                      ==> zc$1 = real_add (ck$1) sk
                                      ==> real_lt (a$1)
                                          (real_add (ck$1) sk) [155]
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,85,84,83,82,89,92,94,149,154;
                                      real_lt (real_of_num 0) sk
                                      ==> k SUBSET
                                          closed_interval
                                          [a,vector_add a (d % vec 1)]
                                      ==> zc$1 =
                                          interval_upperbound k$1
                                      ==> real_lt (a$1) (zc$1) [156]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [SUBSET_INTERVAL;
  INTERVAL_UPPERBOUND_NONEMPTY;
  DIMINDEX_3;
  FORALL_3;
  VECTOR_ADD_COMPONENT;
  VECTOR_MUL_COMPONENT;
  VEC_COMPONENT;
  REAL_MUL_RID]),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,85,84,83,82,89,92,94,149,154,155;
                                      k SUBSET
                                      closed_interval
                                      [a,vector_add a (d % vec 1)]
                                      ==> zc$1 =
                                          interval_upperbound k$1
                                      ==> real_lt (a$1) (zc$1) [157]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "&0 < sk")),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,85,84,83,82,90,89,92,94,149,154,156;
                                      zc$1 = interval_upperbound k$1
                                      ==> real_lt (a$1) (zc$1) [158]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term "(k:real^3->bool) SUBSET interval[a:real^3,a + d % vec 1]")),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,85,84,83,82,90,89,92,94,97,149,154,157;
                                      real_lt (a$1) (zc$1) [159]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term "(zc:real^3)$1 = interval_upperbound (k:real^3->bool)$1")),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,86,85,84,83,82,90,89,92,94,97,149,154,158;
                                      real_lt (a$1) (zc$1)
                                      ==> (?k'.
                                               k' IN D /\
                                               zc IN k' /\
                                               interval_lowerbound k'$1 =
                                               interval_upperbound k$1) [160]
                                      proof
                                        assume real_lt (a$1) (zc$1) [161];
                                        (real_lt (real_add (ck$1) sk)
                                        (real_add (a$1) d)
                                        ==> closed_interval
                                            [ck,
                                             vector_add ck (sk % vec 1)] IN
                                            D /\
                                            zc IN
                                            closed_interval
                                            [ck,
                                             vector_add ck (sk % vec 1)] /\
                                            closed_interval
                                            [ck,
                                             vector_add ck (sk % vec 1)] SUBSET
                                            closed_interval
                                            [a,vector_add a (d % vec 1)]) [162]
                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,86,85,84,83,82,90,89,92,94,97,154,161;
                                        real_lt
                                        (interval_upperbound k$1)
                                        (vector_add a (d % vec 1)$1)
                                        ==> closed_interval
                                            [ck,
                                             vector_add ck (sk % vec 1)] IN
                                            D /\
                                            zc IN
                                            closed_interval
                                            [ck,
                                             vector_add ck (sk % vec 1)] /\
                                            closed_interval
                                            [a,vector_add a (d % vec 1)] SUBSET
                                            closed_interval
                                            [a,vector_add a (d % vec 1)] /\
                                            closed_interval
                                            [ck,
                                             vector_add ck (sk % vec 1)] SUBSET
                                            closed_interval
                                            [a,vector_add a (d % vec 1)] /\
                                            real_lt
                                            (interval_upperbound
                                             (closed_interval
                                             [ck,
                                              vector_add ck
                                              (sk % vec 1)])$
                                             1)
                                            (vector_add a (d % vec 1)$
                                             1) /\
                                            (interval_upperbound
                                             (closed_interval
                                             [ck,
                                              vector_add ck
                                              (sk % vec 1)])$
                                             1 =
                                             ck$1 \/
                                             interval_upperbound
                                             (closed_interval
                                             [ck,
                                              vector_add ck
                                              (sk % vec 1)])$
                                             1 =
                                             vector_add ck (sk % vec 1)$
                                             1) [163]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [SUBSET_REFL;
  INTERVAL_UPPERBOUND_NONEMPTY;
  VECTOR_ADD_COMPONENT;
  VECTOR_MUL_COMPONENT;
  VEC_COMPONENT;
  REAL_MUL_RID]),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,86,85,84,83,82,90,89,92,94,97,154,161,162;
                                        closed_interval
                                        [ck,vector_add ck (sk % vec 1)] IN
                                        D /\
                                        zc IN
                                        closed_interval
                                        [ck,vector_add ck (sk % vec 1)] /\
                                        closed_interval
                                        [a,vector_add a (d % vec 1)] SUBSET
                                        closed_interval
                                        [a,vector_add a (d % vec 1)] /\
                                        closed_interval
                                        [ck,vector_add ck (sk % vec 1)] SUBSET
                                        closed_interval
                                        [a,vector_add a (d % vec 1)] /\
                                        real_lt
                                        (interval_upperbound
                                         (closed_interval
                                         [ck,vector_add ck (sk % vec 1)])$
                                         1)
                                        (vector_add a (d % vec 1)$1) /\
                                        (interval_upperbound
                                         (closed_interval
                                         [ck,vector_add ck (sk % vec 1)])$
                                         1 =
                                         ck$1 \/
                                         interval_upperbound
                                         (closed_interval
                                         [ck,vector_add ck (sk % vec 1)])$
                                         1 =
                                         vector_add ck (sk % vec 1)$1) [164]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "interval_upperbound (k:real^3->bool)$1 <\n         (a + d % vec 1:real^3)$1")),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,86,85,84,83,82,90,89,92,94,97,149,154,161,163;
                                        !jc.
                                            zc IN jc
                                            ==> ~(jc =
                                                  closed_interval
                                                  [ck,
                                                   vector_add ck
                                                   (sk % vec 1)])
                                            ==> jc IN D
                                            ==> (?k'.
                                                     k' IN D /\
                                                     zc IN k' /\
                                                     interval_lowerbound
                                                     k'$
                                                     1 =
                                                     interval_upperbound
                                                     (closed_interval
                                                     [ck,
                                                      vector_add ck
                                                      (sk % vec 1)])$
                                                     1) [165]
                                        proof
                                          let jc be real^3->bool;
                                          assume zc IN jc [166];
                                          assume ~(jc =
                                                   closed_interval
                                                   [ck,
                                                    vector_add ck
                                                    (sk % vec 1)]) [167];
                                          assume jc IN D [168];
                                          ~(interior
                                            (closed_interval
                                            [ck,
                                             vector_add ck (sk % vec 1)]) =
                                            {}) /\
                                          ~(interior jc = {}) /\
                                          closed_interval
                                          [ck,
                                           vector_add ck (sk % vec 1)] IN
                                          D /\
                                          zc IN
                                          closed_interval
                                          [ck,
                                           vector_add ck (sk % vec 1)] /\
                                          real_lt
                                          (interval_lowerbound
                                           (closed_interval
                                           [ck,
                                            vector_add ck (sk % vec 1)])$
                                           2)
                                          (zc$2) /\
                                          real_lt (zc$2)
                                          (interval_upperbound
                                           (closed_interval
                                           [ck,
                                            vector_add ck (sk % vec 1)])$
                                           2) /\
                                          real_lt
                                          (interval_lowerbound
                                           (closed_interval
                                           [ck,
                                            vector_add ck (sk % vec 1)])$
                                           3)
                                          (zc$3) /\
                                          real_lt (zc$3)
                                          (interval_upperbound
                                           (closed_interval
                                           [ck,
                                            vector_add ck (sk % vec 1)])$
                                           3) [169]
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [CUBE_IMP_NONEMPTY_INTERIOR; cube_dissection]),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,86,85,84,83,82,90,89,92,94,97,149,154,161,168,167,166;
                                          D division_of UNIONS D /\
                                          ~(interior
                                            (closed_interval
                                            [ck,
                                             vector_add ck (sk % vec 1)]) =
                                            {}) /\
                                          ~(interior jc = {}) /\
                                          closed_interval
                                          [ck,
                                           vector_add ck (sk % vec 1)] IN
                                          D /\
                                          jc IN D /\
                                          ~(jc =
                                            closed_interval
                                            [ck,
                                             vector_add ck (sk % vec 1)]) /\
                                          zc IN
                                          closed_interval
                                          [ck,
                                           vector_add ck (sk % vec 1)] /\
                                          zc IN jc /\
                                          zc$1 =
                                          interval_upperbound
                                          (closed_interval
                                          [ck,
                                           vector_add ck (sk % vec 1)])$
                                          1 /\
                                          real_lt
                                          (interval_lowerbound
                                           (closed_interval
                                           [ck,
                                            vector_add ck (sk % vec 1)])$
                                           2)
                                          (zc$2) /\
                                          real_lt (zc$2)
                                          (interval_upperbound
                                           (closed_interval
                                           [ck,
                                            vector_add ck (sk % vec 1)])$
                                           2) /\
                                          real_lt
                                          (interval_lowerbound
                                           (closed_interval
                                           [ck,
                                            vector_add ck (sk % vec 1)])$
                                           3)
                                          (zc$3) /\
                                          real_lt (zc$3)
                                          (interval_upperbound
                                           (closed_interval
                                           [ck,
                                            vector_add ck (sk % vec 1)])$
                                           3) [170]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,86,85,84,83,82,90,89,92,94,97,149,154,161,168,167,166,169;
                                          interval_lowerbound jc$1 =
                                          interval_upperbound
                                          (closed_interval
                                          [ck,
                                           vector_add ck (sk % vec 1)])$
                                          1 [171]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (ISPECL
     [parse_term "D:(real^3->bool)->bool";
     parse_term "k:real^3->bool";
     parse_term "jc:real^3->bool";
     parse_term "zc:real^3"] DIVISION_FACE_LOWERBOUND)),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,86,85,84,83,82,90,89,92,94,97,149,154,161,168,167,166,170;
                                          jc IN D /\
                                          zc IN jc /\
                                          interval_lowerbound jc$1 =
                                          interval_upperbound
                                          (closed_interval
                                          [ck,
                                           vector_add ck (sk % vec 1)])$
                                          1 [172]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,86,85,84,83,82,90,89,92,94,97,149,154,161,168,167,166,168,166,171;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "jc:real^3->bool")),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,86,85,84,83,82,90,89,92,94,97,149,154,161,168,167,166,172;
                                        (?j'.
                                             j' IN D /\
                                             ~(j' =
                                               closed_interval
                                               [ck,
                                                vector_add ck
                                                (sk % vec 1)]) /\
                                             zc IN j')
                                        ==> (?k'.
                                                 k' IN D /\
                                                 zc IN k' /\
                                                 interval_lowerbound k'$
                                                 1 =
                                                 interval_upperbound
                                                 (closed_interval
                                                 [ck,
                                                  vector_add ck
                                                  (sk % vec 1)])$
                                                 1) [173]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "jc:real^3->bool") STRIP_ASSUME_TAC)),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,86,85,84,83,82,90,89,92,94,97,149,154,161,165;
                                        (closed_interval
                                         [ck,vector_add ck (sk % vec 1)] IN
                                         D /\
                                         zc IN
                                         closed_interval
                                         [ck,vector_add ck (sk % vec 1)] /\
                                         closed_interval
                                         [a,vector_add a (d % vec 1)] SUBSET
                                         closed_interval
                                         [a,vector_add a (d % vec 1)] /\
                                         closed_interval
                                         [ck,vector_add ck (sk % vec 1)] SUBSET
                                         closed_interval
                                         [a,vector_add a (d % vec 1)] /\
                                         real_lt
                                         (interval_upperbound
                                          (closed_interval
                                          [ck,
                                           vector_add ck (sk % vec 1)])$
                                          1)
                                         (vector_add a (d % vec 1)$1) /\
                                         (interval_upperbound
                                          (closed_interval
                                          [ck,
                                           vector_add ck (sk % vec 1)])$
                                          1 =
                                          ck$1 \/
                                          interval_upperbound
                                          (closed_interval
                                          [ck,
                                           vector_add ck (sk % vec 1)])$
                                          1 =
                                          vector_add ck (sk % vec 1)$1)
                                         ==> (?j'.
                                                  j' IN D /\
                                                  ~(j' =
                                                    closed_interval
                                                    [ck,
                                                     vector_add ck
                                                     (sk % vec 1)]) /\
                                                  zc IN j'))
                                        ==> (?k'.
                                                 k' IN D /\
                                                 zc IN k' /\
                                                 interval_lowerbound k'$
                                                 1 =
                                                 interval_upperbound
                                                 (closed_interval
                                                 [ck,
                                                  vector_add ck
                                                  (sk % vec 1)])$
                                                 1) [174]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,86,85,84,83,82,90,89,92,94,97,149,154,161,164,173;
                                        (D division_of UNIONS D /\
                                         closed_interval
                                         [ck,vector_add ck (sk % vec 1)] IN
                                         D /\
                                         zc IN
                                         closed_interval
                                         [ck,vector_add ck (sk % vec 1)] /\
                                         closed_interval
                                         [a,vector_add a (d % vec 1)] SUBSET
                                         UNIONS D /\
                                         closed_interval
                                         [ck,vector_add ck (sk % vec 1)] SUBSET
                                         closed_interval
                                         [a,vector_add a (d % vec 1)] /\
                                         1 <= 1 /\
                                         1 <= dimindex (:3) /\
                                         real_lt (a$1) (zc$1) /\
                                         real_lt (zc$1)
                                         (vector_add a (d % vec 1)$1) /\
                                         (zc$1 = ck$1 \/
                                          zc$1 =
                                          vector_add ck (sk % vec 1)$1)
                                         ==> (?j'.
                                                  j' IN D /\
                                                  ~(j' =
                                                    closed_interval
                                                    [ck,
                                                     vector_add ck
                                                     (sk % vec 1)]) /\
                                                  zc IN j'))
                                        ==> (?k'.
                                                 k' IN D /\
                                                 zc IN k' /\
                                                 interval_lowerbound k'$
                                                 1 =
                                                 interval_upperbound k$
                                                 1) [175]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [ARITH_RULE (parse_term "1 <= 1");
  DIMINDEX_3;
  ARITH_RULE (parse_term "1 <= 3")]),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,86,85,84,83,82,90,89,92,94,97,149,154,161,174;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "D:(real^3->bool)->bool";
     parse_term "a:real^3";
     parse_term "a + d % vec 1:real^3";
     parse_term "ck:real^3";
     parse_term "ck + sk % vec 1:real^3";
     parse_term "zc:real^3";
     parse_term "1"] POINT_IN_MULTIPLE_DIVISION_OF_GEN)),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,86,85,84,83,82,90,89,92,94,97,149,154,161,175;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(a:real^3)$1 < (zc:real^3)$1") ASSUME_TAC),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,86,85,84,83,82,90,89,92,94,97,149,154,159,160;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(zc:real^3) IN (k:real^3->bool)") ASSUME_TAC),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,86,85,84,83,82,90,89,92,94,97,149,152,153;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "interval_upperbound (k:real^3->bool) $ 1 < (a + d % vec 1:real^3) $ 1")
  ASSUME_TAC),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,86,85,84,83,82,90,89,92,94,97,147,148;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "(k:real^3->bool) SUBSET interval[a:real^3, a + d % vec 1]")
  ASSUME_TAC),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,86,85,84,83,82,90,89,92,94,95,96;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MESON_ASSUME_TAC []
  (parse_term "~(interval[ck:real^3,ck + sk % vec 1] = {})")),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,86,85,84,83,82,90,89,92,93;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MESON_ASSUME_TAC [CUBE_IMP_NONEMPTY] (parse_term "~(k:real^3->bool = {})")),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,86,85,84,83,82,90,89,91;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "?ck:real^3 sk. &0 < sk /\\ k = interval[ck, ck + sk % vec 1]")
  STRIP_ASSUME_TAC),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,86,85,84,83,82,87,88;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,81;
                      !z.
                          z$1 = interval_upperbound k$1 /\
                          real_lt (interval_lowerbound k$2) (z$2) /\
                          real_lt (z$2) (interval_upperbound k$2) /\
                          real_lt (interval_lowerbound k$3) (z$3) /\
                          real_lt (z$3) (interval_upperbound k$3)
                          ==> (?k'.
                                   k' IN D /\
                                   z IN k' /\
                                   interval_lowerbound k'$1 =
                                   interval_upperbound k$1) [176]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "zc:real^3")),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,80;
                      !j.
                          j IN D /\
                          interval_lowerbound j$1 =
                          interval_upperbound k$1 /\
                          (?z.
                               z IN j /\
                               real_lt (interval_lowerbound k$2) (z$2) /\
                               real_lt (z$2) (interval_upperbound k$2) /\
                               real_lt (interval_lowerbound k$3) (z$3) /\
                               real_lt (z$3) (interval_upperbound k$3))
                          ==> real_le (interval_lowerbound k$2)
                              (interval_lowerbound j$2) /\
                              real_le (interval_upperbound j$2)
                              (interval_upperbound k$2) /\
                              real_le (interval_lowerbound k$3)
                              (interval_lowerbound j$3) /\
                              real_le (interval_upperbound j$3)
                              (interval_upperbound k$3) [177]
                      proof
                        let j be real^3->bool;
                        !z''.
                            real_lt (z''$3) (interval_upperbound k$3)
                            ==> real_lt (interval_lowerbound k$3)
                                (z''$3)
                            ==> real_lt (z''$2)
                                (interval_upperbound k$2)
                            ==> real_lt (interval_lowerbound k$2)
                                (z''$2)
                            ==> z'' IN j
                            ==> interval_lowerbound j$1 =
                                interval_upperbound k$1
                            ==> j IN D
                            ==> real_le (interval_lowerbound k$2)
                                (interval_lowerbound j$2) /\
                                real_le (interval_upperbound j$2)
                                (interval_upperbound k$2) /\
                                real_le (interval_lowerbound k$3)
                                (interval_lowerbound j$3) /\
                                real_le (interval_upperbound j$3)
                                (interval_upperbound k$3) [178]
                        proof
                          let z'' be real^3;
                          assume real_lt (z''$3)
                                 (interval_upperbound k$3) [179];
                          assume real_lt (interval_lowerbound k$3)
                                 (z''$3) [180];
                          assume real_lt (z''$2)
                                 (interval_upperbound k$2) [181];
                          assume real_lt (interval_lowerbound k$2)
                                 (z''$2) [182];
                          assume z'' IN j [183];
                          assume interval_lowerbound j$1 =
                                 interval_upperbound k$1 [184];
                          assume j IN D [185];
                          (?z.
                               z IN k /\
                               real_lt (interval_lowerbound v$2) (z$2) /\
                               real_lt (z$2) (interval_upperbound v$2) /\
                               real_lt (interval_lowerbound v$3) (z$3) /\
                               real_lt (z$3) (interval_upperbound v$3)) /\
                          (!j'.
                               j' IN D /\
                               ~(j' = k) /\
                               interval_lowerbound j'$1 =
                               interval_upperbound v$1 /\
                               (?z.
                                    z IN j' /\
                                    real_lt (interval_lowerbound v$2)
                                    (z$2) /\
                                    real_lt (z$2)
                                    (interval_upperbound v$2) /\
                                    real_lt (interval_lowerbound v$3)
                                    (z$3) /\
                                    real_lt (z$3)
                                    (interval_upperbound v$3))
                               ==> real_lt (interval_length k)
                                   (interval_length j')) /\
                          (?z.
                               z IN j /\
                               real_lt (interval_lowerbound k$2) (z$2) /\
                               real_lt (z$2) (interval_upperbound k$2) /\
                               real_lt (interval_lowerbound k$3) (z$3) /\
                               real_lt (z$3) (interval_upperbound k$3)) [186]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,185,184,183,182,181,180,179;
                          real_lt (real_of_num 0) d /\
                          cube_dissection D /\
                          UNIONS D =
                          closed_interval [a,vector_add a (d % vec 1)] /\
                          valley D v /\
                          k IN D /\
                          interval_lowerbound k$1 =
                          interval_upperbound v$1 /\
                          (?z.
                               z IN k /\
                               real_lt (interval_lowerbound v$2) (z$2) /\
                               real_lt (z$2) (interval_upperbound v$2) /\
                               real_lt (interval_lowerbound v$3) (z$3) /\
                               real_lt (z$3) (interval_upperbound v$3)) /\
                          (!j'.
                               j' IN D /\
                               ~(j' = k) /\
                               interval_lowerbound j'$1 =
                               interval_upperbound v$1 /\
                               (?z.
                                    z IN j' /\
                                    real_lt (interval_lowerbound v$2)
                                    (z$2) /\
                                    real_lt (z$2)
                                    (interval_upperbound v$2) /\
                                    real_lt (interval_lowerbound v$3)
                                    (z$3) /\
                                    real_lt (z$3)
                                    (interval_upperbound v$3))
                               ==> real_lt (interval_length k)
                                   (interval_length j')) /\
                          j IN D /\
                          interval_lowerbound j$1 =
                          interval_upperbound k$1 /\
                          (?z.
                               z IN j /\
                               real_lt (interval_lowerbound k$2) (z$2) /\
                               real_lt (z$2) (interval_upperbound k$2) /\
                               real_lt (interval_lowerbound k$3) (z$3) /\
                               real_lt (z$3) (interval_upperbound k$3)) [187]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,185,184,183,182,181,180,179,186;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (ISPECL
     [parse_term "D:(real^3->bool)->bool";
     parse_term "a:real^3";
     parse_term "d:real";
     parse_term "v:real^3->bool";
     parse_term "k:real^3->bool";
     parse_term "j:real^3->bool"] VALLEY_DESCENT_CONTAINMENT)),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,185,184,183,182,181,180,179,187;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,178;
                      !k'.
                          k' IN D /\
                          interval_lowerbound k'$1 =
                          interval_upperbound k$1 /\
                          (?z.
                               z IN k' /\
                               real_lt (interval_lowerbound k$2) (z$2) /\
                               real_lt (z$2) (interval_upperbound k$2) /\
                               real_lt (interval_lowerbound k$3) (z$3) /\
                               real_lt (z$3) (interval_upperbound k$3))
                          ==> real_le (interval_lowerbound k$2)
                              (interval_lowerbound k'$2) /\
                              real_le (interval_upperbound k'$2)
                              (interval_upperbound k$2) /\
                              real_le (interval_lowerbound k$3)
                              (interval_lowerbound k'$3) /\
                              real_le (interval_upperbound k'$3)
                              (interval_upperbound k$3) [188]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "j:real^3->bool")),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,177;
                      !j.
                          j IN D /\
                          interval_lowerbound j$1 =
                          interval_upperbound k$1 /\
                          (?z.
                               z IN j /\
                               real_lt (interval_lowerbound k$2) (z$2) /\
                               real_lt (z$2) (interval_upperbound k$2) /\
                               real_lt (interval_lowerbound k$3) (z$3) /\
                               real_lt (z$3) (interval_upperbound k$3))
                          ==> real_lt (interval_length j)
                              (interval_length k) [189]
                      proof
                        let j be real^3->bool;
                        !z''.
                            real_lt (z''$3) (interval_upperbound k$3)
                            ==> real_lt (interval_lowerbound k$3)
                                (z''$3)
                            ==> real_lt (z''$2)
                                (interval_upperbound k$2)
                            ==> real_lt (interval_lowerbound k$2)
                                (z''$2)
                            ==> z'' IN j
                            ==> interval_lowerbound j$1 =
                                interval_upperbound k$1
                            ==> j IN D
                            ==> real_lt (interval_length j)
                                (interval_length k) [190]
                        proof
                          let z'' be real^3;
                          assume real_lt (z''$3)
                                 (interval_upperbound k$3) [191];
                          assume real_lt (interval_lowerbound k$3)
                                 (z''$3) [192];
                          assume real_lt (z''$2)
                                 (interval_upperbound k$2) [193];
                          assume real_lt (interval_lowerbound k$2)
                                 (z''$2) [194];
                          assume z'' IN j [195];
                          assume interval_lowerbound j$1 =
                                 interval_upperbound k$1 [196];
                          assume j IN D [197];
                          real_lt (z''$3) (interval_upperbound k$3)
                          ==> real_lt (interval_lowerbound k$3) (z''$3)
                          ==> real_lt (z''$2) (interval_upperbound k$2)
                          ==> real_lt (interval_lowerbound k$2) (z''$2)
                          ==> z'' IN k
                          ==> interval_lowerbound k$1 =
                              interval_upperbound k$1
                          ==> F [198]
                          proof
                            assume real_lt (z''$3)
                                   (interval_upperbound k$3) [199];
                            assume real_lt (interval_lowerbound k$3)
                                   (z''$3) [200];
                            assume real_lt (z''$2)
                                   (interval_upperbound k$2) [201];
                            assume real_lt (interval_lowerbound k$2)
                                   (z''$2) [202];
                            assume z'' IN k [203];
                            assume interval_lowerbound k$1 =
                                   interval_upperbound k$1 [204];
                            !a' d'.
                                k =
                                closed_interval
                                [a',vector_add a' (d' % vec 1)]
                                ==> real_lt (real_of_num 0) d'
                                ==> real_lt (real_of_num 0)
                                    (interval_length k) [205]
                            proof
                              let a' be real^3;
                              let d' be real;
                              assume (k =
                                     closed_interval
                                     [a',vector_add a' (d' % vec 1)]) [206];
                              assume real_lt (real_of_num 0) d' [207];
                              real_lt (real_of_num 0)
                              (real_max d' (real_of_num 0)) [208]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,74,204,203,202,201,200,199,207,206;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [INTERVAL_LENGTH_CUBE]),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,74,204,203,202,201,200,199,207,206,208;
                            (?a d.
                                 real_lt (real_of_num 0) d /\
                                 k =
                                 closed_interval
                                 [a,vector_add a (d % vec 1)])
                            ==> real_lt (real_of_num 0)
                                (interval_length k) [209]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,74,204,203,202,201,200,199,205;
                            cube k
                            ==> real_lt (real_of_num 0)
                                (interval_length k) [210]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [cube]),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,74,204,203,202,201,200,199,209;
                            real_lt (real_of_num 0) (interval_length k) [211]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "cube(k:real^3->bool)")),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,74,204,203,202,201,200,199,210;
                            real_lt (real_of_num 0) (interval_length k)
                            ==> ~(real_sub (interval_upperbound k$1)
                                  (interval_upperbound v$1) =
                                  interval_length k) [212]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,74,204,203,202,201,200,199;
                            ~(real_sub (interval_upperbound k$1)
                              (interval_upperbound v$1) =
                              interval_length k) [213]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "&0 < interval_length(k:real^3->bool)") MP_TAC),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,74,204,203,202,201,200,199,211,212;
                            (cube k
                             ==> real_sub (interval_upperbound k$1)
                                 (interval_lowerbound k$1) =
                                 interval_length k)
                            ==> F [214]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,74,204,203,202,201,200,199,213;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL [parse_term "k:real^3->bool"; parse_term "1"]
     INTERVAL_LENGTH_CUBE_COMPONENT)),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,74,204,203,202,201,200,199,214;
                          ~(j = k) [215]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,197,196,195,194,193,192,191,198;
                          ~(j = k)
                          ==> real_lt (interval_length j)
                              (interval_length k) [216]
                          proof
                            assume ~(j = k) [217];
                            (?z.
                                 z IN k /\
                                 real_lt (interval_lowerbound v$2)
                                 (z$2) /\
                                 real_lt (z$2)
                                 (interval_upperbound v$2) /\
                                 real_lt (interval_lowerbound v$3)
                                 (z$3) /\
                                 real_lt (z$3)
                                 (interval_upperbound v$3)) /\
                            (!j'.
                                 j' IN D /\
                                 ~(j' = k) /\
                                 interval_lowerbound j'$1 =
                                 interval_upperbound v$1 /\
                                 (?z.
                                      z IN j' /\
                                      real_lt (interval_lowerbound v$2)
                                      (z$2) /\
                                      real_lt (z$2)
                                      (interval_upperbound v$2) /\
                                      real_lt (interval_lowerbound v$3)
                                      (z$3) /\
                                      real_lt (z$3)
                                      (interval_upperbound v$3))
                                 ==> real_lt (interval_length k)
                                     (interval_length j')) /\
                            (?z.
                                 z IN j /\
                                 real_lt (interval_lowerbound k$2)
                                 (z$2) /\
                                 real_lt (z$2)
                                 (interval_upperbound k$2) /\
                                 real_lt (interval_lowerbound k$3)
                                 (z$3) /\
                                 real_lt (z$3)
                                 (interval_upperbound k$3)) [218]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,197,196,195,194,193,192,191,217;
                            real_lt (real_of_num 0) d /\
                            cube_dissection D /\
                            UNIONS D =
                            closed_interval
                            [a,vector_add a (d % vec 1)] /\
                            valley D v /\
                            k IN D /\
                            interval_lowerbound k$1 =
                            interval_upperbound v$1 /\
                            (?z.
                                 z IN k /\
                                 real_lt (interval_lowerbound v$2)
                                 (z$2) /\
                                 real_lt (z$2)
                                 (interval_upperbound v$2) /\
                                 real_lt (interval_lowerbound v$3)
                                 (z$3) /\
                                 real_lt (z$3)
                                 (interval_upperbound v$3)) /\
                            (!j'.
                                 j' IN D /\
                                 ~(j' = k) /\
                                 interval_lowerbound j'$1 =
                                 interval_upperbound v$1 /\
                                 (?z.
                                      z IN j' /\
                                      real_lt (interval_lowerbound v$2)
                                      (z$2) /\
                                      real_lt (z$2)
                                      (interval_upperbound v$2) /\
                                      real_lt (interval_lowerbound v$3)
                                      (z$3) /\
                                      real_lt (z$3)
                                      (interval_upperbound v$3))
                                 ==> real_lt (interval_length k)
                                     (interval_length j')) /\
                            j IN D /\
                            interval_lowerbound j$1 =
                            interval_upperbound k$1 /\
                            (?z.
                                 z IN j /\
                                 real_lt (interval_lowerbound k$2)
                                 (z$2) /\
                                 real_lt (z$2)
                                 (interval_upperbound k$2) /\
                                 real_lt (interval_lowerbound k$3)
                                 (z$3) /\
                                 real_lt (z$3)
                                 (interval_upperbound k$3)) [219]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,197,196,195,194,193,192,191,217,218;
                            real_le (interval_lowerbound k$2)
                            (interval_lowerbound j$2) /\
                            real_le (interval_upperbound j$2)
                            (interval_upperbound k$2) /\
                            real_le (interval_lowerbound k$3)
                            (interval_lowerbound j$3) /\
                            real_le (interval_upperbound j$3)
                            (interval_upperbound k$3) [220]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (ISPECL
     [parse_term "D:(real^3->bool)->bool";
     parse_term "a:real^3";
     parse_term "d:real";
     parse_term "v:real^3->bool";
     parse_term "k:real^3->bool";
     parse_term "j:real^3->bool"] VALLEY_DESCENT_CONTAINMENT)),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,197,196,195,194,193,192,191,217,219;
                            real_le (interval_upperbound j$3)
                            (interval_upperbound k$3)
                            ==> real_le (interval_lowerbound k$3)
                                (interval_lowerbound j$3)
                            ==> real_le (interval_upperbound j$2)
                                (interval_upperbound k$2)
                            ==> real_le (interval_lowerbound k$2)
                                (interval_lowerbound j$2)
                            ==> real_lt (interval_length j)
                                (interval_length k) [221]
                            proof
                              assume real_le (interval_upperbound j$3)
                                     (interval_upperbound k$3) [222];
                              assume real_le (interval_lowerbound k$3)
                                     (interval_lowerbound j$3) [223];
                              assume real_le (interval_upperbound j$2)
                                     (interval_upperbound k$2) [224];
                              assume real_le (interval_lowerbound k$2)
                                     (interval_lowerbound j$2) [225];
                              cube j
                              ==> real_lt (interval_length j)
                                  (interval_length k) [226]
                              proof
                                assume cube j [227];
                                real_sub (interval_upperbound j$2)
                                (interval_lowerbound j$2) =
                                interval_length j
                                ==> real_sub (interval_upperbound k$2)
                                    (interval_lowerbound k$2) =
                                    interval_length k
                                ==> real_le (interval_length j)
                                    (interval_length k) [228]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,197,196,195,194,193,192,191,217,225,224,223,222,227;
                                (cube j
                                 ==> real_sub (interval_upperbound j$2)
                                     (interval_lowerbound j$2) =
                                     interval_length j)
                                ==> (cube k
                                     ==> real_sub
                                         (interval_upperbound k$2)
                                         (interval_lowerbound k$2) =
                                         interval_length k)
                                ==> real_le (interval_length j)
                                    (interval_length k) [229]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,197,196,195,194,193,192,191,217,225,224,223,222,227,228;
                                (cube k
                                 ==> real_sub (interval_upperbound k$2)
                                     (interval_lowerbound k$2) =
                                     interval_length k)
                                ==> real_le (interval_length j)
                                    (interval_length k) [230]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL [parse_term "j:real^3->bool"; parse_term "2"]
     INTERVAL_LENGTH_CUBE_COMPONENT)),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,197,196,195,194,193,192,191,217,225,224,223,222,227,229;
                                real_le (interval_length j)
                                (interval_length k) [231]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL [parse_term "k:real^3->bool"; parse_term "2"]
     INTERVAL_LENGTH_CUBE_COMPONENT)),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,197,196,195,194,193,192,191,217,225,224,223,222,227,230;
                                ~(interval_length j =
                                  interval_length k) [232]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [pairwise]),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,197,196,195,194,193,192,191,217,225,224,223,222,227;
                                real_le (interval_length j)
                                (interval_length k) /\
                                ~(interval_length j =
                                  interval_length k) [233]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,197,196,195,194,193,192,191,217,225,224,223,222,227,231,232;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "x <= y /\\ ~(x = y) ==> x < y"))),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,197,196,195,194,193,192,191,217,225,224,223,222,227,233;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MESON_ASSUME_TAC [cube_dissection] (parse_term "cube(j:real^3->bool)")),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,197,196,195,194,193,192,191,217,225,224,223,222,226;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "interval_lowerbound (k:real^3->bool) $ 2 <=\n         interval_lowerbound (j:real^3->bool) $ 2 /\\\n       interval_upperbound j $ 2 <= interval_upperbound k $ 2 /\\\n       interval_lowerbound k $ 3 <= interval_lowerbound j $ 3 /\\\n       interval_upperbound j $ 3 <= interval_upperbound k $ 3")
  STRIP_ASSUME_TAC),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,197,196,195,194,193,192,191,217,220,221;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(j:real^3->bool = k)") ASSUME_TAC),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,197,196,195,194,193,192,191,215,216;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,190;
                      !k'.
                          k' IN D /\
                          interval_lowerbound k'$1 =
                          interval_upperbound k$1 /\
                          (?z.
                               z IN k' /\
                               real_lt (interval_lowerbound k$2) (z$2) /\
                               real_lt (z$2) (interval_upperbound k$2) /\
                               real_lt (interval_lowerbound k$3) (z$3) /\
                               real_lt (z$3) (interval_upperbound k$3))
                          ==> real_lt (interval_length k')
                              (interval_length k) [234]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "j:real^3->bool")),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,189;
                      (!z.
                           z$1 = interval_upperbound k$1 /\
                           real_lt (interval_lowerbound k$2) (z$2) /\
                           real_lt (z$2) (interval_upperbound k$2) /\
                           real_lt (interval_lowerbound k$3) (z$3) /\
                           real_lt (z$3) (interval_upperbound k$3)
                           ==> (?k'.
                                    k' IN D /\
                                    z IN k' /\
                                    interval_lowerbound k'$1 =
                                    interval_upperbound k$1)) /\
                      (!k'.
                           k' IN D /\
                           interval_lowerbound k'$1 =
                           interval_upperbound k$1 /\
                           (?z.
                                z IN k' /\
                                real_lt (interval_lowerbound k$2) (z$2) /\
                                real_lt (z$2) (interval_upperbound k$2) /\
                                real_lt (interval_lowerbound k$3) (z$3) /\
                                real_lt (z$3) (interval_upperbound k$3))
                           ==> real_le (interval_lowerbound k$2)
                               (interval_lowerbound k'$2) /\
                               real_le (interval_upperbound k'$2)
                               (interval_upperbound k$2) /\
                               real_le (interval_lowerbound k$3)
                               (interval_lowerbound k'$3) /\
                               real_le (interval_upperbound k'$3)
                               (interval_upperbound k$3)) /\
                      (!k'.
                           k' IN D /\
                           interval_lowerbound k'$1 =
                           interval_upperbound k$1 /\
                           (?z.
                                z IN k' /\
                                real_lt (interval_lowerbound k$2) (z$2) /\
                                real_lt (z$2) (interval_upperbound k$2) /\
                                real_lt (interval_lowerbound k$3) (z$3) /\
                                real_lt (z$3) (interval_upperbound k$3))
                           ==> real_lt (interval_length k')
                               (interval_length k)) [235]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,176,188,234;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,79,235;
                    cube k /\
                    (!z.
                         z$1 = interval_upperbound k$1 /\
                         real_lt (interval_lowerbound k$2) (z$2) /\
                         real_lt (z$2) (interval_upperbound k$2) /\
                         real_lt (interval_lowerbound k$3) (z$3) /\
                         real_lt (z$3) (interval_upperbound k$3)
                         ==> (?k'.
                                  k' IN D /\
                                  z IN k' /\
                                  interval_lowerbound k'$1 =
                                  interval_upperbound k$1)) /\
                    (!k'.
                         k' IN D /\
                         interval_lowerbound k'$1 =
                         interval_upperbound k$1 /\
                         (?z.
                              z IN k' /\
                              real_lt (interval_lowerbound k$2) (z$2) /\
                              real_lt (z$2) (interval_upperbound k$2) /\
                              real_lt (interval_lowerbound k$3) (z$3) /\
                              real_lt (z$3) (interval_upperbound k$3))
                         ==> real_le (interval_lowerbound k$2)
                             (interval_lowerbound k'$2) /\
                             real_le (interval_upperbound k'$2)
                             (interval_upperbound k$2) /\
                             real_le (interval_lowerbound k$3)
                             (interval_lowerbound k'$3) /\
                             real_le (interval_upperbound k'$3)
                             (interval_upperbound k$3)) /\
                    (!k'.
                         k' IN D /\
                         interval_lowerbound k'$1 =
                         interval_upperbound k$1 /\
                         (?z.
                              z IN k' /\
                              real_lt (interval_lowerbound k$2) (z$2) /\
                              real_lt (z$2) (interval_upperbound k$2) /\
                              real_lt (interval_lowerbound k$3) (z$3) /\
                              real_lt (z$3) (interval_upperbound k$3))
                         ==> real_lt (interval_length k')
                             (interval_length k)) [236]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MESON_ASSUME_TAC [cube_dissection] (parse_term "cube(k:real^3->bool)")),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,78;
                    valley D k [237]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [valley]),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,236;
                    k IN D /\
                    real_lt (interval_length k) (interval_length v) /\
                    valley D k [238]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,237;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "k:real^3->bool")),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,77,238;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "interval_length (k:real^3->bool) < interval_length (v:real^3->bool)")
  ASSUME_TAC),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,74,73,72,71,70,69,68,67,75,76;
                (?x.
                     (x IN D /\
                      interval_lowerbound x$1 = interval_upperbound v$1 /\
                      (?z.
                           z IN x /\
                           real_lt (interval_lowerbound v$2) (z$2) /\
                           real_lt (z$2) (interval_upperbound v$2) /\
                           real_lt (interval_lowerbound v$3) (z$3) /\
                           real_lt (z$3) (interval_upperbound v$3))) /\
                     (!y.
                          (y IN D /\
                           interval_lowerbound y$1 =
                           interval_upperbound v$1 /\
                           (?z.
                                z IN y /\
                                real_lt (interval_lowerbound v$2) (z$2) /\
                                real_lt (z$2) (interval_upperbound v$2) /\
                                real_lt (interval_lowerbound v$3) (z$3) /\
                                real_lt (z$3) (interval_upperbound v$3))) /\
                          ~(y = x)
                          ==> real_lt (interval_length x)
                              (interval_length y)))
                ==> (?k.
                         k IN D /\
                         real_lt (interval_length k)
                         (interval_length v) /\
                         valley D k) [239]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "k:real^3->bool") STRIP_ASSUME_TAC)),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,66;
                (?x.
                     x IN
                     {k | k IN D /\
                          interval_lowerbound k$1 =
                          interval_upperbound v$1 /\
                          (?z.
                               z IN k /\
                               real_lt (interval_lowerbound v$2) (z$2) /\
                               real_lt (z$2) (interval_upperbound v$2) /\
                               real_lt (interval_lowerbound v$3) (z$3) /\
                               real_lt (z$3) (interval_upperbound v$3))} /\
                     (!y.
                          y IN
                          {k | k IN D /\
                               interval_lowerbound k$1 =
                               interval_upperbound v$1 /\
                               (?z.
                                    z IN k /\
                                    real_lt (interval_lowerbound v$2)
                                    (z$2) /\
                                    real_lt (z$2)
                                    (interval_upperbound v$2) /\
                                    real_lt (interval_lowerbound v$3)
                                    (z$3) /\
                                    real_lt (z$3)
                                    (interval_upperbound v$3))} /\
                          ~(y = x)
                          ==> real_lt (interval_length x)
                              (interval_length y)))
                ==> (?k.
                         k IN D /\
                         real_lt (interval_length k)
                         (interval_length v) /\
                         valley D k) [240]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,239;
                (FINITE
                 {k | k IN D /\
                      interval_lowerbound k$1 = interval_upperbound v$1 /\
                      (?z.
                           z IN k /\
                           real_lt (interval_lowerbound v$2) (z$2) /\
                           real_lt (z$2) (interval_upperbound v$2) /\
                           real_lt (interval_lowerbound v$3) (z$3) /\
                           real_lt (z$3) (interval_upperbound v$3))} /\
                 ~({k | k IN D /\
                        interval_lowerbound k$1 =
                        interval_upperbound v$1 /\
                        (?z.
                             z IN k /\
                             real_lt (interval_lowerbound v$2) (z$2) /\
                             real_lt (z$2) (interval_upperbound v$2) /\
                             real_lt (interval_lowerbound v$3) (z$3) /\
                             real_lt (z$3) (interval_upperbound v$3))} =
                   {}) /\
                 pairwise
                 (\x y. ~(interval_length x = interval_length y))
                 {k | k IN D /\
                      interval_lowerbound k$1 = interval_upperbound v$1 /\
                      (?z.
                           z IN k /\
                           real_lt (interval_lowerbound v$2) (z$2) /\
                           real_lt (z$2) (interval_upperbound v$2) /\
                           real_lt (interval_lowerbound v$3) (z$3) /\
                           real_lt (z$3) (interval_upperbound v$3))}
                 ==> (?x.
                          x IN
                          {k | k IN D /\
                               interval_lowerbound k$1 =
                               interval_upperbound v$1 /\
                               (?z.
                                    z IN k /\
                                    real_lt (interval_lowerbound v$2)
                                    (z$2) /\
                                    real_lt (z$2)
                                    (interval_upperbound v$2) /\
                                    real_lt (interval_lowerbound v$3)
                                    (z$3) /\
                                    real_lt (z$3)
                                    (interval_upperbound v$3))} /\
                          (!y.
                               y IN
                               {k | k IN D /\
                                    interval_lowerbound k$1 =
                                    interval_upperbound v$1 /\
                                    (?z.
                                         z IN k /\
                                         real_lt
                                         (interval_lowerbound v$2)
                                         (z$2) /\
                                         real_lt (z$2)
                                         (interval_upperbound v$2) /\
                                         real_lt
                                         (interval_lowerbound v$3)
                                         (z$3) /\
                                         real_lt (z$3)
                                         (interval_upperbound v$3))} /\
                               ~(y = x)
                               ==> real_lt (interval_length x)
                                   (interval_length y))))
                ==> (?k.
                         k IN D /\
                         real_lt (interval_length k)
                         (interval_length v) /\
                         valley D k) [241]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,65,240;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "interval_length:(real^3->bool)->real";
     parse_term
       "{k:real^3->bool | k IN D /\\\n       interval_lowerbound k $ 1 = interval_upperbound (v:real^3->bool) $ 1 /\\\n       (?z:real^3. z IN k /\\\n            interval_lowerbound (v:real^3->bool) $ 2 < z$2 /\\\n            z$2 < interval_upperbound (v:real^3->bool) $ 2 /\\\n            interval_lowerbound (v:real^3->bool) $ 3 < z$3 /\\\n            z$3 < interval_upperbound (v:real^3->bool) $ 3)}"]
     FINITE_PAIRWISE_MINIMUM)),7,6,5,4,9,11,13,52,51,50,49,48,47,46,54,241;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MESON_ASSUME_TAC [cube_dissection]
  (parse_term
     "pairwise (\\k:real^3->bool k'. ~(interval_length k = interval_length k')) D")),7,6,5,4,9,11,13,52,51,50,49,48,47,46,53;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "?k0:real^3->bool. k0 IN D /\\\n       interval_lowerbound k0 $ 1 = interval_upperbound (v:real^3->bool) $ 1 /\\\n       (?z:real^3. z IN k0 /\\\n            interval_lowerbound (v:real^3->bool) $ 2 < z$2 /\\\n            z$2 < interval_upperbound (v:real^3->bool) $ 2 /\\\n            interval_lowerbound (v:real^3->bool) $ 3 < z$3 /\\\n            z$3 < interval_upperbound (v:real^3->bool) $ 3)")
  STRIP_ASSUME_TAC),7,6,5,4,9,11,13,44,45;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MESON_ASSUME_TAC [valley] (parse_term "cube(v:real^3->bool)")),7,6,5,4,9,11,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MESON_ASSUME_TAC [division_of] (parse_term "FINITE(D:(real^3->bool)->bool)")),7,6,5,4,9,10;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MESON_ASSUME_TAC [cube_dissection]
  (parse_term "(D:(real^3->bool)->bool) division_of UNIONS D")),7,6,5,4,8;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* Impossibility: no cube dissection of an interval can have a valley *)

let VALLEY_IMPOSSIBLE = Miz3_inline.prove
 (`!D (a:real^3) d (v:real^3->bool).
    &0 < d /\
    cube_dissection D /\
    UNIONS D = interval[a, a + d % vec 1] /\
    valley D v ==> F`,
  ("@binding:100/cubedissection.ml:1540:4:VALLEY_IMPOSSIBLE:0", {miz|forall D a d v.
    &0 < d /\
    cube_dissection D /\
    UNIONS D = interval [a,a + d % vec 1] /\
    valley D v
    ==> false
proof
  let D be (real^3->bool)->bool;
  let a be real^3;
  let d be real;
  let v be real^3->bool;
  assume &0 < d /\
  cube_dissection D /\
  UNIONS D = interval [a,a + d % vec 1] /\
  valley D v [hyp];
  D division_of UNIONS D [fact] by (MESON_ASSUME_TAC [cube_dissection]
    `(D:(real^3->bool)->bool) division_of UNIONS D` THEN FIRST_ASSUM ACCEPT_TAC), hyp;
  FINITE D [fact2] by (MESON_ASSUME_TAC [division_of] `FINITE(D:(real^3->bool)->bool)` THEN FIRST_ASSUM ACCEPT_TAC), hyp, fact;
  forall n.
      (forall m.
           m < n
           ==> (forall v.
                    CARD
                    {k | k IN D /\ interval_length k < interval_length v} =
                    m /\
                    valley D v
                    ==> false))
      ==> (forall v.
               CARD {k | k IN D /\ interval_length k < interval_length v} =
               n /\
               valley D v
               ==> false) [sufficient2]
  proof
    let n be num;
    assume forall m.
        m < n
        ==> (forall v.
                 CARD {k | k IN D /\ interval_length k < interval_length v} =
                 m /\
                 valley D v
                 ==> false) [hyp2];
    now [sufficient3]
      let v' be real^3->bool;
      thus CARD {k | k IN D /\ interval_length k < interval_length v'} = n /\
      valley D v'
      ==> false
      proof
        assume CARD {k | k IN D /\ interval_length k < interval_length v'} = n /\
        valley D v' [hyp3];
        now [sufficient6]
          let k be real^3->bool;
          assume k IN D [hyp4];
          assume interval_length k < interval_length v' [hyp5];
          assume valley D k [hyp6];
          thus false
          proof
            CARD {k' | k' IN D /\ interval_length k' < interval_length k} < n
            ==> (forall v.
                     CARD {k | k IN D /\ interval_length k < interval_length v} =
                     CARD {k' | k' IN D /\ interval_length k' < interval_length k} /\
                     valley D v
                     ==> false) [fact3] by SPEC
              `CARD {k':real^3->bool | k' IN (D:(real^3->bool)->bool) /\
                       interval_length k' < interval_length (k:real^3->bool)}`, hyp2;
            CARD {k' | k' IN D /\ interval_length k' < interval_length k} < n [first]
            proof
              {k' | k' IN D /\ interval_length k' < interval_length k} PSUBSET
              {k' | k' IN D /\ interval_length k' < interval_length v'} [fact4]
              proof
                (forall x.
                     x IN D /\ interval_length x < interval_length k
                     ==> x IN D /\ interval_length x < interval_length v') /\
                ~({k' | k' IN D /\ interval_length k' < interval_length k} =
                  {k' | k' IN D /\ interval_length k' < interval_length v'}) [sufficient9]
                proof
                  thus forall x.
                      x IN D /\ interval_length x < interval_length k
                      ==> x IN D /\ interval_length x < interval_length v' by ASM_MESON_TAC [REAL_LT_TRANS], hyp, fact, fact2, hyp3, hyp4, hyp5, hyp6;
                  thus ~({k' | k' IN D /\ interval_length k' < interval_length k} =
                    {k' | k' IN D /\ interval_length k' < interval_length v'})
                  proof
                    ~(forall x.
                          x IN D /\ interval_length x < interval_length k <=>
                          x IN D /\ interval_length x < interval_length v') [sufficient10] by (DISCH_THEN ((o) MP_TAC (SPEC `k:real^3->bool`)) THEN ASM_REWRITE_TAC [REAL_LT_REFL]), hyp, fact, fact2, hyp3, hyp4, hyp5, hyp6;
                  qed by REWRITE_TAC [EXTENSION; IN_ELIM_THM], sufficient10;
                end;
              qed by REWRITE_TAC [PSUBSET; SUBSET; IN_ELIM_THM], sufficient9;
              FINITE {k' | k' IN D /\ interval_length k' < interval_length v'} [fact5] by MATCH_MP_TAC FINITE_RESTRICT, fact2;
              CARD {k' | k' IN D /\ interval_length k' < interval_length k} <
              CARD {k' | k' IN D /\ interval_length k' < interval_length v'} [first2]
              proof
                {k' | k' IN D /\ interval_length k' < interval_length k} PSUBSET
                {k' | k' IN D /\ interval_length k' < interval_length v'} /\
                FINITE {k' | k' IN D /\ interval_length k' < interval_length v'} [sufficient8] by ASM_REWRITE_TAC [], hyp, fact, fact2, hyp3, hyp4, hyp5, hyp6, fact4, fact5;
              qed by MATCH_MP_TAC CARD_PSUBSET, sufficient8;
              CARD {k' | k' IN D /\ interval_length k' < interval_length k} <
              CARD {k' | k' IN D /\ interval_length k' < interval_length v'}
              ==> CARD {k' | k' IN D /\ interval_length k' < interval_length k} < n [second] by hyp, fact, fact2, hyp3, hyp4, hyp5, hyp6, fact4, fact5 from ASM_REWRITE_TAC [];
            qed by SUBGOAL_THEN
              `CARD {k':real^3->bool | k' IN (D:(real^3->bool)->bool) /\
                           interval_length k' < interval_length (k:real^3->bool)}
                     < CARD {k':real^3->bool | k' IN D /\
                             interval_length k' < interval_length (v':real^3->bool)}`
              MP_TAC, hyp, fact, fact2, hyp3, hyp4, hyp5, hyp6, fact4, fact5, first2, second;
            (forall v.
                 CARD {k | k IN D /\ interval_length k < interval_length v} =
                 CARD {k' | k' IN D /\ interval_length k' < interval_length k} /\
                 valley D v
                 ==> false)
            ==> false [second2] by (DISCH_THEN ((o) MP_TAC (SPEC `k:real^3->bool`)) THEN ASM_REWRITE_TAC []), hyp, fact, fact2, hyp3, hyp4, hyp5, hyp6;
            (CARD {k' | k' IN D /\ interval_length k' < interval_length k} < n
             ==> (forall v.
                      CARD {k | k IN D /\ interval_length k < interval_length v} =
                      CARD {k' | k' IN D /\ interval_length k' < interval_length k} /\
                      valley D v
                      ==> false))
            ==> false [sufficient7] by ANTS_TAC, hyp, fact, fact2, hyp3, hyp4, hyp5, hyp6, first, second2;
          qed by MATCH_MP_TAC, sufficient7, fact3;
        end;
        ~(exists k.
              k IN D /\ interval_length k < interval_length v' /\ valley D k) [sufficient5] by DISCH_THEN (X_CHOOSE_THEN `k:real^3->bool` STRIP_ASSUME_TAC), hyp, fact, fact2, hyp2, hyp3, sufficient6;
        (&0 < d /\
         cube_dissection D /\
         UNIONS D = interval [a,a + d % vec 1] /\
         valley D v'
         ==> (exists k.
                  k IN D /\
                  interval_length k < interval_length v' /\
                  valley D k))
        ==> false [sufficient4] by ASM_REWRITE_TAC [], hyp, fact, fact2, hyp2, hyp3, sufficient5;
      qed by MP_TAC
        (ISPECL
           [`D:(real^3->bool)->bool`;
           `a:real^3`;
           `d:real`;
           `v':real^3->bool`] VALLEY_DESCENT), hyp, fact, fact2, hyp2, hyp3, sufficient4;
    end;
  qed by X_GEN_TAC `v':real^3->bool`, hyp, fact, fact2, hyp2, sufficient3;
  forall n v.
      CARD {k | k IN D /\ interval_length k < interval_length v} = n /\
      valley D v
      ==> false [sufficient] by MATCH_MP_TAC num_WF, sufficient2;
qed by SUBGOAL_THEN
  `!n (v:real^3->bool).
       CARD {k:real^3->bool | k IN (D:(real^3->bool)->bool) /\
             interval_length k < interval_length v}
       = n /\ valley D v ==> F`
  (fun th -> ASM_MESON_TAC [th]), hyp, fact, fact2, sufficient;
|miz}));;

(* For the cube case: use VALLEY_INITIAL + VALLEY_IMPOSSIBLE *)
let ONLY_TRIVIAL_CUBE_DISSECTION_CUBE = Miz3_inline.prove
 (`!(a:real^3) d D.
        &0 < d /\
        cube_dissection D /\
        UNIONS D = interval[a, a + d % vec 1]
        ==> D = {interval[a, a + d % vec 1]}`,
  ("@binding:100/cubedissection.ml:1588:4:ONLY_TRIVIAL_CUBE_DISSECTION_CUBE:0", {miz|!(a:real^3) d D. (&0 < d /\ cube_dissection D /\ UNIONS D = interval [a,a + d % vec 1]
==> D = {interval [a,a + d % vec 1]})
proof
  let a be real^3;
  let d be real;
  let D be (real^3->bool)->bool;
  assume (&0 < d /\ cube_dissection D /\ UNIONS D = interval [a,a + d % vec 1]) [hyp];
  cases;
  suppose D = {interval [a,a + d % vec 1]} [case_hyp];
  qed by ASM_REWRITE_TAC [], case_hyp;
  suppose ~(D = {interval [a,a + d % vec 1]}) [case_hyp2];
    &0 < d /\
    cube_dissection D /\
    UNIONS D = interval [a,a + d % vec 1] /\
    valley D (interval [a - d % basis 1,a - d % basis 1 + d % vec 1]) [first]
    proof
      &0 < d /\
      cube_dissection D /\
      UNIONS D = interval [a,a + d % vec 1] /\
      ~(D = {interval [a,a + d % vec 1]}) [sufficient4] by ASM_REWRITE_TAC [], hyp, case_hyp2;
      valley D (interval [a - d % basis 1,a - d % basis 1 + d % vec 1]) [sufficient3] by MATCH_MP_TAC VALLEY_INITIAL, sufficient4;
    qed by ASM_REWRITE_TAC [], hyp, case_hyp2, sufficient3;
    false ==> false [second] by REWRITE_TAC [];
    (&0 < d /\
     cube_dissection D /\
     UNIONS D = interval [a,a + d % vec 1] /\
     valley D (interval [a - d % basis 1,a - d % basis 1 + d % vec 1])
     ==> false)
    ==> false [sufficient2] by ANTS_TAC, hyp, case_hyp2, first, second;
    false [sufficient] by MP_TAC
      (ISPECL
         [`D:(real^3->bool)->bool`;
         `a:real^3`;
         `d:real`;
         `interval[a - d % basis 1:real^3,
                               a - d % basis 1 + d % vec 1]`]
         VALLEY_IMPOSSIBLE), hyp, case_hyp2, sufficient2;
  qed by ASM_REWRITE_TAC [], hyp, case_hyp2, sufficient;
end;
|miz}));;

(* Clean statement: a cube dissection of a cube is trivial *)

let ONLY_TRIVIAL_CUBE_DISSECTION = Miz3_inline.prove
 (`!D:(real^3->bool)->bool.
        cube_dissection D /\ cube(UNIONS D) ==> D = {UNIONS D}`,
  ("@binding:100/cubedissection.ml:1606:4:ONLY_TRIVIAL_CUBE_DISSECTION:0", {miz|!(D:(real^3->bool)->bool). (cube_dissection D /\ cube (UNIONS D) ==> D = {UNIONS D})
proof
  let D be (real^3->bool)->bool;
  now [sufficient2]
    let a be real^3;
    let d be real;
    assume cube_dissection D [hyp];
    assume &0 < d [hyp2];
    assume (UNIONS D = interval [a,a + d % vec 1]) [hyp3];
    thus D = {UNIONS D}
    proof
      (&0 < d /\ cube_dissection D /\ UNIONS D = interval [a,a + d % vec 1]) [sufficient4] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3;
      D = {interval [a,a + d % vec 1]} [sufficient3] by MATCH_MP_TAC ONLY_TRIVIAL_CUBE_DISSECTION_CUBE, sufficient4;
    qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, sufficient3;
  end;
  cube_dissection D /\
  (exists a d. &0 < d /\ UNIONS D = interval [a,a + d % vec 1])
  ==> D = {UNIONS D} [sufficient] by DISCH_THEN
    (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `a:real^3`
          (X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC))), sufficient2;
qed by REWRITE_TAC [cube], sufficient;
|miz}));;

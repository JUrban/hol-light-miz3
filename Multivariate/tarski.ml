(* ========================================================================= *)
(* Proof that Tarski's axioms for geometry hold in Euclidean space.          *)
(* ========================================================================= *)

needs "Multivariate/convex.ml";;

(* ------------------------------------------------------------------------- *)
(* Axiom 1 (reflexivity for equidistance).                                   *)
(* ------------------------------------------------------------------------- *)

let TARSKI_AXIOM_1_EUCLIDEAN = Miz3_inline.prove
 (`!a b:real^2. dist(a,b) = dist(b,a)`,
  ("@binding:Multivariate/tarski.ml:11:4:TARSKI_AXIOM_1_EUCLIDEAN:0", {miz|!(a:real^2) b. (dist (a,b) = dist (b,a)) by NORM_ARITH_TAC;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Axiom 2 (transitivity for equidistance).                                  *)
(* ------------------------------------------------------------------------- *)

let TARSKI_AXIOM_2_EUCLIDEAN = Miz3_inline.prove
 (`!a b p q r s.
        dist(a,b) = dist(p,q) /\ dist(a,b) = dist(r,s)
        ==> dist(p,q) = dist(r,s)`,
  ("@binding:Multivariate/tarski.ml:19:4:TARSKI_AXIOM_2_EUCLIDEAN:0", {miz|!(a:real^?906151) b (p:real^?906157) q (r:real^?906172) s. (dist (a,b) = dist (p,q) /\ dist (a,b) = dist (r,s)
==> dist (p,q) = dist (r,s)) by REAL_ARITH_TAC;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Axiom 3 (identity for equidistance).                                      *)
(* ------------------------------------------------------------------------- *)

let TARSKI_AXIOM_3_EUCLIDEAN = Miz3_inline.prove
 (`!a b c. dist(a,b) = dist(c,c) ==> a = b`,
  ("@binding:Multivariate/tarski.ml:29:4:TARSKI_AXIOM_3_EUCLIDEAN:0", {miz|!(a:real^?906223) b (c:real^?906229). (dist (a,b) = dist (c,c) ==> a = b) by NORM_ARITH_TAC;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Axiom 4 (segment construction).                                           *)
(* ------------------------------------------------------------------------- *)

let TARSKI_AXIOM_4_EUCLIDEAN = Miz3_inline.prove
 (`!a q b c:real^2. ?x:real^2. between a (q,x) /\ dist(a,x) = dist(b,c)`,
  ("@binding:Multivariate/tarski.ml:37:4:TARSKI_AXIOM_4_EUCLIDEAN:0", {miz|!(a:real^2) q (b:real^2) c. (exists x. between a (q,x) /\ dist (a,x) = dist (b,c))
proof
  forall q b c.
      exists x.
          between (vec 0) (q,x) /\
          (dist :real^2#real^2->real) (vec 0,x) =
          (dist :real^2#real^2->real) (b,c) [sufficient]
  proof
    let q b c be real^2;
    exists x. between (vec 0) (q,x) /\ norm x = dist (b,c) [sufficient2]
    proof
      cases;
      suppose q = vec 0 [case_hyp];
      qed by ASM_SIMP_TAC [BETWEEN_REFL; VECTOR_CHOOSE_SIZE; DIST_POS_LE], case_hyp;
      suppose ~(q = vec 0) [case_hyp2];
        take --(dist (b,c) / norm q % q);
        abs (&1 + norm (b - c) / norm q) * norm q =
        norm q + norm (b - c) / norm q * norm q /\
        norm (b - c) / norm q * norm q = norm (b - c) [sufficient4]
        proof
          thus abs (&1 + norm (b - c) / norm q) * norm q =
          norm q + norm (b - c) / norm q * norm q
          proof
            abs (&1 + norm (b - c) / norm q) = &1 + norm (b - c) / norm q [sufficient5] by SIMP_TAC [REAL_ABS_REFL; REAL_POS; REAL_LE_ADD; REAL_LE_DIV; NORM_POS_LE];
          qed by MATCH_MP_TAC (REAL_RING `a = &1 + b ==> a * q = q + b * q`), sufficient5;
          thus norm (b - c) / norm q * norm q = norm (b - c) by ASM_SIMP_TAC [REAL_DIV_RMUL; NORM_EQ_0], case_hyp2;
        end;
        dist (q,--(dist (b,c) / norm q % q)) =
        norm q + norm (--(dist (b,c) / norm q % q)) /\
        norm (--(dist (b,c) / norm q % q)) = dist (b,c) [sufficient3] by REWRITE_TAC
          [dist;
          NORM_MUL;
          NORM_NEG;
          REAL_ABS_DIV;
          REAL_ABS_NORM;
          VECTOR_ARITH `q - --(a % q) = (&1 + a) % q`], sufficient4;
      qed by REWRITE_TAC [between; DIST_0], sufficient3;
    end;
  qed by REWRITE_TAC [DIST_0], sufficient2;
qed by GEOM_ORIGIN_TAC `a:real^2`, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Axiom 5 (five-segments axiom).                                            *)
(* ------------------------------------------------------------------------- *)

let TARSKI_AXIOM_5_EUCLIDEAN = Miz3_inline.prove
 (`!a b c x:real^2 a' b' c' x':real^2.
        ~(a = b) /\
        dist(a,b) = dist(a',b') /\
        dist(a,c) = dist(a',c') /\
        dist(b,c) = dist(b',c') /\
        between b (a,x) /\ between b' (a',x') /\ dist(b,x) = dist(b',x')
        ==> dist(c,x) = dist(c',x')`,
  ("@binding:Multivariate/tarski.ml:55:4:TARSKI_AXIOM_5_EUCLIDEAN:0", {miz|!a b c x a' b' c' x'.
    ~(a = b) /\
    (distance :real^2#real^2->real) (a,b) =
    (distance :real^2#real^2->real) (a',b') /\
    (distance :real^2#real^2->real) (a,c) =
    (distance :real^2#real^2->real) (a',c') /\
    (distance :real^2#real^2->real) (b,c) =
    (distance :real^2#real^2->real) (b',c') /\
    between b (a,x) /\
    between b' (a',x') /\
    (distance :real^2#real^2->real) (b,x) =
    (distance :real^2#real^2->real) (b',x')
    ==> (distance :real^2#real^2->real) (c,x) =
        (distance :real^2#real^2->real) (c',x') [1]
proof
  !a' b' a b c x c' x'.
      (distance :real^2#real^2->real) (b,x) =
      (distance :real^2#real^2->real) (b',x')
      ==> between b' (a',x')
      ==> between b (a,x)
      ==> (distance :real^2#real^2->real) (b,c) =
          (distance :real^2#real^2->real) (b',c')
      ==> (distance :real^2#real^2->real) (a,c) =
          (distance :real^2#real^2->real) (a',c')
      ==> (distance :real^2#real^2->real) (a,b) =
          (distance :real^2#real^2->real) (a',b')
      ==> ~(a = b)
      ==> (distance :real^2#real^2->real) (c,x) =
          (distance :real^2#real^2->real) (c',x') [2]
  proof
    let a' b' a b c x c' x' be real^2;
    assume distance (b,x) = distance (b',x') [3];
    assume between b' (a',x') [4];
    assume between b (a,x) [5];
    assume distance (b,c) = distance (b',c') [6];
    assume distance (a,c) = distance (a',c') [7];
    assume distance (a,b) = distance (a',b') [8];
    assume ~(a = b) [9];
    distance (a,b) = distance (a',b') /\
    distance (b,c) = distance (b',c') /\
    distance (c,a) = distance (c',a') [10]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [DIST_EQ_0; DIST_SYM]),9,8,7,6,5,4,3;
    !k f.
    orthogonal_transformation f
    ==> a' = vector_add k (f a) /\
    b' = vector_add k (f b) /\
    c' = vector_add k (f c)
    ==> distance (c,x) = distance (c',x') [11]
    proof
      let k be real^2;
      let f be real^2->real^2;
      assume orthogonal_transformation f [12];
      orthogonal_transformation f
      ==> distance (b,x) = distance (vector_add k (f b),x')
      ==> between (vector_add k (f b)) (vector_add k (f a),x')
      ==> between b (a,x)
      ==> distance (b,c) =
          distance (vector_add k (f b),vector_add k (f c))
      ==> distance (a,c) =
          distance (vector_add k (f a),vector_add k (f c))
      ==> distance (a,b) =
          distance (vector_add k (f a),vector_add k (f b))
      ==> distance (c,x) = distance (vector_add k (f c),x') [13]
      proof
        assume orthogonal_transformation f [14];
        assume distance (b,x) = distance (vector_add k (f b),x') [15];
        assume between (vector_add k (f b)) (vector_add k (f a),x') [16];
        assume between b (a,x) [17];
        assume distance (b,c) =
               distance (vector_add k (f b),vector_add k (f c)) [18];
        assume distance (a,c) =
               distance (vector_add k (f a),vector_add k (f c)) [19];
        assume distance (a,b) =
               distance (vector_add k (f a),vector_add k (f b)) [20];
        ~(f b = f a) /\
        between (f b) (f a,f x) /\
        distance (vector_add k (f b),x') = distance (f b,f x) [21] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [BETWEEN_TRANSLATION;
  orthogonal_transformation;
  NORM_ARITH (parse_term "dist(a + x:real^N,a + y) = dist(x,y)");
  ORTHOGONAL_TRANSFORMATION_ISOMETRY;
  BETWEEN_LINEAR_IMAGE_EQ;
  DIST_EQ_0;
  ORTHOGONAL_TRANSFORMATION_INJECTIVE]),9,20,19,18,17,16,15,14;
        ~(vector_add k (f b) = vector_add k (f a)) /\
        between (vector_add k (f b)) (vector_add k (f a),x') /\
        between (vector_add k (f b))
        (vector_add k (f a),vector_add k (f x)) /\
        distance (vector_add k (f b),x') =
        distance (vector_add k (f b),vector_add k (f x)) [22]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [NORM_ARITH (parse_term "dist(a + x:real^N,a + y) = dist(x,y)");
  BETWEEN_TRANSLATION;
  VECTOR_ARITH (parse_term "a + x:real^N = a + y <=> x = y")]),9,20,19,18,17,16,15,14,21;
        ?a b.
            ~(b = a) /\
            between b (a,x') /\
            between b (a,vector_add k (f x)) /\
            distance (b,x') = distance (b,vector_add k (f x)) [23] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "k + (f:real^2->real^2) a";
  parse_term "k + (f:real^2->real^2) b"]),9,20,19,18,17,16,15,14,22;
        x' = vector_add k (f x) [24]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"!a b x y:real^N.\\n      ~(b = a) /\\\\ between b (a,x) /\\\\ between b (a,y) /\\\\ dist(b,x) = dist(b,y)\\n      ==> x = y\"),\n      (then_\n         (then_\n            (then_\n               (then_\n                  (then_\n                     (then_ (REPEAT STRIP_TAC)\n                        (REPEAT\n                           (FIRST_X_ASSUM\n                              ((o) MP_TAC\n                                 (MATCH_MP\n                                    (REWRITE_RULE [IMP_CONJ]\n                                       BETWEEN_EXISTS_EXTENSION))))))\n                     (ASM_SIMP_TAC [])) (REPEAT STRIP_TAC))\n               (UNDISCH_TAC (parse_term \"dist(b:real^N,x) = dist(b,y)\")))\n            (ASM_REWRITE_TAC\n               [NORM_ARITH (parse_term \"dist(b:real^N,b + x) = norm x\");\n               NORM_MUL]))\n         (ASM_SIMP_TAC\n            [REAL_EQ_MUL_RCANCEL; NORM_EQ_0; real_abs; VECTOR_SUB_EQ]))) in\nMATCH_MP_TAC lemma"),9,20,19,18,17,16,15,14,23;
        distance (c,x) = distance (f c,f x) [25] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [BETWEEN_TRANSLATION;
  orthogonal_transformation;
  NORM_ARITH (parse_term "dist(a + x:real^N,a + y) = dist(x,y)");
  ORTHOGONAL_TRANSFORMATION_ISOMETRY;
  BETWEEN_LINEAR_IMAGE_EQ;
  DIST_EQ_0;
  ORTHOGONAL_TRANSFORMATION_INJECTIVE]),9,20,19,18,17,16,15,14;
        distance (c,x) =
        distance (vector_add k (f c),vector_add k (f x)) [26]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [NORM_ARITH (parse_term "dist(a + x:real^N,a + y) = dist(x,y)");
  BETWEEN_TRANSLATION;
  VECTOR_ARITH (parse_term "a + x:real^N = a + y <=> x = y")]),9,20,19,18,17,16,15,14,25;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "x' = k + (f:real^2->real^2) x") SUBST1_TAC),9,20,19,18,17,16,15,14,24,26;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN SUBST_ALL_TAC)),9,8,7,6,5,4,3,12,13;
    (?k f.
    orthogonal_transformation f /\
    a' = vector_add k (f a) /\
    b' = vector_add k (f b) /\
    c' = vector_add k (f c))
    ==> distance (c,x) = distance (c',x') [27] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "k:real^2")
     (X_CHOOSE_THEN (parse_term "f:real^2->real^2")
        (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))),9,8,7,6,5,4,3,11;
    (distance (a,b) = distance (a',b') /\
    distance (b,c) = distance (b',c') /\
    distance (c,a) = distance (c',a')
    ==> (?k f.
    orthogonal_transformation f /\
    a' = vector_add k (f a) /\
    b' = vector_add k (f b) /\
    c' = vector_add k (f c)))
    ==> distance (c,x) = distance (c',x') [28]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),9,8,7,6,5,4,3,10,27;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "a:real^2";
     parse_term "b:real^2";
     parse_term "c:real^2";
     parse_term "a':real^2";
     parse_term "b':real^2";
     parse_term "c':real^2"] RIGID_TRANSFORMATION_BETWEEN_3)),9,8,7,6,5,4,3,28;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Axiom 6 (identity for between-ness).                                      *)
(* ------------------------------------------------------------------------- *)

let TARSKI_AXIOM_6_EUCLIDEAN = Miz3_inline.prove
 (`!a b. between b (a,a) ==> a = b`,
  ("@binding:Multivariate/tarski.ml:94:4:TARSKI_AXIOM_6_EUCLIDEAN:0", {miz|!(a:real^?906808) b. (between b (a,a) ==> a = b) by SIMP_TAC [BETWEEN_REFL_EQ];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Axiom 7 (Pasch's axiom).                                                  *)
(* ------------------------------------------------------------------------- *)

let TARSKI_AXIOM_7_EUCLIDEAN = Miz3_inline.prove
 (`!a b c p q:real^2.
        between p (a,c) /\ between q (b,c)
        ==> ?x. between x (p,b) /\ between x (q,a)`,
  ("@binding:Multivariate/tarski.ml:102:4:TARSKI_AXIOM_7_EUCLIDEAN:0", {miz|!a b c p q.
    (between :real^2->real^2#real^2->bool) p (a,c) /\
    (between :real^2->real^2#real^2->bool) q (b,c)
    ==> (?x.
             (between :real^2->real^2#real^2->bool) x (p,b) /\
             (between :real^2->real^2#real^2->bool) x (q,a)) [1]
proof
  !c p b q a.
      (between :real^2->real^2#real^2->bool) p (a,c) /\
      (between :real^2->real^2#real^2->bool) q (b,c)
      ==> (?x.
               (between :real^2->real^2#real^2->bool) x (p,b) /\
               (between :real^2->real^2#real^2->bool) x (q,a)) [2]
  proof
    let c p b q a be real^2;
    q = c
    ==> between p (a,c) /\ between q (b,c)
    ==> (?x. between x (p,b) /\ between x (q,a)) [3]
    proof
      assume q = c [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [BETWEEN_REFL; BETWEEN_SYM]),4;
    ~(q = c)
    ==> between p (a,c) /\ between q (b,c)
    ==> (?x. between x (p,b) /\ between x (q,a)) [5]
    proof
      assume ~(q = c) [6];
      p = a /\ b = q
      ==> ~(q = c)
      ==> between p (a,c) /\ between q (b,c)
      ==> (?x. between x (p,b) /\ between x (q,a)) [7]
      proof
        assume p = a /\ b = q [8];
      qed
        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [BETWEEN_REFL; BETWEEN_SYM]),8;
      ~(p = a /\ b = q)
      ==> ~(q = c)
      ==> between p (a,c) /\ between q (b,c)
      ==> (?x. between x (p,b) /\ between x (q,a)) [9]
      proof
        assume ~(p = a /\ b = q) [10];
        !c p b.
            ~(b = (vec :num->real^2) 0 /\ p = (vec :num->real^2) 0)
            ==> ~((vec :num->real^2) 0 = c)
            ==> distance (b,c) =
                real_add (vector_norm b) (vector_norm c) /\
                vector_norm c =
                real_add (vector_norm p) (distance (p,c))
            ==> distance (p,b) =
                real_add (vector_norm p) (vector_norm b) [11]
          from NORM_ARITH_TAC;
        !c p b.
            ~(b = (vec :num->real^2) 0 /\ p = (vec :num->real^2) 0)
            ==> ~((vec :num->real^2) 0 = c)
            ==> between ((vec :num->real^2) 0) (b,c) /\
                between p ((vec :num->real^2) 0,c)
            ==> (?x. x = (vec :num->real^2) 0 /\ between x (p,b)) [12]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [UNWIND_THM2; between; DIST_0]),11;
        !c p b.
            ~(b = (vec :num->real^2) 0 /\ p = (vec :num->real^2) 0)
            ==> ~((vec :num->real^2) 0 = c)
            ==> between ((vec :num->real^2) 0) (b,c) /\
                between p ((vec :num->real^2) 0,c)
            ==> (?x.
                     between x
                     ((vec :num->real^2) 0,(vec :num->real^2) 0) /\
                     between x (p,b)) [13]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [BETWEEN_REFL_EQ]),12;
        !c p b.
            ~(p = (vec :num->real^2) 0 /\ b = (vec :num->real^2) 0)
            ==> ~((vec :num->real^2) 0 = c)
            ==> between p ((vec :num->real^2) 0,c) /\
                between ((vec :num->real^2) 0) (b,c)
            ==> (?x.
                     between x (p,b) /\
                     between x
                     ((vec :num->real^2) 0,(vec :num->real^2) 0)) [14]
          by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [CONJ_SYM]),13;
        !q.
            real_le (real_of_num 0) q
            ==> q = (real_of_num 1)
            ==> (!c p b.
                     ~(p = (vec :num->real^2) 0 /\
                       b = (real_of_num 1) % basis 1)
                     ==> ~((real_of_num 1) % basis 1 = c)
                     ==> between p ((vec :num->real^2) 0,c) /\
                         between ((real_of_num 1) % basis 1) (b,c)
                     ==> (?x.
                              between x (p,b) /\
                              between x
                              ((real_of_num 1) % basis 1,
                               (vec :num->real^2) 0))) [15]
        proof
          let q be real;
          !c p b.
              ~(p = (vec :num->real^2) 0 /\ b = basis 1)
              ==> ~(basis 1 = c)
              ==> between p ((vec :num->real^2) 0,c) /\
                  between (basis 1) (b,c)
              ==> (?x.
                       between x (p,b) /\
                       between x (basis 1,(vec :num->real^2) 0)) [16]
          proof
            let c p b be real^2;
            ~(p = vec 0 /\ b = basis 1)
            ==> ~(basis 1 = c)
            ==> between p (c,vec 0) /\ between (basis 1) (c,b)
            ==> (?x. between x (b,p) /\ between x (vec 0,basis 1)) [17]
            proof
              assume ~(p = vec 0 /\ b = basis 1) [18];
              ~(basis 1 = c)
              ==> between p (c,vec 0) /\ between (basis 1) (c,b)
              ==> (?x. between x (b,p) /\ between x (vec 0,basis 1)) [19]
              proof
                assume ~(basis 1 = c) [20];
                !d.
                    p =
                    vector_add (real_sub (real_of_num 1) d % c)
                    (d % vec 0)
                    ==> real_le d (real_of_num 1)
                    ==> real_le (real_of_num 0) d
                    ==> (~(basis 1 = c)
                         ==> (?d.
                                  real_le (real_of_num 0) d /\
                                  b =
                                  vector_add (basis 1)
                                  (d % vector_sub (basis 1) c)))
                    ==> (?x.
                             between x (b,p) /\
                             between x (vec 0,basis 1)) [21]
                proof
                  let d be real;
                  assume p =
                         vector_add (real_sub (real_of_num 1) d % c)
                         (d % vec 0) [22];
                  assume real_le d (real_of_num 1) [23];
                  assume real_le (real_of_num 0) d [24];
                  !e.
                      real_le (real_of_num 0) e /\
                      b =
                      vector_add (basis 1) (e % vector_sub (basis 1) c)
                      ==> (?x.
                               between x
                               (b,
                                vector_add
                                (real_sub (real_of_num 1) d % c)
                                (d % vec 0)) /\
                               between x (vec 0,basis 1)) [25]
                  proof
                    let e be real;
                    b =
                    vector_add (basis 1) (e % vector_sub (basis 1) c)
                    ==> real_le (real_of_num 0) e
                    ==> (?x.
                             between x
                             (b,
                              vector_add
                              (real_sub (real_of_num 1) d % c)
                              (d % vec 0)) /\
                             between x (vec 0,basis 1)) [26]
                    proof
                      assume b =
                             vector_add (basis 1)
                             (e % vector_sub (basis 1) c) [27];
                      assume real_le (real_of_num 0) e [28];
                      d = (real_of_num 1) /\ e = (real_of_num 0)
                      ==> real_lt (real_of_num 0)
                          (real_add (real_sub (real_of_num 1) d) e) [29]
                      proof
                        assume d = (real_of_num 1) /\
                               e = (real_of_num 0) [30];
                        p = vector_add (vec 0) (vec 0)
                        ==> b = vector_add (basis 1) (vec 0)
                        ==> real_lt (real_of_num 0)
                            (real_add (real_of_num 0) (real_of_num 0)) [31]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [VECTOR_ADD_RID; IMP_IMP]),18,20,24,23,28,30;
                        p =
                        vector_add (real_sub (real_of_num 1) d % c)
                        (d % vec 0)
                        ==> b =
                            vector_add (basis 1)
                            (e % vector_sub (basis 1) c)
                        ==> real_lt (real_of_num 0)
                            (real_add (real_sub (real_of_num 1) d) e) [32]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_SUB_REFL; VECTOR_MUL_LZERO; VECTOR_MUL_RZERO]),18,20,24,23,28,30,31;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM ((o) MP_TAC (check ((o) is_eq concl))))),18,20,24,23,22,28,27,30,32;
                      ~(d = (real_of_num 1) /\ e = (real_of_num 0))
                      ==> real_lt (real_of_num 0)
                          (real_add (real_sub (real_of_num 1) d) e) [33]
                      proof
                        assume ~(d = (real_of_num 1) /\
                                 e = (real_of_num 0)) [34];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),18,20,24,23,22,28,27,34;
                      real_lt (real_of_num 0)
                      (real_add (real_sub (real_of_num 1) d) e) [35]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "d = &1 /\\ e = &0")),18,20,24,23,22,28,27,29,33;
                      real_lt (real_of_num 0)
                      (real_add (real_sub (real_of_num 1) d) e)
                      ==> (?x.
                               (?u.
                                    real_le (real_of_num 0) u /\
                                    real_le u (real_of_num 1) /\
                                    x =
                                    vector_add
                                    (real_sub (real_of_num 1) u %
                                     vector_add (basis 1)
                                     (e % vector_sub (basis 1) c))
                                    (u %
                                     vector_add
                                     (real_sub (real_of_num 1) d % c)
                                     (vec 0))) /\
                               (?u.
                                    real_le (real_of_num 0) u /\
                                    real_le u (real_of_num 1) /\
                                    x = u % basis 1)) [36]
                      proof
                        assume real_lt (real_of_num 0)
                               (real_add (real_sub (real_of_num 1) d)
                               e) [37];
                        real_lt (real_of_num 0)
                        (real_add (real_sub (real_of_num 1) d) e)
                        ==> real_mul
                            (real_div
                             (real_add (real_sub (real_of_num 1) d)
                             (real_sub e (real_mul d e)))
                            (real_add (real_sub (real_of_num 1) d) e))
                            (real_of_num 1) =
                            real_add
                            (real_mul
                             (real_sub (real_of_num 1)
                             (real_div e
                             (real_add (real_sub (real_of_num 1) d) e)))
                            (real_add (real_of_num 1)
                            (real_mul e
                            (real_sub (real_of_num 1) (c$1)))))
                            (real_mul
                             (real_div e
                             (real_add (real_sub (real_of_num 1) d) e))
                            (real_add
                             (real_mul (real_sub (real_of_num 1) d)
                             (c$1))
                            (real_of_num 0))) /\
                            real_mul
                            (real_div
                             (real_add (real_sub (real_of_num 1) d)
                             (real_sub e (real_mul d e)))
                            (real_add (real_sub (real_of_num 1) d) e))
                            (real_of_num 0) =
                            real_add
                            (real_mul
                             (real_sub (real_of_num 1)
                             (real_div e
                             (real_add (real_sub (real_of_num 1) d) e)))
                            (real_add (real_of_num 0)
                            (real_mul e
                            (real_sub (real_of_num 0) (c$2)))))
                            (real_mul
                             (real_div e
                             (real_add (real_sub (real_of_num 1) d) e))
                            (real_add
                             (real_mul (real_sub (real_of_num 1) d)
                             (c$2))
                            (real_of_num 0))) [38]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (CONV_TAC REAL_FIELD),18,20,24,23,22,28,27;
                        real_mul
                        (real_div
                         (real_add (real_sub (real_of_num 1) d)
                         (real_sub e (real_mul d e)))
                        (real_add (real_sub (real_of_num 1) d) e))
                        (real_of_num 1) =
                        real_add
                        (real_mul
                         (real_sub (real_of_num 1)
                         (real_div e
                         (real_add (real_sub (real_of_num 1) d) e)))
                        (real_add (real_of_num 1)
                        (real_mul e (real_sub (real_of_num 1) (c$1)))))
                        (real_mul
                         (real_div e
                         (real_add (real_sub (real_of_num 1) d) e))
                        (real_add
                         (real_mul (real_sub (real_of_num 1) d) (c$1))
                        (real_of_num 0))) /\
                        real_mul
                        (real_div
                         (real_add (real_sub (real_of_num 1) d)
                         (real_sub e (real_mul d e)))
                        (real_add (real_sub (real_of_num 1) d) e))
                        (real_of_num 0) =
                        real_add
                        (real_mul
                         (real_sub (real_of_num 1)
                         (real_div e
                         (real_add (real_sub (real_of_num 1) d) e)))
                        (real_add (real_of_num 0)
                        (real_mul e (real_sub (real_of_num 0) (c$2)))))
                        (real_mul
                         (real_div e
                         (real_add (real_sub (real_of_num 1) d) e))
                        (real_add
                         (real_mul (real_sub (real_of_num 1) d) (c$2))
                        (real_of_num 0))) [39]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "&0 < &1 - d + e")),18,20,24,23,22,28,27,37,38;
                        real_div
                        (real_add (real_sub (real_of_num 1) d)
                        (real_sub e (real_mul d e)))
                        (real_add (real_sub (real_of_num 1) d) e) %
                        basis 1 =
                        vector_add
                        (real_sub (real_of_num 1)
                         (real_div e
                         (real_add (real_sub (real_of_num 1) d) e)) %
                         vector_add (basis 1)
                         (e % vector_sub (basis 1) c))
                        (real_div e
                         (real_add (real_sub (real_of_num 1) d) e) %
                         vector_add (real_sub (real_of_num 1) d % c)
                         (vec 0)) [40] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC
  [CART_EQ;
  DIMINDEX_2;
  FORALL_2;
  BASIS_COMPONENT;
  VEC_COMPONENT;
  ARITH;
  VECTOR_ADD_COMPONENT;
  VECTOR_MUL_COMPONENT;
  VECTOR_SUB_COMPONENT]),18,20,24,23,22,28,27,37,39;
                        real_le
                        (real_mul (real_of_num 0)
                        (real_add (real_sub (real_of_num 1) d) e))
                        e /\
                        real_le e
                        (real_mul (real_of_num 1)
                        (real_add (real_sub (real_of_num 1) d) e)) /\
                        real_div
                        (real_add (real_sub (real_of_num 1) d)
                        (real_sub e (real_mul d e)))
                        (real_add (real_sub (real_of_num 1) d) e) %
                        basis 1 =
                        vector_add
                        (real_sub (real_of_num 1)
                         (real_div e
                         (real_add (real_sub (real_of_num 1) d) e)) %
                         vector_add (basis 1)
                         (e % vector_sub (basis 1) c))
                        (real_div e
                         (real_add (real_sub (real_of_num 1) d) e) %
                         vector_add (real_sub (real_of_num 1) d % c)
                         (vec 0)) [41]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (thenl_ CONJ_TAC [ASM_REAL_ARITH_TAC; ALL_TAC])),18,20,24,23,22,28,27,37,40;
                        real_le (real_of_num 0)
                        (real_div e
                        (real_add (real_sub (real_of_num 1) d) e)) /\
                        real_le
                        (real_div e
                        (real_add (real_sub (real_of_num 1) d) e))
                        (real_of_num 1) /\
                        real_div
                        (real_add (real_sub (real_of_num 1) d)
                        (real_sub e (real_mul d e)))
                        (real_add (real_sub (real_of_num 1) d) e) %
                        basis 1 =
                        vector_add
                        (real_sub (real_of_num 1)
                         (real_div e
                         (real_add (real_sub (real_of_num 1) d) e)) %
                         vector_add (basis 1)
                         (e % vector_sub (basis 1) c))
                        (real_div e
                         (real_add (real_sub (real_of_num 1) d) e) %
                         vector_add (real_sub (real_of_num 1) d % c)
                         (vec 0)) [42]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LE_LDIV_EQ; REAL_LE_RDIV_EQ]),18,20,24,23,22,28,27,37,41;
                        ?u.
                            real_le (real_of_num 0) u /\
                            real_le u (real_of_num 1) /\
                            real_div
                            (real_add (real_sub (real_of_num 1) d)
                            (real_sub e (real_mul d e)))
                            (real_add (real_sub (real_of_num 1) d) e) %
                            basis 1 =
                            vector_add
                            (real_sub (real_of_num 1) u %
                             vector_add (basis 1)
                             (e % vector_sub (basis 1) c))
                            (u %
                             vector_add
                             (real_sub (real_of_num 1) d % c)
                             (vec 0)) [43]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "e / (&1 - d + e)")),18,20,24,23,22,28,27,37,42;
                        real_le (real_of_num 0)
                        (real_sub (real_of_num 1) d) /\
                        real_le (real_of_num 0)
                        (real_add (real_of_num 1) e) [44]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),18,20,24,23,22,28,27,37;
                        real_le (real_of_num 0)
                        (real_mul (real_sub (real_of_num 1) d)
                        (real_add (real_of_num 1) e)) [45]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_MUL),18,20,24,23,22,28,27,37,44;
                        real_le (real_of_num 0) d /\
                        real_le (real_of_num 0) e [46]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),18,20,24,23,22,28,27,37;
                        real_le (real_of_num 0) (real_mul d e) [47]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_MUL),18,20,24,23,22,28,27,37,46;
                        real_le (real_of_num 0)
                        (real_mul (real_sub (real_of_num 1) d)
                        (real_add (real_of_num 1) e)) /\
                        real_le (real_of_num 0) (real_mul d e) [48]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),18,20,24,23,22,28,27,37,45,47;
                        real_le (real_of_num 0)
                        (real_mul (real_sub (real_of_num 1) d)
                        (real_add (real_of_num 1) e)) /\
                        real_le (real_of_num 0) (real_mul d e)
                        ==> real_le
                            (real_mul (real_of_num 0)
                            (real_add (real_sub (real_of_num 1) d) e))
                            (real_add (real_sub (real_of_num 1) d)
                            (real_sub e (real_mul d e))) /\
                            real_le
                            (real_add (real_sub (real_of_num 1) d)
                            (real_sub e (real_mul d e)))
                            (real_mul (real_of_num 1)
                            (real_add (real_sub (real_of_num 1) d) e)) [49]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),18,20,24,23,22,28,27,37;
                        real_le
                        (real_mul (real_of_num 0)
                        (real_add (real_sub (real_of_num 1) d) e))
                        (real_add (real_sub (real_of_num 1) d)
                        (real_sub e (real_mul d e))) /\
                        real_le
                        (real_add (real_sub (real_of_num 1) d)
                        (real_sub e (real_mul d e)))
                        (real_mul (real_of_num 1)
                        (real_add (real_sub (real_of_num 1) d) e)) [50]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "&0 <= (&1 - d) * (&1 + e) /\\ &0 <= d * e") MP_TAC),18,20,24,23,22,28,27,37,48,49;
                        real_le (real_of_num 0)
                        (real_div
                         (real_add (real_sub (real_of_num 1) d)
                         (real_sub e (real_mul d e)))
                        (real_add (real_sub (real_of_num 1) d) e)) /\
                        real_le
                        (real_div
                         (real_add (real_sub (real_of_num 1) d)
                         (real_sub e (real_mul d e)))
                        (real_add (real_sub (real_of_num 1) d) e))
                        (real_of_num 1) /\
                        real_div
                        (real_add (real_sub (real_of_num 1) d)
                        (real_sub e (real_mul d e)))
                        (real_add (real_sub (real_of_num 1) d) e) %
                        (basis :num->real^2) 1 =
                        real_div
                        (real_add (real_sub (real_of_num 1) d)
                        (real_sub e (real_mul d e)))
                        (real_add (real_sub (real_of_num 1) d) e) %
                        (basis :num->real^2) 1 [51]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LE_LDIV_EQ; REAL_LE_RDIV_EQ]),18,20,24,23,22,28,27,37,50;
                        ?u.
                            real_le (real_of_num 0) u /\
                            real_le u (real_of_num 1) /\
                            real_div
                            (real_add (real_sub (real_of_num 1) d)
                            (real_sub e (real_mul d e)))
                            (real_add (real_sub (real_of_num 1) d) e) %
                            (basis :num->real^2) 1 =
                            u % (basis :num->real^2) 1 [52]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(&1 - d + e - d * e) / (&1 - d + e)")),18,20,24,23,22,28,27,37,51;
                        (?u.
                             real_le (real_of_num 0) u /\
                             real_le u (real_of_num 1) /\
                             real_div
                             (real_add (real_sub (real_of_num 1) d)
                             (real_sub e (real_mul d e)))
                             (real_add (real_sub (real_of_num 1) d) e) %
                             (basis :num->real^2) 1 =
                             vector_add
                             (real_sub (real_of_num 1) u %
                              vector_add ((basis :num->real^2) 1)
                              (e %
                               vector_sub ((basis :num->real^2) 1) c))
                             (u %
                              vector_add
                              (real_sub (real_of_num 1) d % c)
                              (vec 0))) /\
                        (?u.
                             real_le (real_of_num 0) u /\
                             real_le u (real_of_num 1) /\
                             real_div
                             (real_add (real_sub (real_of_num 1) d)
                             (real_sub e (real_mul d e)))
                             (real_add (real_sub (real_of_num 1) d) e) %
                             (basis :num->real^2) 1 =
                             u % (basis :num->real^2) 1) [53]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),18,20,24,23,22,28,27,37,43,52;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term "(&1 - d + e - d * e) / (&1 - d + e) % basis 1:real^2")),18,20,24,23,22,28,27,37,53;
                      ?x.
                          (?u.
                               real_le (real_of_num 0) u /\
                               real_le u (real_of_num 1) /\
                               x =
                               vector_add
                               (real_sub (real_of_num 1) u %
                                vector_add (basis 1)
                                (e % vector_sub (basis 1) c))
                               (u %
                                vector_add
                                (real_sub (real_of_num 1) d % c)
                                (vec 0))) /\
                          (?u.
                               real_le (real_of_num 0) u /\
                               real_le u (real_of_num 1) /\
                               x = u % basis 1) [54]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "&0 < &1 - d + e") ASSUME_TAC),18,20,24,23,22,28,27,35,36;
                      ?x.
                          (?u.
                               real_le (real_of_num 0) u /\
                               real_le u (real_of_num 1) /\
                               x =
                               vector_add
                               (real_sub (real_of_num 1) u %
                                vector_add (basis 1)
                                (e % vector_sub (basis 1) c))
                               (u %
                                vector_add
                                (real_sub (real_of_num 1) d % c)
                                (d % vec 0))) /\
                          (?u.
                               real_le (real_of_num 0) u /\
                               real_le u (real_of_num 1) /\
                               x =
                               vector_add
                               (real_sub (real_of_num 1) u % vec 0)
                               (u % basis 1)) [55]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [VECTOR_MUL_RZERO; VECTOR_ADD_LID]),18,20,24,23,22,28,27,54;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [BETWEEN_IN_SEGMENT; IN_SEGMENT]),18,20,24,23,22,28,27,55;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),18,20,24,23,22,26;
                  !d'.
                      real_le (real_of_num 0) d' /\
                      b =
                      vector_add (basis 1)
                      (d' % vector_sub (basis 1) c)
                      ==> (?x.
                               between x
                               (b,
                                vector_add
                                (real_sub (real_of_num 1) d % c)
                                (d % vec 0)) /\
                               between x (vec 0,basis 1)) [56]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "e:real")),18,20,24,23,22,25;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LEFT_IMP_EXISTS_THM]),18,20,24,23,22,56;
              qed
                by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2
     ((o) (X_CHOOSE_THEN (parse_term "d:real") STRIP_ASSUME_TAC)
        (REWRITE_RULE [BETWEEN_IN_SEGMENT; IN_SEGMENT]))
     ((o) MP_TAC
        (MATCH_MP (REWRITE_RULE [IMP_CONJ] BETWEEN_EXISTS_EXTENSION))))),18,20,21;
            qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_TAC),18,19;
          qed
            by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [BETWEEN_SYM]),17;
          !c p b.
              ~(p = (vec :num->real^2) 0 /\
                b = (real_of_num 1) % basis 1)
              ==> ~((real_of_num 1) % basis 1 = c)
              ==> between p ((vec :num->real^2) 0,c) /\
                  between ((real_of_num 1) % basis 1) (b,c)
              ==> (?x.
                       between x (p,b) /\
                       between x
                       ((real_of_num 1) % basis 1,(vec :num->real^2) 0)) [57]
            by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [VECTOR_MUL_LID]),16;
        qed
          by MIZ3_HOL_BRANCHES [] 1 (REPEAT (DISCH_THEN (K ALL_TAC))),57;
        !q.
            real_le (real_of_num 0) q
            ==> vector_norm (q % (basis 1 :real^2)) = (real_of_num 1)
            ==> (!c p b.
                     ~(p = vec 0 /\ b = q % (basis 1 :real^2))
                     ==> ~(q % (basis 1 :real^2) = c)
                     ==> between p (vec 0,c) /\
                         between (q % (basis 1 :real^2)) (b,c)
                     ==> (?x.
                              between x (p,b) /\
                              between x (q % (basis 1 :real^2),vec 0))) [58]
          by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [NORM_MUL; NORM_BASIS; real_abs; DIMINDEX_2; ARITH; REAL_MUL_RID]),15;
        !q.
            (vector_norm :real^2->real) q = (real_of_num 1)
            ==> (!c p b.
                     ~(p = vec 0 /\ b = q)
                     ==> ~(q = c)
                     ==> between p (vec 0,c) /\ between q (b,c)
                     ==> (?x. between x (p,b) /\ between x (q,vec 0))) [59]
          by MIZ3_HOL_BRANCHES [] 1 (GEOM_BASIS_MULTIPLE_TAC 1 (parse_term "q:real^2")),58;
        (!c p b.
             ~(p = (vec :num->real^2) 0 /\ b = (vec :num->real^2) 0)
             ==> ~((vec :num->real^2) 0 = c)
             ==> between p ((vec :num->real^2) 0,c) /\
                 between ((vec :num->real^2) 0) (b,c)
             ==> (?x.
                      between x (p,b) /\
                      between x
                      ((vec :num->real^2) 0,(vec :num->real^2) 0))) /\
        (!q.
             vector_norm q = (real_of_num 1)
             ==> (!c p b.
                      ~(p = (vec :num->real^2) 0 /\ b = q)
                      ==> ~(q = c)
                      ==> between p ((vec :num->real^2) 0,c) /\
                          between q (b,c)
                      ==> (?x.
                               between x (p,b) /\
                               between x (q,(vec :num->real^2) 0)))) [60]
          by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),14,59;
        !c p b q.
            ~(p = (vec :num->real^2) 0 /\ b = q)
            ==> ~(q = c)
            ==> between p ((vec :num->real^2) 0,c) /\ between q (b,c)
            ==> (?x.
                     between x (p,b) /\
                     between x (q,(vec :num->real^2) 0)) [61]
          by MIZ3_HOL_BRANCHES [] 1 (GEOM_NORMALIZE_TAC (parse_term "q:real^2")),60;
        ~(p = a /\ b = q)
        ==> ~(q = c)
        ==> between p (a,c) /\ between q (b,c)
        ==> (?x. between x (p,b) /\ between x (q,a)) [62]
          by MIZ3_HOL_BRANCHES [] 1 (GEOM_ORIGIN_TAC (parse_term "a:real^2")),61;
      qed by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),10,62;
      ~(q = c)
      ==> between p (a,c) /\ between q (b,c)
      ==> (?x. between x (p,b) /\ between x (q,a)) [63]
        by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "p:real^2 = a /\\ b:real^2 = q")),7,9;
    qed by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),6,63;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "q:real^2 = c")),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Axiom 8 (lower 2-dimensional axiom).                                      *)
(* ------------------------------------------------------------------------- *)

let TARSKI_AXIOM_8_EUCLIDEAN = Miz3_inline.prove
 (`?a b c:real^2. ~between b (a,c) /\ ~between c (b,a) /\ ~between a (c,b)`,
  ("@binding:Multivariate/tarski.ml:150:4:TARSKI_AXIOM_8_EUCLIDEAN:0", {miz|exists a b c.
    ~(between :real^2->real^2#real^2->bool) b (a,c) /\
    ~(between :real^2->real^2#real^2->bool) c (b,a) /\
    ~(between :real^2->real^2#real^2->bool) a (c,b)
proof
  ~(((vec :num->real^2) 0$1 - (basis :num->real^2) 1$1) *
    ((basis :num->real^2) 2$2 - (basis :num->real^2) 1$2) =
    ((basis :num->real^2) 2$1 - (basis :num->real^2) 1$1) *
    ((vec :num->real^2) 0$2 - (basis :num->real^2) 1$2)) [sufficient4] by (SIMP_TAC [BASIS_COMPONENT; VEC_COMPONENT; DIMINDEX_2; ARITH] THEN CONV_TAC REAL_RAT_REDUCE_CONV);
  exists (a :real^2) (b :real^2) (c :real^2).
      ~(((a :real^2)$1 - (b :real^2)$1) * ((c :real^2)$2 - (b :real^2)$2) =
        ((c :real^2)$1 - (b :real^2)$1) * ((a :real^2)$2 - (b :real^2)$2)) [sufficient3] by MAP_EVERY EXISTS_TAC
    [`vec 0:real^2`;
    `basis 1:real^2`;
    `basis 2:real^2`], sufficient4;
  exists a b c.
      ~((between :real^2->real^2#real^2->bool) b (c,a) \/
        (between :real^2->real^2#real^2->bool) c (a,b) \/
        (between :real^2->real^2#real^2->bool) a (b,c)) [sufficient2] by REWRITE_TAC [GSYM COLLINEAR_BETWEEN_CASES; COLLINEAR_3_2D], sufficient3;
  exists a b c.
      ~((between :real^2->real^2#real^2->bool) b (a,c) \/
        (between :real^2->real^2#real^2->bool) c (b,a) \/
        (between :real^2->real^2#real^2->bool) a (c,b)) [sufficient] by ONCE_REWRITE_TAC [BETWEEN_SYM], sufficient2;
qed by REWRITE_TAC [GSYM DE_MORGAN_THM], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Axiom 9 (upper 2-dimensional axiom).                                      *)
(* ------------------------------------------------------------------------- *)

let TARSKI_AXIOM_9_EUCLIDEAN = Miz3_inline.prove
 (`!p q a b c:real^2.
        ~(p = q) /\
        dist(a,p) = dist(a,q) /\ dist(b,p) = dist(b,q) /\ dist(c,p) = dist(c,q)
        ==> between b (a,c) \/ between c (b,a) \/ between a (c,b)`,
  ("@binding:Multivariate/tarski.ml:163:4:TARSKI_AXIOM_9_EUCLIDEAN:0", {miz|!(p:real^2) q a b c. (~(p = q) /\
dist (a,p) = dist (a,q) /\
dist (b,p) = dist (b,q) /\
dist (c,p) = dist (c,q)
==> between b (a,c) \/ between c (b,a) \/ between a (c,b))
proof
  let p q a b c be real^2;
  ~((p - q) dot (p - q) = &0) /\
  (a - p) dot (a - p) = (a - q) dot (a - q) /\
  (b - p) dot (b - p) = (b - q) dot (b - q) /\
  (c - p) dot (c - p) = (c - q) dot (c - q)
  ==> (a$1 - b$1) * (c$2 - b$2) = (c$1 - b$1) * (a$2 - b$2) [sufficient5] by (REWRITE_TAC [DOT_2; VECTOR_SUB_COMPONENT] THEN CONV_TAC REAL_FIELD);
  ~(norm (p - q) pow 2 = &0) /\
  (a - p) dot (a - p) = (a - q) dot (a - q) /\
  (b - p) dot (b - p) = (b - q) dot (b - q) /\
  (c - p) dot (c - p) = (c - q) dot (c - q)
  ==> collinear {b, c, a} [sufficient4] by REWRITE_TAC [NORM_POW_2; COLLINEAR_3_2D], sufficient5;
  ~(norm (p - q) = &0) /\
  (a - p) dot (a - p) = (a - q) dot (a - q) /\
  (b - p) dot (b - p) = (b - q) dot (b - q) /\
  (c - p) dot (c - p) = (c - q) dot (c - q)
  ==> collinear {b, c, a} [sufficient3] by ONCE_REWRITE_TAC [REAL_RING `~(x = &0) <=> ~(x pow 2 = &0)`], sufficient4;
  ~(p = q) /\
  dist (a,p) = dist (a,q) /\
  dist (b,p) = dist (b,q) /\
  dist (c,p) = dist (c,q)
  ==> collinear {b, c, a} [sufficient2] by REWRITE_TAC
    [dist; NORM_EQ; NORM_ARITH `~(p = q) <=> ~(norm(p - q) = &0)`], sufficient3;
  ~(p = q) /\
  dist (a,p) = dist (a,q) /\
  dist (b,p) = dist (b,q) /\
  dist (c,p) = dist (c,q)
  ==> between b (c,a) \/ between c (a,b) \/ between a (b,c) [sufficient] by REWRITE_TAC [GSYM COLLINEAR_BETWEEN_CASES], sufficient2;
qed by ONCE_REWRITE_TAC [BETWEEN_SYM], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Axiom 10 (Euclidean axiom).                                               *)
(* ------------------------------------------------------------------------- *)

let TARSKI_AXIOM_10_EUCLIDEAN = Miz3_inline.prove
 (`!a b c d t:real^N.
        between d (a,t) /\ between d (b,c) /\ ~(a = d)
        ==> ?x y. between b (a,x) /\ between c (a,y) /\ between t (x,y)`,
  ("@binding:Multivariate/tarski.ml:181:4:TARSKI_AXIOM_10_EUCLIDEAN:0", {miz|!(a:real^N) b c d t. (between d (a,t) /\ between d (b,c) /\ ~(a = d)
==> (exists x y. between b (a,x) /\ between c (a,y) /\ between t (x,y)))
proof
  let a b c d t be real^N;
  forall (d :real^N) b c t.
      between (d :real^N) (vec 0,t) /\
      between (d :real^N) (b,c) /\
      ~(vec 0 = (d :real^N))
      ==> (exists x y.
               between b (vec 0,x) /\
               between c (vec 0,y) /\
               between t (x,y)) [sufficient]
  proof
    let d b c t be real^N;
    assume between d (vec 0,t) /\ between d (b,c) /\ ~(vec 0 = d) [hyp];
    now [sufficient4]
      let u be real;
      thus &0 <= u /\ t = (&1 + u) % d
      ==> (exists x y.
               between b (vec 0,x) /\ between c (vec 0,y) /\ between t (x,y))
      proof
        assume &0 <= u /\ t = (&1 + u) % d [hyp2];
        (&1 + u) * norm b = norm b + u * norm b /\
        (&1 + u) * norm c = norm c + u * norm c /\
        (&1 + u = &0 \/ norm (b - c) = norm (b - d) + norm (d - c)) [sufficient9] by (ASM_REWRITE_TAC [GSYM dist; GSYM between] THEN REAL_ARITH_TAC), hyp, hyp2;
        (&1 + u) * norm b = norm b + u * norm b /\
        (&1 + u) * norm c = norm c + u * norm c /\
        (&1 + u) * norm (b - c) =
        (&1 + u) * norm (b - d) + (&1 + u) * norm (d - c) [sufficient8] by REWRITE_TAC [GSYM REAL_ADD_LDISTRIB; REAL_EQ_MUL_LCANCEL], sufficient9;
        norm ((&1 + u) % b) = norm b + norm (u % b) /\
        norm ((&1 + u) % c) = norm c + norm (u % c) /\
        norm ((&1 + u) % (b - c)) =
        norm ((&1 + u) % (b - d)) + norm ((&1 + u) % (d - c)) [sufficient7] by ASM_SIMP_TAC [NORM_MUL; REAL_LE_ADD; REAL_POS; real_abs], hyp, hyp2, sufficient8;
        norm (vec 0 - (&1 + u) % b) =
        norm (vec 0 - b) + norm (b - (&1 + u) % b) /\
        norm (vec 0 - (&1 + u) % c) =
        norm (vec 0 - c) + norm (c - (&1 + u) % c) /\
        norm ((&1 + u) % (b - c)) =
        norm ((&1 + u) % (b - d)) + norm ((&1 + u) % (d - c)) [sufficient6] by ASM_REWRITE_TAC
          [VECTOR_SUB_LZERO;
          NORM_NEG;
          VECTOR_ARITH `b - (&1 + u) % b:real^N = --(u % b)`], hyp, hyp2, sufficient7;
        between b (vec 0,(&1 + u) % b) /\
        between c (vec 0,(&1 + u) % c) /\
        between t ((&1 + u) % b,(&1 + u) % c) [sufficient5] by ASM_REWRITE_TAC [between; dist; GSYM VECTOR_SUB_LDISTRIB], hyp, hyp2, sufficient6;
      qed by MAP_EVERY EXISTS_TAC
        [`(&1 + u) % b:real^N`; `(&1 + u) % c:real^N`], hyp, hyp2, sufficient5;
    end;
    forall d'.
        &0 <= d' /\ t = (&1 + d') % d
        ==> (exists x y.
                 between b (vec 0,x) /\
                 between c (vec 0,y) /\
                 between t (x,y)) [sufficient3] by X_GEN_TAC `u:real`, hyp, sufficient4;
    (between d (vec 0,t) /\ ~(d = vec 0)
     ==> (exists d'. &0 <= d' /\ t = d + d' % (d - vec 0)))
    ==> (exists x y.
             between b (vec 0,x) /\ between c (vec 0,y) /\ between t (x,y)) [sufficient2] by ASM_REWRITE_TAC
      [LEFT_IMP_EXISTS_THM;
      VECTOR_ARITH `d + u % (d - vec 0):real^N = (&1 + u) % d`], hyp, sufficient3;
  qed by MP_TAC
    (ISPECL
       [`vec 0:real^N`;
       `d:real^N`;
       `t:real^N`] BETWEEN_EXISTS_EXTENSION), hyp, sufficient2;
qed by GEOM_ORIGIN_TAC `a:real^N`, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Axiom 11 (Continuity).                                                    *)
(* ------------------------------------------------------------------------- *)

let TARSKI_AXIOM_11_EUCLIDEAN = Miz3_inline.prove
 (`!X Y:real^2->bool.
        (?a. !x y. x IN X /\ y IN Y ==> between x (a,y))
        ==> (?b. !x y. x IN X /\ y IN Y ==> between b (x,y))`,
  ("@binding:Multivariate/tarski.ml:203:4:TARSKI_AXIOM_11_EUCLIDEAN:0", {miz|!X Y.
    (?a.
         !x y.
             x IN X /\ y IN Y
             ==> (between :real^2->real^2#real^2->bool) x (a,y))
    ==> (?b.
             !x y.
                 x IN X /\ y IN Y
                 ==> (between :real^2->real^2#real^2->bool) b (x,y)) [1]
proof
  !X Y.
      (!x y.
           x IN X /\ y IN Y
           ==> (between :real^2->real^2#real^2->bool) x (vec 0,y))
      ==> (?b.
               !x y.
                   x IN X /\ y IN Y
                   ==> (between :real^2->real^2#real^2->bool) b (x,y)) [2]
  proof
    let X Y be real^2->bool;
    (!x. x IN X ==> x = vec 0)
    ==> (!x y. x IN X /\ y IN Y ==> between x (vec 0,y))
    ==> (?b. !x y. x IN X /\ y IN Y ==> between b (x,y)) [3]
    proof
      assume !x. x IN X ==> x = vec 0 [4];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [BETWEEN_REFL]),4;
    ~(!x. x IN X ==> x = vec 0)
    ==> (!x y. x IN X /\ y IN Y ==> between x (vec 0,y))
    ==> (?b. !x y. x IN X /\ y IN Y ==> between b (x,y)) [5]
    proof
      assume ~(!x. x IN X ==> x = vec 0) [6];
      Y = {}
      ==> ~(!x. x IN X ==> x = vec 0)
      ==> (!x y. x IN X /\ y IN Y ==> between x (vec 0,y))
      ==> (?b. !x y. x IN X /\ y IN Y ==> between b (x,y)) [7]
      proof
        assume Y = {} [8];
      qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [NOT_IN_EMPTY]),8;
      ~(Y = {})
      ==> ~(!x. x IN X ==> x = vec 0)
      ==> (!x y. x IN X /\ y IN Y ==> between x (vec 0,y))
      ==> (?b. !x y. x IN X /\ y IN Y ==> between b (x,y)) [9]
      proof
        assume ~(Y = {}) [10];
        ?c. c IN Y [11] by MIZ3_HOL_CONTEXT [""] (ASM SET_TAC []),10;
        !c.
            c IN Y
            ==> ~(!x. x IN X ==> x = vec 0)
            ==> (!x y. x IN X /\ y IN Y ==> between x (vec 0,y))
            ==> (?b. !x y. x IN X /\ y IN Y ==> between b (x,y)) [12]
        proof
          let c be real^2;
          !c.
              real_le (real_of_num 0) c
              ==> (!X Y.
                       ~(Y = {})
                       ==> c % basis 1 IN Y
                       ==> ~(!x. x IN X ==> x = vec 0)
                       ==> (!x y.
                                x IN X /\ y IN Y
                                ==> between x (vec 0,y))
                       ==> (?(b :real^2).
                                !x y.
                                    x IN X /\ y IN Y
                                    ==> between (b :real^2) (x,y))) [13]
          proof
            let c be real;
            real_le (real_of_num 0) c
            ==> (!X Y.
                     ~(Y = {})
                     ==> c % basis 1 IN Y
                     ==> ~(!x. x IN X ==> x = vec 0)
                     ==> (!x y.
                              x IN X /\ y IN Y ==> between x (vec 0,y))
                     ==> (?(b :real^2).
                              !x y.
                                  x IN X /\ y IN Y
                                  ==> between (b :real^2) (x,y))) [14]
            proof
              assume real_le (real_of_num 0) c [15];
              !X Y.
                  ~(Y = ({} :real^2->bool))
                  ==> c % basis 1 IN Y
                  ==> ~(!x. x IN X ==> x = vec 0)
                  ==> (!x y. x IN X /\ y IN Y ==> between x (vec 0,y))
                  ==> (?b. !x y. x IN X /\ y IN Y ==> between b (x,y)) [16]
              proof
                let X Y be real^2->bool;
                ~(Y = {})
                ==> c % basis 1 IN Y
                ==> ~(!x. x IN X ==> x = vec 0)
                ==> (!x y. x IN X /\ y IN Y ==> between x (vec 0,y))
                ==> (?b. !x y. x IN X /\ y IN Y ==> between b (x,y)) [17]
                proof
                  assume ~(Y = {}) [18];
                  c % basis 1 IN Y
                  ==> ~(!x. x IN X ==> x = vec 0)
                  ==> (!x y. x IN X /\ y IN Y ==> between x (vec 0,y))
                  ==> (?b. !x y. x IN X /\ y IN Y ==> between b (x,y)) [19]
                  proof
                    assume c % basis 1 IN Y [20];
                    !z.
                        ~(z = vec 0)
                        ==> z IN X
                        ==> (!x y.
                                 x IN X /\ y IN Y
                                 ==> between x (vec 0,y))
                        ==> (?b.
                                 !x y.
                                     x IN X /\ y IN Y
                                     ==> between b (x,y)) [21]
                    proof
                      let z be real^2;
                      assume ~(z = vec 0) [22];
                      assume z IN X [23];
                      (!x y. x IN X /\ y IN Y ==> between x (vec 0,y))
                      ==> (?b.
                               !x y.
                                   x IN X /\ y IN Y ==> between b (x,y)) [24]
                      proof
                        assume !x y.
                                   x IN X /\ y IN Y
                                   ==> between x (vec 0,y) [25];
                        !x.
                            x IN X
                            ==> (?x'.
                                     x = x' % basis 1 /\
                                     real_le (real_of_num 0) x') [26]
                        proof
                          let x be real^2;
                          x IN X
                          ==> (?x'.
                                   x = x' % basis 1 /\
                                   real_le (real_of_num 0) x') [27]
                          proof
                            assume x IN X [28];
                            (?u.
                                 real_le (real_of_num 0) u /\
                                 real_le u (real_of_num 1) /\
                                 x = u % c % basis 1)
                            ==> (?x'.
                                     x = x' % basis 1 /\
                                     real_le (real_of_num 0) x') [29]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [VECTOR_MUL_ASSOC; REAL_LE_MUL]),15,18,20,23,22,28;
                            (?u.
                                 real_le (real_of_num 0) u /\
                                 real_le u (real_of_num 1) /\
                                 x =
                                 vector_add
                                 (real_sub (real_of_num 1) u % vec 0)
                                 (u % c % basis 1))
                            ==> (?x'.
                                     x = x' % basis 1 /\
                                     real_le (real_of_num 0) x') [30]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [VECTOR_MUL_RZERO; VECTOR_ADD_LID; IN_ELIM_THM]),15,18,20,23,22,28,29;
                            (x IN X /\ c % basis 1 IN Y
                             ==> between x (vec 0,c % basis 1))
                            ==> (?x'.
                                     x = x' % basis 1 /\
                                     real_le (real_of_num 0) x') [31]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [BETWEEN_IN_SEGMENT; IN_SEGMENT]),15,18,20,23,22,28,30;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; "*"; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC
     (SPECL [parse_term "x:real^2"; parse_term "c % basis 1:real^2"]))),15,18,20,23,22,25,28,31;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; "*"] 1 (DISCH_TAC),15,18,20,23,22,25,27;
                        !d.
                            real_le (real_of_num 0) d
                            ==> z = d % basis 1
                            ==> (!x.
                                     x IN Y
                                     ==> (?x'.
                                              x = x' % basis 1 /\
                                              real_le (real_of_num 0)
                                              x')) [32]
                        proof
                          let d be real;
                          assume real_le (real_of_num 0) d [33];
                          assume z = d % basis 1 [34];
                          ~((basis :num->real^2) 1 = vec 0)
                          ==> ~(d = (real_of_num 0))
                          ==> (!x.
                                   x IN Y
                                   ==> (?x'.
                                            x =
                                            x' % (basis :num->real^2) 1 /\
                                            real_le (real_of_num 0) x')) [35]
                          proof
                            assume ~((basis :num->real^2) 1 = vec 0) [36];
                            assume ~(d = (real_of_num 0)) [37];
                            !y.
                                y IN Y
                                ==> (?x.
                                         y = x % basis 1 /\
                                         real_le (real_of_num 0) x) [38]
                            proof
                              let y be real^2;
                              y IN Y
                              ==> (?x.
                                       y = x % basis 1 /\
                                       real_le (real_of_num 0) x) [39]
                              proof
                                assume y IN Y [40];
                                !u.
                                    real_le (real_of_num 0) u /\
                                    real_le u (real_of_num 1) /\
                                    d % basis 1 = u % y
                                    ==> (?x.
                                             y = x % basis 1 /\
                                             real_le (real_of_num 0) x) [41]
                                proof
                                  let u be real;
                                  u = (real_of_num 0)
                                  ==> real_le (real_of_num 0) u /\
                                      real_le u (real_of_num 1) /\
                                      d % basis 1 = u % y
                                  ==> (?x.
                                           y = x % basis 1 /\
                                           real_le (real_of_num 0) x) [42]
                                  proof
                                    assume u = (real_of_num 0) [43];
                                  qed
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [VECTOR_MUL_LZERO; VECTOR_MUL_EQ_0]),15,18,20,23,34,33,37,36,40,43;
                                  ~(u = (real_of_num 0))
                                  ==> real_le (real_of_num 0) u /\
                                      real_le u (real_of_num 1) /\
                                      d % basis 1 = u % y
                                  ==> (?x.
                                           y = x % basis 1 /\
                                           real_le (real_of_num 0) x) [44]
                                  proof
                                    assume ~(u = (real_of_num 0)) [45];
                                    d % basis 1 = u % y
                                    ==> real_le u (real_of_num 1)
                                    ==> real_le (real_of_num 0) u
                                    ==> (?x.
                                             y = x % basis 1 /\
                                             real_le (real_of_num 0) x) [46]
                                    proof
                                      assume d % basis 1 = u % y [47];
                                      assume real_le u (real_of_num 1) [48];
                                      assume real_le (real_of_num 0) u [49];
                                      y = real_mul (real_inv u) u % y [50]
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [REAL_MUL_LINV; VECTOR_MUL_LID]),15,18,20,23,34,33,37,36,40,45,49,48,47;
                                      y = real_inv u % u % y /\
                                      real_le (real_of_num 0)
                                      (real_mul (real_inv u) d) [51]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LE_MUL; REAL_LE_INV_EQ; VECTOR_MUL_ASSOC]),15,18,20,23,34,33,37,36,40,45,49,48,47,50;
                                      y =
                                      real_mul (real_inv u) d % basis 1 /\
                                      real_le (real_of_num 0)
                                      (real_mul (real_inv u) d) [52]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM VECTOR_MUL_ASSOC]),15,18,20,23,34,33,37,36,40,45,49,48,47,51;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "inv(u) * d:real")),15,18,20,23,34,33,37,36,40,45,49,48,47,52;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),15,18,20,23,34,33,37,36,40,45,46;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "u = &0")),15,18,20,23,34,33,37,36,40,42,44;
                                (?u.
                                     real_le (real_of_num 0) u /\
                                     real_le u (real_of_num 1) /\
                                     d % basis 1 = u % y)
                                ==> (?x.
                                         y = x % basis 1 /\
                                         real_le (real_of_num 0) x) [53]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "u:real") MP_TAC)),15,18,20,23,34,33,37,36,40,41;
                                (?u.
                                     real_le (real_of_num 0) u /\
                                     real_le u (real_of_num 1) /\
                                     d % basis 1 =
                                     vector_add
                                     (real_sub (real_of_num 1) u %
                                      vec 0)
                                     (u % y))
                                ==> (?x.
                                         y = x % basis 1 /\
                                         real_le (real_of_num 0) x) [54]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [VECTOR_MUL_RZERO; VECTOR_ADD_LID; IN_ELIM_THM]),15,18,20,23,34,33,37,36,40,53;
                                between (d % basis 1) (vec 0,y)
                                ==> (?x.
                                         y = x % basis 1 /\
                                         real_le (real_of_num 0) x) [55]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [BETWEEN_IN_SEGMENT; IN_SEGMENT]),15,18,20,23,34,33,37,36,40,54;
                                (z IN X /\ y IN Y
                                 ==> between z (vec 0,y))
                                ==> (?x.
                                         y = x % basis 1 /\
                                         real_le (real_of_num 0) x) [56]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [VECTOR_MUL_ASSOC]),15,18,20,23,34,33,37,36,40,55;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "*"; ""; ""; ""; ""; ""] 1 (REMOVE_THEN "*"
  ((o) MP_TAC (SPECL [parse_term "z:real^2"; parse_term "y:real^2"]))),15,18,20,23,25,34,33,37,36,40,56;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "*"; ""; ""; ""; ""] 1 (DISCH_TAC),15,18,20,23,25,34,33,37,36,39;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "*"; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "y:real^2")),15,18,20,23,25,34,33,37,36,38;
                          ~(d = (real_of_num 0)) /\
                          ~((basis :num->real^2) 1 = vec 0)
                          ==> (!x.
                                   x IN Y
                                   ==> (?x'.
                                            x =
                                            x' % (basis :num->real^2) 1 /\
                                            real_le (real_of_num 0) x')) [57]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "*"; ""; ""] 1 (STRIP_TAC),15,18,20,23,25,34,33,35;
                          ~(z = vec 0)
                          ==> (!x.
                                   x IN Y
                                   ==> (?x'.
                                            x = x' % basis 1 /\
                                            real_le (real_of_num 0) x')) [58]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "*"; ""; ""] 1 (ASM_REWRITE_TAC [VECTOR_MUL_EQ_0; DE_MORGAN_THM]),15,18,20,23,25,34,33,57;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; "*"; ""; ""] 1 (UNDISCH_TAC (parse_term "~(z:real^2 = vec 0)")),15,18,20,23,22,25,34,33,58;
                        (?x.
                             z = x % basis 1 /\
                             real_le (real_of_num 0) x)
                        ==> (!x.
                                 x IN Y
                                 ==> (?x'.
                                          x = x' % basis 1 /\
                                          real_le (real_of_num 0) x')) [59]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; "*"] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "d:real") STRIP_ASSUME_TAC)),15,18,20,23,22,25,32;
                        (z IN X
                         ==> (?x.
                                  z = x % basis 1 /\
                                  real_le (real_of_num 0) x))
                        ==> (!x.
                                 x IN Y
                                 ==> (?x'.
                                          x = x' % basis 1 /\
                                          real_le (real_of_num 0) x')) [60]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; "*"] 1 (ASM_REWRITE_TAC []),15,18,20,23,22,25,59;
                        (!x.
                             x IN X
                             ==> (?x'.
                                      x = x' % basis 1 /\
                                      real_le (real_of_num 0) x'))
                        ==> (!x.
                                 x IN Y
                                 ==> (?x'.
                                          x = x' % basis 1 /\
                                          real_le (real_of_num 0) x')) [61]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; "*"] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "z:real^2")))),15,18,20,23,22,25,60;
                        (!x.
                             x IN X
                             ==> (?x'.
                                      x = x' % basis 1 /\
                                      real_le (real_of_num 0) x')) /\
                        ((!x.
                              x IN X
                              ==> (?x'.
                                       x = x' % basis 1 /\
                                       real_le (real_of_num 0) x'))
                         ==> (!x.
                                  x IN Y
                                  ==> (?x'.
                                           x = x' % basis 1 /\
                                           real_le (real_of_num 0) x'))) [62]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; "*"] 2 (CONJ_TAC),15,18,20,23,22,25,26,61;
                        (!x.
                             x IN X
                             ==> (?x'.
                                      x = x' % basis 1 /\
                                      real_le (real_of_num 0) x')) /\
                        (!x.
                             x IN Y
                             ==> (?x'.
                                      x = x' % basis 1 /\
                                      real_le (real_of_num 0) x')) [63]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; "*"] 1 (MATCH_MP_TAC (TAUT (parse_term "p /\\ (p ==> q) ==> p /\\ q"))),15,18,20,23,22,25,62;
                        X SUBSET
                        IMAGE (\c. c % basis 1)
                        {c | real_le (real_of_num 0) c} /\
                        Y SUBSET
                        IMAGE (\c. c % basis 1)
                        {c | real_le (real_of_num 0) c} [64]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; "*"] 1 (REWRITE_TAC [SUBSET; IN_IMAGE; IN_ELIM_THM]),15,18,20,23,22,25,63;
                        !t s.
                            Y = IMAGE (\c. c % basis 1) t
                            ==> (!x.
                                     x IN t
                                     ==> real_le (real_of_num 0) x)
                            ==> X = IMAGE (\c. c % basis 1) s
                            ==> (!x.
                                     x IN s
                                     ==> real_le (real_of_num 0) x)
                            ==> (?b.
                                     !x y.
                                         x IN X /\ y IN Y
                                         ==> between b (x,y)) [65]
                        proof
                          let t s be real->bool;
                          assume Y = IMAGE (\c. c % basis 1) t [66];
                          assume !x.
                                     x IN t
                                     ==> real_le (real_of_num 0) x [67];
                          assume X = IMAGE (\c. c % basis 1) s [68];
                          assume !x.
                                     x IN s
                                     ==> real_le (real_of_num 0) x [69];
                          (!x.
                               x IN s
                               ==> (!x'. x' IN t ==> real_le x x'))
                          ==> (!x.
                                   x IN s
                                   ==> (!x'.
                                            x' IN t
                                            ==> real_abs
                                                (real_sub x x') =
                                                real_add
                                                (real_abs
                                                (real_sub x (sup s)))
                                                (real_abs
                                                (real_sub (sup s) x')))) [70]
                          proof
                            assume !x.
                                       x IN s
                                       ==> (!x'.
                                                x' IN t
                                                ==> real_le x x') [71];
                            !x.
                                x IN s
                                ==> (!x'.
                                         x' IN t
                                         ==> real_abs (real_sub x x') =
                                             real_add
                                             (real_abs
                                             (real_sub x (sup s)))
                                             (real_abs
                                             (real_sub (sup s) x'))) [72]
                            proof
                              let x be real;
                              x IN s
                              ==> (!x'.
                                       x' IN t
                                       ==> real_abs (real_sub x x') =
                                           real_add
                                           (real_abs
                                           (real_sub x (sup s)))
                                           (real_abs
                                           (real_sub (sup s) x'))) [73]
                              proof
                                assume x IN s [74];
                                !y.
                                    y IN t
                                    ==> real_abs (real_sub x y) =
                                        real_add
                                        (real_abs (real_sub x (sup s)))
                                        (real_abs (real_sub (sup s) y)) [75]
                                proof
                                  let y be real;
                                  y IN t
                                  ==> real_abs (real_sub x y) =
                                      real_add
                                      (real_abs (real_sub x (sup s)))
                                      (real_abs (real_sub (sup s) y)) [76]
                                  proof
                                    assume y IN t [77];
                                    (~(s = {}) /\
                                     (?b. !x. x IN s ==> real_le x b)
                                     ==> (!x.
                                              x IN s
                                              ==> real_le x (sup s)) /\
                                         (!b.
                                              (!x.
                                                   x IN s
                                                   ==> real_le x b)
                                              ==> real_le (sup s) b))
                                    ==> real_le x (sup s) /\
                                        real_le (sup s) y [78]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [IMAGE_EQ_EMPTY; MEMBER_NOT_EMPTY]),15,18,20,23,22,69,68,67,66,71,74,77;
                                    real_le x (sup s) /\
                                    real_le (sup s) y [79]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "s:real->bool") SUP)),15,18,20,23,22,69,68,67,66,71,74,77,78;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term "x <= s /\\ s <= y ==> abs(x - y) = abs(x - s) + abs(s - y)"))),15,18,20,23,22,69,68,67,66,71,74,77,79;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),15,18,20,23,22,69,68,67,66,71,74,76;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "y:real")),15,18,20,23,22,69,68,67,66,71,74,75;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),15,18,20,23,22,69,68,67,66,71,73;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "x:real")),15,18,20,23,22,69,68,67,66,71,72;
                          (!x.
                               x IN s
                               ==> (!x'.
                                        x' IN t
                                        ==> real_abs x' =
                                            real_add (real_abs x)
                                            (real_abs (real_sub x x'))))
                          ==> (!x.
                                   x IN s
                                   ==> (!x'.
                                            x' IN t
                                            ==> real_abs
                                                (real_sub x x') =
                                                real_add
                                                (real_abs
                                                (real_sub x (sup s)))
                                                (real_abs
                                                (real_sub (sup s) x')))) [80]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [REAL_ARITH
     (parse_term
        "&0 <= x /\\ &0 <= y ==> (abs y = abs x + abs(x - y) <=> x <= y)")]),15,18,20,23,22,69,68,67,66,70;
                          (!x.
                               x IN s
                               ==> (!x'.
                                        x' IN t
                                        ==> real_mul (real_abs x')
                                            ((vector_norm :real^2->real)
                                            (basis 1)) =
                                            real_add
                                            (real_mul (real_abs x)
                                            ((vector_norm :real^2->real)
                                            (basis 1)))
                                            (real_mul
                                             (real_abs (real_sub x x'))
                                            ((vector_norm :real^2->real)
                                            (basis 1)))))
                          ==> (!x.
                                   x IN s
                                   ==> (!x'.
                                            x' IN t
                                            ==> real_mul
                                                (real_abs
                                                (real_sub x x'))
                                                ((vector_norm :real^2->real)
                                                (basis 1)) =
                                                real_add
                                                (real_mul
                                                 (real_abs
                                                 (real_sub x (sup s)))
                                                ((vector_norm :real^2->real)
                                                (basis 1)))
                                                (real_mul
                                                 (real_abs
                                                 (real_sub (sup s) x'))
                                                ((vector_norm :real^2->real)
                                                (basis 1))))) [81]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [NORM_BASIS; DIMINDEX_GE_1; LE_REFL; REAL_MUL_RID]),15,18,20,23,22,69,68,67,66,80;
                          (!x.
                               x IN s
                               ==> (!x'.
                                        x' IN t
                                        ==> (vector_norm :real^2->real)
                                            (x' % basis 1) =
                                            real_add
                                            ((vector_norm :real^2->real)
                                            (x % basis 1))
                                            ((vector_norm :real^2->real)
                                            (vector_sub (x % basis 1)
                                            (x' % basis 1)))))
                          ==> (!x.
                                   x IN s
                                   ==> (!x'.
                                            x' IN t
                                            ==> (vector_norm :real^2->real)
                                                (vector_sub
                                                 (x % basis 1)
                                                (x' % basis 1)) =
                                                real_add
                                                ((vector_norm :real^2->real)
                                                (vector_sub
                                                 (x % basis 1)
                                                (sup s % basis 1)))
                                                ((vector_norm :real^2->real)
                                                (vector_sub
                                                 (sup s % basis 1)
                                                (x' % basis 1))))) [82]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM VECTOR_SUB_RDISTRIB; NORM_MUL]),15,18,20,23,22,69,68,67,66,81;
                          (!x.
                               x IN s
                               ==> (!x'.
                                        x' IN t
                                        ==> (between :real^2->real^2#real^2->bool)
                                            (x % basis 1)
                                            (vec 0,x' % basis 1)))
                          ==> (!x.
                                   x IN s
                                   ==> (!x'.
                                            x' IN t
                                            ==> (between :real^2->real^2#real^2->bool)
                                                (sup s % basis 1)
                                                (x % basis 1,
                                                 x' % basis 1))) [83]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [between; dist; NORM_ARITH (parse_term "norm(vec 0 - x) = norm x")]),15,18,20,23,22,69,68,67,66,82;
                          (!x.
                               x IN s
                               ==> (!x'.
                                        x' IN t
                                        ==> (between :real^2->real^2#real^2->bool)
                                            (x % basis 1)
                                            (vec 0,x' % basis 1)))
                          ==> (?b.
                                   !x.
                                       x IN s
                                       ==> (!x'.
                                                x' IN t
                                                ==> (between :real^2->real^2#real^2->bool)
                                                    b
                                                    (x % basis 1,
                                                     x' % basis 1))) [84]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (fun th ->
     then_ (EXISTS_TAC (parse_term "sup s % basis 1 :real^2")) (MP_TAC th))),15,18,20,23,22,69,68,67,66,83;
                          (!x y.
                               x IN X /\ y IN Y ==> between x (vec 0,y))
                          ==> (?b.
                                   !x y.
                                       x IN X /\ y IN Y
                                       ==> between b (x,y)) [85]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE]),15,18,20,23,22,69,68,67,66,84;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; "*"; ""; ""; ""; ""] 1 (REMOVE_THEN "*" MP_TAC),15,18,20,23,22,25,69,68,67,66,85;
                        (?u.
                             (!x. x IN u ==> real_le (real_of_num 0) x) /\
                             X = IMAGE (\c. c % basis 1) u) /\
                        (?u.
                             (!x. x IN u ==> real_le (real_of_num 0) x) /\
                             Y = IMAGE (\c. c % basis 1) u)
                        ==> (?b.
                                 !x y.
                                     x IN X /\ y IN Y
                                     ==> between b (x,y)) [86]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; "*"] 1 (DISCH_THEN
  (CONJUNCTS_THEN2
     (X_CHOOSE_THEN (parse_term "s:real->bool") STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN (parse_term "t:real->bool") STRIP_ASSUME_TAC))),15,18,20,23,22,25,65;
                        (?u.
                             u SUBSET {c | real_le (real_of_num 0) c} /\
                             X = IMAGE (\c. c % basis 1) u) /\
                        (?u.
                             u SUBSET {c | real_le (real_of_num 0) c} /\
                             Y = IMAGE (\c. c % basis 1) u)
                        ==> (?b.
                                 !x y.
                                     x IN X /\ y IN Y
                                     ==> between b (x,y)) [87]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; "*"] 1 (REWRITE_TAC [SUBSET; IN_ELIM_THM]),15,18,20,23,22,25,86;
                        X SUBSET
                        IMAGE (\c. c % basis 1)
                        {c | real_le (real_of_num 0) c} /\
                        Y SUBSET
                        IMAGE (\c. c % basis 1)
                        {c | real_le (real_of_num 0) c}
                        ==> (?b.
                                 !x y.
                                     x IN X /\ y IN Y
                                     ==> between b (x,y)) [88]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; "*"] 1 (REWRITE_TAC [SUBSET_IMAGE]),15,18,20,23,22,25,87;
                      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; "*"] 2 (SUBGOAL_THEN
  (parse_term
     "X SUBSET IMAGE (\\c. c % basis 1:real^2) {c | &0 <= c} /\\\n                Y SUBSET IMAGE (\\c. c % basis 1:real^2) {c | &0 <= c}")
  MP_TAC),15,18,20,23,22,25,64,88;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (LABEL_TAC "*")),15,18,20,23,22,24;
                    (?x. x IN X /\ ~(x = vec 0))
                    ==> (!x y.
                             x IN X /\ y IN Y ==> between x (vec 0,y))
                    ==> (?b.
                             !x y. x IN X /\ y IN Y ==> between b (x,y)) [89]
                      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "z:real^2") STRIP_ASSUME_TAC)),15,18,20,21;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [NOT_FORALL_THM; NOT_IMP]),15,18,20,89;
                qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_TAC),15,18,19;
              qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_TAC),15,17;
            qed by MIZ3_HOL_BRANCHES [""] 1 (REPEAT GEN_TAC),15,16;
          qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),14;
          ~(Y = {})
          ==> c IN Y
          ==> ~(!x. x IN X ==> x = vec 0)
          ==> (!x y. x IN X /\ y IN Y ==> between x (vec 0,y))
          ==> (?b. !x y. x IN X /\ y IN Y ==> between b (x,y)) [90]
            by MIZ3_HOL_BRANCHES [] 1 (GEOM_BASIS_MULTIPLE_TAC 1 (parse_term "c:real^2")),13;
        qed
          by MIZ3_HOL_BRANCHES [""] 1 (REPEAT (POP_ASSUM MP_TAC)),10,90;
      qed
        by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "?c:real^2. c IN Y") (CHOOSE_THEN MP_TAC)),10,11,12;
      ~(!x. x IN X ==> x = vec 0)
      ==> (!x y. x IN X /\ y IN Y ==> between x (vec 0,y))
      ==> (?b. !x y. x IN X /\ y IN Y ==> between b (x,y)) [91]
        by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "Y:real^2->bool = {}")),7,9;
    qed by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),6,91;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "!x:real^2. x IN X ==> x = vec 0")),3,5;
  !X Y a.
      (!x y.
           x IN X /\ y IN Y
           ==> (between :real^2->real^2#real^2->bool) x (a,y))
      ==> (?b.
               !x y.
                   x IN X /\ y IN Y
                   ==> (between :real^2->real^2#real^2->bool) b (x,y)) [92]
    by MIZ3_HOL_BRANCHES [] 1 (GEOM_ORIGIN_TAC (parse_term "a:real^2")),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),92;
|miz}));;

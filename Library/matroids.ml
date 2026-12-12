(* ========================================================================= *)
(* Axiomatic approach to independence. This is matroid-like but without      *)
(* any finiteness assumptions, closely following Pete Clark's "Field Theory" *)
(* notes (http://alpha.math.uga.edu/~pete/FieldTheory.pdf), section 11.4.    *)
(* ========================================================================= *)

needs "Library/card.ml";;

(* ------------------------------------------------------------------------- *)
(* Basic finitary matroid type definition.                                   *)
(* ------------------------------------------------------------------------- *)

let matroid_tybij =
  let eth = Miz3_inline.prove
   (`?m. (!s:A->bool. s SUBSET FST m ==> SND m s SUBSET FST m) /\
         (!s:A->bool. s SUBSET FST m ==> s SUBSET SND m s) /\
         (!s t. s SUBSET t /\ t SUBSET FST m ==> SND m s SUBSET SND m t) /\
         (!s. s SUBSET FST m ==> SND m (SND m s) = SND m s) /\
         (!s x. s SUBSET FST m /\ x IN SND m s
                ==> ?s'. FINITE s' /\ s' SUBSET s /\ x IN SND m (s')) /\
         (!s x y. s SUBSET FST m /\ x IN FST m /\
                  y IN SND m (x INSERT s) /\ ~(y IN SND m s)
                  ==> x IN SND m (y INSERT s))`,
    ("@binding:Library/matroids.ml:14:12:__miz3_local_701:0", {miz|exists m.
    (forall (s :A->bool).
         (s :A->bool) SUBSET FST m ==> SND m (s :A->bool) SUBSET FST m) /\
    (forall (s :A->bool).
         (s :A->bool) SUBSET FST m
         ==> (s :A->bool) SUBSET SND m (s :A->bool)) /\
    (forall (s :A->bool) t.
         (s :A->bool) SUBSET t /\ t SUBSET FST m
         ==> SND m (s :A->bool) SUBSET SND m t) /\
    (forall (s :A->bool).
         (s :A->bool) SUBSET FST m
         ==> SND m (SND m (s :A->bool)) = SND m (s :A->bool)) /\
    (forall (s :A->bool) x.
         (s :A->bool) SUBSET FST m /\ x IN SND m (s :A->bool)
         ==> (exists s'.
                  FINITE s' /\ s' SUBSET (s :A->bool) /\ x IN SND m s')) /\
    (forall (s :A->bool) x y.
         (s :A->bool) SUBSET FST m /\
         x IN FST m /\
         y IN SND m (x INSERT (s :A->bool)) /\
         ~(y IN SND m (s :A->bool))
         ==> x IN SND m (y INSERT (s :A->bool)))
proof
  take ({} :A->bool),(\(x :A->bool). (x :A->bool));
qed by SET_TAC [];
|miz})) in
  new_type_definition "matroid" ("matroid","dest_matroid") eth;;

let matroid_set = new_definition
 `matroid_set:A matroid->A->bool = \m. FST(dest_matroid m)`;;

let matroid_span = new_definition
 `matroid_span = \m:A matroid. SND(dest_matroid m)`;;

let [MATROID_SPAN_SUBSET; MATROID_SPAN_SUPERSET; MATROID_SPAN_MONO;
     MATROID_SPAN_SPAN; MATROID_SPAN_FINITARY; MATROID_SPAN_EXCHANGE] =
   [(Miz3_inline.theorem "@binding:Library/matroids.ml:33:5:MATROID_SPAN_SUBSET:0" {miz|!m (s :A->bool).
    (s :A->bool) SUBSET matroid_set m
    ==> matroid_span m (s :A->bool) SUBSET matroid_set m [1] by exec_tactic "ACCEPT_TAC (List.nth\n  ((o) (map (GEN (parse_term \"m:A matroid\"))) CONJUNCTS\n     (REWRITE_RULE\n        (Stdlib.List.cons (CONJUNCT1 matroid_tybij)\n           (map\n              ((o) ((o) (REWRITE_RULE []) (ONCE_REWRITE_RULE [FUN_EQ_THM]))\n                 SYM) [matroid_set; matroid_span]))\n        (SPEC (parse_term \"dest_matroid(m:A matroid)\")\n           (CONJUNCT2 matroid_tybij)))) 0)";
|miz});(Miz3_inline.theorem "@binding:Library/matroids.ml:33:26:MATROID_SPAN_SUPERSET:0" {miz|!m (s :A->bool).
    (s :A->bool) SUBSET matroid_set m
    ==> (s :A->bool) SUBSET matroid_span m (s :A->bool) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  ((o) (map (GEN (parse_term \"m:A matroid\"))) CONJUNCTS\n     (REWRITE_RULE\n        (Stdlib.List.cons (CONJUNCT1 matroid_tybij)\n           (map\n              ((o) ((o) (REWRITE_RULE []) (ONCE_REWRITE_RULE [FUN_EQ_THM]))\n                 SYM) [matroid_set; matroid_span]))\n        (SPEC (parse_term \"dest_matroid(m:A matroid)\")\n           (CONJUNCT2 matroid_tybij)))) 1)";
|miz});(Miz3_inline.theorem "@binding:Library/matroids.ml:33:49:MATROID_SPAN_MONO:0" {miz|!m (s :A->bool) t.
    (s :A->bool) SUBSET t /\ t SUBSET matroid_set m
    ==> matroid_span m (s :A->bool) SUBSET matroid_span m t [1] by exec_tactic "ACCEPT_TAC (List.nth\n  ((o) (map (GEN (parse_term \"m:A matroid\"))) CONJUNCTS\n     (REWRITE_RULE\n        (Stdlib.List.cons (CONJUNCT1 matroid_tybij)\n           (map\n              ((o) ((o) (REWRITE_RULE []) (ONCE_REWRITE_RULE [FUN_EQ_THM]))\n                 SYM) [matroid_set; matroid_span]))\n        (SPEC (parse_term \"dest_matroid(m:A matroid)\")\n           (CONJUNCT2 matroid_tybij)))) 2)";
|miz});(Miz3_inline.theorem "@binding:Library/matroids.ml:34:5:MATROID_SPAN_SPAN:0" {miz|!m (s :A->bool).
    (s :A->bool) SUBSET matroid_set m
    ==> matroid_span m (matroid_span m (s :A->bool)) =
        matroid_span m (s :A->bool) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  ((o) (map (GEN (parse_term \"m:A matroid\"))) CONJUNCTS\n     (REWRITE_RULE\n        (Stdlib.List.cons (CONJUNCT1 matroid_tybij)\n           (map\n              ((o) ((o) (REWRITE_RULE []) (ONCE_REWRITE_RULE [FUN_EQ_THM]))\n                 SYM) [matroid_set; matroid_span]))\n        (SPEC (parse_term \"dest_matroid(m:A matroid)\")\n           (CONJUNCT2 matroid_tybij)))) 3)";
|miz});(Miz3_inline.theorem "@binding:Library/matroids.ml:34:24:MATROID_SPAN_FINITARY:0" {miz|!m (s :A->bool) x.
    (s :A->bool) SUBSET matroid_set m /\
    x IN matroid_span m (s :A->bool)
    ==> (?s'.
             FINITE s' /\
             s' SUBSET (s :A->bool) /\
             x IN matroid_span m s') [1] by exec_tactic "ACCEPT_TAC (List.nth\n  ((o) (map (GEN (parse_term \"m:A matroid\"))) CONJUNCTS\n     (REWRITE_RULE\n        (Stdlib.List.cons (CONJUNCT1 matroid_tybij)\n           (map\n              ((o) ((o) (REWRITE_RULE []) (ONCE_REWRITE_RULE [FUN_EQ_THM]))\n                 SYM) [matroid_set; matroid_span]))\n        (SPEC (parse_term \"dest_matroid(m:A matroid)\")\n           (CONJUNCT2 matroid_tybij)))) 4)";
|miz});(Miz3_inline.theorem "@binding:Library/matroids.ml:34:47:MATROID_SPAN_EXCHANGE:0" {miz|!m (s :A->bool) x y.
    (s :A->bool) SUBSET matroid_set m /\
    x IN matroid_set m /\
    y IN matroid_span m (x INSERT (s :A->bool)) /\
    ~(y IN matroid_span m (s :A->bool))
    ==> x IN matroid_span m (y INSERT (s :A->bool)) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  ((o) (map (GEN (parse_term \"m:A matroid\"))) CONJUNCTS\n     (REWRITE_RULE\n        (Stdlib.List.cons (CONJUNCT1 matroid_tybij)\n           (map\n              ((o) ((o) (REWRITE_RULE []) (ONCE_REWRITE_RULE [FUN_EQ_THM]))\n                 SYM) [matroid_set; matroid_span]))\n        (SPEC (parse_term \"dest_matroid(m:A matroid)\")\n           (CONJUNCT2 matroid_tybij)))) 5)";
|miz})];;

let MATROID_SPAN_INC = Miz3_inline.prove
 (`!(m:A matroid) s x.
        s SUBSET matroid_set m /\ x IN s ==> x IN matroid_span m s`,
  ("@binding:Library/matroids.ml:41:4:MATROID_SPAN_INC:0", {miz|!(m:(A)matroid) s x. (s SUBSET matroid_set m /\ x IN s ==> x IN matroid_span m s) by MESON_TAC [MATROID_SPAN_SUPERSET; SUBSET];
|miz}));;

let SUBSET_MATROID_SPAN = Miz3_inline.prove
 (`!(m:A matroid) s t.
        s SUBSET matroid_set m /\ t SUBSET matroid_set m
        ==> (matroid_span m s SUBSET matroid_span m t <=>
             s SUBSET matroid_span m t)`,
  ("@binding:Library/matroids.ml:46:4:SUBSET_MATROID_SPAN:0", {miz|!(m:(A)matroid) s t. (s SUBSET matroid_set m /\ t SUBSET matroid_set m
==> (matroid_span m s SUBSET matroid_span m t <=>
     s SUBSET matroid_span m t)) by MESON_TAC
  [MATROID_SPAN_MONO;
  MATROID_SPAN_SPAN;
  MATROID_SPAN_SUBSET;
  MATROID_SPAN_SUPERSET;
  SUBSET_TRANS];
|miz}));;

let MATROID_SPAN_MINIMAL = Miz3_inline.prove
 (`!(m:A matroid) s t.
        t SUBSET matroid_set m /\
        s SUBSET matroid_span m t
        ==> matroid_span m s SUBSET matroid_span m t`,
  ("@binding:Library/matroids.ml:54:4:MATROID_SPAN_MINIMAL:0", {miz|!(m:(A)matroid) s t. (t SUBSET matroid_set m /\ s SUBSET matroid_span m t
==> matroid_span m s SUBSET matroid_span m t) by MESON_TAC [SUBSET_MATROID_SPAN; MATROID_SPAN_SUBSET; SUBSET_TRANS];
|miz}));;

let MATROID_SPAN_SET = Miz3_inline.prove
 (`!(m:A matroid). matroid_span m (matroid_set m) = matroid_set m`,
  ("@binding:Library/matroids.ml:61:4:MATROID_SPAN_SET:0", {miz|!(m:(A)matroid). (matroid_span m (matroid_set m) = matroid_set m) by (REWRITE_TAC [GSYM SUBSET_ANTISYM_EQ] THEN MESON_TAC [MATROID_SPAN_SUPERSET; SUBSET_REFL; MATROID_SPAN_SUBSET]);
|miz}));;

let MATROID_SPAN_EQ = Miz3_inline.prove
 (`!(m:A matroid) s t.
        s SUBSET matroid_set m /\ t SUBSET matroid_set m
        ==> (matroid_span m s = matroid_span m t <=>
             s SUBSET matroid_span m t /\ t SUBSET matroid_span m s)`,
  ("@binding:Library/matroids.ml:66:4:MATROID_SPAN_EQ:0", {miz|!(m:(A)matroid) s t. (s SUBSET matroid_set m /\ t SUBSET matroid_set m
==> (matroid_span m s = matroid_span m t <=>
     s SUBSET matroid_span m t /\ t SUBSET matroid_span m s)) by SIMP_TAC [GSYM SUBSET_ANTISYM_EQ; SUBSET_MATROID_SPAN];
|miz}));;

let MATROID_SPAN_EQ_SET = Miz3_inline.prove
 (`!(m:A matroid) s.
        s SUBSET matroid_set m
        ==> (matroid_span m s = matroid_set m <=>
             matroid_set m SUBSET matroid_span m s)`,
  ("@binding:Library/matroids.ml:73:4:MATROID_SPAN_EQ_SET:0", {miz|!(m:(A)matroid) s. (s SUBSET matroid_set m
==> (matroid_span m s = matroid_set m <=>
     matroid_set m SUBSET matroid_span m s)) by MESON_TAC [MATROID_SPAN_EQ; SUBSET_REFL; MATROID_SPAN_SET];
|miz}));;

let MATROID_SPAN_SUBSET_EQ = Miz3_inline.prove
 (`!(m:A matroid) s t.
        s SUBSET t /\ t SUBSET matroid_set m
        ==> (matroid_span m s = matroid_span m t <=>
             t SUBSET matroid_span m s)`,
  ("@binding:Library/matroids.ml:80:4:MATROID_SPAN_SUBSET_EQ:0", {miz|!(m:(A)matroid) s t. (s SUBSET t /\ t SUBSET matroid_set m
==> (matroid_span m s = matroid_span m t <=> t SUBSET matroid_span m s)) by MESON_TAC [MATROID_SPAN_EQ; SUBSET_TRANS; MATROID_SPAN_SUPERSET];
|miz}));;

let MATROID_SPAN_INTER_SUBSET = Miz3_inline.prove
 (`!(m:A matroid) s t.
        s SUBSET matroid_set m /\ t SUBSET matroid_set m
        ==> matroid_span m (s INTER t) SUBSET
            matroid_span m s INTER matroid_span m t`,
  ("@binding:Library/matroids.ml:87:4:MATROID_SPAN_INTER_SUBSET:0", {miz|!(m:(A)matroid) s t. (s SUBSET matroid_set m /\ t SUBSET matroid_set m
==> matroid_span m (s INTER t) SUBSET
    matroid_span m s INTER matroid_span m t)
proof
  now [first]
    let t s be A->bool;
    let m be (A)matroid;
    assume s SUBSET matroid_set m [hyp];
    assume t SUBSET matroid_set m [hyp2];
    thus matroid_span m (s INTER t) SUBSET matroid_span m s
    proof
      s INTER t SUBSET s /\ s SUBSET matroid_set m [sufficient2] by ASM SET_TAC [], hyp, hyp2;
    qed by MATCH_MP_TAC MATROID_SPAN_MONO, sufficient2;
  end;
  now [second]
    let s t be A->bool;
    let m be (A)matroid;
    assume s SUBSET matroid_set m [hyp3];
    assume t SUBSET matroid_set m [hyp4];
    thus matroid_span m (s INTER t) SUBSET matroid_span m t
    proof
      s INTER t SUBSET t /\ t SUBSET matroid_set m [sufficient3] by ASM SET_TAC [], hyp3, hyp4;
    qed by MATCH_MP_TAC MATROID_SPAN_MONO, sufficient3;
  end;
  forall m (s :A->bool) t.
      (s :A->bool) SUBSET matroid_set m /\ t SUBSET matroid_set m
      ==> matroid_span m ((s :A->bool) INTER t) SUBSET
          matroid_span m (s :A->bool) /\
          matroid_span m ((s :A->bool) INTER t) SUBSET matroid_span m t [sufficient] by REPEAT STRIP_TAC, first, second;
qed by REWRITE_TAC [SUBSET_INTER], sufficient;
|miz}));;

let MATROID_SPAN_UNION = Miz3_inline.prove
 (`!(m:A matroid) s t.
        s SUBSET matroid_set m /\ t SUBSET matroid_set m
        ==> matroid_span m (s UNION t) =
            matroid_span m (matroid_span m s UNION matroid_span m t)`,
  ("@binding:Library/matroids.ml:95:4:MATROID_SPAN_UNION:0", {miz|!(m:(A)matroid) s t. (s SUBSET matroid_set m /\ t SUBSET matroid_set m
==> matroid_span m (s UNION t) =
    matroid_span m (matroid_span m s UNION matroid_span m t))
proof
  let m be (A)matroid;
  let s t be A->bool;
  assume s SUBSET matroid_set m /\ t SUBSET matroid_set m [hyp];
  matroid_span m (s UNION t) SUBSET
  matroid_span m (matroid_span m s UNION matroid_span m t) /\
  matroid_span m (matroid_span m s UNION matroid_span m t) SUBSET
  matroid_span m (s UNION t) [sufficient]
  proof
    thus matroid_span m (s UNION t) SUBSET
    matroid_span m (matroid_span m s UNION matroid_span m t)
    proof
      s UNION t SUBSET matroid_span m s UNION matroid_span m t /\
      matroid_span m s UNION matroid_span m t SUBSET matroid_set m [sufficient3] by ASM_SIMP_TAC [MATROID_SPAN_SUPERSET; SET_RULE
        `s SUBSET s' /\ t SUBSET t' ==> s UNION t SUBSET s' UNION t'`; UNION_SUBSET; MATROID_SPAN_SUBSET; MATROID_SPAN_MONO; SUBSET_UNION], hyp;
    qed by MATCH_MP_TAC MATROID_SPAN_MONO, sufficient3;
    thus matroid_span m (matroid_span m s UNION matroid_span m t) SUBSET
    matroid_span m (s UNION t)
    proof
      s UNION t SUBSET matroid_set m /\
      matroid_span m s UNION matroid_span m t SUBSET
      matroid_span m (s UNION t) [sufficient2] by ASM_SIMP_TAC
        [UNION_SUBSET; MATROID_SPAN_SUBSET; MATROID_SPAN_MONO; SUBSET_UNION], hyp;
    qed by MATCH_MP_TAC MATROID_SPAN_MINIMAL, sufficient2;
  end;
qed by MATCH_MP_TAC SUBSET_ANTISYM, sufficient;
|miz}));;

let MATROID_SPAN_UNION_LEFT = Miz3_inline.prove
 (`!(m:A matroid) s t.
        s SUBSET matroid_set m /\ t SUBSET matroid_set m
        ==> matroid_span m (s UNION t) =
            matroid_span m (matroid_span m s UNION t)`,
  ("@binding:Library/matroids.ml:108:4:MATROID_SPAN_UNION_LEFT:0", {miz|!(m:(A)matroid) s t. (s SUBSET matroid_set m /\ t SUBSET matroid_set m
==> matroid_span m (s UNION t) =
    matroid_span m (matroid_span m s UNION t)) by ASM_MESON_TAC [MATROID_SPAN_UNION; MATROID_SPAN_SPAN; MATROID_SPAN_SUBSET];
|miz}));;

let MATROID_SPAN_UNION_RIGHT = Miz3_inline.prove
 (`!(m:A matroid) s t.
        s SUBSET matroid_set m /\ t SUBSET matroid_set m
        ==> matroid_span m (s UNION t) =
            matroid_span m (s UNION matroid_span m t)`,
  ("@binding:Library/matroids.ml:115:4:MATROID_SPAN_UNION_RIGHT:0", {miz|!(m:(A)matroid) s t. (s SUBSET matroid_set m /\ t SUBSET matroid_set m
==> matroid_span m (s UNION t) =
    matroid_span m (s UNION matroid_span m t)) by ASM_MESON_TAC [MATROID_SPAN_UNION; MATROID_SPAN_SPAN; MATROID_SPAN_SUBSET];
|miz}));;

let MATROID_SPAN_UNION_SUBSET = Miz3_inline.prove
 (`!(m:A matroid) s t.
        s SUBSET matroid_set m /\ t SUBSET matroid_set m
        ==> matroid_span m s UNION matroid_span m t SUBSET
            matroid_span m (s UNION t)`,
  ("@binding:Library/matroids.ml:122:4:MATROID_SPAN_UNION_SUBSET:0", {miz|!(m:(A)matroid) s t. (s SUBSET matroid_set m /\ t SUBSET matroid_set m
==> matroid_span m s UNION matroid_span m t SUBSET
    matroid_span m (s UNION t))
proof
  now [first]
    let m be (A)matroid;
    let s t be A->bool;
    assume s SUBSET matroid_set m [hyp];
    assume t SUBSET matroid_set m [hyp2];
    thus matroid_span m s SUBSET matroid_span m (s UNION t)
    proof
      s SUBSET s UNION t /\ s UNION t SUBSET matroid_set m [sufficient2] by ASM SET_TAC [], hyp, hyp2;
    qed by MATCH_MP_TAC MATROID_SPAN_MONO, sufficient2;
  end;
  now [second]
    let m be (A)matroid;
    let s t be A->bool;
    assume s SUBSET matroid_set m [hyp3];
    assume t SUBSET matroid_set m [hyp4];
    thus matroid_span m t SUBSET matroid_span m (s UNION t)
    proof
      t SUBSET s UNION t /\ s UNION t SUBSET matroid_set m [sufficient3] by ASM SET_TAC [], hyp3, hyp4;
    qed by MATCH_MP_TAC MATROID_SPAN_MONO, sufficient3;
  end;
  forall m (s :A->bool) t.
      (s :A->bool) SUBSET matroid_set m /\ t SUBSET matroid_set m
      ==> matroid_span m (s :A->bool) SUBSET
          matroid_span m ((s :A->bool) UNION t) /\
          matroid_span m t SUBSET matroid_span m ((s :A->bool) UNION t) [sufficient] by REPEAT STRIP_TAC, first, second;
qed by REWRITE_TAC [UNION_SUBSET], sufficient;
|miz}));;

let MATROID_SPAN_EXCHANGE_DELETE = Miz3_inline.prove
 (`!(m:A matroid) a b s.
        s SUBSET matroid_set m /\
        b IN matroid_set m /\
        a IN matroid_span m s /\
        ~(a IN matroid_span m (s DELETE b))
        ==> b IN matroid_span m (a INSERT (s DELETE b))`,
  ("@binding:Library/matroids.ml:130:4:MATROID_SPAN_EXCHANGE_DELETE:0", {miz|!(m:(A)matroid) a b s. (s SUBSET matroid_set m /\
b IN matroid_set m /\
a IN matroid_span m s /\
~(a IN matroid_span m (s DELETE b))
==> b IN matroid_span m (a INSERT (s DELETE b)))
proof
  let m be (A)matroid;
  let a b be A;
  let s be A->bool;
  assume s SUBSET matroid_set m /\
  b IN matroid_set m /\
  a IN matroid_span m s /\
  ~(a IN matroid_span m (s DELETE b)) [hyp];
  s SUBSET matroid_set m [part] by MESON_TAC, hyp;
  b IN matroid_set m [part2] by MESON_TAC, hyp;
  a IN matroid_span m s [part3] by MESON_TAC, hyp;
  ~(a IN matroid_span m (s DELETE b)) [part4] by MESON_TAC, hyp;
  s DELETE b SUBSET matroid_set m /\
  a IN matroid_span m (b INSERT (s DELETE b)) [sufficient2]
  proof
    thus s DELETE b SUBSET matroid_set m by ASM SET_TAC [], part, part2, part3, part4;
    thus a IN matroid_span m (b INSERT (s DELETE b))
    proof
      s SUBSET b INSERT (s DELETE b) /\
      b INSERT (s DELETE b) SUBSET matroid_set m [sufficient4] by ASM SET_TAC [], part, part2, part4;
      matroid_span m s SUBSET matroid_span m (b INSERT (s DELETE b)) [sufficient3] by MATCH_MP_TAC MATROID_SPAN_MONO, sufficient4;
    qed by FIRST_X_ASSUM
      ((o) MATCH_MP_TAC
         (MATCH_MP (SET_RULE `x IN s ==> s SUBSET t ==> x IN t`))), part, part2, part3, part4, sufficient3;
  end;
  s DELETE b SUBSET matroid_set m /\
  b IN matroid_set m /\
  a IN matroid_span m (b INSERT (s DELETE b)) /\
  ~(a IN matroid_span m (s DELETE b)) [sufficient] by ASM_REWRITE_TAC [], part, part2, part3, part4, sufficient2;
qed by MATCH_MP_TAC MATROID_SPAN_EXCHANGE, sufficient;
|miz}));;

let MATROID_SPAN_UNION_EQ = Miz3_inline.prove
 (`!m s t:A->bool.
        s SUBSET matroid_set m /\ t SUBSET matroid_set m
        ==> (matroid_span m (s UNION t) = matroid_span m t <=>
             s SUBSET matroid_span m t)`,
  ("@binding:Library/matroids.ml:143:4:MATROID_SPAN_UNION_EQ:0", {miz|!(m:(A)matroid) s t. (s SUBSET matroid_set m /\ t SUBSET matroid_set m
==> (matroid_span m (s UNION t) = matroid_span m t <=>
     s SUBSET matroid_span m t))
proof
  let m be (A)matroid;
  let s t be A->bool;
  assume s SUBSET matroid_set m /\ t SUBSET matroid_set m [hyp];
  (t SUBSET s UNION t /\ s UNION t SUBSET matroid_set m
   ==> (matroid_span m t = matroid_span m (s UNION t) <=>
        s UNION t SUBSET matroid_span m t))
  ==> (matroid_span m (s UNION t) = matroid_span m t <=>
       s SUBSET matroid_span m t) [sufficient] by (ASM_REWRITE_TAC [UNION_SUBSET; SUBSET_UNION] THEN ASM_MESON_TAC [MATROID_SPAN_SUPERSET]), hyp;
qed by MP_TAC
  (ISPECL
     [`m:A matroid`;
     `t:A->bool`;
     `s UNION t:A->bool`] MATROID_SPAN_SUBSET_EQ), hyp, sufficient;
|miz}));;

let MATROID_SPAN_INSERT_EQ = Miz3_inline.prove
 (`!(m:A matroid) s x.
        s SUBSET matroid_set m /\ x IN matroid_set m
        ==> (matroid_span m (x INSERT s) = matroid_span m s <=>
             x IN matroid_span m s)`,
  ("@binding:Library/matroids.ml:154:4:MATROID_SPAN_INSERT_EQ:0", {miz|!(m:(A)matroid) s x. (s SUBSET matroid_set m /\ x IN matroid_set m
==> (matroid_span m (x INSERT s) = matroid_span m s <=>
     x IN matroid_span m s)) by (ONCE_REWRITE_TAC [SET_RULE `x INSERT s = {x} UNION s`] THEN MESON_TAC [GSYM SING_SUBSET; MATROID_SPAN_UNION_EQ]);
|miz}));;

let MATROID_SPAN_DELETE_EQ = Miz3_inline.prove
 (`!(m:A matroid) s x.
        x IN s /\ s SUBSET matroid_set m
        ==> (matroid_span m (s DELETE x) = matroid_span m s <=>
             x IN matroid_span m (s DELETE x))`,
  ("@binding:Library/matroids.ml:162:4:MATROID_SPAN_DELETE_EQ:0", {miz|!(m:(A)matroid) s x. (x IN s /\ s SUBSET matroid_set m
==> (matroid_span m (s DELETE x) = matroid_span m s <=>
     x IN matroid_span m (s DELETE x)))
proof
  forall m s (x :A).
      (x :A) IN s /\ s SUBSET matroid_set m
      ==> (s SUBSET matroid_span m (s DELETE (x :A)) <=>
           (x :A) IN matroid_span m (s DELETE (x :A))) [sufficient] by ASM_MESON_TAC
    [MATROID_SPAN_SUPERSET;
    SET_RULE
      `x IN s ==> (s SUBSET t <=> x IN t /\ s DELETE x SUBSET t)`];
qed by SIMP_TAC [MATROID_SPAN_SUBSET_EQ; DELETE_SUBSET], sufficient;
|miz}));;

let MATROID_SPAN_TRANS = Miz3_inline.prove
 (`!(m:A matroid) x y s.
        s SUBSET matroid_set m /\
        x IN matroid_span m s /\
        y IN matroid_span m (x INSERT s)
        ==> y IN matroid_span m s`,
  ("@binding:Library/matroids.ml:171:4:MATROID_SPAN_TRANS:0", {miz|!(m:(A)matroid) x y s. (s SUBSET matroid_set m /\
x IN matroid_span m s /\
y IN matroid_span m (x INSERT s)
==> y IN matroid_span m s) by MESON_TAC [SUBSET; MATROID_SPAN_SUBSET; MATROID_SPAN_INSERT_EQ];
|miz}));;

let MATROID_SPAN_FINITARY_GEN = Miz3_inline.prove
 (`!(m:A matroid) s k.
        s SUBSET matroid_set m /\
        FINITE k /\ k SUBSET matroid_span m s
        ==> exists s'. FINITE s' /\ s' SUBSET s /\ k SUBSET matroid_span m s'`,
  ("@binding:Library/matroids.ml:179:4:MATROID_SPAN_FINITARY_GEN:0", {miz|!(m:(A)matroid) s k. (s SUBSET matroid_set m /\ FINITE k /\ k SUBSET matroid_span m s
==> (exists s'. FINITE s' /\ s' SUBSET s /\ k SUBSET matroid_span m s'))
proof
  let m be (A)matroid;
  let s be A->bool;
  s SUBSET matroid_set m
  ==> (forall k.
           FINITE k
           ==> k SUBSET matroid_span m s
           ==> (exists s'.
                    FINITE s' /\
                    s' SUBSET s /\
                    k SUBSET matroid_span m s')) [sufficient]
  proof
    assume s SUBSET matroid_set m [hyp];
    (exists s'. FINITE s' /\ s' SUBSET s) /\
    (forall x k.
         (k SUBSET matroid_span m s
          ==> (exists s'.
                   FINITE s' /\ s' SUBSET s /\ k SUBSET matroid_span m s')) /\
         ~(x IN k) /\
         FINITE k /\
         x IN matroid_span m s /\
         k SUBSET matroid_span m s
         ==> (exists s'.
                  FINITE s' /\
                  s' SUBSET s /\
                  x IN matroid_span m s' /\
                  k SUBSET matroid_span m s')) [sufficient3]
    proof
      thus exists s'. FINITE s' /\ s' SUBSET s by MESON_TAC [FINITE_EMPTY; EMPTY_SUBSET], hyp;
      thus forall x k.
          (k SUBSET matroid_span m s
           ==> (exists s'.
                    FINITE s' /\ s' SUBSET s /\ k SUBSET matroid_span m s')) /\
          ~(x IN k) /\
          FINITE k /\
          x IN matroid_span m s /\
          k SUBSET matroid_span m s
          ==> (exists s'.
                   FINITE s' /\
                   s' SUBSET s /\
                   x IN matroid_span m s' /\
                   k SUBSET matroid_span m s')
      proof
        let x be A;
        let k be A->bool;
        now [sufficient4]
          assume ~(x IN k) [hyp2];
          assume FINITE k [hyp3];
          assume x IN matroid_span m s [hyp4];
          assume k SUBSET matroid_span m s [hyp5];
          thus (k SUBSET matroid_span m s
           ==> (exists s'.
                    FINITE s' /\ s' SUBSET s /\ k SUBSET matroid_span m s'))
          ==> (exists s'.
                   FINITE s' /\
                   s' SUBSET s /\
                   x IN matroid_span m s' /\
                   k SUBSET matroid_span m s')
          proof
            now [sufficient6]
              let t be A->bool;
              thus FINITE t /\ t SUBSET s /\ k SUBSET matroid_span m t
              ==> (exists s'.
                       FINITE s' /\
                       s' SUBSET s /\
                       x IN matroid_span m s' /\
                       k SUBSET matroid_span m s')
              proof
                assume FINITE t /\ t SUBSET s /\ k SUBSET matroid_span m t [hyp6];
                FINITE t [part] by MESON_TAC, hyp6;
                t SUBSET s [part2] by MESON_TAC, hyp6;
                k SUBSET matroid_span m t [part3] by MESON_TAC, hyp6;
                now [sufficient9]
                  let u be A->bool;
                  thus FINITE u /\ u SUBSET s /\ x IN matroid_span m u
                  ==> (exists s'.
                           FINITE s' /\
                           s' SUBSET s /\
                           x IN matroid_span m s' /\
                           k SUBSET matroid_span m s')
                  proof
                    assume FINITE u /\ u SUBSET s /\ x IN matroid_span m u [hyp7];
                    FINITE u [part4] by MESON_TAC, hyp7;
                    u SUBSET s [part5] by MESON_TAC, hyp7;
                    x IN matroid_span m u [part6] by MESON_TAC, hyp7;
                    take t UNION u;
                    x IN matroid_span m (t UNION u) /\ k SUBSET matroid_span m (t UNION u) [sufficient10]
                    proof
                      thus x IN matroid_span m (t UNION u)
                      proof
                        u SUBSET t UNION u /\ t UNION u SUBSET matroid_set m [sufficient14] by ASM SET_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, part, part2, part3, part4, part5;
                        matroid_span m u SUBSET matroid_span m (t UNION u) [sufficient13] by MATCH_MP_TAC MATROID_SPAN_MONO, sufficient14;
                      qed by FIRST_X_ASSUM
                        ((o) MATCH_MP_TAC
                           (MATCH_MP (SET_RULE `x IN s ==> s SUBSET t ==> x IN t`))), hyp, hyp2, hyp3, hyp4, hyp5, part, part2, part3, part4, part5, part6, sufficient13;
                      thus k SUBSET matroid_span m (t UNION u)
                      proof
                        t SUBSET t UNION u /\ t UNION u SUBSET matroid_set m [sufficient12] by ASM SET_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, part, part2, part4, part5, part6;
                        matroid_span m t SUBSET matroid_span m (t UNION u) [sufficient11] by MATCH_MP_TAC MATROID_SPAN_MONO, sufficient12;
                      qed by FIRST_X_ASSUM
                        ((o) MATCH_MP_TAC (MATCH_MP (REWRITE_RULE [IMP_CONJ] SUBSET_TRANS))), hyp, hyp2, hyp3, hyp4, hyp5, part, part2, part3, part4, part5, part6, sufficient11;
                    end;
                  qed by ASM_REWRITE_TAC [FINITE_UNION; UNION_SUBSET], hyp, hyp2, hyp3, hyp4, hyp5, part, part2, part3, part4, part5, part6, sufficient10;
                end;
                forall s'.
                    FINITE s' /\ s' SUBSET s /\ x IN matroid_span m s'
                    ==> (exists s'.
                             FINITE s' /\
                             s' SUBSET s /\
                             x IN matroid_span m s' /\
                             k SUBSET matroid_span m s') [sufficient8] by X_GEN_TAC `u:A->bool`, hyp, hyp2, hyp3, hyp4, hyp5, part, part2, part3, sufficient9;
                (s SUBSET matroid_set m /\ x IN matroid_span m s
                 ==> (exists s'. FINITE s' /\ s' SUBSET s /\ x IN matroid_span m s'))
                ==> (exists s'.
                         FINITE s' /\
                         s' SUBSET s /\
                         x IN matroid_span m s' /\
                         k SUBSET matroid_span m s') [sufficient7] by ASM_REWRITE_TAC [LEFT_IMP_EXISTS_THM], hyp, hyp2, hyp3, hyp4, hyp5, part, part2, part3, sufficient8;
              qed by MP_TAC
                (ISPECL
                   [`m:A matroid`; `s:A->bool`; `x:A`]
                   MATROID_SPAN_FINITARY), hyp, hyp2, hyp3, hyp4, hyp5, part, part2, part3, sufficient7;
            end;
            forall s'.
                FINITE s' /\ s' SUBSET s /\ k SUBSET matroid_span m s'
                ==> (exists s'.
                         FINITE s' /\
                         s' SUBSET s /\
                         x IN matroid_span m s' /\
                         k SUBSET matroid_span m s') [sufficient5] by X_GEN_TAC `t:A->bool`, hyp, hyp2, hyp3, hyp4, hyp5, sufficient6;
          qed by ASM_REWRITE_TAC [LEFT_IMP_EXISTS_THM], hyp, hyp2, hyp3, hyp4, hyp5, sufficient5;
        end;
      qed by DISCH_THEN (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC), hyp, sufficient4;
    end;
    ({} SUBSET matroid_span m s
     ==> (exists s'.
              FINITE s' /\ s' SUBSET s /\ {} SUBSET matroid_span m s')) /\
    (forall x k.
         (k SUBSET matroid_span m s
          ==> (exists s'.
                   FINITE s' /\ s' SUBSET s /\ k SUBSET matroid_span m s')) /\
         ~(x IN k) /\
         FINITE k
         ==> x INSERT k SUBSET matroid_span m s
         ==> (exists s'.
                  FINITE s' /\
                  s' SUBSET s /\
                  x INSERT k SUBSET matroid_span m s')) [sufficient2] by REWRITE_TAC [EMPTY_SUBSET; INSERT_SUBSET; IMP_IMP; GSYM CONJ_ASSOC], sufficient3;
  qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM], sufficient;
|miz}));;

let MATROID_SPAN_FINITARY_MINIMAL = Miz3_inline.prove
 (`!(m:A matroid) s x.
         s SUBSET matroid_set m /\
         x IN matroid_span m s
         ==> ?t. FINITE t /\ t SUBSET s /\ x IN matroid_span m t /\
                 !t'. t' PSUBSET t ==> ~(x IN matroid_span m t')`,
  ("@binding:Library/matroids.ml:204:4:MATROID_SPAN_FINITARY_MINIMAL:0", {miz|!(m:(A)matroid) s x. (s SUBSET matroid_set m /\ x IN matroid_span m s
==> (exists t.
         FINITE t /\
         t SUBSET s /\
         x IN matroid_span m t /\
         (forall t'. t' PSUBSET t ==> ~(x IN matroid_span m t'))))
proof
  let m be (A)matroid;
  let s be A->bool;
  let x be A;
  assume s SUBSET matroid_set m /\ x IN matroid_span m s [hyp];
  now [sufficient3]
    let u be A->bool;
    assume FINITE u [hyp2];
    assume u SUBSET s [hyp3];
    assume x IN matroid_span m u [hyp4];
    thus exists t.
        FINITE t /\
        t SUBSET s /\
        x IN matroid_span m t /\
        (forall t'. t' PSUBSET t ==> ~(x IN matroid_span m t'))
    proof
      WF (\t1 t2. t1 PSUBSET t2 /\ t2 SUBSET u) [fact] by MATCH_MP WF_PSUBSET, hyp2;
      exists x'. x' SUBSET u /\ x IN matroid_span m x' [first] by ASM_MESON_TAC [SUBSET_REFL], hyp, hyp2, hyp3, hyp4;
      (exists x'.
           (x' SUBSET u /\ x IN matroid_span m x') /\
           (forall y.
                y PSUBSET x' /\ x' SUBSET u
                ==> ~(y SUBSET u /\ x IN matroid_span m y)))
      ==> (exists t.
               FINITE t /\
               t SUBSET s /\
               x IN matroid_span m t /\
               (forall t'. t' PSUBSET t ==> ~(x IN matroid_span m t'))) [second]
      proof
        forall t.
            (t SUBSET u /\ x IN matroid_span m t) /\
            (forall y.
                 y PSUBSET t /\ t SUBSET u
                 ==> ~(y SUBSET u /\ x IN matroid_span m y))
            ==> FINITE t /\
                t SUBSET s /\
                x IN matroid_span m t /\
                (forall t'. t' PSUBSET t ==> ~(x IN matroid_span m t')) [sufficient8]
        proof
          let t be A->bool;
          assume (t SUBSET u /\ x IN matroid_span m t) /\
          (forall y.
               y PSUBSET t /\ t SUBSET u
               ==> ~(y SUBSET u /\ x IN matroid_span m y)) [hyp5];
          thus FINITE t by ASM_MESON_TAC [FINITE_SUBSET], hyp, hyp2, hyp3, hyp4, hyp5;
          thus t SUBSET s /\
          x IN matroid_span m t /\
          (forall t'. t' PSUBSET t ==> ~(x IN matroid_span m t')) by ASM SET_TAC [], hyp, hyp2, hyp3, hyp4, hyp5;
        end;
      qed by MATCH_MP_TAC MONO_EXISTS, sufficient8;
      ((exists x'. x' SUBSET u /\ x IN matroid_span m x')
       ==> (exists x'.
                (x' SUBSET u /\ x IN matroid_span m x') /\
                (forall y.
                     y PSUBSET x' /\ x' SUBSET u
                     ==> ~(y SUBSET u /\ x IN matroid_span m y))))
      ==> (exists t.
               FINITE t /\
               t SUBSET s /\
               x IN matroid_span m t /\
               (forall t'. t' PSUBSET t ==> ~(x IN matroid_span m t'))) [sufficient7] by ANTS_TAC, hyp, hyp2, hyp3, hyp4, first, second;
      ((exists x'. (\s. s SUBSET u /\ x IN matroid_span m s) x')
       ==> (exists x'.
                (\s. s SUBSET u /\ x IN matroid_span m s) x' /\
                (forall y.
                     y PSUBSET x' /\ x' SUBSET u
                     ==> ~(\s. s SUBSET u /\ x IN matroid_span m s) y)))
      ==> (exists t.
               FINITE t /\
               t SUBSET s /\
               x IN matroid_span m t /\
               (forall t'. t' PSUBSET t ==> ~(x IN matroid_span m t'))) [sufficient6] by REWRITE_TAC [], sufficient7;
      (forall P.
           (exists x. P x)
           ==> (exists x.
                    P x /\ (forall y. y PSUBSET x /\ x SUBSET u ==> ~P y)))
      ==> (exists t.
               FINITE t /\
               t SUBSET s /\
               x IN matroid_span m t /\
               (forall t'. t' PSUBSET t ==> ~(x IN matroid_span m t'))) [sufficient5] by DISCH_THEN
        ((o) MP_TAC
           (SPEC `\s. s SUBSET u /\ (x:A) IN matroid_span m s`)), hyp, hyp2, hyp3, hyp4, sufficient6;
      WF (\t1 t2. t1 PSUBSET t2 /\ t2 SUBSET u)
      ==> (exists t.
               FINITE t /\
               t SUBSET s /\
               x IN matroid_span m t /\
               (forall t'. t' PSUBSET t ==> ~(x IN matroid_span m t'))) [sufficient4] by REWRITE_TAC [WF], sufficient5;
    qed by MATCH_MP_TAC, sufficient4, fact;
  end;
  (exists s'. FINITE s' /\ s' SUBSET s /\ x IN matroid_span m s')
  ==> (exists t.
           FINITE t /\
           t SUBSET s /\
           x IN matroid_span m t /\
           (forall t'. t' PSUBSET t ==> ~(x IN matroid_span m t'))) [sufficient2] by DISCH_THEN (X_CHOOSE_THEN `u:A->bool` STRIP_ASSUME_TAC), hyp, sufficient3;
  (s SUBSET matroid_set m /\ x IN matroid_span m s
   ==> (exists s'. FINITE s' /\ s' SUBSET s /\ x IN matroid_span m s'))
  ==> (exists t.
           FINITE t /\
           t SUBSET s /\
           x IN matroid_span m t /\
           (forall t'. t' PSUBSET t ==> ~(x IN matroid_span m t'))) [sufficient] by ASM_REWRITE_TAC [], hyp, sufficient2;
qed by MP_TAC
  (ISPECL
     [`m:A matroid`; `s:A->bool`; `x:A`]
     MATROID_SPAN_FINITARY), hyp, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Definitions of linear algebra notions in terms of span.                   *)
(* We build in the assumption that they are subsets of the overall set.      *)
(* ------------------------------------------------------------------------- *)

let matroid_spanning = new_definition
 `matroid_spanning (m:A matroid) s <=>
        s SUBSET matroid_set m /\ matroid_span m s = matroid_set m`;;

let matroid_independent = new_definition
  `matroid_independent (m:A matroid) s <=>
        s SUBSET matroid_set m /\
        !x. x IN s ==> ~(x IN matroid_span m (s DELETE x))`;;

let matroid_basis = new_definition
 `matroid_basis (m:A matroid) s <=>
        matroid_spanning m s /\ matroid_independent m s`;;

let matroid_dependent = define
 `matroid_dependent (m:A matroid) s <=>
        s SUBSET matroid_set m /\ ~matroid_independent m s`;;

let MATROID_SPANNING_IMP_SUBSET = Miz3_inline.prove
 (`!(m:A matroid) s. matroid_spanning m s ==> s SUBSET matroid_set m`,
  ("@binding:Library/matroids.ml:244:4:MATROID_SPANNING_IMP_SUBSET:0", {miz|!(m:(A)matroid) s. (matroid_spanning m s ==> s SUBSET matroid_set m) by SIMP_TAC [matroid_spanning];
|miz}));;

let MATROID_INDEPENDENT_IMP_SUBSET = Miz3_inline.prove
 (`!(m:A matroid) s. matroid_independent m s ==> s SUBSET matroid_set m`,
  ("@binding:Library/matroids.ml:248:4:MATROID_INDEPENDENT_IMP_SUBSET:0", {miz|!(m:(A)matroid) s. (matroid_independent m s ==> s SUBSET matroid_set m) by SIMP_TAC [matroid_independent];
|miz}));;

let MATROID_DEPENDENT_IMP_SUBSET = Miz3_inline.prove
 (`!(m:A matroid) s. matroid_dependent m s ==> s SUBSET matroid_set m`,
  ("@binding:Library/matroids.ml:252:4:MATROID_DEPENDENT_IMP_SUBSET:0", {miz|!(m:(A)matroid) s. (matroid_dependent m s ==> s SUBSET matroid_set m) by SIMP_TAC [matroid_dependent];
|miz}));;

let MATROID_BASIS_IMP_SUBSET = Miz3_inline.prove
 (`!(m:A matroid) s. matroid_basis m s ==> s SUBSET matroid_set m`,
  ("@binding:Library/matroids.ml:256:4:MATROID_BASIS_IMP_SUBSET:0", {miz|!(m:(A)matroid) s. (matroid_basis m s ==> s SUBSET matroid_set m) by SIMP_TAC [matroid_basis; matroid_spanning];
|miz}));;

let MATROID_SPANNING_ALT = Miz3_inline.prove
 (`!(m:A matroid) s.
        matroid_spanning m s <=>
        s SUBSET matroid_set m /\
        matroid_set m SUBSET matroid_span m s`,
  ("@binding:Library/matroids.ml:260:4:MATROID_SPANNING_ALT:0", {miz|!(m:(A)matroid) s. (matroid_spanning m s <=>
s SUBSET matroid_set m /\ matroid_set m SUBSET matroid_span m s) by (REWRITE_TAC [matroid_spanning] THEN MESON_TAC [MATROID_SPAN_EQ_SET]);
|miz}));;

let MATROID_SPANNING_SET = Miz3_inline.prove
 (`!(m:A matroid).
        matroid_spanning m (matroid_set m)`,
  ("@binding:Library/matroids.ml:267:4:MATROID_SPANNING_SET:0", {miz|!(m:(A)matroid). (matroid_spanning m (matroid_set m)) by SIMP_TAC [matroid_spanning; SUBSET_REFL; MATROID_SPAN_SET];
|miz}));;

let MATROID_INDEPENDENT = Miz3_inline.prove
 (`!(m:A matroid) s.
        matroid_independent m s <=>
        s SUBSET matroid_set m /\ ~matroid_dependent m s`,
  ("@binding:Library/matroids.ml:272:4:MATROID_INDEPENDENT:0", {miz|!(m:(A)matroid) s. (matroid_independent m s <=>
s SUBSET matroid_set m /\ ~matroid_dependent m s) by (REWRITE_TAC [matroid_dependent; matroid_independent] THEN SET_TAC []);
|miz}));;

let MATROID_DEPENDENT = Miz3_inline.prove
 (`!(m:A matroid) s.
        matroid_dependent m s <=>
        s SUBSET matroid_set m /\
        ?x. x IN s /\ x IN matroid_span m (s DELETE x)`,
  ("@binding:Library/matroids.ml:278:4:MATROID_DEPENDENT:0", {miz|!(m:(A)matroid) s. (matroid_dependent m s <=>
s SUBSET matroid_set m /\
(exists x. x IN s /\ x IN matroid_span m (s DELETE x))) by (REWRITE_TAC [matroid_dependent; matroid_independent] THEN SET_TAC []);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Properties of independent sets (which in other formulations could         *)
(* be the matroid axioms).                                                   *)
(* ------------------------------------------------------------------------- *)

let MATROID_INDEPENDENT_EMPTY = Miz3_inline.prove
 (`!m:A matroid. matroid_independent m {}`,
  ("@binding:Library/matroids.ml:290:4:MATROID_INDEPENDENT_EMPTY:0", {miz|!(m:(A)matroid). (matroid_independent m {}) by REWRITE_TAC [matroid_independent; NOT_IN_EMPTY; EMPTY_SUBSET];
|miz}));;

let MATROID_INDEPENDENT_MONO = Miz3_inline.prove
 (`!(m:A matroid) s t.
        matroid_independent m t /\ s SUBSET t ==> matroid_independent m s`,
  ("@binding:Library/matroids.ml:294:4:MATROID_INDEPENDENT_MONO:0", {miz|!(m:(A)matroid) s t. (matroid_independent m t /\ s SUBSET t ==> matroid_independent m s)
proof
  let m be (A)matroid;
  let s t be A->bool;
  (t SUBSET matroid_set m /\
   (forall x. x IN t ==> ~(x IN matroid_span m (t DELETE x)))) /\
  s SUBSET t
  ==> s SUBSET matroid_set m /\
      (forall x. x IN s ==> ~(x IN matroid_span m (s DELETE x))) [sufficient]
  proof
    assume (t SUBSET matroid_set m /\
     (forall x. x IN t ==> ~(x IN matroid_span m (t DELETE x)))) /\
    s SUBSET t [hyp];
    t SUBSET matroid_set m [part] by MESON_TAC, hyp;
    forall x. x IN t ==> ~(x IN matroid_span m (t DELETE x)) [part2] by MESON_TAC, hyp;
    s SUBSET t [part3] by MESON_TAC, hyp;
    thus s SUBSET matroid_set m by ASM SET_TAC [], part, part2, part3;
    thus forall x. x IN s ==> ~(x IN matroid_span m (s DELETE x))
    proof
      let x be A;
      assume x IN s [hyp2];
      x IN t ==> ~(x IN matroid_span m (t DELETE x)) [fact] by SPEC `x:A`, part2;
      (s DELETE x SUBSET t DELETE x /\ t DELETE x SUBSET matroid_set m
       ==> matroid_span m (s DELETE x) SUBSET matroid_span m (t DELETE x))
      ==> (x IN t ==> ~(x IN matroid_span m (t DELETE x)))
      ==> ~(x IN matroid_span m (s DELETE x)) [sufficient3] by ASM SET_TAC [], part, part3, hyp2;
      (x IN t ==> ~(x IN matroid_span m (t DELETE x)))
      ==> ~(x IN matroid_span m (s DELETE x)) [sufficient2] by MP_TAC
        (ISPECL
           [`m:A matroid`;
           `s DELETE (x:A)`;
           `t DELETE (x:A)`] MATROID_SPAN_MONO), part, part3, hyp2, sufficient3;
    qed by MATCH_MP_TAC, sufficient2, fact;
  end;
qed by REWRITE_TAC [matroid_independent], sufficient;
|miz}));;

let MATROID_INDEPENDENT_FINITARY = Miz3_inline.prove
 (`!(m:A matroid) s.
        matroid_independent m s <=>
        s SUBSET matroid_set m /\
        !t. FINITE t /\ t SUBSET s ==> matroid_independent m t`,
  ("@binding:Library/matroids.ml:304:4:MATROID_INDEPENDENT_FINITARY:0", {miz|!(m:(A)matroid) s. (matroid_independent m s <=>
s SUBSET matroid_set m /\
(forall t. FINITE t /\ t SUBSET s ==> matroid_independent m t))
proof
  let m be (A)matroid;
  let s be A->bool;
  matroid_independent m s
  ==> s SUBSET matroid_set m /\
      (forall t. FINITE t /\ t SUBSET s ==> matroid_independent m t) [forward] by ASM_MESON_TAC [MATROID_INDEPENDENT_MONO; MATROID_INDEPENDENT_IMP_SUBSET];
  s SUBSET matroid_set m /\
  (forall t. FINITE t /\ t SUBSET s ==> matroid_independent m t)
  ==> matroid_independent m s [backward]
  proof
    s SUBSET matroid_set m /\
    (forall t.
         FINITE t /\ t SUBSET s
         ==> t SUBSET matroid_set m /\
             (forall x. x IN t ==> ~(x IN matroid_span m (t DELETE x))))
    ==> s SUBSET matroid_set m /\
        (forall x. x IN s ==> ~(x IN matroid_span m (s DELETE x))) [sufficient]
    proof
      assume s SUBSET matroid_set m /\
      (forall t.
           FINITE t /\ t SUBSET s
           ==> t SUBSET matroid_set m /\
               (forall x. x IN t ==> ~(x IN matroid_span m (t DELETE x)))) [hyp];
      s SUBSET matroid_set m [part] by MESON_TAC, hyp;
      forall t.
          FINITE t /\ t SUBSET s
          ==> t SUBSET matroid_set m /\
              (forall x. x IN t ==> ~(x IN matroid_span m (t DELETE x))) [part2] by MESON_TAC, hyp;
      forall x. x IN s ==> ~(x IN matroid_span m (s DELETE x)) [sufficient2]
      proof
        let x be A;
        now [sufficient3]
          assume x IN s [hyp2];
          assume x IN matroid_span m (s DELETE x) [hyp3];
          thus false
          proof
            s DELETE x SUBSET matroid_set m /\ x IN matroid_span m (s DELETE x) [first] by ASM SET_TAC [], part, part2, hyp2, hyp3;
            (exists s'.
                 FINITE s' /\ s' SUBSET s DELETE x /\ x IN matroid_span m s')
            ==> false [second]
            proof
              now [sufficient6]
                let t be A->bool;
                thus ~(FINITE t /\ t SUBSET s DELETE x /\ x IN matroid_span m t)
                proof
                  now [sufficient7]
                    assume FINITE t [hyp4];
                    assume t SUBSET s DELETE x [hyp5];
                    thus x IN matroid_span m t ==> false
                    proof
                      FINITE (x INSERT t) /\ x INSERT t SUBSET s
                      ==> x INSERT t SUBSET matroid_set m /\
                          (forall x'.
                               x' IN x INSERT t
                               ==> ~(x' IN matroid_span m ((x INSERT t) DELETE x'))) [fact] by SPEC `(x:A) INSERT t`, part2;
                      FINITE (x INSERT t) /\ x INSERT t SUBSET s [first2] by (ASM_REWRITE_TAC [FINITE_INSERT] THEN ASM SET_TAC []), part, hyp2, hyp3, hyp4, hyp5;
                      x INSERT t SUBSET matroid_set m /\
                      (forall x'.
                           x' IN x INSERT t
                           ==> ~(x' IN matroid_span m ((x INSERT t) DELETE x')))
                      ==> x IN matroid_span m t
                      ==> false [second2]
                      proof
                        matroid_span m t = matroid_span m ((x INSERT t) DELETE x) [sufficient12] by (AP_TERM_TAC THEN ASM SET_TAC []), part, hyp2, hyp3, hyp4, hyp5;
                        x IN matroid_span m t <=> x IN matroid_span m ((x INSERT t) DELETE x) [sufficient11] by AP_TERM_TAC, sufficient12;
                        x IN matroid_span m t ==> x IN matroid_span m ((x INSERT t) DELETE x) [sufficient10] by MATCH_MP_TAC EQ_IMP, sufficient11;
                        (x IN x INSERT t ==> ~(x IN matroid_span m ((x INSERT t) DELETE x)))
                        ==> x IN matroid_span m t
                        ==> false [sufficient9] by ASM_REWRITE_TAC [IN_INSERT; CONTRAPOS_THM], part, hyp2, hyp3, hyp4, hyp5, sufficient10;
                      qed by DISCH_THEN ((o) ((o) MP_TAC (SPEC `x:A`)) CONJUNCT2), part, hyp2, hyp3, hyp4, hyp5, sufficient9;
                      (FINITE (x INSERT t) /\ x INSERT t SUBSET s
                       ==> x INSERT t SUBSET matroid_set m /\
                           (forall x'.
                                x' IN x INSERT t
                                ==> ~(x' IN matroid_span m ((x INSERT t) DELETE x'))))
                      ==> x IN matroid_span m t
                      ==> false [sufficient8] by ANTS_TAC, part, hyp2, hyp3, hyp4, hyp5, first2, second2;
                    qed by MATCH_MP_TAC, sufficient8, fact;
                  end;
                qed by REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)), part, part2, hyp2, hyp3, sufficient7;
              end;
              forall s'.
                  ~(FINITE s' /\ s' SUBSET s DELETE x /\ x IN matroid_span m s') [sufficient5] by X_GEN_TAC `t:A->bool`, part, part2, hyp2, hyp3, sufficient6;
            qed by REWRITE_TAC [LEFT_IMP_EXISTS_THM], sufficient5;
            (s DELETE x SUBSET matroid_set m /\ x IN matroid_span m (s DELETE x)
             ==> (exists s'.
                      FINITE s' /\ s' SUBSET s DELETE x /\ x IN matroid_span m s'))
            ==> false [sufficient4] by ANTS_TAC, part, part2, hyp2, hyp3, first, second;
          qed by MP_TAC
            (ISPECL
               [`m:A matroid`;
               `s DELETE (x:A)`;
               `x:A`] MATROID_SPAN_FINITARY), part, part2, hyp2, hyp3, sufficient4;
        end;
      qed by REPEAT STRIP_TAC, part, part2, sufficient3;
    qed by ASM_REWRITE_TAC [], part, part2, sufficient2;
  qed by ASM_REWRITE_TAC [matroid_independent], sufficient;
qed by EQ_TAC, forward, backward;
|miz}));;

let MATROID_DEPENDENT_FINITARY = Miz3_inline.prove
 (`!(m:A matroid) s.
         matroid_dependent m s <=>
         s SUBSET matroid_set m /\
         ?t. FINITE t /\ t SUBSET s /\ matroid_dependent m t`,
  ("@binding:Library/matroids.ml:324:4:MATROID_DEPENDENT_FINITARY:0", {miz|!(m:(A)matroid) s. (matroid_dependent m s <=>
s SUBSET matroid_set m /\
(exists t. FINITE t /\ t SUBSET s /\ matroid_dependent m t))
proof
  let m be (A)matroid;
  let s be A->bool;
  s SUBSET matroid_set m /\ ~matroid_independent m s <=>
  s SUBSET matroid_set m /\
  (exists t.
       FINITE t /\
       t SUBSET s /\
       t SUBSET matroid_set m /\
       ~matroid_independent m t) [sufficient] by (GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV)
    [MATROID_INDEPENDENT_FINITARY] THEN SET_TAC []);
qed by REWRITE_TAC [matroid_dependent], sufficient;
|miz}));;

let MATROID_INDEPENDENT_INSERT = Miz3_inline.prove
 (`!(m:A matroid) s a.
        matroid_independent m (a INSERT s) <=>
        if a IN s then matroid_independent m s
        else a IN matroid_set m /\
             matroid_independent m s /\
             ~(a IN matroid_span m s)`,
  ("@binding:Library/matroids.ml:334:4:MATROID_INDEPENDENT_INSERT:0", {miz|!(m:(A)matroid) s a. (matroid_independent m (a INSERT s) <=>
(if a IN s
 then matroid_independent m s
 else a IN matroid_set m /\
      matroid_independent m s /\
      ~(a IN matroid_span m s)))
proof
  let m be (A)matroid;
  let s be A->bool;
  let a be A;
  cases;
  suppose a IN s [case_hyp];
  qed by ASM_SIMP_TAC [SET_RULE `a IN s ==> a INSERT s = s`], case_hyp;
  suppose ~(a IN s) [case_hyp2];
    (a IN matroid_set m /\ s SUBSET matroid_set m) /\
    ~(a IN matroid_span m ((a INSERT s) DELETE a)) /\
    (forall x. x IN s ==> ~(x IN matroid_span m ((a INSERT s) DELETE x))) <=>
    a IN matroid_set m /\
    (s SUBSET matroid_set m /\
     (forall x. x IN s ==> ~(x IN matroid_span m (s DELETE x)))) /\
    ~(a IN matroid_span m s) [sufficient]
    proof
      cases;
      suppose a IN matroid_set m [case_hyp3];
        s SUBSET matroid_set m /\
        ~(a IN matroid_span m ((a INSERT s) DELETE a)) /\
        (forall x. x IN s ==> ~(x IN matroid_span m ((a INSERT s) DELETE x))) <=>
        (s SUBSET matroid_set m /\
         (forall x. x IN s ==> ~(x IN matroid_span m (s DELETE x)))) /\
        ~(a IN matroid_span m s) [sufficient2]
        proof
          cases;
          suppose s SUBSET matroid_set m [case_hyp4];
            ~(a IN matroid_span m s)
            ==> ((forall x.
                      x IN s ==> ~(x IN matroid_span m ((a INSERT s) DELETE x))) <=>
                 (forall x. x IN s ==> ~(x IN matroid_span m (s DELETE x)))) [sufficient5]
            proof
              assume ~(a IN matroid_span m s) [hyp];
              now [sufficient7]
                let b be A;
                thus b IN s
                ==> (b IN matroid_span m ((a INSERT s) DELETE b) <=>
                     b IN matroid_span m (s DELETE b))
                proof
                  assume b IN s [hyp2];
                  b IN matroid_span m ((a INSERT s) DELETE b)
                  ==> b IN matroid_span m (s DELETE b) [forward]
                  proof
                    cases;
                    suppose b = a [case_hyp5];
                    qed by ASM_SIMP_TAC
                      [SET_RULE `~(a IN s) ==> (a INSERT s) DELETE a = s`], case_hyp2, case_hyp3, case_hyp4, hyp, hyp2, case_hyp5;
                    suppose ~(b = a) [case_hyp6];
                      (s DELETE b SUBSET matroid_set m /\
                       a IN matroid_set m /\
                       b IN matroid_span m (a INSERT (s DELETE b)) /\
                       ~(b IN matroid_span m (s DELETE b))
                       ==> a IN matroid_span m (b INSERT (s DELETE b)))
                      ==> b IN matroid_span m (a INSERT (s DELETE b))
                      ==> b IN matroid_span m (s DELETE b) [sufficient9] by (ASM_SIMP_TAC [SET_RULE `b IN s ==> b INSERT (s DELETE b) = s`] THEN ASM SET_TAC []), case_hyp2, case_hyp3, case_hyp4, hyp, hyp2, case_hyp6;
                      b IN matroid_span m (a INSERT (s DELETE b))
                      ==> b IN matroid_span m (s DELETE b) [sufficient8] by MP_TAC
                        (ISPECL
                           [`m:A matroid`;
                           `s DELETE (b:A)`;
                           `a:A`;
                           `b:A`] MATROID_SPAN_EXCHANGE), case_hyp2, case_hyp3, case_hyp4, hyp, hyp2, case_hyp6, sufficient9;
                    qed by ASM_SIMP_TAC
                      [SET_RULE
                         `~(a IN s) /\ ~(b = a)
                         ==> ((a INSERT s) DELETE b = a INSERT (s DELETE b))`], case_hyp2, case_hyp3, case_hyp4, hyp, hyp2, case_hyp6, sufficient8;
                  end;
                  b IN matroid_span m (s DELETE b)
                  ==> b IN matroid_span m ((a INSERT s) DELETE b) [backward]
                  proof
                    s DELETE b SUBSET (a INSERT s) DELETE b /\
                    (a INSERT s) DELETE b SUBSET matroid_set m [sufficient11] by ASM SET_TAC [], case_hyp2, case_hyp3, case_hyp4, hyp, hyp2;
                    matroid_span m (s DELETE b) SUBSET
                    matroid_span m ((a INSERT s) DELETE b) [sufficient10] by MATCH_MP_TAC MATROID_SPAN_MONO, sufficient11;
                  qed by MATCH_MP_TAC (SET_RULE `s SUBSET t ==> a IN s ==> a IN t`), sufficient10;
                qed by EQ_TAC, forward, backward;
              end;
              forall x.
                  x IN s
                  ==> (x IN matroid_span m ((a INSERT s) DELETE x) <=>
                       x IN matroid_span m (s DELETE x)) [sufficient6] by X_GEN_TAC `b:A`, case_hyp2, case_hyp3, case_hyp4, hyp, sufficient7;
            qed by MATCH_MP_TAC
              (SET_RULE
                 `(!x. p x ==> (q x <=> r x))
                ==> ((!x. p x ==> ~q x) <=> (!x. p x ==> ~r x))`), sufficient6;
            ~(a IN matroid_span m s) /\
            (forall x. x IN s ==> ~(x IN matroid_span m ((a INSERT s) DELETE x))) <=>
            (forall x. x IN s ==> ~(x IN matroid_span m (s DELETE x))) /\
            ~(a IN matroid_span m s) [sufficient4] by REWRITE_TAC
              [TAUT `(~p /\ q <=> q' /\ ~p) <=> ~p ==> (q <=> q')`], sufficient5;
            ~(a IN matroid_span m ((a INSERT s) DELETE a)) /\
            (forall x. x IN s ==> ~(x IN matroid_span m ((a INSERT s) DELETE x))) <=>
            (forall x. x IN s ==> ~(x IN matroid_span m (s DELETE x))) /\
            ~(a IN matroid_span m s) [sufficient3] by ASM_SIMP_TAC
              [SET_RULE `~(a IN s) ==> (a INSERT s) DELETE a = s`], case_hyp2, case_hyp3, case_hyp4, sufficient4;
          qed by ASM_REWRITE_TAC [], case_hyp2, case_hyp3, case_hyp4, sufficient3;
          suppose ~(s SUBSET matroid_set m) [case_hyp7];
          qed by ASM_REWRITE_TAC [], case_hyp7;
        end;
      qed by ASM_REWRITE_TAC [], case_hyp2, case_hyp3, sufficient2;
      suppose ~(a IN matroid_set m) [case_hyp8];
      qed by ASM_REWRITE_TAC [], case_hyp8;
    end;
    matroid_independent m (a INSERT s) <=>
    a IN matroid_set m /\
    matroid_independent m s /\
    ~(a IN matroid_span m s) [reduced] by REWRITE_TAC [matroid_independent; INSERT_SUBSET; FORALL_IN_INSERT], sufficient;
  qed by REWRITE_TAC, case_hyp2, reduced;
end;
|miz}));;

let MATROID_SPAN_PSUBSET_INDEPENDENT = Miz3_inline.prove
 (`!(m:A matroid) s t.
        s PSUBSET t /\ matroid_independent m t
        ==> matroid_span m s PSUBSET matroid_span m t`,
  ("@binding:Library/matroids.ml:365:4:MATROID_SPAN_PSUBSET_INDEPENDENT:0", {miz|!(m:(A)matroid) s t. (s PSUBSET t /\ matroid_independent m t
==> matroid_span m s PSUBSET matroid_span m t)
proof
  let m be (A)matroid;
  let s t be A->bool;
  assume s PSUBSET t /\ matroid_independent m t [hyp];
  s PSUBSET t [part] by MESON_TAC, hyp;
  matroid_independent m t [part2] by MESON_TAC, hyp;
  now [sufficient2]
    let x be A;
    assume s SUBSET t [hyp2];
    assume x IN t [hyp3];
    assume ~(x IN s) [hyp4];
    thus matroid_span m s PSUBSET matroid_span m t
    proof
      now [sufficient3]
        assume t SUBSET matroid_set m [hyp5];
        thus (x IN t ==> ~(x IN matroid_span m (t DELETE x)))
        ==> matroid_span m s PSUBSET matroid_span m t
        proof
          ~(x IN matroid_span m (t DELETE x))
          ==> (exists a. a IN matroid_span m t /\ ~(a IN matroid_span m s)) [sufficient4]
          proof
            assume ~(x IN matroid_span m (t DELETE x)) [hyp6];
            take x;
            (s SUBSET t DELETE x /\ t DELETE x SUBSET matroid_set m
             ==> matroid_span m s SUBSET matroid_span m (t DELETE x))
            ==> x IN matroid_span m t /\ ~(x IN matroid_span m s) [sufficient5] by ASM SET_TAC [MATROID_SPAN_INC], part2, hyp2, hyp3, hyp4, hyp5, hyp6;
          qed by MP_TAC
            (SPECL
               [`m:A matroid`;
               `s:A->bool`;
               `t DELETE (x:A)`] MATROID_SPAN_MONO), part2, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient5;
        qed by ASM_SIMP_TAC [PSUBSET_ALT; MATROID_SPAN_MONO], part2, hyp2, hyp3, hyp4, hyp5, sufficient4;
      end;
    qed by FIRST_ASSUM
      ((o) (CONJUNCTS_THEN2 ASSUME_TAC ((o) MP_TAC (SPEC `x:A`)))
         (GEN_REWRITE_RULE I [matroid_independent])), part2, hyp2, hyp3, hyp4, sufficient3;
  end;
  s SUBSET t /\ (exists a. a IN t /\ ~(a IN s))
  ==> matroid_span m s PSUBSET matroid_span m t [sufficient] by DISCH_THEN
    (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC)), part2, sufficient2;
qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [PSUBSET_ALT])), part, part2, sufficient;
|miz}));;

let MATROID_SPAN_PSUBSET_EXPLICIT = Miz3_inline.prove
 (`!(m:A matroid) s t.
        s PSUBSET t /\ matroid_independent m t
        ==> ?a. a IN t /\ ~(a IN matroid_span m s)`,
  ("@binding:Library/matroids.ml:381:4:MATROID_SPAN_PSUBSET_EXPLICIT:0", {miz|!(m:(A)matroid) s t. (s PSUBSET t /\ matroid_independent m t
==> (exists a. a IN t /\ ~(a IN matroid_span m s)))
proof
  let m be (A)matroid;
  let s t be A->bool;
  assume s PSUBSET t /\ matroid_independent m t [hyp];
  s PSUBSET t [part] by MESON_TAC, hyp;
  matroid_independent m t [part2] by MESON_TAC, hyp;
  t SUBSET matroid_set m [fact] by MATCH_MP MATROID_INDEPENDENT_IMP_SUBSET, part2;
  t SUBSET matroid_set m
  ==> (t SUBSET matroid_set m /\ s SUBSET matroid_set m
       ==> (matroid_span m t SUBSET matroid_span m s <=>
            t SUBSET matroid_span m s))
  ==> (s PSUBSET t /\ matroid_independent m t
       ==> matroid_span m s PSUBSET matroid_span m t)
  ==> (exists a. a IN t /\ ~(a IN matroid_span m s)) [sufficient3] by ASM SET_TAC [], part, part2;
  (t SUBSET matroid_set m /\ s SUBSET matroid_set m
   ==> (matroid_span m t SUBSET matroid_span m s <=>
        t SUBSET matroid_span m s))
  ==> (s PSUBSET t /\ matroid_independent m t
       ==> matroid_span m s PSUBSET matroid_span m t)
  ==> (exists a. a IN t /\ ~(a IN matroid_span m s)) [sufficient2] by MATCH_MP_TAC, sufficient3, fact;
  (s PSUBSET t /\ matroid_independent m t
   ==> matroid_span m s PSUBSET matroid_span m t)
  ==> (exists a. a IN t /\ ~(a IN matroid_span m s)) [sufficient] by MP_TAC
    (ISPECL
       [`m:A matroid`;
       `t:A->bool`;
       `s:A->bool`] SUBSET_MATROID_SPAN), part, part2, sufficient2;
qed by MP_TAC
  (ISPECL
     [`m:A matroid`;
     `s:A->bool`;
     `t:A->bool`] MATROID_SPAN_PSUBSET_INDEPENDENT), part, part2, sufficient;
|miz}));;

let MATROID_SPANNING_SUBSET_INDEPENDENT = Miz3_inline.prove
 (`!(m:A matroid) s t.
        t SUBSET s /\ matroid_independent m s /\ s SUBSET matroid_span m t
        ==> s = t`,
  ("@binding:Library/matroids.ml:393:4:MATROID_SPANNING_SUBSET_INDEPENDENT:0", {miz|!(m:(A)matroid) s t. (t SUBSET s /\ matroid_independent m s /\ s SUBSET matroid_span m t
==> s = t)
proof
  forall m s (t :A->bool).
      (t :A->bool) SUBSET s /\
      matroid_independent m s /\
      s SUBSET matroid_span m (t :A->bool)
      ==> s SUBSET (t :A->bool) [sufficient]
  proof
    let m be (A)matroid;
    let s t be A->bool;
    assume t SUBSET s /\ matroid_independent m s /\ s SUBSET matroid_span m t [hyp];
    t SUBSET s [part] by MESON_TAC, hyp;
    matroid_independent m s [part2] by MESON_TAC, hyp;
    s SUBSET matroid_span m t [part3] by MESON_TAC, hyp;
    now [sufficient3]
      let a be A;
      thus a IN s ==> a IN t
      proof
        assume a IN s [hyp2];
        now [sufficient5]
          assume s SUBSET matroid_set m [hyp3];
          thus (a IN s ==> ~(a IN matroid_span m (s DELETE a))) ==> a IN t
          proof
            (t SUBSET s DELETE a /\ s DELETE a SUBSET matroid_set m
             ==> matroid_span m t SUBSET matroid_span m (s DELETE a))
            ==> (a IN s ==> ~(a IN matroid_span m (s DELETE a)))
            ==> a IN t [sufficient6] by ASM SET_TAC [], part, part3, hyp2, hyp3;
          qed by MP_TAC
            (ISPECL
               [`m:A matroid`;
               `t:A->bool`;
               `s DELETE (a:A)`] MATROID_SPAN_MONO), part, part3, hyp2, hyp3, sufficient6;
        end;
        s SUBSET matroid_set m /\
        (forall x. x IN s ==> ~(x IN matroid_span m (s DELETE x)))
        ==> a IN t [sufficient4] by DISCH_THEN
          (CONJUNCTS_THEN2 ASSUME_TAC ((o) MP_TAC (SPEC `a:A`))), part, part3, hyp2, sufficient5;
      qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [matroid_independent])), part, part2, part3, hyp2, sufficient4;
    end;
    forall x. x IN s ==> x IN t [sufficient2] by X_GEN_TAC `a:A`, part, part2, part3, sufficient3;
  qed by REWRITE_TAC [SUBSET], sufficient2;
qed by SIMP_TAC [GSYM SUBSET_ANTISYM_EQ], sufficient;
|miz}));;

let MATROID_SPANNING_PSUBSET_INDEPENDENT = Miz3_inline.prove
 (`!(m:A matroid) s t.
        ~(s PSUBSET t /\ matroid_spanning m s /\ matroid_independent m t)`,
  ("@binding:Library/matroids.ml:405:4:MATROID_SPANNING_PSUBSET_INDEPENDENT:0", {miz|!(m:(A)matroid) s t. (~(s PSUBSET t /\ matroid_spanning m s /\ matroid_independent m t))
proof
  now [sufficient]
    let m be (A)matroid;
    let s t be A->bool;
    assume s PSUBSET t [hyp];
    assume matroid_spanning m s [hyp2];
    assume matroid_independent m t [hyp3];
    thus false
    proof
      matroid_span m t SUBSET matroid_span m s [sufficient4] by ASM_MESON_TAC [MATROID_SPAN_SUBSET; matroid_spanning; matroid_independent], hyp, hyp2, hyp3;
      ~(matroid_span m s PSUBSET matroid_span m t) [sufficient3] by MATCH_MP_TAC (SET_RULE `s SUBSET t ==> ~(t PSUBSET s)`), sufficient4;
      (s PSUBSET t /\ matroid_independent m t
       ==> matroid_span m s PSUBSET matroid_span m t)
      ==> false [sufficient2] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, sufficient3;
    qed by MP_TAC
      (ISPECL
         [`m:A matroid`;
         `s:A->bool`;
         `t:A->bool`] MATROID_SPAN_PSUBSET_INDEPENDENT), hyp, hyp2, hyp3, sufficient2;
  end;
qed by REPEAT STRIP_TAC, sufficient;
|miz}));;

let MATROID_MAXIMAL_INDEPENDENT_SUBSET_SPAN = Miz3_inline.prove
 (`!(m:A matroid) s t.
        s SUBSET t /\ t SUBSET matroid_set m /\
        matroid_independent m s /\
        (!s'. s PSUBSET s' /\ s' SUBSET t ==> ~matroid_independent m s')
        ==> matroid_span m s = matroid_span m t`,
  ("@binding:Library/matroids.ml:415:4:MATROID_MAXIMAL_INDEPENDENT_SUBSET_SPAN:0", {miz|!(m:(A)matroid) s t. (s SUBSET t /\
t SUBSET matroid_set m /\
matroid_independent m s /\
(forall s'. s PSUBSET s' /\ s' SUBSET t ==> ~matroid_independent m s')
==> matroid_span m s = matroid_span m t)
proof
  let m be (A)matroid;
  let s t be A->bool;
  assume s SUBSET t /\
  t SUBSET matroid_set m /\
  matroid_independent m s /\
  (forall s'. s PSUBSET s' /\ s' SUBSET t ==> ~matroid_independent m s') [hyp];
  s SUBSET t [part] by MESON_TAC, hyp;
  t SUBSET matroid_set m [part2] by MESON_TAC, hyp;
  matroid_independent m s [part3] by MESON_TAC, hyp;
  forall s'. s PSUBSET s' /\ s' SUBSET t ==> ~matroid_independent m s' [part4] by MESON_TAC, hyp;
  s SUBSET matroid_set m [fact] by (FIRST_ASSUM ((o) ASSUME_TAC (MATCH_MP MATROID_INDEPENDENT_IMP_SUBSET)) THEN FIRST_ASSUM ACCEPT_TAC), part, part2, part3, part4;
  forall x. x IN t ==> x IN matroid_span m s [sufficient4]
  proof
    let x be A;
    assume x IN t [hyp2];
    s PSUBSET x INSERT s /\ x INSERT s SUBSET t
    ==> ~matroid_independent m (x INSERT s) [fact2] by SPEC `(x:A) INSERT s`, part4;
    (s PSUBSET x INSERT s /\ x INSERT s SUBSET t
     ==> ~(if x IN s
           then true
           else x IN matroid_set m /\ ~(x IN matroid_span m s)))
    ==> x IN matroid_span m s [sufficient6]
    proof
      cases;
      suppose x IN s [case_hyp];
        x IN matroid_span m s [sufficient7] by ASM_MESON_TAC [SUBSET; INSERT_SUBSET; MATROID_SPAN_SUPERSET], part, part2, part3, fact, hyp2, case_hyp;
        (s PSUBSET x INSERT s /\ x INSERT s SUBSET t ==> ~true)
        ==> x IN matroid_span m s [reduced] by ASM_REWRITE_TAC [SET_RULE `s PSUBSET x INSERT s <=> ~(x IN s)`], part, part2, part3, fact, hyp2, case_hyp, sufficient7;
      qed by REWRITE_TAC, case_hyp, reduced;
      suppose ~(x IN s) [case_hyp2];
        (x INSERT s SUBSET t
         ==> ~(x IN matroid_set m /\ ~(x IN matroid_span m s)))
        ==> x IN matroid_span m s [sufficient8] by ASM_MESON_TAC [SUBSET; INSERT_SUBSET; MATROID_SPAN_SUPERSET], part, part2, part3, fact, hyp2, case_hyp2;
        (s PSUBSET x INSERT s /\ x INSERT s SUBSET t
         ==> ~(x IN matroid_set m /\ ~(x IN matroid_span m s)))
        ==> x IN matroid_span m s [reduced2] by ASM_REWRITE_TAC [SET_RULE `s PSUBSET x INSERT s <=> ~(x IN s)`], part, part2, part3, fact, hyp2, case_hyp2, sufficient8;
      qed by REWRITE_TAC, case_hyp2, reduced2;
    end;
    (s PSUBSET x INSERT s /\ x INSERT s SUBSET t
     ==> ~matroid_independent m (x INSERT s))
    ==> x IN matroid_span m s [sufficient5] by ASM_REWRITE_TAC [MATROID_INDEPENDENT_INSERT], part, part2, part3, fact, hyp2, sufficient6;
  qed by MATCH_MP_TAC, sufficient5, fact2;
  t SUBSET matroid_span m s [sufficient3] by REWRITE_TAC [SUBSET], sufficient4;
  matroid_span m t SUBSET matroid_span m s [sufficient2] by ASM_SIMP_TAC [SUBSET_MATROID_SPAN], part, part2, part3, part4, fact, sufficient3;
  matroid_span m s SUBSET matroid_span m t /\
  matroid_span m t SUBSET matroid_span m s [sufficient] by ASM_SIMP_TAC [MATROID_SPAN_MONO], part, part2, part3, part4, fact, sufficient2;
qed by MATCH_MP_TAC SUBSET_ANTISYM, sufficient;
|miz}));;

let MATROID_BASIS_EQ_MAXIMAL_INDEPENDENT = Miz3_inline.prove
 (`!(m:A matroid) s.
        matroid_basis m s <=>
        matroid_independent m s /\
        !s'. s PSUBSET s' ==> ~matroid_independent m s'`,
  ("@binding:Library/matroids.ml:431:4:MATROID_BASIS_EQ_MAXIMAL_INDEPENDENT:0", {miz|!(m:(A)matroid) s. (matroid_basis m s <=>
matroid_independent m s /\
(forall s'. s PSUBSET s' ==> ~matroid_independent m s'))
proof
  let m be (A)matroid;
  let s be A->bool;
  matroid_basis m s
  ==> matroid_independent m s /\
      (forall s'. s PSUBSET s' ==> ~matroid_independent m s') [forward] by ASM_MESON_TAC [MATROID_SPANNING_PSUBSET_INDEPENDENT; matroid_basis];
  now [backward]
    assume matroid_independent m s /\
    (forall s'. s PSUBSET s' ==> ~matroid_independent m s') [hyp];
    matroid_independent m s [part] by MESON_TAC, hyp;
    forall s'. s PSUBSET s' ==> ~matroid_independent m s' [part2] by MESON_TAC, hyp;
    thus matroid_basis m s
    proof
      s SUBSET matroid_set m [fact] by (FIRST_ASSUM ((o) ASSUME_TAC (MATCH_MP MATROID_INDEPENDENT_IMP_SUBSET)) THEN FIRST_ASSUM ACCEPT_TAC), part, part2;
      s SUBSET matroid_set m /\
      matroid_set m SUBSET matroid_set m /\
      matroid_independent m s /\
      (forall s'.
           s PSUBSET s' /\ s' SUBSET matroid_set m
           ==> ~matroid_independent m s') [sufficient4] by ASM_SIMP_TAC [SUBSET_REFL], part, part2, fact;
      matroid_span m s = matroid_span m (matroid_set m) [sufficient3] by MATCH_MP_TAC MATROID_MAXIMAL_INDEPENDENT_SUBSET_SPAN, sufficient4;
      matroid_span m s = matroid_set m [sufficient2] by ONCE_REWRITE_TAC [GSYM MATROID_SPAN_SET], sufficient3;
      matroid_spanning m s [sufficient] by ASM_REWRITE_TAC [matroid_spanning], part, part2, fact, sufficient2;
    qed by ASM_REWRITE_TAC [matroid_basis], part, part2, sufficient;
  end;
qed by EQ_TAC, forward, backward;
|miz}));;

let MATROID_BASIS_EQ_MINIMAL_SPANNING = Miz3_inline.prove
 (`!(m:A matroid) s.
        matroid_basis m s <=>
        matroid_spanning m s /\
        !s'. s' PSUBSET s ==> ~matroid_spanning m s'`,
  ("@binding:Library/matroids.ml:445:4:MATROID_BASIS_EQ_MINIMAL_SPANNING:0", {miz|!(m:(A)matroid) s. (matroid_basis m s <=>
matroid_spanning m s /\
(forall s'. s' PSUBSET s ==> ~matroid_spanning m s'))
proof
  let m be (A)matroid;
  let s be A->bool;
  matroid_basis m s
  ==> matroid_spanning m s /\
      (forall s'. s' PSUBSET s ==> ~matroid_spanning m s') [forward] by ASM_MESON_TAC [MATROID_SPANNING_PSUBSET_INDEPENDENT; matroid_basis];
  now [backward]
    assume matroid_spanning m s /\
    (forall s'. s' PSUBSET s ==> ~matroid_spanning m s') [hyp];
    matroid_spanning m s [part] by MESON_TAC, hyp;
    forall s'. s' PSUBSET s ==> ~matroid_spanning m s' [part2] by MESON_TAC, hyp;
    thus matroid_basis m s
    proof
      s SUBSET matroid_set m [fact] by (FIRST_ASSUM ((o) ASSUME_TAC (MATCH_MP MATROID_SPANNING_IMP_SUBSET)) THEN FIRST_ASSUM ACCEPT_TAC), part, part2;
      forall x. x IN s ==> ~(x IN matroid_span m (s DELETE x)) [sufficient2]
      proof
        let x be A;
        now [sufficient3]
          assume x IN s [hyp2];
          assume x IN matroid_span m (s DELETE x) [hyp3];
          thus false
          proof
            s DELETE x PSUBSET s ==> ~matroid_spanning m (s DELETE x) [fact2] by SPEC `s DELETE (x:A)`, part2;
            s DELETE x PSUBSET s /\
            s DELETE x SUBSET matroid_set m /\
            matroid_span m (s DELETE x) = matroid_set m [sufficient5] by (REPEAT (thenl_ CONJ_TAC [ASM SET_TAC []; ALL_TAC]) THEN ASM_MESON_TAC [MATROID_SPAN_DELETE_EQ; matroid_spanning]), part, fact, hyp2, hyp3;
            (s DELETE x PSUBSET s ==> ~matroid_spanning m (s DELETE x)) ==> false [sufficient4] by REWRITE_TAC [matroid_spanning; NOT_IMP], sufficient5;
          qed by MATCH_MP_TAC, sufficient4, fact2;
        end;
      qed by REPEAT STRIP_TAC, part, part2, fact, sufficient3;
      matroid_independent m s [sufficient] by ASM_REWRITE_TAC [matroid_independent], part, part2, fact, sufficient2;
    qed by ASM_REWRITE_TAC [matroid_basis], part, part2, sufficient;
  end;
qed by EQ_TAC, forward, backward;
|miz}));;

let MATROID_INDEPENDENT_CHAIN = Miz3_inline.prove
 (`!(m:A matroid) c.
        (!s. s IN c ==> matroid_independent m s) /\
        (!s t. s IN c /\ t IN c ==> s SUBSET t \/ t SUBSET s)
        ==> matroid_independent m (UNIONS c)`,
  ("@binding:Library/matroids.ml:461:4:MATROID_INDEPENDENT_CHAIN:0", {miz|!(m:(A)matroid) c. ((forall s. s IN c ==> matroid_independent m s) /\
(forall s t. s IN c /\ t IN c ==> s SUBSET t \/ t SUBSET s)
==> matroid_independent m (UNIONS c))
proof
  let m be (A)matroid;
  let c be (A->bool)->bool;
  assume (forall s. s IN c ==> matroid_independent m s) /\
  (forall s t. s IN c /\ t IN c ==> s SUBSET t \/ t SUBSET s) [hyp];
  cases;
  suppose c = {} [case_hyp];
  qed by ASM_REWRITE_TAC [UNIONS_0; MATROID_INDEPENDENT_EMPTY], case_hyp;
  suppose ~(c = {}) [case_hyp2];
    UNIONS c SUBSET matroid_set m /\
    (forall t. FINITE t /\ t SUBSET UNIONS c ==> matroid_independent m t) [sufficient]
    proof
      thus UNIONS c SUBSET matroid_set m
      proof
        now [sufficient4]
          assume forall s.
              s IN c
              ==> s SUBSET matroid_set m /\
                  (forall x. x IN s ==> ~(x IN matroid_span m (s DELETE x))) [hyp3];
          thus UNIONS c SUBSET matroid_set m by ASM SET_TAC [], hyp3, hyp, case_hyp2;
        end;
      qed by RULE_ASSUM_TAC (REWRITE_RULE [matroid_independent]), hyp, case_hyp2, sufficient4;
      thus forall t. FINITE t /\ t SUBSET UNIONS c ==> matroid_independent m t
      proof
        now [sufficient2]
          let s be A->bool;
          thus FINITE s /\ s SUBSET UNIONS c ==> matroid_independent m s
          proof
            assume FINITE s /\ s SUBSET UNIONS c [hyp2];
            (FINITE s /\
             s SUBSET UNIONS c /\
             ~(c = {}) /\
             (forall t u. t IN c /\ u IN c ==> t SUBSET u \/ u SUBSET t)
             ==> (exists t. t IN c /\ s SUBSET t))
            ==> matroid_independent m s [sufficient3] by ASM_MESON_TAC [MATROID_INDEPENDENT_MONO], hyp, case_hyp2, hyp2;
          qed by MP_TAC
            (ISPECL [`c:(A->bool)->bool`; `s:A->bool`]
               FINITE_SUBSET_UNIONS_CHAIN), hyp, case_hyp2, hyp2, sufficient3;
        end;
      qed by X_GEN_TAC `s:A->bool`, hyp, case_hyp2, sufficient2;
    end;
  qed by ONCE_REWRITE_TAC [MATROID_INDEPENDENT_FINITARY], sufficient;
end;
|miz}));;

let MATROID_SPAN_CHAIN = Miz3_inline.prove
 (`!(m:A matroid) c.
        ~(c = {}) /\
        (!s. s IN c ==> s SUBSET matroid_set m) /\
        (!s t. s IN c /\ t IN c ==> s SUBSET t \/ t SUBSET s)
        ==> matroid_span m (UNIONS c) = UNIONS {matroid_span m s | s IN c}`,
  ("@binding:Library/matroids.ml:476:4:MATROID_SPAN_CHAIN:0", {miz|!(m:(A)matroid) c. (~(c = {}) /\
(forall s. s IN c ==> s SUBSET matroid_set m) /\
(forall s t. s IN c /\ t IN c ==> s SUBSET t \/ t SUBSET s)
==> matroid_span m (UNIONS c) = UNIONS {matroid_span m s | s IN c})
proof
  let m be (A)matroid;
  let c be (A->bool)->bool;
  assume ~(c = {}) /\
  (forall s. s IN c ==> s SUBSET matroid_set m) /\
  (forall s t. s IN c /\ t IN c ==> s SUBSET t \/ t SUBSET s) [hyp];
  matroid_span m (UNIONS c) SUBSET UNIONS {matroid_span m s | s IN c} /\
  UNIONS {matroid_span m s | s IN c} SUBSET matroid_span m (UNIONS c) [sufficient]
  proof
    thus matroid_span m (UNIONS c) SUBSET UNIONS {matroid_span m s | s IN c}
    proof
      now [sufficient5]
        let a be A;
        thus a IN matroid_span m (UNIONS c)
        ==> a IN UNIONS {matroid_span m s | s IN c}
        proof
          assume a IN matroid_span m (UNIONS c) [hyp3];
          UNIONS c SUBSET matroid_set m
          ==> (exists s'.
                   FINITE s' /\ s' SUBSET UNIONS c /\ a IN matroid_span m s') [fact] by MATCH_MP (REWRITE_RULE [IMP_CONJ_ALT] MATROID_SPAN_FINITARY), hyp3;
          now [sufficient8]
            let t be A->bool;
            assume FINITE t [hyp4];
            assume t SUBSET UNIONS c [hyp5];
            assume a IN matroid_span m t [hyp6];
            thus a IN UNIONS {matroid_span m s | s IN c}
            proof
              (FINITE t /\
               t SUBSET UNIONS c /\
               ~(c = {}) /\
               (forall t u. t IN c /\ u IN c ==> t SUBSET u \/ u SUBSET t)
               ==> (exists t'. t' IN c /\ t SUBSET t'))
              ==> a IN UNIONS {matroid_span m s | s IN c} [sufficient9] by ASM SET_TAC [MATROID_SPAN_MONO], hyp, hyp4, hyp5, hyp6;
            qed by MP_TAC
              (ISPECL [`c:(A->bool)->bool`; `t:A->bool`]
                 FINITE_SUBSET_UNIONS_CHAIN), hyp, hyp4, hyp5, hyp6, sufficient9;
          end;
          (exists s'. FINITE s' /\ s' SUBSET UNIONS c /\ a IN matroid_span m s')
          ==> a IN UNIONS {matroid_span m s | s IN c} [sufficient7] by DISCH_THEN (X_CHOOSE_THEN `t:A->bool` STRIP_ASSUME_TAC), hyp, sufficient8;
          (UNIONS c SUBSET matroid_set m
           ==> (exists s'.
                    FINITE s' /\ s' SUBSET UNIONS c /\ a IN matroid_span m s'))
          ==> a IN UNIONS {matroid_span m s | s IN c} [sufficient6] by ASM_REWRITE_TAC [UNIONS_SUBSET], hyp, sufficient7;
        qed by MATCH_MP_TAC, sufficient6, fact;
      end;
      forall x.
          x IN matroid_span m (UNIONS c)
          ==> x IN UNIONS {matroid_span m s | s IN c} [sufficient4] by X_GEN_TAC `a:A`, hyp, sufficient5;
    qed by REWRITE_TAC [SUBSET], sufficient4;
    thus UNIONS {matroid_span m s | s IN c} SUBSET matroid_span m (UNIONS c)
    proof
      forall s. s IN c ==> matroid_span m s SUBSET matroid_span m (UNIONS c) [sufficient2]
      proof
        let s be A->bool;
        assume s IN c [hyp2];
        s SUBSET UNIONS c /\ UNIONS c SUBSET matroid_set m [sufficient3] by ASM SET_TAC [], hyp, hyp2;
      qed by MATCH_MP_TAC MATROID_SPAN_MONO, sufficient3;
    qed by REWRITE_TAC [UNIONS_SUBSET; FORALL_IN_GSPEC], sufficient2;
  end;
qed by MATCH_MP_TAC SUBSET_ANTISYM, sufficient;
|miz}));;

let MATROID_INTERMEDIATE_SPAN = Miz3_inline.prove
 (`!(m:A matroid) s t.
        matroid_independent m s /\
        t SUBSET matroid_set m /\
        s SUBSET matroid_span m t
        ==> ?b. s SUBSET b /\ b SUBSET (s UNION t) /\
                matroid_independent m b /\
                matroid_span m b = matroid_span m t`,
  ("@binding:Library/matroids.ml:495:4:MATROID_INTERMEDIATE_SPAN:0", {miz|!(m:(A)matroid) s t. (matroid_independent m s /\
t SUBSET matroid_set m /\
s SUBSET matroid_span m t
==> (exists b.
         s SUBSET b /\
         b SUBSET s UNION t /\
         matroid_independent m b /\
         matroid_span m b = matroid_span m t))
proof
  let m be (A)matroid;
  let s t be A->bool;
  assume matroid_independent m s /\
  t SUBSET matroid_set m /\
  s SUBSET matroid_span m t [hyp];
  matroid_independent m s [part] by MESON_TAC, hyp;
  t SUBSET matroid_set m [part2] by MESON_TAC, hyp;
  s SUBSET matroid_span m t [part3] by MESON_TAC, hyp;
  (exists x. s SUBSET x /\ x SUBSET s UNION t /\ matroid_independent m x) /\
  (forall c.
       (exists x. x IN c) /\
       (forall x.
            x IN c
            ==> s SUBSET x /\
                x SUBSET s UNION t /\
                matroid_independent m x) /\
       (forall x y. x IN c /\ y IN c ==> x SUBSET y \/ y SUBSET x)
       ==> s SUBSET UNIONS c /\
           UNIONS c SUBSET s UNION t /\
           matroid_independent m (UNIONS c)) [first]
  proof
    thus exists x. s SUBSET x /\ x SUBSET s UNION t /\ matroid_independent m x
    proof
      take s;
    qed by ASM SET_TAC [], part, part2, part3;
    thus forall c.
        (exists x. x IN c) /\
        (forall x.
             x IN c
             ==> s SUBSET x /\
                 x SUBSET s UNION t /\
                 matroid_independent m x) /\
        (forall x y. x IN c /\ y IN c ==> x SUBSET y \/ y SUBSET x)
        ==> s SUBSET UNIONS c /\
            UNIONS c SUBSET s UNION t /\
            matroid_independent m (UNIONS c)
    proof
      let c be (A->bool)->bool;
      assume (exists x. x IN c) /\
      (forall x.
           x IN c
           ==> s SUBSET x /\ x SUBSET s UNION t /\ matroid_independent m x) /\
      (forall x y. x IN c /\ y IN c ==> x SUBSET y \/ y SUBSET x) [given];
      consider x such that x IN c [given_fact] by MESON_TAC, given;
      forall x.
          x IN c
          ==> s SUBSET x /\ x SUBSET s UNION t /\ matroid_independent m x [given_fact2] by MESON_TAC, given;
      forall x y. x IN c /\ y IN c ==> x SUBSET y \/ y SUBSET x [given_fact3] by MESON_TAC, given;
    qed by (ASM_SIMP_TAC [MATROID_INDEPENDENT_CHAIN; UNION_SUBSET] THEN ASM SET_TAC []), part, part2, part3, given_fact, given_fact2, given_fact3;
  end;
  (exists a.
       (s SUBSET a /\ a SUBSET s UNION t /\ matroid_independent m a) /\
       (forall x.
            (s SUBSET x /\ x SUBSET s UNION t /\ matroid_independent m x) /\
            a SUBSET x
            ==> a = x))
  ==> (exists b.
           s SUBSET b /\
           b SUBSET s UNION t /\
           matroid_independent m b /\
           matroid_span m b = matroid_span m t) [second]
  proof
    now [sufficient4]
      let b be A->bool;
      thus (s SUBSET b /\ b SUBSET s UNION t /\ matroid_independent m b) /\
      (forall x.
           (s SUBSET x /\ x SUBSET s UNION t /\ matroid_independent m x) /\
           b SUBSET x
           ==> b = x)
      ==> s SUBSET b /\
          b SUBSET s UNION t /\
          matroid_independent m b /\
          matroid_span m b = matroid_span m t
      proof
        assume (s SUBSET b /\ b SUBSET s UNION t /\ matroid_independent m b) /\
        (forall x.
             (s SUBSET x /\ x SUBSET s UNION t /\ matroid_independent m x) /\
             b SUBSET x
             ==> b = x) [hyp2];
        s SUBSET b [part4] by MESON_TAC, hyp2;
        b SUBSET s UNION t [part5] by MESON_TAC, hyp2;
        matroid_independent m b [part6] by MESON_TAC, hyp2;
        forall x.
            (s SUBSET x /\ x SUBSET s UNION t /\ matroid_independent m x) /\
            b SUBSET x
            ==> b = x [part7] by MESON_TAC, hyp2;
        b SUBSET matroid_set m [fact] by (FIRST_ASSUM ((o) ASSUME_TAC (MATCH_MP MATROID_INDEPENDENT_IMP_SUBSET)) THEN FIRST_ASSUM ACCEPT_TAC), part, part2, part3, part4, part5, part6, part7;
        matroid_span m b SUBSET matroid_span m t /\
        matroid_span m t SUBSET matroid_span m b [sufficient6]
        proof
          thus matroid_span m b SUBSET matroid_span m t
          proof
            b SUBSET s UNION t /\ s UNION t SUBSET matroid_span m t [sufficient14] by (ASM_REWRITE_TAC [UNION_SUBSET] THEN ASM_SIMP_TAC [MATROID_SPAN_SUPERSET]), part, part2, part3, part4, part5, part6, part7, fact;
            b SUBSET matroid_span m t [sufficient13] by TRANS_TAC SUBSET_TRANS `s UNION t:A->bool`, part, part2, part3, part4, part5, part6, part7, fact, sufficient14;
            t SUBSET matroid_set m /\ b SUBSET matroid_span m t [sufficient12] by thenl_ CONJ_TAC [ASM SET_TAC []; ALL_TAC], part, part2, part3, part4, part5, part6, part7, fact, sufficient13;
          qed by MATCH_MP_TAC MATROID_SPAN_MINIMAL, sufficient12;
          thus matroid_span m t SUBSET matroid_span m b
          proof
            forall x. x IN t ==> x IN matroid_span m b [sufficient9]
            proof
              let x be A;
              assume x IN t [hyp3];
              (s SUBSET x INSERT b /\
               x INSERT b SUBSET s UNION t /\
               matroid_independent m (x INSERT b)) /\
              b SUBSET x INSERT b
              ==> b = x INSERT b [fact2] by SPEC `(x:A) INSERT b`, part7;
              ((s SUBSET x INSERT b /\
                x INSERT b SUBSET s UNION t /\
                (if x IN b
                 then true
                 else x IN matroid_set m /\ ~(x IN matroid_span m b))) /\
               b SUBSET x INSERT b
               ==> b = x INSERT b)
              ==> x IN matroid_span m b [sufficient11]
              proof
                cases;
                suppose x IN b [case_hyp];
                  ((s SUBSET x INSERT b /\ x INSERT b SUBSET s UNION t /\ true) /\
                   b SUBSET x INSERT b
                   ==> b = x INSERT b)
                  ==> x IN matroid_span m b [reduced] by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [MATROID_SPAN_INC]), part, part2, part3, part4, part5, part6, fact, hyp3, case_hyp;
                qed by REWRITE_TAC, case_hyp, reduced;
                suppose ~(x IN b) [case_hyp2];
                  ((s SUBSET x INSERT b /\
                    x INSERT b SUBSET s UNION t /\
                    x IN matroid_set m /\
                    ~(x IN matroid_span m b)) /\
                   b SUBSET x INSERT b
                   ==> b = x INSERT b)
                  ==> x IN matroid_span m b [reduced2] by ASM SET_TAC [], part, part2, part3, part4, part5, part6, fact, hyp3, case_hyp2;
                qed by REWRITE_TAC, case_hyp2, reduced2;
              end;
              ((s SUBSET x INSERT b /\
                x INSERT b SUBSET s UNION t /\
                matroid_independent m (x INSERT b)) /\
               b SUBSET x INSERT b
               ==> b = x INSERT b)
              ==> x IN matroid_span m b [sufficient10] by ASM_REWRITE_TAC [MATROID_INDEPENDENT_INSERT], part, part2, part3, part4, part5, part6, fact, hyp3, sufficient11;
            qed by MATCH_MP_TAC, sufficient10, fact2;
            t SUBSET matroid_span m b [sufficient8] by REWRITE_TAC [SUBSET], sufficient9;
            b SUBSET matroid_set m /\ t SUBSET matroid_span m b [sufficient7] by thenl_ CONJ_TAC [ASM SET_TAC []; ALL_TAC], part, part2, part3, part4, part5, part6, part7, fact, sufficient8;
          qed by MATCH_MP_TAC MATROID_SPAN_MINIMAL, sufficient7;
        end;
        matroid_span m b = matroid_span m t [sufficient5] by MATCH_MP_TAC SUBSET_ANTISYM, sufficient6;
      qed by ASM_REWRITE_TAC [], part, part2, part3, part4, part5, part6, part7, sufficient5;
    end;
    forall a.
        (s SUBSET a /\ a SUBSET s UNION t /\ matroid_independent m a) /\
        (forall x.
             (s SUBSET x /\ x SUBSET s UNION t /\ matroid_independent m x) /\
             a SUBSET x
             ==> a = x)
        ==> s SUBSET a /\
            a SUBSET s UNION t /\
            matroid_independent m a /\
            matroid_span m a = matroid_span m t [sufficient3] by X_GEN_TAC `b:A->bool`, part, part2, part3, sufficient4;
  qed by MATCH_MP_TAC MONO_EXISTS, sufficient3;
  ((exists x.
        s SUBSET x /\ x SUBSET s UNION t /\ matroid_independent m x) /\
   (forall c.
        (exists x. x IN c) /\
        (forall x.
             x IN c
             ==> s SUBSET x /\
                 x SUBSET s UNION t /\
                 matroid_independent m x) /\
        (forall x y. x IN c /\ y IN c ==> x SUBSET y \/ y SUBSET x)
        ==> s SUBSET UNIONS c /\
            UNIONS c SUBSET s UNION t /\
            matroid_independent m (UNIONS c))
   ==> (exists a.
            (s SUBSET a /\ a SUBSET s UNION t /\ matroid_independent m a) /\
            (forall x.
                 (s SUBSET x /\
                  x SUBSET s UNION t /\
                  matroid_independent m x) /\
                 a SUBSET x
                 ==> a = x)))
  ==> (exists b.
           s SUBSET b /\
           b SUBSET s UNION t /\
           matroid_independent m b /\
           matroid_span m b = matroid_span m t) [sufficient2] by ANTS_TAC, part, part2, part3, first, second;
  ((exists x.
        (\u. s SUBSET u /\ u SUBSET s UNION t /\ matroid_independent m u)
        x) /\
   (forall c.
        (exists x. x IN c) /\
        (forall x.
             x IN c
             ==> (\u.
                      s SUBSET u /\
                      u SUBSET s UNION t /\
                      matroid_independent m u)
                 x) /\
        (forall x y. x IN c /\ y IN c ==> x SUBSET y \/ y SUBSET x)
        ==> (\u.
                 s SUBSET u /\
                 u SUBSET s UNION t /\
                 matroid_independent m u)
            (UNIONS c))
   ==> (exists a.
            (\u.
                 s SUBSET u /\
                 u SUBSET s UNION t /\
                 matroid_independent m u)
            a /\
            (forall x.
                 (\u.
                      s SUBSET u /\
                      u SUBSET s UNION t /\
                      matroid_independent m u)
                 x /\
                 a SUBSET x
                 ==> a = x)))
  ==> (exists b.
           s SUBSET b /\
           b SUBSET s UNION t /\
           matroid_independent m b /\
           matroid_span m b = matroid_span m t) [sufficient] by ASM_REWRITE_TAC [], part, part2, part3, sufficient2;
qed by MP_TAC
  (ISPEC
     `\u:A->bool. s SUBSET u /\ u SUBSET (s UNION t) /\
                            matroid_independent m u`
     ZL_SUBSETS_UNIONS_NONEMPTY), part, part2, part3, sufficient;
|miz}));;

let MATROID_INTERMEDIATE_BASIS = Miz3_inline.prove
 (`!(m:A matroid) s t.
        matroid_independent m s /\ matroid_spanning m t
        ==> ?b. s SUBSET b /\ b SUBSET (s UNION t) /\ matroid_basis m b`,
  ("@binding:Library/matroids.ml:525:4:MATROID_INTERMEDIATE_BASIS:0", {miz|!(m:(A)matroid) s t. (matroid_independent m s /\ matroid_spanning m t
==> (exists b. s SUBSET b /\ b SUBSET s UNION t /\ matroid_basis m b))
proof
  forall (m :(A)matroid) s t.
      matroid_independent (m :(A)matroid) s /\
      t SUBSET matroid_set (m :(A)matroid) /\
      matroid_span (m :(A)matroid) t = matroid_set (m :(A)matroid)
      ==> (exists b.
               s SUBSET b /\
               b SUBSET s UNION t /\
               (b SUBSET matroid_set (m :(A)matroid) /\
                matroid_span (m :(A)matroid) b =
                matroid_set (m :(A)matroid)) /\
               matroid_independent (m :(A)matroid) b) [sufficient]
  proof
    let m be (A)matroid;
    let s t be A->bool;
    assume matroid_independent m s /\
    t SUBSET matroid_set m /\
    matroid_span m t = matroid_set m [hyp];
    (matroid_independent m s /\
     t SUBSET matroid_set m /\
     s SUBSET matroid_span m t
     ==> (exists b.
              s SUBSET b /\
              b SUBSET s UNION t /\
              matroid_independent m b /\
              matroid_span m b = matroid_span m t))
    ==> (exists b.
             s SUBSET b /\
             b SUBSET s UNION t /\
             (b SUBSET matroid_set m /\ matroid_span m b = matroid_set m) /\
             matroid_independent m b) [sufficient2] by ASM_MESON_TAC [matroid_independent], hyp;
  qed by MP_TAC
    (ISPECL
       [`m:A matroid`;
       `s:A->bool`;
       `t:A->bool`] MATROID_INTERMEDIATE_SPAN), hyp, sufficient2;
qed by REWRITE_TAC [matroid_spanning; matroid_basis], sufficient;
|miz}));;

let MATROID_INDEPENDENT_EXTENDS_TO_BASIS = Miz3_inline.prove
 (`!(m:A matroid) s.
        matroid_independent m s ==> ?b. s SUBSET b /\ matroid_basis m b`,
  ("@binding:Library/matroids.ml:534:4:MATROID_INDEPENDENT_EXTENDS_TO_BASIS:0", {miz|!(m:(A)matroid) s. (matroid_independent m s ==> (exists b. s SUBSET b /\ matroid_basis m b))
proof
  let m be (A)matroid;
  let s be A->bool;
  assume matroid_independent m s [hyp];
  (matroid_independent m s /\ matroid_spanning m (matroid_set m)
   ==> (exists b.
            s SUBSET b /\
            b SUBSET s UNION matroid_set m /\
            matroid_basis m b))
  ==> (exists b. s SUBSET b /\ matroid_basis m b) [sufficient] by (ASM_REWRITE_TAC [MATROID_SPANNING_SET] THEN MESON_TAC []), hyp;
qed by MP_TAC
  (ISPECL
     [`m:A matroid`;
     `s:A->bool`;
     `matroid_set m:A->bool`] MATROID_INTERMEDIATE_BASIS), hyp, sufficient;
|miz}));;

let MATROID_BASIS_EXISTS = Miz3_inline.prove
 (`!(m:A matroid). ?b. matroid_basis m b`,
  ("@binding:Library/matroids.ml:542:4:MATROID_BASIS_EXISTS:0", {miz|!(m:(A)matroid). (exists b. matroid_basis m b) by MESON_TAC [MATROID_INDEPENDENT_EXTENDS_TO_BASIS; MATROID_INDEPENDENT_EMPTY];
|miz}));;

let MATROID_SPANNING_CONTAINS_BASIS = Miz3_inline.prove
 (`!(m:A matroid) s.
        matroid_spanning m s ==> ?b. b SUBSET s /\ matroid_basis m b`,
  ("@binding:Library/matroids.ml:546:4:MATROID_SPANNING_CONTAINS_BASIS:0", {miz|!(m:(A)matroid) s. (matroid_spanning m s ==> (exists b. b SUBSET s /\ matroid_basis m b))
proof
  let m be (A)matroid;
  let s be A->bool;
  assume matroid_spanning m s [hyp];
  (matroid_independent m {} /\ matroid_spanning m s
   ==> (exists b.
            {} SUBSET b /\ b SUBSET {} UNION s /\ matroid_basis m b))
  ==> (exists b. b SUBSET s /\ matroid_basis m b) [sufficient] by (ASM_REWRITE_TAC [MATROID_INDEPENDENT_EMPTY; UNION_EMPTY] THEN MESON_TAC []), hyp;
qed by MP_TAC
  (ISPECL
     [`m:A matroid`;
     `{}:A->bool`;
     `s:A->bool`] MATROID_INTERMEDIATE_BASIS), hyp, sufficient;
|miz}));;

let MATROID_SPAN_DEPENDENCE = Miz3_inline.prove
 (`!(m:A matroid) s x.
        x IN matroid_set m /\ s SUBSET matroid_set m
        ==> (x IN matroid_span m s <=>
             x IN s \/
             ?t. t SUBSET s /\
                 matroid_independent m t /\
                 matroid_dependent m (x INSERT t))`,
  ("@binding:Library/matroids.ml:554:4:MATROID_SPAN_DEPENDENCE:0", {miz|!(m:(A)matroid) s x. (x IN matroid_set m /\ s SUBSET matroid_set m
==> (x IN matroid_span m s <=>
     x IN s \/
     (exists t.
          t SUBSET s /\
          matroid_independent m t /\
          matroid_dependent m (x INSERT t))))
proof
  let m be (A)matroid;
  let s be A->bool;
  let x be A;
  assume x IN matroid_set m /\ s SUBSET matroid_set m [hyp];
  now [forward]
    assume x IN matroid_span m s [hyp2];
    thus x IN s \/
    (exists t.
         matroid_independent m t /\
         t SUBSET s /\
         t SUBSET matroid_set m /\
         ~(x IN t) /\
         x IN matroid_span m t)
    proof
      cases;
      suppose x IN s [case_hyp];
      qed by ASM_REWRITE_TAC [], case_hyp;
      suppose ~(x IN s) [case_hyp2];
        forall b.
            b SUBSET s /\
            matroid_independent m b /\
            matroid_span m b = matroid_span m s
            ==> matroid_independent m b /\
                b SUBSET s /\
                b SUBSET matroid_set m /\
                ~(x IN b) /\
                x IN matroid_span m b [sufficient9] by ASM SET_TAC [], hyp, hyp2, case_hyp2;
        (exists b.
             b SUBSET s /\
             matroid_independent m b /\
             matroid_span m b = matroid_span m s)
        ==> (exists t.
                 matroid_independent m t /\
                 t SUBSET s /\
                 t SUBSET matroid_set m /\
                 ~(x IN t) /\
                 x IN matroid_span m t) [sufficient8] by MATCH_MP_TAC MONO_EXISTS, sufficient9;
        (matroid_independent m {} /\
         s SUBSET matroid_set m /\
         {} SUBSET matroid_span m s
         ==> (exists b.
                  {} SUBSET b /\
                  b SUBSET {} UNION s /\
                  matroid_independent m b /\
                  matroid_span m b = matroid_span m s))
        ==> (exists t.
                 matroid_independent m t /\
                 t SUBSET s /\
                 t SUBSET matroid_set m /\
                 ~(x IN t) /\
                 x IN matroid_span m t) [sufficient7] by ASM_REWRITE_TAC [MATROID_INDEPENDENT_EMPTY; EMPTY_SUBSET; UNION_EMPTY], hyp, hyp2, case_hyp2, sufficient8;
        exists t.
            matroid_independent m t /\
            t SUBSET s /\
            t SUBSET matroid_set m /\
            ~(x IN t) /\
            x IN matroid_span m t [sufficient6] by MP_TAC
          (ISPECL
             [`m:A matroid`;
             `{}:A->bool`;
             `s:A->bool`] MATROID_INTERMEDIATE_SPAN), hyp, hyp2, case_hyp2, sufficient7;
      qed by ASM_REWRITE_TAC [], hyp, hyp2, case_hyp2, sufficient6;
    end;
  end;
  x IN s \/
  (exists t.
       matroid_independent m t /\
       t SUBSET s /\
       t SUBSET matroid_set m /\
       ~(x IN t) /\
       x IN matroid_span m t)
  ==> x IN matroid_span m s [backward] by ASM_MESON_TAC [MATROID_SPAN_MONO; MATROID_SPAN_INC; SUBSET], hyp;
  x IN matroid_span m s <=>
  x IN s \/
  (exists t.
       matroid_independent m t /\
       t SUBSET s /\
       t SUBSET matroid_set m /\
       ~(x IN t) /\
       x IN matroid_span m t) [sufficient5] by EQ_TAC, forward, backward;
  x IN matroid_span m s <=>
  x IN s \/
  (exists t.
       ~(matroid_independent m t
         ==> ~(t SUBSET s /\
               t SUBSET matroid_set m /\
               ~(x IN t) /\
               x IN matroid_span m t))) [sufficient4] by REWRITE_TAC [NOT_IMP; GSYM CONJ_ASSOC], sufficient5;
  x IN matroid_span m s <=>
  x IN s \/
  (exists t.
       ~(matroid_independent m t
         ==> ~(t SUBSET s /\
               t SUBSET matroid_set m /\
               ~(if x IN t
                 then matroid_independent m t
                 else matroid_independent m t /\ ~(x IN matroid_span m t))))) [sufficient3] by SIMP_TAC [MESON [] `~(if p then T else ~x) <=> ~p /\ x`], hyp, sufficient4;
  x IN matroid_span m s <=>
  x IN s \/
  (exists t.
       t SUBSET s /\
       matroid_independent m t /\
       t SUBSET matroid_set m /\
       ~(if x IN t
         then matroid_independent m t
         else matroid_independent m t /\ ~(x IN matroid_span m t))) [sufficient2] by ONCE_REWRITE_TAC [TAUT `p /\ q /\ r <=> ~(q ==> ~(p /\ r))`], sufficient3;
  x IN matroid_span m s <=>
  x IN s \/
  (exists t.
       t SUBSET s /\
       matroid_independent m t /\
       x INSERT t SUBSET matroid_set m /\
       ~(if x IN t
         then matroid_independent m t
         else x IN matroid_set m /\
              matroid_independent m t /\
              ~(x IN matroid_span m t))) [sufficient] by ASM_REWRITE_TAC [INSERT_SUBSET], hyp, sufficient2;
qed by REWRITE_TAC [MATROID_INDEPENDENT_INSERT; matroid_dependent], sufficient;
|miz}));;

let MATROID_STEINITZ_EXCHANGE = Miz3_inline.prove
 (`!(m:A matroid) s t.
      t SUBSET matroid_set m /\
      FINITE s /\ matroid_independent m s /\ s SUBSET matroid_span m t
      ==> ?t'. t' SUBSET t /\ t' HAS_SIZE (CARD s) /\
               matroid_span m ((t DIFF t') UNION s) = matroid_span m t`,
  ("@binding:Library/matroids.ml:575:4:MATROID_STEINITZ_EXCHANGE:0", {miz|!m s (t :A->bool).
    (t :A->bool) SUBSET matroid_set m /\
    FINITE s /\
    matroid_independent m s /\
    s SUBSET matroid_span m (t :A->bool)
    ==> (?t'.
             t' SUBSET (t :A->bool) /\
             t' HAS_SIZE CARD s /\
             matroid_span m ((t :A->bool) DIFF t' UNION s) =
             matroid_span m (t :A->bool)) [1]
proof
  let m be (A)matroid;
  !t s.
      t SUBSET matroid_set m /\
      FINITE s /\
      matroid_independent m s /\
      s SUBSET matroid_span m t
      ==> (?t'.
               t' SUBSET t /\
               t' HAS_SIZE CARD s /\
               matroid_span m (t DIFF t' UNION s) = matroid_span m t) [2]
  proof
    let t be A->bool;
    t SUBSET matroid_set m
    ==> (!s.
    FINITE s
    ==> matroid_independent m s
    ==> s SUBSET matroid_span m t
    ==> (?t'.
            t' SUBSET t /\
            t' HAS_SIZE CARD s /\
            matroid_span m (t DIFF t' UNION s) = matroid_span m t)) [3]
    proof
      assume t SUBSET matroid_set m [4];
      ({} :A->bool) SUBSET matroid_span m t
      ==> matroid_independent m ({} :A->bool)
      ==> (?t'.
               t' SUBSET t /\
               t' HAS_SIZE CARD ({} :A->bool) /\
               matroid_span m (t DIFF t' UNION ({} :A->bool)) =
               matroid_span m t) [5]
      proof
        assume {} SUBSET matroid_span m t [6];
        assume matroid_independent m {} [7];
        t DIFF {} UNION {} = t [8]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (SET_TAC []),4,7,6;
        matroid_span m (t DIFF {} UNION {}) = matroid_span m t [9]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_TERM_TAC),4,7,6,8;
        ({} :A->bool) SUBSET t /\
        ({} :A->bool) HAS_SIZE CARD ({} :A->bool) /\
        matroid_span m (t DIFF ({} :A->bool) UNION ({} :A->bool)) =
        matroid_span m t [10]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [HAS_SIZE; FINITE_EMPTY; EMPTY_SUBSET]),4,7,6,9;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "{}:A->bool")),4,7,6,10;
      matroid_independent m ({} :A->bool)
      ==> ({} :A->bool) SUBSET matroid_span m t
      ==> (?t'.
               t' SUBSET t /\
               t' HAS_SIZE CARD ({} :A->bool) /\
               matroid_span m (t DIFF t' UNION ({} :A->bool)) =
               matroid_span m t) [11]
        by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),4,5;
      !x s.
          (matroid_independent m s
           ==> s SUBSET matroid_span m t
           ==> (?t'.
                    t' SUBSET t /\
                    t' HAS_SIZE CARD s /\
                    matroid_span m (t DIFF t' UNION s) =
                    matroid_span m t)) /\
          ~(x IN s) /\
          FINITE s
          ==> matroid_independent m (x INSERT s)
          ==> x INSERT s SUBSET matroid_span m t
          ==> (?t'.
                   t' SUBSET t /\
                   t' HAS_SIZE CARD (x INSERT s) /\
                   matroid_span m (t DIFF t' UNION x INSERT s) =
                   matroid_span m t) [12]
      proof
        let x be A;
        let s be A->bool;
        s SUBSET matroid_span m t
        ==> x IN matroid_span m t
        ==> matroid_independent m (x INSERT s)
        ==> FINITE s
        ==> ~(x IN s)
        ==> (matroid_independent m s /\ s SUBSET matroid_span m t
             ==> (?t'.
                      t' SUBSET t /\
                      t' HAS_SIZE CARD s /\
                      matroid_span m (t DIFF t' UNION s) =
                      matroid_span m t))
        ==> (?t'.
                 t' SUBSET t /\
                 t' HAS_SIZE CARD (x INSERT s) /\
                 matroid_span m (t DIFF t' UNION x INSERT s) =
                 matroid_span m t) [13]
        proof
          assume s SUBSET matroid_span m t [14];
          assume x IN matroid_span m t [15];
          assume matroid_independent m (x INSERT s) [16];
          assume FINITE s [17];
          assume ~(x IN s) [18];
          assume matroid_independent m s /\ s SUBSET matroid_span m t
                 ==> (?t'.
                          t' SUBSET t /\
                          t' HAS_SIZE CARD s /\
                          matroid_span m (t DIFF t' UNION s) =
                          matroid_span m t) [19];
          matroid_independent m s /\ s SUBSET matroid_span m t [20]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [MATROID_INDEPENDENT_MONO; SET_RULE (parse_term "s SUBSET x INSERT s")]),4,18,17,16,15,14;
          !u.
              matroid_span m (t DIFF u UNION s) = matroid_span m t
              ==> u HAS_SIZE CARD s
              ==> u SUBSET t
              ==> (?t'.
                       t' SUBSET t /\
                       t' HAS_SIZE CARD (x INSERT s) /\
                       matroid_span m (t DIFF t' UNION x INSERT s) =
                       matroid_span m t) [21]
          proof
            let u be A->bool;
            assume matroid_span m (t DIFF u UNION s) = matroid_span m t [22];
            assume u HAS_SIZE CARD s [23];
            assume u SUBSET t [24];
            t DIFF u UNION s SUBSET matroid_set m [25]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC [MATROID_SPAN_SUBSET]),4,18,17,16,15,14,24,23,22;
            !v.
                FINITE v /\
                v SUBSET t DIFF u UNION s /\
                x IN matroid_span m v /\
                (!t''. t'' PSUBSET v ==> ~(x IN matroid_span m t''))
                ==> (?t'.
                         t' SUBSET t /\
                         t' HAS_SIZE CARD (x INSERT s) /\
                         matroid_span m (t DIFF t' UNION x INSERT s) =
                         matroid_span m t) [26]
            proof
              let v be A->bool;
              (!t''. t'' PSUBSET v ==> ~(x IN matroid_span m t''))
              ==> x IN matroid_span m v
              ==> v SUBSET t DIFF u UNION s
              ==> FINITE v
              ==> (?t'.
                       t' SUBSET t /\
                       t' HAS_SIZE CARD (x INSERT s) /\
                       matroid_span m (t DIFF t' UNION x INSERT s) =
                       matroid_span m t) [27]
              proof
                assume !t''.
                           t'' PSUBSET v ==> ~(x IN matroid_span m t'') [28];
                assume x IN matroid_span m v [29];
                assume v SUBSET t DIFF u UNION s [30];
                assume FINITE v [31];
                (x IN matroid_set m /\ s SUBSET matroid_set m) /\
                ~(x IN matroid_span m s) /\
                (!x'.
                     x' IN s
                     ==> ~(x' IN
                           matroid_span m ((x INSERT s) DELETE x')))
                ==> v SUBSET s
                ==> (?t'.
                         t' SUBSET t /\
                         t' HAS_SIZE CARD (x INSERT s) /\
                         matroid_span m (t DIFF t' UNION x INSERT s) =
                         matroid_span m t) [32]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [MATROID_SPAN_MONO; SUBSET]),4,18,17,15,14,24,23,22,31,30,29,28;
                (x IN matroid_set m /\ s SUBSET matroid_set m) /\
                ~(x IN matroid_span m ((x INSERT s) DELETE x)) /\
                (!x'.
                     x' IN s
                     ==> ~(x' IN
                           matroid_span m ((x INSERT s) DELETE x')))
                ==> v SUBSET s
                ==> (?t'.
                         t' SUBSET t /\
                         t' HAS_SIZE CARD (x INSERT s) /\
                         matroid_span m (t DIFF t' UNION x INSERT s) =
                         matroid_span m t) [33]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [SET_RULE (parse_term "~(x IN s) ==> (x INSERT s) DELETE x = s")]),4,18,17,15,14,24,23,22,31,30,29,28,32;
                x INSERT s SUBSET matroid_set m /\
                (!x'.
                     x' IN x INSERT s
                     ==> ~(x' IN
                           matroid_span m ((x INSERT s) DELETE x')))
                ==> v SUBSET s
                ==> (?t'.
                         t' SUBSET t /\
                         t' HAS_SIZE CARD (x INSERT s) /\
                         matroid_span m (t DIFF t' UNION x INSERT s) =
                         matroid_span m t) [34]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_IN_INSERT; INSERT_SUBSET]),4,18,17,15,14,24,23,22,31,30,29,28,33;
                v SUBSET s
                ==> (?t'.
                         t' SUBSET t /\
                         t' HAS_SIZE CARD (x INSERT s) /\
                         matroid_span m (t DIFF t' UNION x INSERT s) =
                         matroid_span m t) [35]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [matroid_independent]))),4,18,17,16,15,14,24,23,22,31,30,29,28,34;
                !y.
                    y IN v /\ y IN t /\ ~(y IN u)
                    ==> (?t'.
                             t' SUBSET t /\
                             t' HAS_SIZE CARD (x INSERT s) /\
                             matroid_span m
                             (t DIFF t' UNION x INSERT s) =
                             matroid_span m t) [36]
                proof
                  let y be A;
                  ~(y IN u)
                  ==> y IN t
                  ==> y IN v
                  ==> (?t'.
                           t' SUBSET t /\
                           t' HAS_SIZE CARD (x INSERT s) /\
                           matroid_span m (t DIFF t' UNION x INSERT s) =
                           matroid_span m t) [37]
                  proof
                    assume ~(y IN u) [38];
                    assume y IN t [39];
                    assume y IN v [40];
                    CARD u = CARD s
                    ==> FINITE u
                    ==> y INSERT u SUBSET t /\
                        y INSERT u HAS_SIZE CARD (x INSERT s) /\
                        matroid_span m
                        (t DIFF y INSERT u UNION x INSERT s) =
                        matroid_span m t [41]
                    proof
                      assume CARD u = CARD s [42];
                      assume FINITE u [43];
                      !n.
                          CARD s = n
                          ==> CARD u = n
                          ==> y INSERT u SUBSET t /\
                              y INSERT u HAS_SIZE CARD (x INSERT s) /\
                              matroid_span m
                              (t DIFF y INSERT u UNION x INSERT s) =
                              matroid_span m t [44]
                      proof
                        let n be num;
                        assume CARD s = n [45];
                        assume CARD u = n [46];
                        t SUBSET matroid_set m /\
                        t DIFF y INSERT u UNION x INSERT s SUBSET
                        matroid_span m t [47]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC [MATROID_SPAN_SUPERSET]),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45;
                        matroid_span m
                        (t DIFF y INSERT u UNION x INSERT s) SUBSET
                        matroid_span m t [48]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MATROID_SPAN_MINIMAL),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45,47;
                        t DIFF y INSERT u UNION x INSERT s SUBSET
                        matroid_set m [49]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC [MATROID_SPAN_SUBSET]),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45;
                        t SUBSET matroid_span m (t DIFF u UNION s) [50]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [MATROID_SPAN_SUPERSET]),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45;
                        t DIFF u UNION s SUBSET
                        {y} UNION t DIFF y INSERT u UNION x INSERT s [51]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SET_TAC []),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45;
                        v DELETE y PSUBSET v [52]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),4,18,17,16,15,14,24,22,31,30,29,40,39,38,43,46,45;
                        ~(x IN matroid_span m (v DELETE y)) [53]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45,52;
                        v DELETE y SUBSET matroid_set m /\
                        y IN matroid_set m /\
                        ~(x IN matroid_span m (v DELETE y)) [54]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (thenl_ CONJ_TAC [ASM SET_TAC [MATROID_SPAN_SUBSET]; ALL_TAC])),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45,53;
                        v DELETE y SUBSET matroid_set m /\
                        y IN matroid_set m /\
                        x IN matroid_span m (y INSERT (v DELETE y)) /\
                        ~(x IN matroid_span m (v DELETE y)) [55]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [SET_RULE (parse_term "y IN v ==> y INSERT (v DELETE y) = v")]),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45,54;
                        y IN matroid_span m (x INSERT (v DELETE y)) [56]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MATROID_SPAN_EXCHANGE),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45,55;
                        {y} SUBSET
                        matroid_span m (x INSERT (v DELETE y)) [57]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SING_SUBSET]),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45,56;
                        x INSERT (v DELETE y) SUBSET
                        t DIFF y INSERT u UNION x INSERT s /\
                        t DIFF y INSERT u UNION x INSERT s SUBSET
                        matroid_set m [58]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC [MATROID_SPAN_SUBSET]),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45;
                        matroid_span m (x INSERT (v DELETE y)) SUBSET
                        matroid_span m
                        (t DIFF y INSERT u UNION x INSERT s) [59]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MATROID_SPAN_MONO),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45,58;
                        {y} SUBSET
                        matroid_span m (x INSERT (v DELETE y)) /\
                        matroid_span m (x INSERT (v DELETE y)) SUBSET
                        matroid_span m
                        (t DIFF y INSERT u UNION x INSERT s) [60]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45,57,59;
                        {y} SUBSET
                        matroid_span m
                        (t DIFF y INSERT u UNION x INSERT s) [61]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC SUBSET_TRANS
  (parse_term "matroid_span m ((x:A) INSERT (v DELETE y))")),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45,60;
                        t DIFF y INSERT u UNION x INSERT s SUBSET
                        matroid_span m
                        (t DIFF y INSERT u UNION x INSERT s) [62]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MATROID_SPAN_SUPERSET),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45,49;
                        {y} SUBSET
                        matroid_span m
                        (t DIFF y INSERT u UNION x INSERT s) /\
                        t DIFF y INSERT u UNION x INSERT s SUBSET
                        matroid_span m
                        (t DIFF y INSERT u UNION x INSERT s) [63]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45,61,62;
                        {y} UNION t DIFF y INSERT u UNION x INSERT s SUBSET
                        matroid_span m
                        (t DIFF y INSERT u UNION x INSERT s) [64]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [UNION_SUBSET]),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45,63;
                        t DIFF u UNION s SUBSET
                        {y} UNION t DIFF y INSERT u UNION x INSERT s /\
                        {y} UNION t DIFF y INSERT u UNION x INSERT s SUBSET
                        matroid_span m
                        (t DIFF y INSERT u UNION x INSERT s) [65]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45,51,64;
                        t DIFF u UNION s SUBSET
                        matroid_span m
                        (t DIFF y INSERT u UNION x INSERT s) [66]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC SUBSET_TRANS
  (parse_term "{y:A} UNION (t DIFF (y INSERT u) UNION (x INSERT s))")),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45,65;
                        t DIFF y INSERT u UNION x INSERT s SUBSET
                        matroid_set m /\
                        t DIFF u UNION s SUBSET
                        matroid_span m
                        (t DIFF y INSERT u UNION x INSERT s) [67]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45,49,66;
                        matroid_span m (t DIFF u UNION s) SUBSET
                        matroid_span m
                        (t DIFF y INSERT u UNION x INSERT s) [68]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MATROID_SPAN_MINIMAL),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45,67;
                        t SUBSET matroid_span m (t DIFF u UNION s) /\
                        matroid_span m (t DIFF u UNION s) SUBSET
                        matroid_span m
                        (t DIFF y INSERT u UNION x INSERT s) [69]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45,50,68;
                        t SUBSET
                        matroid_span m
                        (t DIFF y INSERT u UNION x INSERT s) [70]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC SUBSET_TRANS
  (parse_term "matroid_span (m:A matroid) (t DIFF u UNION s)")),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45,69;
                        t DIFF y INSERT u UNION x INSERT s SUBSET
                        matroid_set m /\
                        t SUBSET
                        matroid_span m
                        (t DIFF y INSERT u UNION x INSERT s) [71]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45,49,70;
                        matroid_span m t SUBSET
                        matroid_span m
                        (t DIFF y INSERT u UNION x INSERT s) [72]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MATROID_SPAN_MINIMAL),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45,71;
                        matroid_span m
                        (t DIFF y INSERT u UNION x INSERT s) SUBSET
                        matroid_span m t /\
                        matroid_span m t SUBSET
                        matroid_span m
                        (t DIFF y INSERT u UNION x INSERT s) [73]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45,48,72;
                        matroid_span m
                        (t DIFF y INSERT u UNION x INSERT s) =
                        matroid_span m t [74]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSET_ANTISYM),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45,73;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [INSERT_SUBSET; HAS_SIZE; CARD_CLAUSES; FINITE_INSERT]),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45,74;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "n = CARD(s:A->bool)")),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,42,44;
                    y INSERT u SUBSET t /\
                    y INSERT u HAS_SIZE CARD (x INSERT s) /\
                    matroid_span m (t DIFF y INSERT u UNION x INSERT s) =
                    matroid_span m t [75]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) STRIP_ASSUME_TAC (GEN_REWRITE_RULE I [HAS_SIZE]))),4,18,17,16,15,14,24,23,22,31,30,29,28,40,39,38,41;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(y:A) INSERT u")),4,18,17,16,15,14,24,23,22,31,30,29,28,40,39,38,75;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),4,18,17,16,15,14,24,23,22,31,30,29,28,37;
                !a.
                    a IN v /\ a IN t /\ ~(a IN u)
                    ==> (?t'.
                             t' SUBSET t /\
                             t' HAS_SIZE CARD (x INSERT s) /\
                             matroid_span m
                             (t DIFF t' UNION x INSERT s) =
                             matroid_span m t) [76]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "y:A")),4,18,17,16,15,14,24,23,22,31,30,29,28,36;
                (?a. a IN v /\ a IN t DIFF u)
                ==> (?t'.
                         t' SUBSET t /\
                         t' HAS_SIZE CARD (x INSERT s) /\
                         matroid_span m (t DIFF t' UNION x INSERT s) =
                         matroid_span m t) [77]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_DIFF; LEFT_IMP_EXISTS_THM]),4,18,17,16,15,14,24,23,22,31,30,29,28,76;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (FIRST_ASSUM
  ((o) (DISJ_CASES_THEN MP_TAC)
     (MATCH_MP
        (SET_RULE
           (parse_term
              "v SUBSET t UNION s ==> v SUBSET s \\/ ?a. a IN v /\\ a IN t"))))),4,18,17,16,15,14,24,23,22,31,30,29,28,35,77;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),4,18,17,16,15,14,24,23,22,27;
            !t'.
                FINITE t' /\
                t' SUBSET t DIFF u UNION s /\
                x IN matroid_span m t' /\
                (!t''. t'' PSUBSET t' ==> ~(x IN matroid_span m t''))
                ==> (?t'.
                         t' SUBSET t /\
                         t' HAS_SIZE CARD (x INSERT s) /\
                         matroid_span m (t DIFF t' UNION x INSERT s) =
                         matroid_span m t) [78]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "v:A->bool")),4,18,17,16,15,14,24,23,22,26;
            (?t'.
                 FINITE t' /\
                 t' SUBSET t DIFF u UNION s /\
                 x IN matroid_span m t' /\
                 (!t''. t'' PSUBSET t' ==> ~(x IN matroid_span m t'')))
            ==> (?t'.
                     t' SUBSET t /\
                     t' HAS_SIZE CARD (x INSERT s) /\
                     matroid_span m (t DIFF t' UNION x INSERT s) =
                     matroid_span m t) [79]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LEFT_IMP_EXISTS_THM]),4,18,17,16,15,14,24,23,22,78;
            (t DIFF u UNION s SUBSET matroid_set m
             ==> (?t'.
                      FINITE t' /\
                      t' SUBSET t DIFF u UNION s /\
                      x IN matroid_span m t' /\
                      (!t''.
                           t'' PSUBSET t'
                           ==> ~(x IN matroid_span m t''))))
            ==> (?t'.
                     t' SUBSET t /\
                     t' HAS_SIZE CARD (x INSERT s) /\
                     matroid_span m (t DIFF t' UNION x INSERT s) =
                     matroid_span m t) [80]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),4,18,17,16,15,14,24,23,22,25,79;
            (t DIFF u UNION s SUBSET matroid_set m /\
             x IN matroid_span m (t DIFF u UNION s)
             ==> (?t'.
                      FINITE t' /\
                      t' SUBSET t DIFF u UNION s /\
                      x IN matroid_span m t' /\
                      (!t''.
                           t'' PSUBSET t'
                           ==> ~(x IN matroid_span m t''))))
            ==> (?t'.
                     t' SUBSET t /\
                     t' HAS_SIZE CARD (x INSERT s) /\
                     matroid_span m (t DIFF t' UNION x INSERT s) =
                     matroid_span m t) [81]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,18,17,16,15,14,24,23,22,80;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "m:A matroid";
     parse_term "t DIFF u UNION s:A->bool";
     parse_term "x:A"] MATROID_SPAN_FINITARY_MINIMAL)),4,18,17,16,15,14,24,23,22,81;
          (?t'.
               t' SUBSET t /\
               t' HAS_SIZE CARD s /\
               matroid_span m (t DIFF t' UNION s) = matroid_span m t)
          ==> (?t'.
                   t' SUBSET t /\
                   t' HAS_SIZE CARD (x INSERT s) /\
                   matroid_span m (t DIFF t' UNION x INSERT s) =
                   matroid_span m t) [82]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "u:A->bool") STRIP_ASSUME_TAC)),4,18,17,16,15,14,21;
          (matroid_independent m s /\ s SUBSET matroid_span m t
           ==> (?t'.
                    t' SUBSET t /\
                    t' HAS_SIZE CARD s /\
                    matroid_span m (t DIFF t' UNION s) =
                    matroid_span m t))
          ==> (?t'.
                   t' SUBSET t /\
                   t' HAS_SIZE CARD (x INSERT s) /\
                   matroid_span m (t DIFF t' UNION x INSERT s) =
                   matroid_span m t) [83]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),4,18,17,16,15,14,20,82;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (check ((o) is_imp concl)))),4,19,18,17,16,15,14,83;
        (((matroid_independent m s /\ s SUBSET matroid_span m t
           ==> (?t'.
                    t' SUBSET t /\
                    t' HAS_SIZE CARD s /\
                    matroid_span m (t DIFF t' UNION s) =
                    matroid_span m t)) /\
          ~(x IN s) /\
          FINITE s) /\
         matroid_independent m (x INSERT s)) /\
        x IN matroid_span m t /\
        s SUBSET matroid_span m t
        ==> (?t'.
                 t' SUBSET t /\
                 t' HAS_SIZE CARD (x INSERT s) /\
                 matroid_span m (t DIFF t' UNION x INSERT s) =
                 matroid_span m t) [84]
          by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),4,13;
        (((matroid_independent m s /\ s SUBSET matroid_span m t
           ==> (?t'.
                    t' SUBSET t /\
                    t' HAS_SIZE CARD s /\
                    matroid_span m (t DIFF t' UNION s) =
                    matroid_span m t)) /\
          ~(x IN s) /\
          FINITE s) /\
         matroid_independent m (x INSERT s)) /\
        x INSERT s SUBSET matroid_span m t
        ==> (?t'.
                 t' SUBSET t /\
                 t' HAS_SIZE CARD (x INSERT s) /\
                 matroid_span m (t DIFF t' UNION x INSERT s) =
                 matroid_span m t) [85]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [INSERT_SUBSET]),4,84;
      qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IMP_IMP]),4,85;
      (matroid_independent m ({} :A->bool)
       ==> ({} :A->bool) SUBSET matroid_span m t
       ==> (?t'.
                t' SUBSET t /\
                t' HAS_SIZE CARD ({} :A->bool) /\
                matroid_span m (t DIFF t' UNION ({} :A->bool)) =
                matroid_span m t)) /\
      (!x s.
           (matroid_independent m s
            ==> s SUBSET matroid_span m t
            ==> (?t'.
                     t' SUBSET t /\
                     t' HAS_SIZE CARD s /\
                     matroid_span m (t DIFF t' UNION s) =
                     matroid_span m t)) /\
           ~(x IN s) /\
           FINITE s
           ==> matroid_independent m (x INSERT s)
           ==> x INSERT s SUBSET matroid_span m t
           ==> (?t'.
                    t' SUBSET t /\
                    t' HAS_SIZE CARD (x INSERT s) /\
                    matroid_span m (t DIFF t' UNION x INSERT s) =
                    matroid_span m t)) [86]
        by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),4,11,12;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),4,86;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM; IMP_CONJ]),3;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC I [SWAP_FORALL_THM]),2;
|miz}));;

let MATROID_INDEPENDENT_CARD_LE_SPAN_FINITE = Miz3_inline.prove
 (`!(m:A matroid) s t.
        FINITE t /\ t SUBSET matroid_set m /\
        matroid_independent m s /\ s SUBSET matroid_span m t
        ==> FINITE s /\ CARD s <= CARD t`,
  ("@binding:Library/matroids.ml:634:4:MATROID_INDEPENDENT_CARD_LE_SPAN_FINITE:0", {miz|!(m:(A)matroid) s t. (FINITE t /\
t SUBSET matroid_set m /\
matroid_independent m s /\
s SUBSET matroid_span m t
==> FINITE s /\ CARD s <= CARD t)
proof
  let m be (A)matroid;
  let s t be A->bool;
  assume FINITE t /\
  t SUBSET matroid_set m /\
  matroid_independent m s /\
  s SUBSET matroid_span m t [hyp];
  now [sufficient3]
    assume FINITE s ==> CARD t + 1 <= CARD s [hyp2];
    thus false
    proof
      now [sufficient4]
        let u be A->bool;
        assume u SUBSET s [hyp3];
        assume FINITE u [hyp4];
        assume CARD u = CARD t + 1 [hyp5];
        thus false
        proof
          matroid_independent m u [branch] by ASM_MESON_TAC [MATROID_INDEPENDENT_MONO], hyp, hyp2, hyp3, hyp4, hyp5;
          u SUBSET matroid_span m t [branch2] by ASM SET_TAC [], hyp, hyp2, hyp3, hyp4, hyp5;
          ~(exists t'.
                t' SUBSET t /\
                (FINITE t' /\ CARD t' = CARD t + 1) /\
                matroid_span m (t DIFF t' UNION u) = matroid_span m t) [branch3] by ASM_MESON_TAC
            [FINITE_SUBSET;
            CARD_SUBSET;
            ARITH_RULE `m <= n ==> ~(n + 1 = m)`], hyp, hyp2, hyp3, hyp4, hyp5;
          (matroid_independent m u /\ u SUBSET matroid_span m t) /\
          ~(exists t'.
                t' SUBSET t /\
                (FINITE t' /\ CARD t' = CARD t + 1) /\
                matroid_span m (t DIFF t' UNION u) = matroid_span m t) [sufficient6] by REPEAT CONJ_TAC, hyp, hyp2, hyp3, hyp4, hyp5, branch, branch2, branch3;
          (t SUBSET matroid_set m /\
           FINITE u /\
           matroid_independent m u /\
           u SUBSET matroid_span m t
           ==> (exists t'.
                    t' SUBSET t /\
                    t' HAS_SIZE CARD u /\
                    matroid_span m (t DIFF t' UNION u) = matroid_span m t))
          ==> false [sufficient5] by ASM_REWRITE_TAC [NOT_IMP; HAS_SIZE], hyp, hyp2, hyp3, hyp4, hyp5, sufficient6;
        qed by MP_TAC
          (ISPECL
             [`m:A matroid`;
             `u:A->bool`;
             `t:A->bool`] MATROID_STEINITZ_EXCHANGE), hyp, hyp2, hyp3, hyp4, hyp5, sufficient5;
      end;
    qed by FIRST_ASSUM
      ((o)
         ((o) (X_CHOOSE_THEN `u:A->bool` STRIP_ASSUME_TAC)
            (REWRITE_RULE [HAS_SIZE])) (MATCH_MP CHOOSE_SUBSET_STRONG)), hyp, hyp2, sufficient4;
  end;
  ~(FINITE s ==> CARD t + 1 <= CARD s) [sufficient2] by DISCH_TAC, hyp, sufficient3;
  ~(FINITE s ==> ~(CARD s <= CARD t)) [sufficient] by REWRITE_TAC [ARITH_RULE `~(a <= b) <=> b + 1 <= a`], sufficient2;
qed by REWRITE_TAC [TAUT `p /\ q <=> ~(p ==> ~q)`], sufficient;
|miz}));;

let MATROID_EQ_SPANS_FINITE = Miz3_inline.prove
 (`!(m:A matroid) s t.
        matroid_independent m s /\ matroid_independent m t /\
        matroid_span m s = matroid_span m t
        ==> (FINITE s <=> FINITE t)`,
  ("@binding:Library/matroids.ml:652:4:MATROID_EQ_SPANS_FINITE:0", {miz|!(m:(A)matroid) s t. (matroid_independent m s /\
matroid_independent m t /\
matroid_span m s = matroid_span m t
==> (FINITE s <=> FINITE t)) by MESON_TAC
  [SUBSET_MATROID_SPAN;
  SUBSET_REFL;
  matroid_independent;
  MATROID_INDEPENDENT_CARD_LE_SPAN_FINITE];
|miz}));;

let MATROID_EQ_SPANS_SIZE = Miz3_inline.prove
 (`!(m:A matroid) s t n.
        matroid_independent m s /\ matroid_independent m t /\
        matroid_span m s = matroid_span m t
        ==> (s HAS_SIZE n <=> t HAS_SIZE n)`,
  ("@binding:Library/matroids.ml:660:4:MATROID_EQ_SPANS_SIZE:0", {miz|!(m:(A)matroid) s t n. (matroid_independent m s /\
matroid_independent m t /\
matroid_span m s = matroid_span m t
==> (s HAS_SIZE n <=> t HAS_SIZE n))
proof
  forall (m :(A)matroid) s t n.
      matroid_independent (m :(A)matroid) s /\
      matroid_independent (m :(A)matroid) t /\
      matroid_span (m :(A)matroid) s = matroid_span (m :(A)matroid) t
      ==> (FINITE s /\ CARD s = n <=> FINITE t /\ CARD t = n) [sufficient] by MESON_TAC
    [SUBSET_MATROID_SPAN;
    SUBSET_REFL;
    matroid_independent;
    MATROID_INDEPENDENT_CARD_LE_SPAN_FINITE;
    LE_ANTISYM];
qed by REWRITE_TAC [HAS_SIZE], sufficient;
|miz}));;

let MATROID_BASES_FINITE = Miz3_inline.prove
 (`!(m:A matroid) s t.
        matroid_basis m s /\ matroid_basis m t ==> (FINITE s <=> FINITE t)`,
  ("@binding:Library/matroids.ml:669:4:MATROID_BASES_FINITE:0", {miz|!(m:(A)matroid) s t. (matroid_basis m s /\ matroid_basis m t ==> (FINITE s <=> FINITE t)) by (REWRITE_TAC [matroid_basis; matroid_spanning] THEN MESON_TAC [MATROID_EQ_SPANS_FINITE]);
|miz}));;

let MATROID_BASES_SIZE = Miz3_inline.prove
 (`!(m:A matroid) s t n.
        matroid_basis m s /\ matroid_basis m t
        ==> (s HAS_SIZE n <=> t HAS_SIZE n)`,
  ("@binding:Library/matroids.ml:675:4:MATROID_BASES_SIZE:0", {miz|!(m:(A)matroid) s t n. (matroid_basis m s /\ matroid_basis m t
==> (s HAS_SIZE n <=> t HAS_SIZE n)) by (REWRITE_TAC [matroid_basis; matroid_spanning] THEN MESON_TAC [MATROID_EQ_SPANS_SIZE]);
|miz}));;

let MATROID_INDEPENDENT_CARD_LE_SPAN = Miz3_inline.prove
 (`!(m:A matroid) s t.
        t SUBSET matroid_set m /\
        matroid_independent m s /\ s SUBSET matroid_span m t
        ==> s <=_c t`,
  ("@binding:Library/matroids.ml:682:4:MATROID_INDEPENDENT_CARD_LE_SPAN:0", {miz|!(m:(A)matroid) s t. (t SUBSET matroid_set m /\
matroid_independent m s /\
s SUBSET matroid_span m t
==> s <=_c t)
proof
  let m be (A)matroid;
  let s t be A->bool;
  assume t SUBSET matroid_set m /\
  matroid_independent m s /\
  s SUBSET matroid_span m t [hyp];
  cases;
  suppose FINITE t [case_hyp];
  qed by ASM_MESON_TAC [MATROID_INDEPENDENT_CARD_LE_SPAN_FINITE; CARD_LE_CARD], hyp, case_hyp;
  suppose ~FINITE t [case_hyp2];
    now [sufficient]
      assume INFINITE t [hyp2];
      thus s <=_c t
      proof
        forall b.
            s SUBSET b /\
            b SUBSET s UNION t /\
            matroid_independent m b /\
            matroid_span m b = matroid_span m t
            ==> s <=_c t [sufficient3]
        proof
          let b be A->bool;
          assume s SUBSET b /\
          b SUBSET s UNION t /\
          matroid_independent m b /\
          matroid_span m b = matroid_span m t [hyp3];
          exists m.
              matroid_independent m b /\
              INFINITE t /\
              t SUBSET matroid_set m /\
              matroid_span m t = matroid_span m b [sufficient6] by ASM_MESON_TAC [], hyp, hyp2, hyp3;
          b <=_c t [sufficient5] by exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"!(m:A matroid) s t.\\n          matroid_independent m s /\\\\\\n          INFINITE t /\\\\ t SUBSET matroid_set m /\\\\\\n          matroid_span m t = matroid_span m s\\n          ==> s <=_c t\"),\n      (thenl_\n         (then_\n            (thenl_\n               (then_\n                  (then_\n                     (then_\n                        (then_\n                           (then_\n                              (thenl_\n                                 (then_ (REPEAT STRIP_TAC)\n                                    (SUBGOAL_THEN\n                                       (parse_term\n                                          \"!x:A. x IN t\\n            ==> ?k. FINITE k /\\\\ k SUBSET s /\\\\ x IN matroid_span m k\")\n                                       MP_TAC))\n                                 [then_\n                                    (then_ (REPEAT STRIP_TAC)\n                                       (MATCH_MP_TAC MATROID_SPAN_FINITARY))\n                                    (ASM_MESON_TAC\n                                       [MATROID_SPAN_SUPERSET;\n                                       matroid_independent;\n                                       SUBSET]);\n                                 REWRITE_TAC\n                                   [RIGHT_IMP_EXISTS_THM; SKOLEM_THM]])\n                              (DISCH_THEN\n                                 (X_CHOOSE_TAC (parse_term \"k:A->A->bool\"))))\n                           (MP_TAC\n                              (ISPECL\n                                 [parse_term \"m:A matroid\";\n                                 parse_term\n                                   \"UNIONS {(k:A->A->bool) x | x IN t}\";\n                                 parse_term \"s:A->bool\"]\n                                 MATROID_SPAN_PSUBSET_INDEPENDENT)))\n                        (ASM_REWRITE_TAC []))\n                     (MATCH_MP_TAC\n                        (SET_RULE\n                           (parse_term\n                              \"t SUBSET s /\\\\ (t SUBSET s ==> s' SUBSET t' /\\\\ (s SUBSET t ==> P))\\n      ==> (t PSUBSET s ==> t' PSUBSET s') ==> P\"))))\n                  CONJ_TAC)\n               [then_ (REWRITE_TAC [UNIONS_SUBSET; FORALL_IN_GSPEC])\n                  (ASM_MESON_TAC [MATROID_SPAN_SUPERSET; SUBSET]);\n               STRIP_TAC]) CONJ_TAC)\n         [then_\n            (then_\n               (then_\n                  (then_\n                     (then_\n                        (then_\n                           (then_\n                              (then_\n                                 (then_\n                                    (then_\n                                       (thenl_\n                                          (then_\n                                             (then_\n                                                (FIRST_X_ASSUM\n                                                   ((o) SUBST1_TAC SYM))\n                                                (MATCH_MP_TAC\n                                                   MATROID_SPAN_MINIMAL))\n                                             CONJ_TAC)\n                                          [ASM SET_TAC [matroid_independent];\n                                          ALL_TAC]) (REWRITE_TAC [SUBSET]))\n                                    (X_GEN_TAC (parse_term \"x:A\"))) DISCH_TAC)\n                              (FIRST_X_ASSUM\n                                 ((o) MP_TAC (SPEC (parse_term \"x:A\")))))\n                           (ASM_REWRITE_TAC [])) STRIP_TAC)\n                     (FIRST_X_ASSUM\n                        ((o) MATCH_MP_TAC\n                           (MATCH_MP\n                              (SET_RULE\n                                 (parse_term\n                                    \"x IN t ==> t SUBSET s ==> x IN s\"))))))\n                  (MATCH_MP_TAC MATROID_SPAN_MONO))\n               (RULE_ASSUM_TAC (REWRITE_RULE [matroid_independent])))\n            (ASM SET_TAC []);\n         then_\n           (then_\n              (then_\n                 (then_ (DISCH_THEN ((o) MP_TAC (MATCH_MP CARD_LE_SUBSET)))\n                    (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] CARD_LE_TRANS)))\n                 (MATCH_MP_TAC CARD_LE_UNIONS))\n              (ASM_SIMP_TAC [SIMPLE_IMAGE; CARD_LE_IMAGE; FORALL_IN_IMAGE]))\n           (ASM_SIMP_TAC [CARD_LE_FINITE_INFINITE])])) in\nMATCH_MP_TAC lemma", hyp, hyp2, hyp3, sufficient6;
          s <=_c b /\ b <=_c t [sufficient4] by ASM_SIMP_TAC [CARD_LE_SUBSET], hyp, hyp2, hyp3, sufficient5;
        qed by TRANS_TAC CARD_LE_TRANS `b:A->bool`, hyp, hyp2, hyp3, sufficient4;
        (matroid_independent m s /\
         t SUBSET matroid_set m /\
         s SUBSET matroid_span m t
         ==> (exists b.
                  s SUBSET b /\
                  b SUBSET s UNION t /\
                  matroid_independent m b /\
                  matroid_span m b = matroid_span m t))
        ==> s <=_c t [sufficient2] by ASM_REWRITE_TAC [LEFT_IMP_EXISTS_THM], hyp, hyp2, sufficient3;
      qed by MP_TAC
        (ISPECL
           [`m:A matroid`;
           `s:A->bool`;
           `t:A->bool`] MATROID_INTERMEDIATE_SPAN), hyp, hyp2, sufficient2;
    end;
  qed by RULE_ASSUM_TAC (REWRITE_RULE [GSYM INFINITE]), hyp, case_hyp2, sufficient;
end;
|miz}));;

let MATROID_INDEPENDENT_CARD_LE_SPANNING = Miz3_inline.prove
 (`!(m:A matroid) s t.
        matroid_independent m s /\ matroid_spanning m t
        ==> s <=_c t`,
  ("@binding:Library/matroids.ml:739:4:MATROID_INDEPENDENT_CARD_LE_SPANNING:0", {miz|!(m:(A)matroid) s t. (matroid_independent m s /\ matroid_spanning m t ==> s <=_c t)
proof
  forall (m :(A)matroid) s t.
      matroid_independent (m :(A)matroid) s /\
      t SUBSET matroid_set (m :(A)matroid) /\
      matroid_span (m :(A)matroid) t = matroid_set (m :(A)matroid)
      ==> s <=_c t [sufficient]
  proof
    let m be (A)matroid;
    let s t be A->bool;
    assume matroid_independent m s /\
    t SUBSET matroid_set m /\
    matroid_span m t = matroid_set m [hyp];
    exists m.
        t SUBSET matroid_set m /\
        matroid_independent m s /\
        s SUBSET matroid_span m t [sufficient2] by ASM_MESON_TAC [matroid_independent], hyp;
  qed by MATCH_MP_TAC MATROID_INDEPENDENT_CARD_LE_SPAN, sufficient2;
qed by REWRITE_TAC [matroid_spanning], sufficient;
|miz}));;

let MATROID_EQ_SPANS_CARD_EQ = Miz3_inline.prove
 (`!(m:A matroid) s t.
        matroid_independent m s /\ matroid_independent m t /\
        matroid_span m s = matroid_span m t
        ==> s =_c t`,
  ("@binding:Library/matroids.ml:747:4:MATROID_EQ_SPANS_CARD_EQ:0", {miz|!(m:(A)matroid) s t. (matroid_independent m s /\
matroid_independent m t /\
matroid_span m s = matroid_span m t
==> s =_c t)
proof
  let m be (A)matroid;
qed by (REWRITE_TAC [GSYM CARD_LE_ANTISYM] THEN MESON_TAC
  [MATROID_INDEPENDENT_CARD_LE_SPAN;
  matroid_independent;
  MATROID_SPAN_SUPERSET]);
|miz}));;

let MATROID_BASES_CARD_EQ = Miz3_inline.prove
 (`!(m:A matroid) s t.
        matroid_basis m s /\ matroid_basis m t ==> s =_c t`,
  ("@binding:Library/matroids.ml:756:4:MATROID_BASES_CARD_EQ:0", {miz|!(m:(A)matroid) s t. (matroid_basis m s /\ matroid_basis m t ==> s =_c t) by (REWRITE_TAC [matroid_basis; matroid_spanning] THEN MESON_TAC [MATROID_EQ_SPANS_CARD_EQ]);
|miz}));;

let MATROID_INDEPENDENT_SPANNING_FINITE = Miz3_inline.prove
 (`!(m:A matroid) s t.
        matroid_independent m s /\ matroid_spanning m t /\ FINITE t
        ==> FINITE s`,
  ("@binding:Library/matroids.ml:762:4:MATROID_INDEPENDENT_SPANNING_FINITE:0", {miz|!(m:(A)matroid) s t. (matroid_independent m s /\ matroid_spanning m t /\ FINITE t
==> FINITE s) by MESON_TAC [CARD_LE_FINITE; MATROID_INDEPENDENT_CARD_LE_SPANNING];
|miz}));;

let MATROID_DEPENDENT_FINITARY_MINIMAL = Miz3_inline.prove
 (`!(m:A matroid) s.
        matroid_dependent m s
        ==> ?t. FINITE t /\ t SUBSET s /\ matroid_dependent m t /\
                forall t'. t' PSUBSET t ==> matroid_independent m t'`,
  ("@binding:Library/matroids.ml:768:4:MATROID_DEPENDENT_FINITARY_MINIMAL:0", {miz|!(m:(A)matroid) s. (matroid_dependent m s
==> (exists t.
         FINITE t /\
         t SUBSET s /\
         matroid_dependent m t /\
         (forall t'. t' PSUBSET t ==> matroid_independent m t')))
proof
  let m be (A)matroid;
  let s be A->bool;
  assume matroid_dependent m s [hyp];
  now [sufficient3]
    let u be A->bool;
    assume s SUBSET matroid_set m [hyp2];
    assume FINITE u [hyp3];
    assume u SUBSET s [hyp4];
    assume matroid_dependent m u [hyp5];
    thus exists t.
        FINITE t /\
        t SUBSET s /\
        matroid_dependent m t /\
        (forall t'. t' PSUBSET t ==> matroid_independent m t')
    proof
      WF (\t1 t2. t1 PSUBSET t2 /\ t2 SUBSET u) [fact] by MATCH_MP WF_PSUBSET, hyp3;
      exists x. x SUBSET u /\ matroid_dependent m x [first] by ASM_MESON_TAC [SUBSET_REFL], hyp, hyp2, hyp3, hyp4, hyp5;
      (exists x.
           (x SUBSET u /\ matroid_dependent m x) /\
           (forall y.
                y PSUBSET x /\ x SUBSET u
                ==> ~(y SUBSET u /\ matroid_dependent m y)))
      ==> (exists t.
               FINITE t /\
               t SUBSET s /\
               matroid_dependent m t /\
               (forall t'. t' PSUBSET t ==> matroid_independent m t')) [second]
      proof
        forall t.
            (t SUBSET u /\ matroid_dependent m t) /\
            (forall y.
                 y PSUBSET t /\ t SUBSET u
                 ==> ~(y SUBSET u /\ matroid_dependent m y))
            ==> FINITE t /\
                t SUBSET s /\
                matroid_dependent m t /\
                (forall t'. t' PSUBSET t ==> matroid_independent m t') [sufficient8]
        proof
          let t be A->bool;
          assume (t SUBSET u /\ matroid_dependent m t) /\
          (forall y.
               y PSUBSET t /\ t SUBSET u
               ==> ~(y SUBSET u /\ matroid_dependent m y)) [hyp6];
          t SUBSET u [part] by MESON_TAC, hyp6;
          matroid_dependent m t [part2] by MESON_TAC, hyp6;
          forall y.
              y PSUBSET t /\ t SUBSET u
              ==> ~(y SUBSET u /\ matroid_dependent m y) [part3] by MESON_TAC, hyp6;
          now [sufficient10]
            let v be A->bool;
            thus v PSUBSET t ==> matroid_independent m v
            proof
              assume v PSUBSET t [hyp7];
              v PSUBSET t /\ t SUBSET u ==> ~(v SUBSET u /\ matroid_dependent m v) [fact2] by SPEC `v:A->bool`, part3;
              (v PSUBSET t /\ t SUBSET u ==> ~(v SUBSET u /\ matroid_dependent m v))
              ==> matroid_independent m v [sufficient11] by (REWRITE_TAC [matroid_dependent] THEN ASM SET_TAC []), hyp, hyp2, hyp3, hyp4, hyp5, part, part2, hyp7;
            qed by MATCH_MP_TAC, sufficient11, fact2;
          end;
          forall t'. t' PSUBSET t ==> matroid_independent m t' [sufficient9] by X_GEN_TAC `v:A->bool`, hyp, hyp2, hyp3, hyp4, hyp5, part, part2, part3, sufficient10;
        qed by REPEAT (thenl_ CONJ_TAC [ASM_MESON_TAC [FINITE_SUBSET; SUBSET]; ALL_TAC]), hyp, hyp2, hyp3, hyp4, hyp5, part, part2, part3, sufficient9;
      qed by MATCH_MP_TAC MONO_EXISTS, sufficient8;
      ((exists x. x SUBSET u /\ matroid_dependent m x)
       ==> (exists x.
                (x SUBSET u /\ matroid_dependent m x) /\
                (forall y.
                     y PSUBSET x /\ x SUBSET u
                     ==> ~(y SUBSET u /\ matroid_dependent m y))))
      ==> (exists t.
               FINITE t /\
               t SUBSET s /\
               matroid_dependent m t /\
               (forall t'. t' PSUBSET t ==> matroid_independent m t')) [sufficient7] by ANTS_TAC, hyp, hyp2, hyp3, hyp4, hyp5, first, second;
      ((exists x. (\s. s SUBSET u /\ matroid_dependent m s) x)
       ==> (exists x.
                (\s. s SUBSET u /\ matroid_dependent m s) x /\
                (forall y.
                     y PSUBSET x /\ x SUBSET u
                     ==> ~(\s. s SUBSET u /\ matroid_dependent m s) y)))
      ==> (exists t.
               FINITE t /\
               t SUBSET s /\
               matroid_dependent m t /\
               (forall t'. t' PSUBSET t ==> matroid_independent m t')) [sufficient6] by REWRITE_TAC [], sufficient7;
      (forall P.
           (exists x. P x)
           ==> (exists x.
                    P x /\ (forall y. y PSUBSET x /\ x SUBSET u ==> ~P y)))
      ==> (exists t.
               FINITE t /\
               t SUBSET s /\
               matroid_dependent m t /\
               (forall t'. t' PSUBSET t ==> matroid_independent m t')) [sufficient5] by DISCH_THEN
        ((o) MP_TAC
           (SPEC `\s:A->bool. s SUBSET u /\ matroid_dependent m s`)), hyp, hyp2, hyp3, hyp4, hyp5, sufficient6;
      WF (\t1 t2. t1 PSUBSET t2 /\ t2 SUBSET u)
      ==> (exists t.
               FINITE t /\
               t SUBSET s /\
               matroid_dependent m t /\
               (forall t'. t' PSUBSET t ==> matroid_independent m t')) [sufficient4] by REWRITE_TAC [WF], sufficient5;
    qed by MATCH_MP_TAC, sufficient4, fact;
  end;
  s SUBSET matroid_set m /\
  (exists t. FINITE t /\ t SUBSET s /\ matroid_dependent m t)
  ==> (exists t.
           FINITE t /\
           t SUBSET s /\
           matroid_dependent m t /\
           (forall t'. t' PSUBSET t ==> matroid_independent m t')) [sufficient2] by DISCH_THEN
    (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `u:A->bool` STRIP_ASSUME_TAC)), hyp, sufficient3;
  (matroid_dependent m s <=>
   s SUBSET matroid_set m /\
   (exists t. FINITE t /\ t SUBSET s /\ matroid_dependent m t))
  ==> (exists t.
           FINITE t /\
           t SUBSET s /\
           matroid_dependent m t /\
           (forall t'. t' PSUBSET t ==> matroid_independent m t')) [sufficient] by ASM_REWRITE_TAC [], hyp, sufficient2;
qed by MP_TAC
  (ISPECL [`m:A matroid`; `s:A->bool`]
     MATROID_DEPENDENT_FINITARY), hyp, sufficient;
|miz}));;

let MATROID_MINIMALLY_DEPENDENT = Miz3_inline.prove
 (`!(m:A matroid) s.
        (!t. t PSUBSET s ==> matroid_independent m t)
        ==> (matroid_dependent m s <=>
             ~(s = {}) /\ s SUBSET matroid_set m /\
             !a. a IN s ==> a IN matroid_span m (s DELETE a))`,
  ("@binding:Library/matroids.ml:788:4:MATROID_MINIMALLY_DEPENDENT:0", {miz|!(m:(A)matroid) s. ((forall t. t PSUBSET s ==> matroid_independent m t)
==> (matroid_dependent m s <=>
     ~(s = {}) /\
     s SUBSET matroid_set m /\
     (forall a. a IN s ==> a IN matroid_span m (s DELETE a))))
proof
  let m be (A)matroid;
  let s be A->bool;
  assume forall t. t PSUBSET s ==> matroid_independent m t [hyp];
  s SUBSET matroid_set m /\
  (exists x. x IN s /\ x IN matroid_span m (s DELETE x)) <=>
  ~(s = {}) /\
  s SUBSET matroid_set m /\
  (forall a. a IN s ==> a IN matroid_span m (s DELETE a)) [sufficient]
  proof
    cases;
    suppose s SUBSET matroid_set m [case_hyp];
      (exists x. x IN s /\ x IN matroid_span m (s DELETE x)) <=>
      ~(s = {}) /\ (forall a. a IN s ==> a IN matroid_span m (s DELETE a)) [sufficient2]
      proof
        cases;
        suppose s = {} [case_hyp2];
        qed by ASM_REWRITE_TAC [NOT_IN_EMPTY], case_hyp2;
        suppose ~(s = {}) [case_hyp3];
          (exists x. x IN s /\ x IN matroid_span m (s DELETE x))
          ==> (forall a. a IN s ==> a IN matroid_span m (s DELETE a)) [forward]
          proof
            now [sufficient4]
              let b be A;
              assume b IN s [hyp2];
              assume b IN matroid_span m (s DELETE b) [hyp3];
              thus forall a. a IN s ==> a IN matroid_span m (s DELETE a)
              proof
                let a be A;
                assume a IN s [hyp4];
                cases;
                suppose a = b [case_hyp4];
                qed by ASM_MESON_TAC [], hyp, case_hyp, case_hyp3, hyp2, hyp3, hyp4, case_hyp4;
                suppose ~(a = b) [case_hyp5];
                  s DELETE a PSUBSET s ==> matroid_independent m (s DELETE a) [fact] by SPEC `s DELETE (a:A)`, hyp;
                  ~(b IN matroid_span m (s DELETE a DELETE b))
                  ==> (s DIFF {a, b} SUBSET matroid_set m /\
                       a IN matroid_set m /\
                       ~(b IN matroid_span m (s DIFF {a, b}))
                       ==> a IN matroid_span m (s DELETE a))
                  ==> a IN matroid_span m (s DELETE a) [sufficient9] by (REWRITE_TAC [SET_RULE `s DELETE a DELETE b = s DIFF {a,b}`] THEN ASM SET_TAC []), case_hyp, case_hyp3, hyp2, hyp3, hyp4, case_hyp5;
                  (b IN s DELETE a ==> ~(b IN matroid_span m (s DELETE a DELETE b)))
                  ==> (s DIFF {a, b} SUBSET matroid_set m /\
                       a IN matroid_set m /\
                       b IN matroid_span m (a INSERT (s DIFF {a, b})) /\
                       ~(b IN matroid_span m (s DIFF {a, b}))
                       ==> a IN matroid_span m (b INSERT (s DIFF {a, b})))
                  ==> a IN matroid_span m (s DELETE a) [sufficient8] by ASM_SIMP_TAC
                    [IN_DELETE;
                    SET_RULE
                      `a IN s /\ b IN s /\ ~(a = b)
                      ==> a INSERT (s DIFF {a, b}) = s DELETE b /\
                          b INSERT  (s DIFF {a, b}) = s DELETE a`], case_hyp, case_hyp3, hyp2, hyp3, hyp4, case_hyp5, sufficient9;
                  s DELETE a SUBSET matroid_set m /\
                  (forall x.
                       x IN s DELETE a ==> ~(x IN matroid_span m (s DELETE a DELETE x)))
                  ==> (s DIFF {a, b} SUBSET matroid_set m /\
                       a IN matroid_set m /\
                       b IN matroid_span m (a INSERT (s DIFF {a, b})) /\
                       ~(b IN matroid_span m (s DIFF {a, b}))
                       ==> a IN matroid_span m (b INSERT (s DIFF {a, b})))
                  ==> a IN matroid_span m (s DELETE a) [sufficient7] by DISCH_THEN ((o) ((o) MP_TAC (SPEC `b:A`)) CONJUNCT2), case_hyp, case_hyp3, hyp2, hyp3, hyp4, case_hyp5, sufficient8;
                  (s DELETE a PSUBSET s ==> matroid_independent m (s DELETE a))
                  ==> (s DIFF {a, b} SUBSET matroid_set m /\
                       a IN matroid_set m /\
                       b IN matroid_span m (a INSERT (s DIFF {a, b})) /\
                       ~(b IN matroid_span m (s DIFF {a, b}))
                       ==> a IN matroid_span m (b INSERT (s DIFF {a, b})))
                  ==> a IN matroid_span m (s DELETE a) [sufficient6] by ASM_REWRITE_TAC
                    [matroid_independent;
                    SET_RULE `s DELETE a PSUBSET s <=> a IN s`], case_hyp, case_hyp3, hyp2, hyp3, hyp4, case_hyp5, sufficient7;
                  (s DIFF {a, b} SUBSET matroid_set m /\
                   a IN matroid_set m /\
                   b IN matroid_span m (a INSERT (s DIFF {a, b})) /\
                   ~(b IN matroid_span m (s DIFF {a, b}))
                   ==> a IN matroid_span m (b INSERT (s DIFF {a, b})))
                  ==> a IN matroid_span m (s DELETE a) [sufficient5] by MATCH_MP_TAC, sufficient6, fact;
                qed by MP_TAC
                  (ISPECL
                     [`m:A matroid`;
                     `s DIFF {a:A,b}`;
                     `a:A`;
                     `b:A`] MATROID_SPAN_EXCHANGE), hyp, case_hyp, case_hyp3, hyp2, hyp3, hyp4, case_hyp5, sufficient5;
              end;
            end;
          qed by DISCH_THEN (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC), hyp, case_hyp, case_hyp3, sufficient4;
          (forall a. a IN s ==> a IN matroid_span m (s DELETE a))
          ==> (exists x. x IN s /\ x IN matroid_span m (s DELETE x)) [backward] by ASM SET_TAC [], hyp, case_hyp, case_hyp3;
          (exists x. x IN s /\ x IN matroid_span m (s DELETE x)) <=>
          (forall a. a IN s ==> a IN matroid_span m (s DELETE a)) [sufficient3] by EQ_TAC, forward, backward;
        qed by ASM_REWRITE_TAC [NOT_IN_EMPTY], hyp, case_hyp, case_hyp3, sufficient3;
      end;
    qed by ASM_REWRITE_TAC [], hyp, case_hyp, sufficient2;
    suppose ~(s SUBSET matroid_set m) [case_hyp6];
    qed by ASM_REWRITE_TAC [], case_hyp6;
  end;
qed by REWRITE_TAC [MATROID_DEPENDENT], sufficient;
|miz}));;

let MATROID_MINIMALLY_DEPENDENT_SUBSET = Miz3_inline.prove
 (`!(m:A matroid) s.
        matroid_dependent m s
        ==> ?t. FINITE t /\ t SUBSET s /\
                matroid_dependent m t /\ ~(t = {}) /\
                !a. a IN t ==> a IN matroid_span m (t DELETE a)`,
  ("@binding:Library/matroids.ml:815:4:MATROID_MINIMALLY_DEPENDENT_SUBSET:0", {miz|!(m:(A)matroid) s. (matroid_dependent m s
==> (exists t.
         FINITE t /\
         t SUBSET s /\
         matroid_dependent m t /\
         ~(t = {}) /\
         (forall a. a IN t ==> a IN matroid_span m (t DELETE a))))
proof
  let m be (A)matroid;
  let s be A->bool;
  assume matroid_dependent m s [hyp];
  exists t.
      FINITE t /\
      t SUBSET s /\
      matroid_dependent m t /\
      (forall t'. t' PSUBSET t ==> matroid_independent m t') [fact] by MATCH_MP MATROID_DEPENDENT_FINITARY_MINIMAL, hyp;
  (exists t.
       FINITE t /\
       t SUBSET s /\
       matroid_dependent m t /\
       (forall t'. t' PSUBSET t ==> matroid_independent m t'))
  ==> (exists t.
           FINITE t /\
           t SUBSET s /\
           matroid_dependent m t /\
           ~(t = {}) /\
           (forall a. a IN t ==> a IN matroid_span m (t DELETE a))) [sufficient] by MESON_TAC [MATROID_MINIMALLY_DEPENDENT], hyp;
qed by MATCH_MP_TAC, sufficient, fact;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Subspaces, i.e. sets closed under the matroid span operation.             *)
(* ------------------------------------------------------------------------- *)

let matroid_subspace = new_definition
 `matroid_subspace (m:A matroid) s <=>
        s SUBSET matroid_set m /\ matroid_span m s = s`;;

let MATROID_SUBSPACE_IMP_SUBSET = Miz3_inline.prove
 (`!(m:A matroid) s. matroid_subspace m s ==> s SUBSET matroid_set m`,
  ("@binding:Library/matroids.ml:833:4:MATROID_SUBSPACE_IMP_SUBSET:0", {miz|!(m:(A)matroid) s. (matroid_subspace m s ==> s SUBSET matroid_set m) by SIMP_TAC [matroid_subspace];
|miz}));;

let MATROID_SUBSPACE_SET = Miz3_inline.prove
 (`!m:A matroid. matroid_subspace m (matroid_set m)`,
  ("@binding:Library/matroids.ml:837:4:MATROID_SUBSPACE_SET:0", {miz|!(m:(A)matroid). (matroid_subspace m (matroid_set m)) by REWRITE_TAC [matroid_subspace; SUBSET_REFL; MATROID_SPAN_SET];
|miz}));;

let MATROID_SUBSPACE_SPAN = Miz3_inline.prove
 (`!(m:A matroid) s.
        s SUBSET matroid_set m
        ==> matroid_subspace m (matroid_span m s)`,
  ("@binding:Library/matroids.ml:841:4:MATROID_SUBSPACE_SPAN:0", {miz|!(m:(A)matroid) s. (s SUBSET matroid_set m ==> matroid_subspace m (matroid_span m s)) by SIMP_TAC [matroid_subspace; MATROID_SPAN_SUBSET; MATROID_SPAN_SPAN];
|miz}));;

let MATROID_SUBSPACE = Miz3_inline.prove
 (`!(m:A matroid) s.
        matroid_subspace m s <=>
        s SUBSET matroid_set m /\ matroid_span m s SUBSET s`,
  ("@binding:Library/matroids.ml:847:4:MATROID_SUBSPACE:0", {miz|!(m:(A)matroid) s. (matroid_subspace m s <=>
s SUBSET matroid_set m /\ matroid_span m s SUBSET s) by (REWRITE_TAC [matroid_subspace; GSYM SUBSET_ANTISYM_EQ] THEN MESON_TAC [MATROID_SPAN_SUPERSET]);
|miz}));;

let MATROID_SUBSPACE_INTERS = Miz3_inline.prove
 (`!(m:A matroid) f.
        ~(f = {}) /\ (!s. s IN f ==> matroid_subspace m s)
        ==> matroid_subspace m (INTERS f)`,
  ("@binding:Library/matroids.ml:854:4:MATROID_SUBSPACE_INTERS:0", {miz|!(m:(A)matroid) f. (~(f = {}) /\ (forall s. s IN f ==> matroid_subspace m s)
==> matroid_subspace m (INTERS f))
proof
  let m be (A)matroid;
  let f be (A->bool)->bool;
  assume ~(f = {}) /\ (forall s. s IN f ==> matroid_subspace m s) [hyp];
  now [sufficient2]
    assume forall s. s IN f ==> s SUBSET matroid_set m /\ matroid_span m s = s [hyp2];
    thus INTERS f SUBSET matroid_set m /\
    (forall t. t IN f ==> matroid_span m (INTERS f) SUBSET t)
    proof
      thus INTERS f SUBSET matroid_set m by ASM SET_TAC [], hyp, hyp2;
      thus forall t. t IN f ==> matroid_span m (INTERS f) SUBSET t
      proof
        now [sufficient3]
          let s be A->bool;
          thus s IN f ==> matroid_span m (INTERS f) SUBSET s
          proof
            assume s IN f [hyp3];
            s IN f ==> s SUBSET matroid_set m /\ matroid_span m s = s [fact] by SPEC `s:A->bool`, hyp2;
            now [sufficient6]
              assume s SUBSET matroid_set m [hyp4];
              thus matroid_span m (INTERS f) SUBSET matroid_span m s
              proof
                INTERS f SUBSET s /\ s SUBSET matroid_set m [sufficient7] by ASM SET_TAC [], hyp, hyp3, hyp4;
              qed by MATCH_MP_TAC MATROID_SPAN_MONO, sufficient7;
            end;
            s SUBSET matroid_set m /\ matroid_span m s = s
            ==> matroid_span m (INTERS f) SUBSET s [sufficient5] by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ((o) SUBST1_TAC SYM)), hyp, hyp3, sufficient6;
            (s IN f ==> s SUBSET matroid_set m /\ matroid_span m s = s)
            ==> matroid_span m (INTERS f) SUBSET s [sufficient4] by ASM_REWRITE_TAC [], hyp, hyp3, sufficient5;
          qed by MATCH_MP_TAC, sufficient4, fact;
        end;
      qed by X_GEN_TAC `s:A->bool`, hyp, hyp2, sufficient3;
    end;
  end;
  INTERS f SUBSET matroid_set m /\
  (forall t. t IN f ==> matroid_span m (INTERS f) SUBSET t) [sufficient] by RULE_ASSUM_TAC (REWRITE_RULE [matroid_subspace]), hyp, sufficient2;
qed by REWRITE_TAC [MATROID_SUBSPACE; SUBSET_INTERS], sufficient;
|miz}));;

let MATROID_SUBSPACE_INTER = Miz3_inline.prove
 (`!(m:A matroid) s t.
        matroid_subspace m s /\ matroid_subspace m t
        ==> matroid_subspace m (s INTER t)`,
  ("@binding:Library/matroids.ml:865:4:MATROID_SUBSPACE_INTER:0", {miz|!(m:(A)matroid) s t. (matroid_subspace m s /\ matroid_subspace m t
==> matroid_subspace m (s INTER t))
proof
  let m be (A)matroid;
  let s t be A->bool;
  assume matroid_subspace m s /\ matroid_subspace m t [hyp];
  ~({s, t} = {}) /\ (forall s'. s' IN {s, t} ==> matroid_subspace m s') [sufficient2] by ASM SET_TAC [], hyp;
  matroid_subspace m (INTERS {s, t}) [sufficient] by MATCH_MP_TAC MATROID_SUBSPACE_INTERS, sufficient2;
qed by REWRITE_TAC [GSYM INTERS_2], sufficient;
|miz}));;

let MATROID_SPAN_INTER_SPANS = Miz3_inline.prove
 (`!(m:A matroid) s t.
        s SUBSET matroid_set m /\ t SUBSET matroid_set m
        ==> matroid_span m (matroid_span m s INTER matroid_span m t) =
            matroid_span m s INTER matroid_span m t`,
  ("@binding:Library/matroids.ml:872:4:MATROID_SPAN_INTER_SPANS:0", {miz|!(m:(A)matroid) s t. (s SUBSET matroid_set m /\ t SUBSET matroid_set m
==> matroid_span m (matroid_span m s INTER matroid_span m t) =
    matroid_span m s INTER matroid_span m t) by MESON_TAC
  [matroid_subspace;
  MATROID_SPAN_SPAN;
  MATROID_SPAN_SUBSET;
  MATROID_SUBSPACE_INTER];
|miz}));;

let MATROID_SUBSPACE_CHAIN = Miz3_inline.prove
 (`!(m:A matroid) c.
        ~(c = {}) /\
        (!s. s IN c ==> matroid_subspace m s) /\
        (!s t. s IN c /\ t IN c ==> s SUBSET t \/ t SUBSET s)
        ==> matroid_subspace m (UNIONS c)`,
  ("@binding:Library/matroids.ml:880:4:MATROID_SUBSPACE_CHAIN:0", {miz|!(m:(A)matroid) c. (~(c = {}) /\
(forall s. s IN c ==> matroid_subspace m s) /\
(forall s t. s IN c /\ t IN c ==> s SUBSET t \/ t SUBSET s)
==> matroid_subspace m (UNIONS c))
proof
  forall m (c :(A->bool)->bool).
      ~((c :(A->bool)->bool) = {}) /\
      (forall s.
           s IN (c :(A->bool)->bool)
           ==> s SUBSET matroid_set m /\ matroid_span m s = s) /\
      (forall s t.
           s IN (c :(A->bool)->bool) /\ t IN (c :(A->bool)->bool)
           ==> s SUBSET t \/ t SUBSET s)
      ==> UNIONS (c :(A->bool)->bool) SUBSET matroid_set m /\
          matroid_span m (UNIONS (c :(A->bool)->bool)) =
          UNIONS (c :(A->bool)->bool) [sufficient] by (ASM_SIMP_TAC [MATROID_SPAN_CHAIN] THEN SET_TAC []);
qed by REWRITE_TAC [matroid_subspace], sufficient;
|miz}));;

let MATROID_SPAN_SUBSPACE = Miz3_inline.prove
 (`!(m:A matroid) s b.
        b SUBSET s /\ s SUBSET matroid_span m b /\ matroid_subspace m s
        ==> matroid_span m b = s`,
  ("@binding:Library/matroids.ml:889:4:MATROID_SPAN_SUBSPACE:0", {miz|!(m:(A)matroid) s b. (b SUBSET s /\ s SUBSET matroid_span m b /\ matroid_subspace m s
==> matroid_span m b = s) by (SIMP_TAC [GSYM SUBSET_ANTISYM_EQ] THEN MESON_TAC [MATROID_SPAN_MINIMAL; matroid_subspace]);
|miz}));;

let MATROID_SPAN_EQ_SELF = Miz3_inline.prove
 (`!(m:A matroid) s.
        s SUBSET matroid_set m
        ==> (matroid_span m s = s <=> matroid_subspace m s)`,
  ("@binding:Library/matroids.ml:896:4:MATROID_SPAN_EQ_SELF:0", {miz|!(m:(A)matroid) s. (s SUBSET matroid_set m
==> (matroid_span m s = s <=> matroid_subspace m s)) by SIMP_TAC [matroid_subspace];
|miz}));;

let MATROID_SPAN_OF_SUBSPACE = Miz3_inline.prove
 (`!(m:A matroid) s.
        matroid_subspace m s ==> matroid_span m s = s`,
  ("@binding:Library/matroids.ml:902:4:MATROID_SPAN_OF_SUBSPACE:0", {miz|!(m:(A)matroid) s. (matroid_subspace m s ==> matroid_span m s = s) by SIMP_TAC [matroid_subspace];
|miz}));;

let MATROID_SPAN_SUBSET_SUBSPACE = Miz3_inline.prove
 (`!(m:A matroid) s t.
        s SUBSET t /\ matroid_subspace m t ==> matroid_span m s SUBSET t`,
  ("@binding:Library/matroids.ml:907:4:MATROID_SPAN_SUBSET_SUBSPACE:0", {miz|!(m:(A)matroid) s t. (s SUBSET t /\ matroid_subspace m t ==> matroid_span m s SUBSET t) by MESON_TAC [matroid_subspace; MATROID_SPAN_MONO];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Sub-matroids                                                              *)
(* ------------------------------------------------------------------------- *)

let submatroid = new_definition
 `submatroid (m:A matroid) s =
        matroid(matroid_span m (matroid_set m INTER s),matroid_span m)`;;

let SUBMATROID_GEN = Miz3_inline.prove
 (`(!m s:A->bool. matroid_set (submatroid m s) =
                  matroid_span m (matroid_set m INTER s)) /\
   (!m s:A->bool. matroid_span (submatroid m s) = matroid_span m)`,
  ("@binding:Library/matroids.ml:920:4:SUBMATROID_GEN:0", {miz|(forall (m :(A)matroid) s.
     matroid_set (submatroid (m :(A)matroid) s) =
     matroid_span (m :(A)matroid) (matroid_set (m :(A)matroid) INTER s)) /\
(forall (m :(A)matroid) s.
     matroid_span (submatroid (m :(A)matroid) s) =
     matroid_span (m :(A)matroid))
proof
  forall (m :(A)matroid) s.
      matroid_set (submatroid (m :(A)matroid) s) =
      matroid_span (m :(A)matroid) (matroid_set (m :(A)matroid) INTER s) /\
      matroid_span (submatroid (m :(A)matroid) s) =
      matroid_span (m :(A)matroid) [sufficient]
  proof
    let m be (A)matroid;
    let s be A->bool;
    now [branch]
      let s' be A->bool;
      assume matroid_span m (matroid_set m INTER s) SUBSET matroid_set m [hyp];
      assume s' SUBSET matroid_span m (matroid_set m INTER s) [hyp2];
      thus matroid_span m s' SUBSET matroid_span m (matroid_set m INTER s)
      proof
        matroid_set m INTER s SUBSET matroid_set m /\
        s' SUBSET matroid_span m (matroid_set m INTER s) [sufficient7] by ASM SET_TAC [], hyp, hyp2;
      qed by MATCH_MP_TAC MATROID_SPAN_MINIMAL, sufficient7;
    end;
    now [branch2]
      let s' be A->bool;
      assume matroid_span m (matroid_set m INTER s) SUBSET matroid_set m [hyp3];
      assume s' SUBSET matroid_span m (matroid_set m INTER s) [hyp4];
      thus s' SUBSET matroid_span m s'
      proof
        s' SUBSET matroid_set m [sufficient8] by ASM SET_TAC [], hyp3, hyp4;
      qed by MATCH_MP_TAC MATROID_SPAN_SUPERSET, sufficient8;
    end;
    now [branch3]
      let s' t be A->bool;
      assume matroid_span m (matroid_set m INTER s) SUBSET matroid_set m [hyp5];
      assume s' SUBSET t [hyp6];
      assume t SUBSET matroid_span m (matroid_set m INTER s) [hyp7];
      thus matroid_span m s' SUBSET matroid_span m t
      proof
        s' SUBSET t /\ t SUBSET matroid_set m [sufficient9] by ASM SET_TAC [], hyp5, hyp6, hyp7;
      qed by MATCH_MP_TAC MATROID_SPAN_MONO, sufficient9;
    end;
    now [branch4]
      let s' be A->bool;
      assume matroid_span m (matroid_set m INTER s) SUBSET matroid_set m [hyp8];
      assume s' SUBSET matroid_span m (matroid_set m INTER s) [hyp9];
      thus matroid_span m (matroid_span m s') = matroid_span m s'
      proof
        s' SUBSET matroid_set m [sufficient10] by ASM SET_TAC [], hyp8, hyp9;
      qed by MATCH_MP_TAC MATROID_SPAN_SPAN, sufficient10;
    end;
    now [branch5]
      let s' be A->bool;
      let x be A;
      assume matroid_span m (matroid_set m INTER s) SUBSET matroid_set m [hyp10];
      assume s' SUBSET matroid_span m (matroid_set m INTER s) [hyp11];
      assume x IN matroid_span m s' [hyp12];
      thus exists s''. FINITE s'' /\ s'' SUBSET s' /\ x IN matroid_span m s''
      proof
        s' SUBSET matroid_set m /\ x IN matroid_span m s' [sufficient11] by ASM SET_TAC [], hyp10, hyp11, hyp12;
      qed by MATCH_MP_TAC MATROID_SPAN_FINITARY, sufficient11;
    end;
    now [branch6]
      let x y be A;
      let s' be A->bool;
      assume matroid_span m (matroid_set m INTER s) SUBSET matroid_set m [hyp13];
      assume s' SUBSET matroid_span m (matroid_set m INTER s) [hyp14];
      assume x IN matroid_span m (matroid_set m INTER s) [hyp15];
      assume y IN matroid_span m (x INSERT s') [hyp16];
      assume ~(y IN matroid_span m s') [hyp17];
      thus x IN matroid_span m (y INSERT s')
      proof
        s' SUBSET matroid_set m /\
        x IN matroid_set m /\
        y IN matroid_span m (x INSERT s') /\
        ~(y IN matroid_span m s') [sufficient12] by ASM SET_TAC [], hyp13, hyp14, hyp15, hyp16, hyp17;
      qed by MATCH_MP_TAC MATROID_SPAN_EXCHANGE, sufficient12;
    end;
    matroid_span m (matroid_set m INTER s) SUBSET matroid_set m
    ==> (forall s'.
             s' SUBSET matroid_span m (matroid_set m INTER s)
             ==> matroid_span m s' SUBSET
                 matroid_span m (matroid_set m INTER s)) /\
        (forall s'.
             s' SUBSET matroid_span m (matroid_set m INTER s)
             ==> s' SUBSET matroid_span m s') /\
        (forall s' t.
             s' SUBSET t /\ t SUBSET matroid_span m (matroid_set m INTER s)
             ==> matroid_span m s' SUBSET matroid_span m t) /\
        (forall s'.
             s' SUBSET matroid_span m (matroid_set m INTER s)
             ==> matroid_span m (matroid_span m s') = matroid_span m s') /\
        (forall s' x.
             s' SUBSET matroid_span m (matroid_set m INTER s) /\
             x IN matroid_span m s'
             ==> (exists s''.
                      FINITE s'' /\
                      s'' SUBSET s' /\
                      x IN matroid_span m s'')) /\
        (forall s' x y.
             s' SUBSET matroid_span m (matroid_set m INTER s) /\
             x IN matroid_span m (matroid_set m INTER s) /\
             y IN matroid_span m (x INSERT s') /\
             ~(y IN matroid_span m s')
             ==> x IN matroid_span m (y INSERT s')) [sufficient6] by REPEAT STRIP_TAC, branch, branch2, branch3, branch4, branch5, branch6;
    (matroid_set m INTER s SUBSET matroid_set m
     ==> matroid_span m (matroid_set m INTER s) SUBSET matroid_set m)
    ==> (forall s'.
             s' SUBSET matroid_span m (matroid_set m INTER s)
             ==> matroid_span m s' SUBSET
                 matroid_span m (matroid_set m INTER s)) /\
        (forall s'.
             s' SUBSET matroid_span m (matroid_set m INTER s)
             ==> s' SUBSET matroid_span m s') /\
        (forall s' t.
             s' SUBSET t /\ t SUBSET matroid_span m (matroid_set m INTER s)
             ==> matroid_span m s' SUBSET matroid_span m t) /\
        (forall s'.
             s' SUBSET matroid_span m (matroid_set m INTER s)
             ==> matroid_span m (matroid_span m s') = matroid_span m s') /\
        (forall s' x.
             s' SUBSET matroid_span m (matroid_set m INTER s) /\
             x IN matroid_span m s'
             ==> (exists s''.
                      FINITE s'' /\
                      s'' SUBSET s' /\
                      x IN matroid_span m s'')) /\
        (forall s' x y.
             s' SUBSET matroid_span m (matroid_set m INTER s) /\
             x IN matroid_span m (matroid_set m INTER s) /\
             y IN matroid_span m (x INSERT s') /\
             ~(y IN matroid_span m s')
             ==> x IN matroid_span m (y INSERT s')) [sufficient5] by REWRITE_TAC [INTER_SUBSET], sufficient6;
    (forall s'.
         s' SUBSET matroid_span m (matroid_set m INTER s)
         ==> matroid_span m s' SUBSET
             matroid_span m (matroid_set m INTER s)) /\
    (forall s'.
         s' SUBSET matroid_span m (matroid_set m INTER s)
         ==> s' SUBSET matroid_span m s') /\
    (forall s' t.
         s' SUBSET t /\ t SUBSET matroid_span m (matroid_set m INTER s)
         ==> matroid_span m s' SUBSET matroid_span m t) /\
    (forall s'.
         s' SUBSET matroid_span m (matroid_set m INTER s)
         ==> matroid_span m (matroid_span m s') = matroid_span m s') /\
    (forall s' x.
         s' SUBSET matroid_span m (matroid_set m INTER s) /\
         x IN matroid_span m s'
         ==> (exists s''.
                  FINITE s'' /\ s'' SUBSET s' /\ x IN matroid_span m s'')) /\
    (forall s' x y.
         s' SUBSET matroid_span m (matroid_set m INTER s) /\
         x IN matroid_span m (matroid_set m INTER s) /\
         y IN matroid_span m (x INSERT s') /\
         ~(y IN matroid_span m s')
         ==> x IN matroid_span m (y INSERT s')) [sufficient4] by MP_TAC
      (ISPECL
         [`m:A matroid`; `matroid_set m INTER s:A->bool`]
         MATROID_SPAN_SUBSET), sufficient5;
    dest_matroid
    (matroid (matroid_span m (matroid_set m INTER s),matroid_span m)) =
    matroid_span m (matroid_set m INTER s),matroid_span m [sufficient3] by REWRITE_TAC [GSYM (CONJUNCT2 matroid_tybij)], sufficient4;
    (\m. FST (dest_matroid m)) (submatroid m s) =
    matroid_span m (matroid_set m INTER s) /\
    (\m. SND (dest_matroid m)) (submatroid m s) = matroid_span m [sufficient2] by REWRITE_TAC [GSYM PAIR_EQ; submatroid], sufficient3;
  qed by GEN_REWRITE_TAC ((o) ((o) BINOP_CONV LAND_CONV) ONCE_DEPTH_CONV)
    [matroid_set; matroid_span], sufficient2;
qed by REWRITE_TAC [AND_FORALL_THM], sufficient;
|miz}));;

let SUBMATROID = Miz3_inline.prove
 (`(!m s:A->bool.
        matroid_subspace m s ==> matroid_set (submatroid m s) = s) /\
   (!m s:A->bool. matroid_span (submatroid m s) = matroid_span m)`,
  ("@binding:Library/matroids.ml:940:4:SUBMATROID:0", {miz|(forall (m :(A)matroid) s.
     matroid_subspace (m :(A)matroid) s
     ==> matroid_set (submatroid (m :(A)matroid) s) = s) /\
(forall (m :(A)matroid) s.
     matroid_span (submatroid (m :(A)matroid) s) =
     matroid_span (m :(A)matroid)) by (REWRITE_TAC [SUBMATROID_GEN] THEN SIMP_TAC
  [matroid_subspace; SET_RULE `s SUBSET u ==> u INTER s = s`]);
|miz}));;

let SUBMATROID_SPAN = Miz3_inline.prove
 (`!m s:A->bool.
        s SUBSET matroid_set m
        ==> submatroid m (matroid_span m s) = submatroid m s`,
  ("@binding:Library/matroids.ml:947:4:SUBMATROID_SPAN:0", {miz|!(m:(A)matroid) s. (s SUBSET matroid_set m
==> submatroid m (matroid_span m s) = submatroid m s) by SIMP_TAC
  [submatroid;
  MATROID_SPAN_SPAN;
  MATROID_SPAN_SUBSET;
  SET_RULE `t SUBSET s ==> s INTER t = t`];
|miz}));;

let SUBMATROID_SUBSET = Miz3_inline.prove
 (`(!m s:A->bool.
        s SUBSET matroid_set m
        ==> matroid_set (submatroid m s) = matroid_span m s) /\
   (!m s:A->bool. matroid_span (submatroid m s) = matroid_span m)`,
  ("@binding:Library/matroids.ml:954:4:SUBMATROID_SUBSET:0", {miz|(forall m (s :A->bool).
     (s :A->bool) SUBSET matroid_set m
     ==> matroid_set (submatroid m (s :A->bool)) =
         matroid_span m (s :A->bool)) /\
(forall m (s :A->bool).
     matroid_span (submatroid m (s :A->bool)) = matroid_span m) by MESON_TAC [SUBMATROID_SPAN; SUBMATROID; MATROID_SUBSPACE_SPAN];
|miz}));;

let SUBMATROID_SET = Miz3_inline.prove
 (`!m:A matroid. submatroid m (matroid_set m) = m`,
  ("@binding:Library/matroids.ml:961:4:SUBMATROID_SET:0", {miz|!(m:(A)matroid). (submatroid m (matroid_set m) = m) by (REWRITE_TAC [submatroid; INTER_IDEMPOT; MATROID_SPAN_SET] THEN REWRITE_TAC [matroid_set; matroid_span; PAIR; CONJUNCT1 matroid_tybij]);
|miz}));;

let MATROID_INDEPENDENT_SUBMATROID = Miz3_inline.prove
 (`!(m:A matroid) s b.
        s SUBSET matroid_set m
        ==> (matroid_independent (submatroid m s) b <=>
             b SUBSET matroid_span m s /\ matroid_independent m b)`,
  ("@binding:Library/matroids.ml:966:4:MATROID_INDEPENDENT_SUBMATROID:0", {miz|!(m:(A)matroid) s b. (s SUBSET matroid_set m
==> (matroid_independent (submatroid m s) b <=>
     b SUBSET matroid_span m s /\ matroid_independent m b)) by (SIMP_TAC [matroid_independent; SUBMATROID_SUBSET] THEN MESON_TAC [MATROID_SPAN_SUBSET; SUBSET_TRANS]);
|miz}));;

let MATROID_SPANNING_SUBMATROID = Miz3_inline.prove
 (`!(m:A matroid) s b.
       s SUBSET matroid_set m
       ==> (matroid_spanning (submatroid m s) b <=>
            b SUBSET matroid_span m s /\ matroid_span m b = matroid_span m s)`,
  ("@binding:Library/matroids.ml:974:4:MATROID_SPANNING_SUBMATROID:0", {miz|!(m:(A)matroid) s b. (s SUBSET matroid_set m
==> (matroid_spanning (submatroid m s) b <=>
     b SUBSET matroid_span m s /\ matroid_span m b = matroid_span m s)) by SIMP_TAC [matroid_spanning; SUBMATROID_SUBSET];
|miz}));;

let MATROID_SPANNING_SUBMATROID_SELF = Miz3_inline.prove
 (`!(m:A matroid) s.
       s SUBSET matroid_set m ==> matroid_spanning (submatroid m s) s`,
  ("@binding:Library/matroids.ml:981:4:MATROID_SPANNING_SUBMATROID_SELF:0", {miz|!(m:(A)matroid) s. (s SUBSET matroid_set m ==> matroid_spanning (submatroid m s) s) by SIMP_TAC [MATROID_SPANNING_SUBMATROID; MATROID_SPAN_SUPERSET];
|miz}));;

let MATROID_BASIS_SUBMATROID = Miz3_inline.prove
 (`!(m:A matroid) s b.
       s SUBSET matroid_set m
       ==> (matroid_basis (submatroid m s) b <=>
            b SUBSET matroid_span m s /\
            matroid_independent m b /\
            matroid_span m b = matroid_span m s)`,
  ("@binding:Library/matroids.ml:986:4:MATROID_BASIS_SUBMATROID:0", {miz|!(m:(A)matroid) s b. (s SUBSET matroid_set m
==> (matroid_basis (submatroid m s) b <=>
     b SUBSET matroid_span m s /\
     matroid_independent m b /\
     matroid_span m b = matroid_span m s))
proof
  forall m (s :A->bool) b.
      (s :A->bool) SUBSET matroid_set m
      ==> (matroid_spanning (submatroid m (s :A->bool)) b /\
           matroid_independent (submatroid m (s :A->bool)) b <=>
           b SUBSET matroid_span m (s :A->bool) /\
           matroid_independent m b /\
           matroid_span m b = matroid_span m (s :A->bool)) [sufficient] by (SIMP_TAC [MATROID_INDEPENDENT_SUBMATROID; MATROID_SPANNING_SUBMATROID] THEN MESON_TAC []);
qed by REWRITE_TAC [matroid_basis], sufficient;
|miz}));;

let MATROID_SUBSET_CONTAINS_BASIS = Miz3_inline.prove
 (`!(m:A matroid) s.
        s SUBSET matroid_set m
        ==> ?b. b SUBSET s /\
                matroid_independent m b /\
                matroid_span m b = matroid_span m s`,
  ("@binding:Library/matroids.ml:997:4:MATROID_SUBSET_CONTAINS_BASIS:0", {miz|!(m:(A)matroid) s. (s SUBSET matroid_set m
==> (exists b.
         b SUBSET s /\
         matroid_independent m b /\
         matroid_span m b = matroid_span m s))
proof
  let m be (A)matroid;
  let s be A->bool;
  assume s SUBSET matroid_set m [hyp];
  matroid_spanning (submatroid m s) s [fact] by MATCH_MP MATROID_SPANNING_SUBMATROID_SELF, hyp;
  (exists b. b SUBSET s /\ matroid_basis (submatroid m s) b)
  ==> (exists b.
           b SUBSET s /\
           matroid_independent m b /\
           matroid_span m b = matroid_span m s) [sufficient2] by (ASM_SIMP_TAC [MATROID_BASIS_SUBMATROID] THEN MESON_TAC []), hyp;
  matroid_spanning (submatroid m s) s
  ==> (exists b.
           b SUBSET s /\
           matroid_independent m b /\
           matroid_span m b = matroid_span m s) [sufficient] by DISCH_THEN ((o) MP_TAC (MATCH_MP MATROID_SPANNING_CONTAINS_BASIS)), hyp, sufficient2;
qed by MATCH_MP_TAC, sufficient, fact;
|miz}));;

let MATROID_STEINITZ_EXCHANGE_FINITE = Miz3_inline.prove
 (`!(m:A matroid) s t.
        FINITE t /\ t SUBSET matroid_set m /\
        matroid_independent m s /\ s SUBSET matroid_span m t
        ==> ?t'. t' HAS_SIZE (CARD t) /\
                 s SUBSET t' /\
                 t' SUBSET (s UNION t) /\
                 matroid_span m t' = matroid_span m t`,
  ("@binding:Library/matroids.ml:1008:4:MATROID_STEINITZ_EXCHANGE_FINITE:0", {miz|!(m:(A)matroid) s t. (FINITE t /\
t SUBSET matroid_set m /\
matroid_independent m s /\
s SUBSET matroid_span m t
==> (exists t'.
         t' HAS_SIZE CARD t /\
         s SUBSET t' /\
         t' SUBSET s UNION t /\
         matroid_span m t' = matroid_span m t))
proof
  let m be (A)matroid;
  let s t be A->bool;
  assume FINITE t /\
  t SUBSET matroid_set m /\
  matroid_independent m s /\
  s SUBSET matroid_span m t [hyp];
  now [sufficient3]
    let b be A->bool;
    assume s SUBSET b [hyp2];
    assume b SUBSET s UNION t [hyp3];
    assume b SUBSET matroid_span m t [hyp4];
    assume matroid_span m b = matroid_span m t [hyp5];
    assume matroid_independent m b [hyp6];
    thus exists t'.
        t' HAS_SIZE CARD t /\
        s SUBSET t' /\
        t' SUBSET s UNION t /\
        matroid_span m t' = matroid_span m t
    proof
      FINITE b /\ CARD b <= CARD t [first] by ASM_MESON_TAC [MATROID_INDEPENDENT_CARD_LE_SPAN_FINITE], hyp, hyp2, hyp3, hyp4, hyp5, hyp6;
      (exists t'. b SUBSET t' /\ t' SUBSET s UNION t /\ t' HAS_SIZE CARD t)
      ==> (exists t'.
               t' HAS_SIZE CARD t /\
               s SUBSET t' /\
               t' SUBSET s UNION t /\
               matroid_span m t' = matroid_span m t) [second]
      proof
        now [sufficient7]
          let u be A->bool;
          thus b SUBSET u /\ u SUBSET s UNION t /\ u HAS_SIZE CARD t
          ==> u HAS_SIZE CARD t /\
              s SUBSET u /\
              u SUBSET s UNION t /\
              matroid_span m u = matroid_span m t
          proof
            assume b SUBSET u /\ u SUBSET s UNION t /\ u HAS_SIZE CARD t [hyp7];
            s SUBSET u /\ matroid_span m u = matroid_span m t [sufficient8]
            proof
              thus s SUBSET u by ASM SET_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7;
              thus matroid_span m u = matroid_span m t
              proof
                matroid_span m u SUBSET matroid_span m t /\
                matroid_span m t SUBSET matroid_span m u [sufficient9]
                proof
                  thus matroid_span m u SUBSET matroid_span m t
                  proof
                    u SUBSET s UNION t /\ s UNION t SUBSET matroid_set m [sufficient15] by ASM SET_TAC [MATROID_SPAN_SUBSET], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7;
                    matroid_span m u SUBSET matroid_span m (s UNION t) [sufficient14] by MATCH_MP_TAC MATROID_SPAN_MONO, sufficient15;
                    matroid_span m (s UNION t) = matroid_span m t
                    ==> matroid_span m u SUBSET matroid_span m t [sufficient13] by DISCH_THEN ((o) SUBST1_TAC SYM), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, sufficient14;
                    (s SUBSET matroid_set m /\ t SUBSET matroid_set m
                     ==> (matroid_span m (s UNION t) = matroid_span m t <=>
                          s SUBSET matroid_span m t))
                    ==> matroid_span m u SUBSET matroid_span m t [sufficient12] by ASM_SIMP_TAC [MATROID_INDEPENDENT_IMP_SUBSET], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, sufficient13;
                  qed by MP_TAC
                    (ISPECL
                       [`m:A matroid`;
                       `s:A->bool`;
                       `t:A->bool`] MATROID_SPAN_UNION_EQ), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, sufficient12;
                  thus matroid_span m t SUBSET matroid_span m u
                  proof
                    b SUBSET u /\ u SUBSET matroid_set m [sufficient11] by ASM SET_TAC [MATROID_SPAN_SUBSET], hyp, hyp2, hyp3, hyp4, hyp6, hyp7;
                    matroid_span m b SUBSET matroid_span m u [sufficient10] by MATCH_MP_TAC MATROID_SPAN_MONO, sufficient11;
                  qed by FIRST_X_ASSUM (fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, sufficient10;
                end;
              qed by MATCH_MP_TAC SUBSET_ANTISYM, sufficient9;
            end;
          qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, sufficient8;
        end;
        forall t'.
            b SUBSET t' /\ t' SUBSET s UNION t /\ t' HAS_SIZE CARD t
            ==> t' HAS_SIZE CARD t /\
                s SUBSET t' /\
                t' SUBSET s UNION t /\
                matroid_span m t' = matroid_span m t [sufficient6] by X_GEN_TAC `u:A->bool`, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient7;
      qed by MATCH_MP_TAC MONO_EXISTS, sufficient6;
      (FINITE b /\ CARD b <= CARD t
       ==> (exists t'.
                b SUBSET t' /\ t' SUBSET s UNION t /\ t' HAS_SIZE CARD t))
      ==> (exists t'.
               t' HAS_SIZE CARD t /\
               s SUBSET t' /\
               t' SUBSET s UNION t /\
               matroid_span m t' = matroid_span m t) [sufficient5] by ANTS_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, first, second;
      (b SUBSET s UNION t /\
       FINITE b /\
       CARD b <= CARD t /\
       (FINITE (s UNION t) ==> CARD t <= CARD (s UNION t))
       ==> (exists t'.
                b SUBSET t' /\ t' SUBSET s UNION t /\ t' HAS_SIZE CARD t))
      ==> (exists t'.
               t' HAS_SIZE CARD t /\
               s SUBSET t' /\
               t' SUBSET s UNION t /\
               matroid_span m t' = matroid_span m t) [sufficient4] by ASM_SIMP_TAC [CARD_SUBSET; SUBSET_UNION], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient5;
    qed by MP_TAC
      (SPECL
         [`CARD(t:A->bool)`;
         `b:A->bool`;
         `s UNION t:A->bool`] CHOOSE_SUBSET_BETWEEN), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient4;
  end;
  (exists b.
       s SUBSET b /\
       b SUBSET s UNION t /\
       (b SUBSET matroid_span m t /\ matroid_span m b = matroid_span m t) /\
       b SUBSET matroid_span m t /\
       matroid_independent m b)
  ==> (exists t'.
           t' HAS_SIZE CARD t /\
           s SUBSET t' /\
           t' SUBSET s UNION t /\
           matroid_span m t' = matroid_span m t) [sufficient2] by DISCH_THEN (X_CHOOSE_THEN `b:A->bool` STRIP_ASSUME_TAC), hyp, sufficient3;
  (matroid_independent (submatroid m t) s /\
   matroid_spanning (submatroid m t) t
   ==> (exists b.
            s SUBSET b /\
            b SUBSET s UNION t /\
            matroid_basis (submatroid m t) b))
  ==> (exists t'.
           t' HAS_SIZE CARD t /\
           s SUBSET t' /\
           t' SUBSET s UNION t /\
           matroid_span m t' = matroid_span m t) [sufficient] by ASM_SIMP_TAC
    [MATROID_INDEPENDENT_SUBMATROID;
    SUBMATROID;
    matroid_basis;
    MATROID_SPANNING_SUBMATROID;
    MATROID_SPAN_SUPERSET], hyp, sufficient2;
qed by MP_TAC
  (ISPECL
     [`submatroid m (t:A->bool)`;
     `s:A->bool`;
     `t:A->bool`] MATROID_INTERMEDIATE_BASIS), hyp, sufficient;
|miz}));;

let MATROID_STEINITZ_EXCHANGE_ALT = Miz3_inline.prove
 (`!(m:A matroid) s t.
        FINITE t /\ t SUBSET matroid_set m /\
        matroid_independent m s /\ s SUBSET matroid_span m t
        ==> ?t'. t' SUBSET t /\ CARD(t') + CARD s = CARD t /\
                 matroid_span m (s UNION t') = matroid_span m t`,
  ("@binding:Library/matroids.ml:1036:4:MATROID_STEINITZ_EXCHANGE_ALT:0", {miz|!m s (t :A->bool).
    FINITE (t :A->bool) /\
    (t :A->bool) SUBSET matroid_set m /\
    matroid_independent m s /\
    s SUBSET matroid_span m (t :A->bool)
    ==> (?t'.
             t' SUBSET (t :A->bool) /\
             CARD t' + CARD s = CARD (t :A->bool) /\
             matroid_span m (s UNION t') = matroid_span m (t :A->bool)) [1]
proof
  !(s :A->bool) t m.
      (s :A->bool) SUBSET matroid_span m t
      ==> matroid_independent m (s :A->bool)
      ==> t SUBSET matroid_set m
      ==> FINITE t
      ==> (?t'.
               t' SUBSET t /\
               CARD t' + CARD (s :A->bool) = CARD t /\
               matroid_span m ((s :A->bool) UNION t') =
               matroid_span m t) [2]
  proof
    let s t be A->bool;
    let m be (A)matroid;
    assume s SUBSET matroid_span m t [3];
    assume matroid_independent m s [4];
    assume t SUBSET matroid_set m [5];
    assume FINITE t [6];
    t SUBSET matroid_set m /\
    FINITE s /\
    matroid_independent m s /\
    s SUBSET matroid_span m t [7]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [MATROID_INDEPENDENT_CARD_LE_SPAN_FINITE]),6,5,4,3;
    !u.
    matroid_span m (t DIFF u UNION s) = matroid_span m t
    ==> u HAS_SIZE CARD s
    ==> u SUBSET t
    ==> (?t'.
       t' SUBSET t /\
       CARD t' + CARD s = CARD t /\
       matroid_span m (s UNION t') = matroid_span m t) [8]
    proof
      let u be A->bool;
      assume matroid_span m (t DIFF u UNION s) = matroid_span m t [9];
      assume u HAS_SIZE CARD s [10];
      assume u SUBSET t [11];
      matroid_span m (t DIFF u UNION s) = matroid_span m t
      ==> FINITE u /\ CARD u = CARD s
      ==> t DIFF u SUBSET t /\
          CARD (t DIFF u) + CARD s = CARD t /\
          matroid_span m (t DIFF u UNION s) = matroid_span m t [12]
      proof
        assume matroid_span m (t DIFF u UNION s) = matroid_span m t [13];
        assume FINITE u /\ CARD u = CARD s [14];
        CARD s <= CARD t [15]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [CARD_SUBSET]),6,5,4,3,11,14,13;
        CARD t - CARD s + CARD s = CARD t [16]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUB_ADD),6,5,4,3,11,14,13,15;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [SUBSET_DIFF; CARD_DIFF; FINITE_DIFF]),6,5,4,3,11,14,13,16;
      t DIFF u SUBSET t /\
      CARD (t DIFF u) + CARD s = CARD t /\
      matroid_span m (t DIFF u UNION s) = matroid_span m t [17]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [HAS_SIZE])),6,5,4,3,11,10,9,12;
      t DIFF u SUBSET t /\
      CARD (t DIFF u) + CARD s = CARD t /\
      matroid_span m (s UNION t DIFF u) = matroid_span m t [18]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [UNION_COMM]),6,5,4,3,11,10,9,17;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "t DIFF u:A->bool")),6,5,4,3,11,10,9,18;
    (?t'.
    t' SUBSET t /\
    t' HAS_SIZE CARD s /\
    matroid_span m (t DIFF t' UNION s) = matroid_span m t)
    ==> (?t'.
    t' SUBSET t /\
    CARD t' + CARD s = CARD t /\
    matroid_span m (s UNION t') = matroid_span m t) [19]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "u:A->bool") STRIP_ASSUME_TAC)),6,5,4,3,8;
    (t SUBSET matroid_set m /\
    FINITE s /\
    matroid_independent m s /\
    s SUBSET matroid_span m t
    ==> (?t'.
    t' SUBSET t /\
    t' HAS_SIZE CARD s /\
    matroid_span m (t DIFF t' UNION s) = matroid_span m t))
    ==> (?t'.
    t' SUBSET t /\
    CARD t' + CARD s = CARD t /\
    matroid_span m (s UNION t') = matroid_span m t) [20]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ANTS_TAC),6,5,4,3,7,19;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "m:(A)matroid";
     parse_term "s:A->bool";
     parse_term "t:A->bool"] MATROID_STEINITZ_EXCHANGE)),6,5,4,3,20;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Finite-dimensionality and dimension, both of whole matroid and a subset.  *)
(* ------------------------------------------------------------------------- *)

let matroid_finite_dimensional = define
 `matroid_finite_dimensional (m:A matroid) <=>
        ?b. FINITE b /\ matroid_spanning m b`;;

let matroid_dimension = define
 `matroid_dimension (m:A matroid) =
        @n. !b. matroid_basis m b ==> b HAS_SIZE n`;;

let matroid_finite_dim = define
 `matroid_finite_dim (m:A matroid) s <=>
        s SUBSET matroid_set m /\
        matroid_finite_dimensional(submatroid m s)`;;

let matroid_dim = define
 `matroid_dim (m:A matroid) s = matroid_dimension(submatroid m s)`;;

let MATROID_FINITE_DIM_IMP_SUBSET = Miz3_inline.prove
 (`!(m:A matroid) s. matroid_finite_dim m s ==> s SUBSET matroid_set m`,
  ("@binding:Library/matroids.ml:1073:4:MATROID_FINITE_DIM_IMP_SUBSET:0", {miz|!(m:(A)matroid) s. (matroid_finite_dim m s ==> s SUBSET matroid_set m) by SIMP_TAC [matroid_finite_dim];
|miz}));;

let MATROID_FINITE_DIM_SET = Miz3_inline.prove
 (`!(m:A matroid).
    matroid_finite_dim m (matroid_set m) = matroid_finite_dimensional m`,
  ("@binding:Library/matroids.ml:1077:4:MATROID_FINITE_DIM_SET:0", {miz|!(m:(A)matroid). (matroid_finite_dim m (matroid_set m) <=> matroid_finite_dimensional m) by REWRITE_TAC [matroid_finite_dim; SUBMATROID_SET; SUBSET_REFL];
|miz}));;

let MATROID_DIM_SET = Miz3_inline.prove
 (`!(m:A matroid).
      matroid_dim m (matroid_set m) = matroid_dimension m`,
  ("@binding:Library/matroids.ml:1082:4:MATROID_DIM_SET:0", {miz|!(m:(A)matroid). (matroid_dim m (matroid_set m) = matroid_dimension m) by REWRITE_TAC [matroid_dim; SUBMATROID_SET];
|miz}));;

let MATROID_FINITE_DIM_SPAN_EQ = Miz3_inline.prove
 (`!(m:A matroid) s.
        matroid_finite_dim m s <=>
        s SUBSET matroid_set m /\ matroid_finite_dim m (matroid_span m s)`,
  ("@binding:Library/matroids.ml:1087:4:MATROID_FINITE_DIM_SPAN_EQ:0", {miz|!(m:(A)matroid) s. (matroid_finite_dim m s <=>
s SUBSET matroid_set m /\ matroid_finite_dim m (matroid_span m s)) by (REWRITE_TAC [matroid_finite_dim] THEN MESON_TAC [SUBMATROID_SPAN; MATROID_SPAN_SUBSET]);
|miz}));;

let MATROID_FINITE_DIM_SPAN = Miz3_inline.prove
 (`!(m:A matroid) s.
        s SUBSET matroid_set m
        ==> (matroid_finite_dim m (matroid_span m s) <=>
             matroid_finite_dim m s)`,
  ("@binding:Library/matroids.ml:1094:4:MATROID_FINITE_DIM_SPAN:0", {miz|!(m:(A)matroid) s. (s SUBSET matroid_set m
==> (matroid_finite_dim m (matroid_span m s) <=>
     matroid_finite_dim m s)) by MESON_TAC [MATROID_FINITE_DIM_SPAN_EQ];
|miz}));;

let MATROID_DIM_SPAN = Miz3_inline.prove
 (`!(m:A matroid) s.
        s SUBSET matroid_set m
        ==> matroid_dim m (matroid_span m s) = matroid_dim m s`,
  ("@binding:Library/matroids.ml:1101:4:MATROID_DIM_SPAN:0", {miz|!(m:(A)matroid) s. (s SUBSET matroid_set m
==> matroid_dim m (matroid_span m s) = matroid_dim m s) by SIMP_TAC [matroid_dim; SUBMATROID_SPAN];
|miz}));;

let MATROID_FINITE_DIMENSIONAL = Miz3_inline.prove
 (`!(m:A matroid).
        matroid_finite_dimensional m <=>
        ?b. FINITE b /\
            b SUBSET matroid_set m /\
            matroid_set m SUBSET matroid_span m b`,
  ("@binding:Library/matroids.ml:1107:4:MATROID_FINITE_DIMENSIONAL:0", {miz|!(m:(A)matroid). (matroid_finite_dimensional m <=>
(exists b.
     FINITE b /\
     b SUBSET matroid_set m /\
     matroid_set m SUBSET matroid_span m b)) by (REWRITE_TAC [matroid_finite_dimensional; matroid_spanning] THEN MESON_TAC [MATROID_SPAN_EQ_SET]);
|miz}));;

let MATROID_FINITE_DIMENSIONAL_BASIS = Miz3_inline.prove
 (`!(m:A matroid).
        matroid_finite_dimensional m <=>
        ?b. FINITE b /\ matroid_basis m b`,
  ("@binding:Library/matroids.ml:1116:4:MATROID_FINITE_DIMENSIONAL_BASIS:0", {miz|!(m:(A)matroid). (matroid_finite_dimensional m <=>
(exists b. FINITE b /\ matroid_basis m b)) by (REWRITE_TAC [matroid_finite_dimensional] THEN MESON_TAC [MATROID_SPANNING_CONTAINS_BASIS; FINITE_SUBSET; matroid_basis]);
|miz}));;

let MATROID_FINITE_DIMENSIONAL_CONTAINS_BASIS = Miz3_inline.prove
 (`!(m:A matroid) s.
        matroid_finite_dimensional m /\ matroid_spanning m s
        ==> ?b. FINITE b /\ b SUBSET s /\ matroid_basis m b`,
  ("@binding:Library/matroids.ml:1124:4:MATROID_FINITE_DIMENSIONAL_CONTAINS_BASIS:0", {miz|!(m:(A)matroid) s. (matroid_finite_dimensional m /\ matroid_spanning m s
==> (exists b. FINITE b /\ b SUBSET s /\ matroid_basis m b))
proof
  let m be (A)matroid;
  let s be A->bool;
  assume matroid_finite_dimensional m /\ matroid_spanning m s [hyp];
  matroid_finite_dimensional m [part] by MESON_TAC, hyp;
  matroid_spanning m s [part2] by MESON_TAC, hyp;
  exists b. b SUBSET s /\ matroid_basis m b [fact] by MATCH_MP MATROID_SPANNING_CONTAINS_BASIS, part2;
  now [sufficient2]
    assume exists b. FINITE b /\ matroid_basis m b [hyp2];
    thus (exists b. b SUBSET s /\ matroid_basis m b)
    ==> (exists b. FINITE b /\ b SUBSET s /\ matroid_basis m b) by ASM_MESON_TAC [MATROID_BASES_FINITE], hyp2, part2;
  end;
  (exists b. b SUBSET s /\ matroid_basis m b)
  ==> (exists b. FINITE b /\ b SUBSET s /\ matroid_basis m b) [sufficient] by RULE_ASSUM_TAC (REWRITE_RULE [MATROID_FINITE_DIMENSIONAL_BASIS]), part, part2, sufficient2;
qed by MATCH_MP_TAC, sufficient, fact;
|miz}));;

let MATROID_FINITE_DIMENSIONAL_ANY = Miz3_inline.prove
 (`!(m:A matroid) b.
        matroid_basis m b
        ==> (matroid_finite_dimensional (m:A matroid) <=> FINITE b)`,
  ("@binding:Library/matroids.ml:1133:4:MATROID_FINITE_DIMENSIONAL_ANY:0", {miz|!(m:(A)matroid) b. (matroid_basis m b ==> (matroid_finite_dimensional m <=> FINITE b)) by MESON_TAC
  [MATROID_FINITE_DIMENSIONAL_BASIS;
  MATROID_BASES_FINITE;
  MATROID_BASIS_EXISTS];
|miz}));;

let [MATROID_FINITE_DIM; MATROID_FINITE_DIM_SUBSET; MATROID_FINITE_DIM_BASIS] =
    [(Miz3_inline.theorem "@binding:Library/matroids.ml:1140:5:MATROID_FINITE_DIM:0" {miz|!(m :(A)matroid) s.
    matroid_finite_dim (m :(A)matroid) s =
    (?b.
         FINITE b /\
         b SUBSET matroid_set (m :(A)matroid) /\
         s SUBSET matroid_span (m :(A)matroid) b) [1]
proof
  !(m :(A)matroid) s.
      matroid_finite_dim (m :(A)matroid) s =
      (?b.
           FINITE b /\
           b SUBSET matroid_set (m :(A)matroid) /\
           s SUBSET matroid_span (m :(A)matroid) b) /\
      matroid_finite_dim (m :(A)matroid) s =
      (s SUBSET matroid_set (m :(A)matroid) /\
       (?b.
            FINITE b /\
            b SUBSET s /\
            s SUBSET matroid_span (m :(A)matroid) b)) /\
      matroid_finite_dim (m :(A)matroid) s =
      (s SUBSET matroid_set (m :(A)matroid) /\
       (?b.
            FINITE b /\
            b SUBSET s /\
            matroid_independent (m :(A)matroid) b /\
            matroid_span (m :(A)matroid) b =
            matroid_span (m :(A)matroid) s)) [2]
  proof
    let m be (A)matroid;
    let s be A->bool;
    s SUBSET matroid_set m /\
    (?b.
    FINITE b /\
    b SUBSET s /\
    matroid_independent m b /\
    matroid_span m b = matroid_span m s)
    ==> s SUBSET matroid_set m /\
    (?b. FINITE b /\ b SUBSET s /\ s SUBSET matroid_span m b) [3]
      by ASM SET_TAC [MATROID_SPAN_SUPERSET];
    s SUBSET matroid_set m /\
    (?b. FINITE b /\ b SUBSET s /\ s SUBSET matroid_span m b)
    ==> (?b.
    FINITE b /\
    b SUBSET matroid_span m s /\
    matroid_span m b SUBSET matroid_span m s /\
    matroid_span m s SUBSET matroid_span m b) [4]
      from MESON_TAC [MATROID_SPAN_MINIMAL; MATROID_SPAN_SUPERSET; SUBSET_TRANS];
    s SUBSET matroid_set m /\
    (?b. FINITE b /\ b SUBSET s /\ s SUBSET matroid_span m b)
    ==> (?b.
    FINITE b /\
    b SUBSET matroid_span m s /\
    matroid_span m b = matroid_span m s) [5]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM SUBSET_ANTISYM_EQ]),4;
    s SUBSET matroid_set m /\
    (?b.
    FINITE b /\
    b SUBSET matroid_span m s /\
    matroid_span m b = matroid_span m s)
    ==> (?b. FINITE b /\ b SUBSET matroid_set m /\ s SUBSET matroid_span m b) [6]
      from MESON_TAC [SUBSET_MATROID_SPAN; MATROID_SPAN_SUBSET; SUBSET];
    !c.
    s SUBSET matroid_span m c
    ==> c SUBSET matroid_set m
    ==> FINITE c
    ==> s SUBSET matroid_set m /\
    (?b.
       FINITE b /\
       b SUBSET s /\
       matroid_independent m b /\
       matroid_span m b = matroid_span m s) [7]
    proof
      let c be A->bool;
      assume s SUBSET matroid_span m c [8];
      assume c SUBSET matroid_set m [9];
      assume FINITE c [10];
      s SUBSET matroid_set m [11]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM SET_TAC [MATROID_SPAN_SUBSET]),10,9,8;
      s SUBSET matroid_set m
      ==> (?b.
               FINITE b /\
               b SUBSET s /\
               matroid_independent m b /\
               matroid_span m b = matroid_span m s) [12]
      proof
        assume s SUBSET matroid_set m [13];
        !b.
            matroid_span m b = matroid_span m s
            ==> matroid_independent m b
            ==> b SUBSET s
            ==> FINITE b [14]
        proof
          let b be A->bool;
          assume matroid_span m b = matroid_span m s [15];
          assume matroid_independent m b [16];
          assume b SUBSET s [17];
          (FINITE c /\
           c SUBSET matroid_set m /\
           matroid_independent m b /\
           b SUBSET matroid_span m c
           ==> FINITE b /\ CARD b <= CARD c)
          ==> FINITE b [18]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC [MATROID_SPAN_SUBSET; MATROID_SPAN_SUPERSET]),10,9,8,13,17,16,15;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "m:A matroid";
     parse_term "b:A->bool";
     parse_term "c:A->bool"] MATROID_INDEPENDENT_CARD_LE_SPAN_FINITE)),10,9,8,13,17,16,15,18;
        !b.
            matroid_span m b = matroid_span m s
            ==> matroid_independent m b
            ==> b SUBSET s
            ==> b SUBSET s [19]
        proof
          let b be A->bool;
          assume matroid_span m b = matroid_span m s [20];
          assume matroid_independent m b [21];
          assume b SUBSET s [22];
        qed by ACCEPT_TAC,22;
        !b.
            matroid_span m b = matroid_span m s
            ==> matroid_independent m b
            ==> b SUBSET s
            ==> matroid_independent m b [23]
        proof
          let b be A->bool;
          assume matroid_span m b = matroid_span m s [24];
          assume matroid_independent m b [25];
          assume b SUBSET s [26];
        qed by ACCEPT_TAC,25;
        !b.
            matroid_span m b = matroid_span m s
            ==> matroid_independent m b
            ==> b SUBSET s
            ==> matroid_span m b = matroid_span m s [27]
        proof
          let b be A->bool;
          assume matroid_span m b = matroid_span m s [28];
          assume matroid_independent m b [29];
          assume b SUBSET s [30];
        qed by ACCEPT_TAC,28;
        !b.
            b SUBSET s /\
            matroid_independent m b /\
            matroid_span m b = matroid_span m s
            ==> FINITE b /\
                b SUBSET s /\
                matroid_independent m b /\
                matroid_span m b = matroid_span m s [31]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 4 (REPEAT STRIP_TAC),10,9,8,13,14,19,23,27;
        (?b.
             b SUBSET s /\
             matroid_independent m b /\
             matroid_span m b = matroid_span m s)
        ==> (?b.
                 FINITE b /\
                 b SUBSET s /\
                 matroid_independent m b /\
                 matroid_span m b = matroid_span m s) [32]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),10,9,8,13,31;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP MATROID_SUBSET_CONTAINS_BASIS))),10,9,8,13,32;
      s SUBSET matroid_set m /\
      (s SUBSET matroid_set m
       ==> (?b.
                FINITE b /\
                b SUBSET s /\
                matroid_independent m b /\
                matroid_span m b = matroid_span m s)) [33]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),10,9,8,11,12;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "p /\\ (p ==> q) ==> p /\\ q"))),10,9,8,33;
    (?b. FINITE b /\ b SUBSET matroid_set m /\ s SUBSET matroid_span m b)
    ==> s SUBSET matroid_set m /\
    (?b.
    FINITE b /\
    b SUBSET s /\
    matroid_independent m b /\
    matroid_span m b = matroid_span m s) [34]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "c:A->bool") STRIP_ASSUME_TAC)),7;
    (s SUBSET matroid_set m /\
    (?b. FINITE b /\ b SUBSET s /\ s SUBSET matroid_span m b)
    ==> (?b.
    FINITE b /\
    b SUBSET matroid_span m s /\
    matroid_span m b = matroid_span m s)) /\
    (s SUBSET matroid_set m /\
    (?b.
    FINITE b /\
    b SUBSET matroid_span m s /\
    matroid_span m b = matroid_span m s)
    ==> (?b. FINITE b /\ b SUBSET matroid_set m /\ s SUBSET matroid_span m b)) /\
    ((?b. FINITE b /\ b SUBSET matroid_set m /\ s SUBSET matroid_span m b)
    ==> s SUBSET matroid_set m /\
    (?b.
    FINITE b /\
    b SUBSET s /\
    matroid_independent m b /\
    matroid_span m b = matroid_span m s)) [35]
      by MIZ3_HOL_BRANCHES [] 3 (REPEAT CONJ_TAC),5,6,34;
    (s SUBSET matroid_set m /\
    (?b. FINITE b /\ b SUBSET s /\ s SUBSET matroid_span m b)
    ==> (?b.
    FINITE b /\
    b SUBSET matroid_span m s /\
    matroid_span m b = matroid_span m s)) /\
    (~(s SUBSET matroid_set m
    ==> ~(?b.
       FINITE b /\
       b SUBSET matroid_span m s /\
       matroid_span m b = matroid_span m s))
    ==> (?b. FINITE b /\ b SUBSET matroid_set m /\ s SUBSET matroid_span m b)) /\
    ((?b. FINITE b /\ b SUBSET matroid_set m /\ s SUBSET matroid_span m b)
    ==> s SUBSET matroid_set m /\
    (?b.
    FINITE b /\
    b SUBSET s /\
    matroid_independent m b /\
    matroid_span m b = matroid_span m s)) [36]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_IMP]),35;
    (s SUBSET matroid_set m /\
    (?b. FINITE b /\ b SUBSET s /\ s SUBSET matroid_span m b)
    ==> ~(s SUBSET matroid_set m
    ==> ~matroid_finite_dimensional (submatroid m s))) /\
    (~(s SUBSET matroid_set m ==> ~matroid_finite_dimensional (submatroid m s))
    ==> (?b. FINITE b /\ b SUBSET matroid_set m /\ s SUBSET matroid_span m b)) /\
    ((?b. FINITE b /\ b SUBSET matroid_set m /\ s SUBSET matroid_span m b)
    ==> s SUBSET matroid_set m /\
    (?b.
    FINITE b /\
    b SUBSET s /\
    matroid_independent m b /\
    matroid_span m b = matroid_span m s)) [37] by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [matroid_finite_dimensional;
  SUBMATROID_SUBSET;
  MATROID_SPANNING_SUBMATROID]),36;
    (s SUBSET matroid_set m /\
    (?b. FINITE b /\ b SUBSET s /\ s SUBSET matroid_span m b)
    ==> matroid_finite_dim m s) /\
    (matroid_finite_dim m s
    ==> (?b. FINITE b /\ b SUBSET matroid_set m /\ s SUBSET matroid_span m b)) /\
    ((?b. FINITE b /\ b SUBSET matroid_set m /\ s SUBSET matroid_span m b)
    ==> s SUBSET matroid_set m /\
    (?b.
    FINITE b /\
    b SUBSET s /\
    matroid_independent m b /\
    matroid_span m b = matroid_span m s)) [38] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [ONCE_REWRITE_RULE [TAUT (parse_term "p /\\ q <=> ~(p ==> ~q)")]
     matroid_finite_dim]),37;
    (s SUBSET matroid_set m /\
    (?b.
    FINITE b /\
    b SUBSET s /\
    matroid_independent m b /\
    matroid_span m b = matroid_span m s)
    ==> s SUBSET matroid_set m /\
    (?b. FINITE b /\ b SUBSET s /\ s SUBSET matroid_span m b)) /\
    (s SUBSET matroid_set m /\
    (?b. FINITE b /\ b SUBSET s /\ s SUBSET matroid_span m b)
    ==> matroid_finite_dim m s) /\
    (matroid_finite_dim m s
    ==> (?b. FINITE b /\ b SUBSET matroid_set m /\ s SUBSET matroid_span m b)) /\
    ((?b. FINITE b /\ b SUBSET matroid_set m /\ s SUBSET matroid_span m b)
    ==> s SUBSET matroid_set m /\
    (?b.
    FINITE b /\
    b SUBSET s /\
    matroid_independent m b /\
    matroid_span m b = matroid_span m s)) [39]
      by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),3,38;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term
        "(s ==> r) /\\ (r ==> p) /\\ (p ==> q) /\\ (q ==> s)\n    ==> (p <=> q) /\\ (p <=> r) /\\ (p <=> s)"))),39;
  (!(m :(A)matroid) s.
       matroid_finite_dim (m :(A)matroid) s =
       (?b.
            FINITE b /\
            b SUBSET matroid_set (m :(A)matroid) /\
            s SUBSET matroid_span (m :(A)matroid) b)) /\
  (!(m :(A)matroid) s.
       matroid_finite_dim (m :(A)matroid) s =
       (s SUBSET matroid_set (m :(A)matroid) /\
        (?b.
             FINITE b /\
             b SUBSET s /\
             s SUBSET matroid_span (m :(A)matroid) b))) /\
  (!(m :(A)matroid) s.
       matroid_finite_dim (m :(A)matroid) s =
       (s SUBSET matroid_set (m :(A)matroid) /\
        (?b.
             FINITE b /\
             b SUBSET s /\
             matroid_independent (m :(A)matroid) b /\
             matroid_span (m :(A)matroid) b =
             matroid_span (m :(A)matroid) s))) [40]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!(m:A matroid) s.\n        matroid_finite_dim m s <=>\n        ?b. FINITE b /\\ b SUBSET matroid_set m /\\ s SUBSET matroid_span m b) /\\\n   (!(m:A matroid) s.\n        matroid_finite_dim m s <=>\n        s SUBSET matroid_set m /\\\n        ?b. FINITE b /\\ b SUBSET s /\\ s SUBSET matroid_span m b) /\\\n   (!(m:A matroid) s.\n        matroid_finite_dim m s <=>\n        s SUBSET matroid_set m /\\\n        ?b. FINITE b /\\\n            b SUBSET s /\\\n            matroid_independent m b /\\\n            matroid_span m b = matroid_span m s)") (fun th -> ACCEPT_TAC (List.nth (CONJUNCTS th) 0))),40;
|miz});(Miz3_inline.theorem "@binding:Library/matroids.ml:1140:25:MATROID_FINITE_DIM_SUBSET:0" {miz|!(m :(A)matroid) s.
    matroid_finite_dim (m :(A)matroid) s =
    (s SUBSET matroid_set (m :(A)matroid) /\
     (?b.
          FINITE b /\
          b SUBSET s /\
          s SUBSET matroid_span (m :(A)matroid) b)) [1]
proof
  !(m :(A)matroid) s.
      matroid_finite_dim (m :(A)matroid) s =
      (?b.
           FINITE b /\
           b SUBSET matroid_set (m :(A)matroid) /\
           s SUBSET matroid_span (m :(A)matroid) b) /\
      matroid_finite_dim (m :(A)matroid) s =
      (s SUBSET matroid_set (m :(A)matroid) /\
       (?b.
            FINITE b /\
            b SUBSET s /\
            s SUBSET matroid_span (m :(A)matroid) b)) /\
      matroid_finite_dim (m :(A)matroid) s =
      (s SUBSET matroid_set (m :(A)matroid) /\
       (?b.
            FINITE b /\
            b SUBSET s /\
            matroid_independent (m :(A)matroid) b /\
            matroid_span (m :(A)matroid) b =
            matroid_span (m :(A)matroid) s)) [2]
  proof
    let m be (A)matroid;
    let s be A->bool;
    s SUBSET matroid_set m /\
    (?b.
    FINITE b /\
    b SUBSET s /\
    matroid_independent m b /\
    matroid_span m b = matroid_span m s)
    ==> s SUBSET matroid_set m /\
    (?b. FINITE b /\ b SUBSET s /\ s SUBSET matroid_span m b) [3]
      by ASM SET_TAC [MATROID_SPAN_SUPERSET];
    s SUBSET matroid_set m /\
    (?b. FINITE b /\ b SUBSET s /\ s SUBSET matroid_span m b)
    ==> (?b.
    FINITE b /\
    b SUBSET matroid_span m s /\
    matroid_span m b SUBSET matroid_span m s /\
    matroid_span m s SUBSET matroid_span m b) [4]
      from MESON_TAC [MATROID_SPAN_MINIMAL; MATROID_SPAN_SUPERSET; SUBSET_TRANS];
    s SUBSET matroid_set m /\
    (?b. FINITE b /\ b SUBSET s /\ s SUBSET matroid_span m b)
    ==> (?b.
    FINITE b /\
    b SUBSET matroid_span m s /\
    matroid_span m b = matroid_span m s) [5]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM SUBSET_ANTISYM_EQ]),4;
    s SUBSET matroid_set m /\
    (?b.
    FINITE b /\
    b SUBSET matroid_span m s /\
    matroid_span m b = matroid_span m s)
    ==> (?b. FINITE b /\ b SUBSET matroid_set m /\ s SUBSET matroid_span m b) [6]
      from MESON_TAC [SUBSET_MATROID_SPAN; MATROID_SPAN_SUBSET; SUBSET];
    !c.
    s SUBSET matroid_span m c
    ==> c SUBSET matroid_set m
    ==> FINITE c
    ==> s SUBSET matroid_set m /\
    (?b.
       FINITE b /\
       b SUBSET s /\
       matroid_independent m b /\
       matroid_span m b = matroid_span m s) [7]
    proof
      let c be A->bool;
      assume s SUBSET matroid_span m c [8];
      assume c SUBSET matroid_set m [9];
      assume FINITE c [10];
      s SUBSET matroid_set m [11]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM SET_TAC [MATROID_SPAN_SUBSET]),10,9,8;
      s SUBSET matroid_set m
      ==> (?b.
               FINITE b /\
               b SUBSET s /\
               matroid_independent m b /\
               matroid_span m b = matroid_span m s) [12]
      proof
        assume s SUBSET matroid_set m [13];
        !b.
            matroid_span m b = matroid_span m s
            ==> matroid_independent m b
            ==> b SUBSET s
            ==> FINITE b [14]
        proof
          let b be A->bool;
          assume matroid_span m b = matroid_span m s [15];
          assume matroid_independent m b [16];
          assume b SUBSET s [17];
          (FINITE c /\
           c SUBSET matroid_set m /\
           matroid_independent m b /\
           b SUBSET matroid_span m c
           ==> FINITE b /\ CARD b <= CARD c)
          ==> FINITE b [18]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC [MATROID_SPAN_SUBSET; MATROID_SPAN_SUPERSET]),10,9,8,13,17,16,15;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "m:A matroid";
     parse_term "b:A->bool";
     parse_term "c:A->bool"] MATROID_INDEPENDENT_CARD_LE_SPAN_FINITE)),10,9,8,13,17,16,15,18;
        !b.
            matroid_span m b = matroid_span m s
            ==> matroid_independent m b
            ==> b SUBSET s
            ==> b SUBSET s [19]
        proof
          let b be A->bool;
          assume matroid_span m b = matroid_span m s [20];
          assume matroid_independent m b [21];
          assume b SUBSET s [22];
        qed by ACCEPT_TAC,22;
        !b.
            matroid_span m b = matroid_span m s
            ==> matroid_independent m b
            ==> b SUBSET s
            ==> matroid_independent m b [23]
        proof
          let b be A->bool;
          assume matroid_span m b = matroid_span m s [24];
          assume matroid_independent m b [25];
          assume b SUBSET s [26];
        qed by ACCEPT_TAC,25;
        !b.
            matroid_span m b = matroid_span m s
            ==> matroid_independent m b
            ==> b SUBSET s
            ==> matroid_span m b = matroid_span m s [27]
        proof
          let b be A->bool;
          assume matroid_span m b = matroid_span m s [28];
          assume matroid_independent m b [29];
          assume b SUBSET s [30];
        qed by ACCEPT_TAC,28;
        !b.
            b SUBSET s /\
            matroid_independent m b /\
            matroid_span m b = matroid_span m s
            ==> FINITE b /\
                b SUBSET s /\
                matroid_independent m b /\
                matroid_span m b = matroid_span m s [31]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 4 (REPEAT STRIP_TAC),10,9,8,13,14,19,23,27;
        (?b.
             b SUBSET s /\
             matroid_independent m b /\
             matroid_span m b = matroid_span m s)
        ==> (?b.
                 FINITE b /\
                 b SUBSET s /\
                 matroid_independent m b /\
                 matroid_span m b = matroid_span m s) [32]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),10,9,8,13,31;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP MATROID_SUBSET_CONTAINS_BASIS))),10,9,8,13,32;
      s SUBSET matroid_set m /\
      (s SUBSET matroid_set m
       ==> (?b.
                FINITE b /\
                b SUBSET s /\
                matroid_independent m b /\
                matroid_span m b = matroid_span m s)) [33]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),10,9,8,11,12;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "p /\\ (p ==> q) ==> p /\\ q"))),10,9,8,33;
    (?b. FINITE b /\ b SUBSET matroid_set m /\ s SUBSET matroid_span m b)
    ==> s SUBSET matroid_set m /\
    (?b.
    FINITE b /\
    b SUBSET s /\
    matroid_independent m b /\
    matroid_span m b = matroid_span m s) [34]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "c:A->bool") STRIP_ASSUME_TAC)),7;
    (s SUBSET matroid_set m /\
    (?b. FINITE b /\ b SUBSET s /\ s SUBSET matroid_span m b)
    ==> (?b.
    FINITE b /\
    b SUBSET matroid_span m s /\
    matroid_span m b = matroid_span m s)) /\
    (s SUBSET matroid_set m /\
    (?b.
    FINITE b /\
    b SUBSET matroid_span m s /\
    matroid_span m b = matroid_span m s)
    ==> (?b. FINITE b /\ b SUBSET matroid_set m /\ s SUBSET matroid_span m b)) /\
    ((?b. FINITE b /\ b SUBSET matroid_set m /\ s SUBSET matroid_span m b)
    ==> s SUBSET matroid_set m /\
    (?b.
    FINITE b /\
    b SUBSET s /\
    matroid_independent m b /\
    matroid_span m b = matroid_span m s)) [35]
      by MIZ3_HOL_BRANCHES [] 3 (REPEAT CONJ_TAC),5,6,34;
    (s SUBSET matroid_set m /\
    (?b. FINITE b /\ b SUBSET s /\ s SUBSET matroid_span m b)
    ==> (?b.
    FINITE b /\
    b SUBSET matroid_span m s /\
    matroid_span m b = matroid_span m s)) /\
    (~(s SUBSET matroid_set m
    ==> ~(?b.
       FINITE b /\
       b SUBSET matroid_span m s /\
       matroid_span m b = matroid_span m s))
    ==> (?b. FINITE b /\ b SUBSET matroid_set m /\ s SUBSET matroid_span m b)) /\
    ((?b. FINITE b /\ b SUBSET matroid_set m /\ s SUBSET matroid_span m b)
    ==> s SUBSET matroid_set m /\
    (?b.
    FINITE b /\
    b SUBSET s /\
    matroid_independent m b /\
    matroid_span m b = matroid_span m s)) [36]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_IMP]),35;
    (s SUBSET matroid_set m /\
    (?b. FINITE b /\ b SUBSET s /\ s SUBSET matroid_span m b)
    ==> ~(s SUBSET matroid_set m
    ==> ~matroid_finite_dimensional (submatroid m s))) /\
    (~(s SUBSET matroid_set m ==> ~matroid_finite_dimensional (submatroid m s))
    ==> (?b. FINITE b /\ b SUBSET matroid_set m /\ s SUBSET matroid_span m b)) /\
    ((?b. FINITE b /\ b SUBSET matroid_set m /\ s SUBSET matroid_span m b)
    ==> s SUBSET matroid_set m /\
    (?b.
    FINITE b /\
    b SUBSET s /\
    matroid_independent m b /\
    matroid_span m b = matroid_span m s)) [37] by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [matroid_finite_dimensional;
  SUBMATROID_SUBSET;
  MATROID_SPANNING_SUBMATROID]),36;
    (s SUBSET matroid_set m /\
    (?b. FINITE b /\ b SUBSET s /\ s SUBSET matroid_span m b)
    ==> matroid_finite_dim m s) /\
    (matroid_finite_dim m s
    ==> (?b. FINITE b /\ b SUBSET matroid_set m /\ s SUBSET matroid_span m b)) /\
    ((?b. FINITE b /\ b SUBSET matroid_set m /\ s SUBSET matroid_span m b)
    ==> s SUBSET matroid_set m /\
    (?b.
    FINITE b /\
    b SUBSET s /\
    matroid_independent m b /\
    matroid_span m b = matroid_span m s)) [38] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [ONCE_REWRITE_RULE [TAUT (parse_term "p /\\ q <=> ~(p ==> ~q)")]
     matroid_finite_dim]),37;
    (s SUBSET matroid_set m /\
    (?b.
    FINITE b /\
    b SUBSET s /\
    matroid_independent m b /\
    matroid_span m b = matroid_span m s)
    ==> s SUBSET matroid_set m /\
    (?b. FINITE b /\ b SUBSET s /\ s SUBSET matroid_span m b)) /\
    (s SUBSET matroid_set m /\
    (?b. FINITE b /\ b SUBSET s /\ s SUBSET matroid_span m b)
    ==> matroid_finite_dim m s) /\
    (matroid_finite_dim m s
    ==> (?b. FINITE b /\ b SUBSET matroid_set m /\ s SUBSET matroid_span m b)) /\
    ((?b. FINITE b /\ b SUBSET matroid_set m /\ s SUBSET matroid_span m b)
    ==> s SUBSET matroid_set m /\
    (?b.
    FINITE b /\
    b SUBSET s /\
    matroid_independent m b /\
    matroid_span m b = matroid_span m s)) [39]
      by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),3,38;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term
        "(s ==> r) /\\ (r ==> p) /\\ (p ==> q) /\\ (q ==> s)\n    ==> (p <=> q) /\\ (p <=> r) /\\ (p <=> s)"))),39;
  (!(m :(A)matroid) s.
       matroid_finite_dim (m :(A)matroid) s =
       (?b.
            FINITE b /\
            b SUBSET matroid_set (m :(A)matroid) /\
            s SUBSET matroid_span (m :(A)matroid) b)) /\
  (!(m :(A)matroid) s.
       matroid_finite_dim (m :(A)matroid) s =
       (s SUBSET matroid_set (m :(A)matroid) /\
        (?b.
             FINITE b /\
             b SUBSET s /\
             s SUBSET matroid_span (m :(A)matroid) b))) /\
  (!(m :(A)matroid) s.
       matroid_finite_dim (m :(A)matroid) s =
       (s SUBSET matroid_set (m :(A)matroid) /\
        (?b.
             FINITE b /\
             b SUBSET s /\
             matroid_independent (m :(A)matroid) b /\
             matroid_span (m :(A)matroid) b =
             matroid_span (m :(A)matroid) s))) [40]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!(m:A matroid) s.\n        matroid_finite_dim m s <=>\n        ?b. FINITE b /\\ b SUBSET matroid_set m /\\ s SUBSET matroid_span m b) /\\\n   (!(m:A matroid) s.\n        matroid_finite_dim m s <=>\n        s SUBSET matroid_set m /\\\n        ?b. FINITE b /\\ b SUBSET s /\\ s SUBSET matroid_span m b) /\\\n   (!(m:A matroid) s.\n        matroid_finite_dim m s <=>\n        s SUBSET matroid_set m /\\\n        ?b. FINITE b /\\\n            b SUBSET s /\\\n            matroid_independent m b /\\\n            matroid_span m b = matroid_span m s)") (fun th -> ACCEPT_TAC (List.nth (CONJUNCTS th) 1))),40;
|miz});(Miz3_inline.theorem "@binding:Library/matroids.ml:1140:52:MATROID_FINITE_DIM_BASIS:0" {miz|!(m :(A)matroid) s.
    matroid_finite_dim (m :(A)matroid) s =
    (s SUBSET matroid_set (m :(A)matroid) /\
     (?b.
          FINITE b /\
          b SUBSET s /\
          matroid_independent (m :(A)matroid) b /\
          matroid_span (m :(A)matroid) b =
          matroid_span (m :(A)matroid) s)) [1]
proof
  !(m :(A)matroid) s.
      matroid_finite_dim (m :(A)matroid) s =
      (?b.
           FINITE b /\
           b SUBSET matroid_set (m :(A)matroid) /\
           s SUBSET matroid_span (m :(A)matroid) b) /\
      matroid_finite_dim (m :(A)matroid) s =
      (s SUBSET matroid_set (m :(A)matroid) /\
       (?b.
            FINITE b /\
            b SUBSET s /\
            s SUBSET matroid_span (m :(A)matroid) b)) /\
      matroid_finite_dim (m :(A)matroid) s =
      (s SUBSET matroid_set (m :(A)matroid) /\
       (?b.
            FINITE b /\
            b SUBSET s /\
            matroid_independent (m :(A)matroid) b /\
            matroid_span (m :(A)matroid) b =
            matroid_span (m :(A)matroid) s)) [2]
  proof
    let m be (A)matroid;
    let s be A->bool;
    s SUBSET matroid_set m /\
    (?b.
    FINITE b /\
    b SUBSET s /\
    matroid_independent m b /\
    matroid_span m b = matroid_span m s)
    ==> s SUBSET matroid_set m /\
    (?b. FINITE b /\ b SUBSET s /\ s SUBSET matroid_span m b) [3]
      by ASM SET_TAC [MATROID_SPAN_SUPERSET];
    s SUBSET matroid_set m /\
    (?b. FINITE b /\ b SUBSET s /\ s SUBSET matroid_span m b)
    ==> (?b.
    FINITE b /\
    b SUBSET matroid_span m s /\
    matroid_span m b SUBSET matroid_span m s /\
    matroid_span m s SUBSET matroid_span m b) [4]
      from MESON_TAC [MATROID_SPAN_MINIMAL; MATROID_SPAN_SUPERSET; SUBSET_TRANS];
    s SUBSET matroid_set m /\
    (?b. FINITE b /\ b SUBSET s /\ s SUBSET matroid_span m b)
    ==> (?b.
    FINITE b /\
    b SUBSET matroid_span m s /\
    matroid_span m b = matroid_span m s) [5]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM SUBSET_ANTISYM_EQ]),4;
    s SUBSET matroid_set m /\
    (?b.
    FINITE b /\
    b SUBSET matroid_span m s /\
    matroid_span m b = matroid_span m s)
    ==> (?b. FINITE b /\ b SUBSET matroid_set m /\ s SUBSET matroid_span m b) [6]
      from MESON_TAC [SUBSET_MATROID_SPAN; MATROID_SPAN_SUBSET; SUBSET];
    !c.
    s SUBSET matroid_span m c
    ==> c SUBSET matroid_set m
    ==> FINITE c
    ==> s SUBSET matroid_set m /\
    (?b.
       FINITE b /\
       b SUBSET s /\
       matroid_independent m b /\
       matroid_span m b = matroid_span m s) [7]
    proof
      let c be A->bool;
      assume s SUBSET matroid_span m c [8];
      assume c SUBSET matroid_set m [9];
      assume FINITE c [10];
      s SUBSET matroid_set m [11]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM SET_TAC [MATROID_SPAN_SUBSET]),10,9,8;
      s SUBSET matroid_set m
      ==> (?b.
               FINITE b /\
               b SUBSET s /\
               matroid_independent m b /\
               matroid_span m b = matroid_span m s) [12]
      proof
        assume s SUBSET matroid_set m [13];
        !b.
            matroid_span m b = matroid_span m s
            ==> matroid_independent m b
            ==> b SUBSET s
            ==> FINITE b [14]
        proof
          let b be A->bool;
          assume matroid_span m b = matroid_span m s [15];
          assume matroid_independent m b [16];
          assume b SUBSET s [17];
          (FINITE c /\
           c SUBSET matroid_set m /\
           matroid_independent m b /\
           b SUBSET matroid_span m c
           ==> FINITE b /\ CARD b <= CARD c)
          ==> FINITE b [18]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC [MATROID_SPAN_SUBSET; MATROID_SPAN_SUPERSET]),10,9,8,13,17,16,15;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "m:A matroid";
     parse_term "b:A->bool";
     parse_term "c:A->bool"] MATROID_INDEPENDENT_CARD_LE_SPAN_FINITE)),10,9,8,13,17,16,15,18;
        !b.
            matroid_span m b = matroid_span m s
            ==> matroid_independent m b
            ==> b SUBSET s
            ==> b SUBSET s [19]
        proof
          let b be A->bool;
          assume matroid_span m b = matroid_span m s [20];
          assume matroid_independent m b [21];
          assume b SUBSET s [22];
        qed by ACCEPT_TAC,22;
        !b.
            matroid_span m b = matroid_span m s
            ==> matroid_independent m b
            ==> b SUBSET s
            ==> matroid_independent m b [23]
        proof
          let b be A->bool;
          assume matroid_span m b = matroid_span m s [24];
          assume matroid_independent m b [25];
          assume b SUBSET s [26];
        qed by ACCEPT_TAC,25;
        !b.
            matroid_span m b = matroid_span m s
            ==> matroid_independent m b
            ==> b SUBSET s
            ==> matroid_span m b = matroid_span m s [27]
        proof
          let b be A->bool;
          assume matroid_span m b = matroid_span m s [28];
          assume matroid_independent m b [29];
          assume b SUBSET s [30];
        qed by ACCEPT_TAC,28;
        !b.
            b SUBSET s /\
            matroid_independent m b /\
            matroid_span m b = matroid_span m s
            ==> FINITE b /\
                b SUBSET s /\
                matroid_independent m b /\
                matroid_span m b = matroid_span m s [31]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 4 (REPEAT STRIP_TAC),10,9,8,13,14,19,23,27;
        (?b.
             b SUBSET s /\
             matroid_independent m b /\
             matroid_span m b = matroid_span m s)
        ==> (?b.
                 FINITE b /\
                 b SUBSET s /\
                 matroid_independent m b /\
                 matroid_span m b = matroid_span m s) [32]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),10,9,8,13,31;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP MATROID_SUBSET_CONTAINS_BASIS))),10,9,8,13,32;
      s SUBSET matroid_set m /\
      (s SUBSET matroid_set m
       ==> (?b.
                FINITE b /\
                b SUBSET s /\
                matroid_independent m b /\
                matroid_span m b = matroid_span m s)) [33]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),10,9,8,11,12;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "p /\\ (p ==> q) ==> p /\\ q"))),10,9,8,33;
    (?b. FINITE b /\ b SUBSET matroid_set m /\ s SUBSET matroid_span m b)
    ==> s SUBSET matroid_set m /\
    (?b.
    FINITE b /\
    b SUBSET s /\
    matroid_independent m b /\
    matroid_span m b = matroid_span m s) [34]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "c:A->bool") STRIP_ASSUME_TAC)),7;
    (s SUBSET matroid_set m /\
    (?b. FINITE b /\ b SUBSET s /\ s SUBSET matroid_span m b)
    ==> (?b.
    FINITE b /\
    b SUBSET matroid_span m s /\
    matroid_span m b = matroid_span m s)) /\
    (s SUBSET matroid_set m /\
    (?b.
    FINITE b /\
    b SUBSET matroid_span m s /\
    matroid_span m b = matroid_span m s)
    ==> (?b. FINITE b /\ b SUBSET matroid_set m /\ s SUBSET matroid_span m b)) /\
    ((?b. FINITE b /\ b SUBSET matroid_set m /\ s SUBSET matroid_span m b)
    ==> s SUBSET matroid_set m /\
    (?b.
    FINITE b /\
    b SUBSET s /\
    matroid_independent m b /\
    matroid_span m b = matroid_span m s)) [35]
      by MIZ3_HOL_BRANCHES [] 3 (REPEAT CONJ_TAC),5,6,34;
    (s SUBSET matroid_set m /\
    (?b. FINITE b /\ b SUBSET s /\ s SUBSET matroid_span m b)
    ==> (?b.
    FINITE b /\
    b SUBSET matroid_span m s /\
    matroid_span m b = matroid_span m s)) /\
    (~(s SUBSET matroid_set m
    ==> ~(?b.
       FINITE b /\
       b SUBSET matroid_span m s /\
       matroid_span m b = matroid_span m s))
    ==> (?b. FINITE b /\ b SUBSET matroid_set m /\ s SUBSET matroid_span m b)) /\
    ((?b. FINITE b /\ b SUBSET matroid_set m /\ s SUBSET matroid_span m b)
    ==> s SUBSET matroid_set m /\
    (?b.
    FINITE b /\
    b SUBSET s /\
    matroid_independent m b /\
    matroid_span m b = matroid_span m s)) [36]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_IMP]),35;
    (s SUBSET matroid_set m /\
    (?b. FINITE b /\ b SUBSET s /\ s SUBSET matroid_span m b)
    ==> ~(s SUBSET matroid_set m
    ==> ~matroid_finite_dimensional (submatroid m s))) /\
    (~(s SUBSET matroid_set m ==> ~matroid_finite_dimensional (submatroid m s))
    ==> (?b. FINITE b /\ b SUBSET matroid_set m /\ s SUBSET matroid_span m b)) /\
    ((?b. FINITE b /\ b SUBSET matroid_set m /\ s SUBSET matroid_span m b)
    ==> s SUBSET matroid_set m /\
    (?b.
    FINITE b /\
    b SUBSET s /\
    matroid_independent m b /\
    matroid_span m b = matroid_span m s)) [37] by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [matroid_finite_dimensional;
  SUBMATROID_SUBSET;
  MATROID_SPANNING_SUBMATROID]),36;
    (s SUBSET matroid_set m /\
    (?b. FINITE b /\ b SUBSET s /\ s SUBSET matroid_span m b)
    ==> matroid_finite_dim m s) /\
    (matroid_finite_dim m s
    ==> (?b. FINITE b /\ b SUBSET matroid_set m /\ s SUBSET matroid_span m b)) /\
    ((?b. FINITE b /\ b SUBSET matroid_set m /\ s SUBSET matroid_span m b)
    ==> s SUBSET matroid_set m /\
    (?b.
    FINITE b /\
    b SUBSET s /\
    matroid_independent m b /\
    matroid_span m b = matroid_span m s)) [38] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [ONCE_REWRITE_RULE [TAUT (parse_term "p /\\ q <=> ~(p ==> ~q)")]
     matroid_finite_dim]),37;
    (s SUBSET matroid_set m /\
    (?b.
    FINITE b /\
    b SUBSET s /\
    matroid_independent m b /\
    matroid_span m b = matroid_span m s)
    ==> s SUBSET matroid_set m /\
    (?b. FINITE b /\ b SUBSET s /\ s SUBSET matroid_span m b)) /\
    (s SUBSET matroid_set m /\
    (?b. FINITE b /\ b SUBSET s /\ s SUBSET matroid_span m b)
    ==> matroid_finite_dim m s) /\
    (matroid_finite_dim m s
    ==> (?b. FINITE b /\ b SUBSET matroid_set m /\ s SUBSET matroid_span m b)) /\
    ((?b. FINITE b /\ b SUBSET matroid_set m /\ s SUBSET matroid_span m b)
    ==> s SUBSET matroid_set m /\
    (?b.
    FINITE b /\
    b SUBSET s /\
    matroid_independent m b /\
    matroid_span m b = matroid_span m s)) [39]
      by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),3,38;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term
        "(s ==> r) /\\ (r ==> p) /\\ (p ==> q) /\\ (q ==> s)\n    ==> (p <=> q) /\\ (p <=> r) /\\ (p <=> s)"))),39;
  (!(m :(A)matroid) s.
       matroid_finite_dim (m :(A)matroid) s =
       (?b.
            FINITE b /\
            b SUBSET matroid_set (m :(A)matroid) /\
            s SUBSET matroid_span (m :(A)matroid) b)) /\
  (!(m :(A)matroid) s.
       matroid_finite_dim (m :(A)matroid) s =
       (s SUBSET matroid_set (m :(A)matroid) /\
        (?b.
             FINITE b /\
             b SUBSET s /\
             s SUBSET matroid_span (m :(A)matroid) b))) /\
  (!(m :(A)matroid) s.
       matroid_finite_dim (m :(A)matroid) s =
       (s SUBSET matroid_set (m :(A)matroid) /\
        (?b.
             FINITE b /\
             b SUBSET s /\
             matroid_independent (m :(A)matroid) b /\
             matroid_span (m :(A)matroid) b =
             matroid_span (m :(A)matroid) s))) [40]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!(m:A matroid) s.\n        matroid_finite_dim m s <=>\n        ?b. FINITE b /\\ b SUBSET matroid_set m /\\ s SUBSET matroid_span m b) /\\\n   (!(m:A matroid) s.\n        matroid_finite_dim m s <=>\n        s SUBSET matroid_set m /\\\n        ?b. FINITE b /\\ b SUBSET s /\\ s SUBSET matroid_span m b) /\\\n   (!(m:A matroid) s.\n        matroid_finite_dim m s <=>\n        s SUBSET matroid_set m /\\\n        ?b. FINITE b /\\\n            b SUBSET s /\\\n            matroid_independent m b /\\\n            matroid_span m b = matroid_span m s)") (fun th -> ACCEPT_TAC (List.nth (CONJUNCTS th) 2))),40;
|miz})];;

let MATROID_FINITE_DIMENSIONAL_DIM = Miz3_inline.prove
 (`!(m:A matroid) s.
        matroid_finite_dimensional m /\ s SUBSET matroid_set m
        ==> matroid_finite_dim m s`,
  ("@binding:Library/matroids.ml:1178:4:MATROID_FINITE_DIMENSIONAL_DIM:0", {miz|!(m:(A)matroid) s. (matroid_finite_dimensional m /\ s SUBSET matroid_set m
==> matroid_finite_dim m s) by (REWRITE_TAC
  [matroid_finite_dimensional; matroid_spanning; MATROID_FINITE_DIM] THEN SET_TAC []);
|miz}));;

let FINITE_IMP_MATROID_FINITE_DIM = Miz3_inline.prove
 (`!(m:A matroid) s.
        FINITE s /\ s SUBSET matroid_set m ==> matroid_finite_dim m s`,
  ("@binding:Library/matroids.ml:1186:4:FINITE_IMP_MATROID_FINITE_DIM:0", {miz|!(m:(A)matroid) s. (FINITE s /\ s SUBSET matroid_set m ==> matroid_finite_dim m s) by (REWRITE_TAC [MATROID_FINITE_DIM] THEN MESON_TAC [MATROID_SPAN_SUPERSET]);
|miz}));;

let MATROID_FINITE_DIM_FINITE = Miz3_inline.prove
 (`!m s:A->bool.
        FINITE s ==> (matroid_finite_dim m s <=> s SUBSET matroid_set m)`,
  ("@binding:Library/matroids.ml:1191:4:MATROID_FINITE_DIM_FINITE:0", {miz|!(m:(A)matroid) s. (FINITE s ==> (matroid_finite_dim m s <=> s SUBSET matroid_set m)) by MESON_TAC [matroid_finite_dim; FINITE_IMP_MATROID_FINITE_DIM];
|miz}));;

let MATROID_FINITE_DIM_EMPTY = Miz3_inline.prove
 (`!m:A matroid. matroid_finite_dim m {}`,
  ("@binding:Library/matroids.ml:1196:4:MATROID_FINITE_DIM_EMPTY:0", {miz|!(m:(A)matroid). (matroid_finite_dim m {}) by SIMP_TAC [FINITE_IMP_MATROID_FINITE_DIM; EMPTY_SUBSET; FINITE_EMPTY];
|miz}));;

let MATROID_FINITE_DIM_MONO = Miz3_inline.prove
 (`!(m:A matroid) s t.
        matroid_finite_dim m t /\ s SUBSET t ==> matroid_finite_dim m s`,
  ("@binding:Library/matroids.ml:1200:4:MATROID_FINITE_DIM_MONO:0", {miz|!(m:(A)matroid) s t. (matroid_finite_dim m t /\ s SUBSET t ==> matroid_finite_dim m s) by (REWRITE_TAC [MATROID_FINITE_DIM] THEN SET_TAC []);
|miz}));;

let MATROID_FINITE_DIM_UNION = Miz3_inline.prove
 (`!m s t:A->bool.
        matroid_finite_dim m (s UNION t) <=>
        matroid_finite_dim m s /\ matroid_finite_dim m t`,
  ("@binding:Library/matroids.ml:1205:4:MATROID_FINITE_DIM_UNION:0", {miz|!(m:(A)matroid) s t. (matroid_finite_dim m (s UNION t) <=>
matroid_finite_dim m s /\ matroid_finite_dim m t)
proof
  let m be (A)matroid;
  let s t be A->bool;
  matroid_finite_dim m (s UNION t)
  ==> matroid_finite_dim m s /\ matroid_finite_dim m t [forward] by MESON_TAC [MATROID_FINITE_DIM_MONO; SUBSET_UNION];
  matroid_finite_dim m s /\ matroid_finite_dim m t
  ==> matroid_finite_dim m (s UNION t) [backward]
  proof
    now [sufficient2]
      let c b be A->bool;
      assume FINITE b [hyp];
      assume b SUBSET matroid_set m [hyp2];
      assume s SUBSET matroid_span m b [hyp3];
      assume FINITE c [hyp4];
      assume c SUBSET matroid_set m [hyp5];
      assume t SUBSET matroid_span m c [hyp6];
      thus exists b.
          FINITE b /\
          b SUBSET matroid_set m /\
          s UNION t SUBSET matroid_span m b
      proof
        take b UNION c;
        s SUBSET matroid_span m (b UNION c) /\
        t SUBSET matroid_span m (b UNION c) [sufficient3]
        proof
          thus s SUBSET matroid_span m (b UNION c) by ASM_MESON_TAC [MATROID_SPAN_MONO; UNION_SUBSET; SUBSET_TRANS; SUBSET_UNION], hyp, hyp2, hyp3, hyp4, hyp5, hyp6;
          thus t SUBSET matroid_span m (b UNION c) by ASM_MESON_TAC [MATROID_SPAN_MONO; UNION_SUBSET; SUBSET_TRANS; SUBSET_UNION], hyp, hyp2, hyp3, hyp4, hyp5, hyp6;
        end;
      qed by ASM_REWRITE_TAC [UNION_SUBSET; FINITE_UNION], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient3;
    end;
    (exists b.
         FINITE b /\ b SUBSET matroid_set m /\ s SUBSET matroid_span m b) /\
    (exists b.
         FINITE b /\ b SUBSET matroid_set m /\ t SUBSET matroid_span m b)
    ==> (exists b.
             FINITE b /\
             b SUBSET matroid_set m /\
             s UNION t SUBSET matroid_span m b) [sufficient] by DISCH_THEN
      (CONJUNCTS_THEN2 (X_CHOOSE_THEN `b:A->bool` STRIP_ASSUME_TAC)
         (X_CHOOSE_THEN `c:A->bool` STRIP_ASSUME_TAC)), sufficient2;
  qed by REWRITE_TAC [MATROID_FINITE_DIM], sufficient;
qed by EQ_TAC, forward, backward;
|miz}));;

let MATROID_FINITE_DIM_INSERT = Miz3_inline.prove
 (`!m s x:A.
        matroid_finite_dim m (x INSERT s) <=>
        x IN matroid_set m /\ matroid_finite_dim m s`,
  ("@binding:Library/matroids.ml:1219:4:MATROID_FINITE_DIM_INSERT:0", {miz|!(m:(A)matroid) s x. (matroid_finite_dim m (x INSERT s) <=>
x IN matroid_set m /\ matroid_finite_dim m s)
proof
  let m be (A)matroid;
  let s be A->bool;
  let x be A;
  matroid_finite_dim m ({x} UNION s) <=>
  x IN matroid_set m /\ matroid_finite_dim m s [sufficient] by SIMP_TAC
    [MATROID_FINITE_DIM_UNION;
    MATROID_FINITE_DIM_FINITE;
    FINITE_SING;
    SING_SUBSET];
qed by ONCE_REWRITE_TAC [SET_RULE `a INSERT s = {a} UNION s`], sufficient;
|miz}));;

let MATROID_DIMENSION_ALT = Miz3_inline.prove
 (`!m:A matroid.
        matroid_dimension m = @n. ?b. matroid_basis m b /\ b HAS_SIZE n`,
  ("@binding:Library/matroids.ml:1228:4:MATROID_DIMENSION_ALT:0", {miz|!(m:(A)matroid). (matroid_dimension m = (@n. exists b. matroid_basis m b /\ b HAS_SIZE n))
proof
  let m be (A)matroid;
  (\n. forall b. matroid_basis m b ==> b HAS_SIZE n) =
  (\n. exists b. matroid_basis m b /\ b HAS_SIZE n) [sufficient2] by (GEN_REWRITE_TAC I [FUN_EQ_THM] THEN MESON_TAC [MATROID_BASES_SIZE; MATROID_BASIS_EXISTS]);
  (@n. forall b. matroid_basis m b ==> b HAS_SIZE n) =
  (@n. exists b. matroid_basis m b /\ b HAS_SIZE n) [sufficient] by AP_TERM_TAC, sufficient2;
qed by REWRITE_TAC [matroid_dimension], sufficient;
|miz}));;

let MATROID_DIM_BASIS = Miz3_inline.prove
 (`!(m:A matroid) s.
        s SUBSET matroid_set m
        ==> (matroid_dim m s =
             @n. ?b. b SUBSET s /\
                     matroid_independent m b /\
                     matroid_span m b = matroid_span m s /\
                     b HAS_SIZE n)`,
  ("@binding:Library/matroids.ml:1235:4:MATROID_DIM_BASIS:0", {miz|!(m:(A)matroid) s. (s SUBSET matroid_set m
==> matroid_dim m s =
    (@n.
         exists b.
             b SUBSET s /\
             matroid_independent m b /\
             matroid_span m b = matroid_span m s /\
             b HAS_SIZE n))
proof
  forall m (s :A->bool).
      (s :A->bool) SUBSET matroid_set m
      ==> (@n.
               exists b.
                   (b SUBSET matroid_span m (s :A->bool) /\
                    matroid_independent m b /\
                    matroid_span m b = matroid_span m (s :A->bool)) /\
                   b HAS_SIZE n) =
          (@n.
               exists b.
                   b SUBSET (s :A->bool) /\
                   matroid_independent m b /\
                   matroid_span m b = matroid_span m (s :A->bool) /\
                   b HAS_SIZE n) [sufficient2]
  proof
    let m be (A)matroid;
    let s be A->bool;
    assume s SUBSET matroid_set m [hyp];
    exists b.
        b SUBSET s /\
        matroid_independent m b /\
        matroid_span m b = matroid_span m s [fact] by MATCH_MP MATROID_SUBSET_CONTAINS_BASIS, hyp;
    (exists b.
         b SUBSET s /\
         matroid_independent m b /\
         matroid_span m b = matroid_span m s)
    ==> (forall x.
             (\n.
                  exists b.
                      (b SUBSET matroid_span m s /\
                       matroid_independent m b /\
                       matroid_span m b = matroid_span m s) /\
                      b HAS_SIZE n)
             x <=>
             (\n.
                  exists b.
                      b SUBSET s /\
                      matroid_independent m b /\
                      matroid_span m b = matroid_span m s /\
                      b HAS_SIZE n)
             x) [sufficient5] by ASM_MESON_TAC [MATROID_EQ_SPANS_SIZE; MATROID_SPAN_SUPERSET; SUBSET_TRANS], hyp;
    forall x.
        (\n.
             exists b.
                 (b SUBSET matroid_span m s /\
                  matroid_independent m b /\
                  matroid_span m b = matroid_span m s) /\
                 b HAS_SIZE n)
        x <=>
        (\n.
             exists b.
                 b SUBSET s /\
                 matroid_independent m b /\
                 matroid_span m b = matroid_span m s /\
                 b HAS_SIZE n)
        x [sufficient4] by MATCH_MP_TAC, sufficient5, fact;
    (\n.
         exists b.
             (b SUBSET matroid_span m s /\
              matroid_independent m b /\
              matroid_span m b = matroid_span m s) /\
             b HAS_SIZE n) =
    (\n.
         exists b.
             b SUBSET s /\
             matroid_independent m b /\
             matroid_span m b = matroid_span m s /\
             b HAS_SIZE n) [sufficient3] by GEN_REWRITE_TAC I [FUN_EQ_THM], hyp, sufficient4;
  qed by AP_TERM_TAC, sufficient3;
  forall m (s :A->bool).
      (s :A->bool) SUBSET matroid_set m
      ==> (@n.
               exists b.
                   matroid_basis (submatroid m (s :A->bool)) b /\
                   b HAS_SIZE n) =
          (@n.
               exists b.
                   b SUBSET (s :A->bool) /\
                   matroid_independent m b /\
                   matroid_span m b = matroid_span m (s :A->bool) /\
                   b HAS_SIZE n) [sufficient] by SIMP_TAC [MATROID_BASIS_SUBMATROID], sufficient2;
qed by REWRITE_TAC [matroid_dim; MATROID_DIMENSION_ALT], sufficient;
|miz}));;

let MATROID_DIM_ALT = Miz3_inline.prove
 (`!(m:A matroid) s.
        s SUBSET matroid_set m
        ==> (matroid_dim m s =
             @n. ?b. b SUBSET s /\
                     matroid_independent m b /\
                     s SUBSET matroid_span m b /\
                     b HAS_SIZE n)`,
  ("@binding:Library/matroids.ml:1249:4:MATROID_DIM_ALT:0", {miz|!(m:(A)matroid) s. (s SUBSET matroid_set m
==> matroid_dim m s =
    (@n.
         exists b.
             b SUBSET s /\
             matroid_independent m b /\
             s SUBSET matroid_span m b /\
             b HAS_SIZE n))
proof
  let m be (A)matroid;
  let s be A->bool;
  assume s SUBSET matroid_set m [hyp];
  now [sufficient2]
    let b be A->bool;
    let n be num;
    thus b SUBSET s /\
    matroid_independent m b /\
    matroid_span m b = matroid_span m s /\
    b HAS_SIZE n <=>
    b SUBSET s /\
    matroid_independent m b /\
    s SUBSET matroid_span m b /\
    b HAS_SIZE n by ASM_MESON_TAC [MATROID_SPAN_EQ; MATROID_SPAN_MINIMAL; SUBSET_TRANS], hyp;
  end;
  (@n.
       exists b.
           b SUBSET s /\
           matroid_independent m b /\
           matroid_span m b = matroid_span m s /\
           b HAS_SIZE n) =
  (@n.
       exists b.
           b SUBSET s /\
           matroid_independent m b /\
           s SUBSET matroid_span m b /\
           b HAS_SIZE n) [sufficient] by REPLICATE_TAC 2 (then_ AP_TERM_TAC ABS_TAC), hyp, sufficient2;
qed by ASM_SIMP_TAC [MATROID_DIM_BASIS], hyp, sufficient;
|miz}));;

let MATROID_DIMENSION_UNIQUE = Miz3_inline.prove
 (`!(m:A matroid) b n.
        matroid_basis m b /\ b HAS_SIZE n ==> matroid_dimension m = n`,
  ("@binding:Library/matroids.ml:1261:4:MATROID_DIMENSION_UNIQUE:0", {miz|!(m:(A)matroid) b n. (matroid_basis m b /\ b HAS_SIZE n ==> matroid_dimension m = n) by (REWRITE_TAC [matroid_dimension] THEN MESON_TAC [MATROID_BASES_SIZE; HAS_SIZE]);
|miz}));;

let MATROID_DIMENSION_EQ_CARD = Miz3_inline.prove
 (`!(m:A matroid) b.
        matroid_basis m b /\ FINITE b ==> matroid_dimension m = CARD b`,
  ("@binding:Library/matroids.ml:1267:4:MATROID_DIMENSION_EQ_CARD:0", {miz|!(m:(A)matroid) b. (matroid_basis m b /\ FINITE b ==> matroid_dimension m = CARD b) by MESON_TAC [MATROID_DIMENSION_UNIQUE; HAS_SIZE];
|miz}));;

let MATROID_DIM_UNIQUE_ALT = Miz3_inline.prove
 (`!(m:A matroid) s b n.
        s SUBSET matroid_set m /\ b SUBSET matroid_set m /\ b HAS_SIZE n /\
        matroid_independent m b /\ matroid_span m b = matroid_span m s
        ==> matroid_dim m s = n`,
  ("@binding:Library/matroids.ml:1272:4:MATROID_DIM_UNIQUE_ALT:0", {miz|!(m:(A)matroid) s b n. (s SUBSET matroid_set m /\
b SUBSET matroid_set m /\
b HAS_SIZE n /\
matroid_independent m b /\
matroid_span m b = matroid_span m s
==> matroid_dim m s = n)
proof
  let m be (A)matroid;
  let s b be A->bool;
  let n be num;
  assume s SUBSET matroid_set m /\
  b SUBSET matroid_set m /\
  b HAS_SIZE n /\
  matroid_independent m b /\
  matroid_span m b = matroid_span m s [hyp];
  matroid_basis (submatroid m s) b /\ b HAS_SIZE n [second] by (ASM_SIMP_TAC [MATROID_BASIS_SUBMATROID] THEN ASM_MESON_TAC [MATROID_SPAN_SUPERSET]), hyp;
  matroid_basis (submatroid m s) b /\ b HAS_SIZE n [sufficient3] by SUBGOAL_THEN `(s:A->bool) SUBSET matroid_set m` ASSUME_TAC, hyp, second;
  exists b. matroid_basis (submatroid m s) b /\ b HAS_SIZE n [sufficient2] by EXISTS_TAC `b:A->bool`, hyp, sufficient3;
  matroid_dimension (submatroid m s) = n [sufficient] by MATCH_MP_TAC MATROID_DIMENSION_UNIQUE, sufficient2;
qed by REWRITE_TAC [matroid_dim], sufficient;
|miz}));;

let MATROID_DIM_UNIQUE = Miz3_inline.prove
 (`!(m:A matroid) s b n.
        b SUBSET s /\ b HAS_SIZE n /\
        matroid_independent m b /\ s SUBSET matroid_span m b
        ==> matroid_dim m s = n`,
  ("@binding:Library/matroids.ml:1284:4:MATROID_DIM_UNIQUE:0", {miz|!(m:(A)matroid) s b n. (b SUBSET s /\
b HAS_SIZE n /\
matroid_independent m b /\
s SUBSET matroid_span m b
==> matroid_dim m s = n)
proof
  let m be (A)matroid;
  let s b be A->bool;
  let n be num;
  assume b SUBSET s /\
  b HAS_SIZE n /\
  matroid_independent m b /\
  s SUBSET matroid_span m b [hyp];
  b SUBSET s [part] by MESON_TAC, hyp;
  b HAS_SIZE n [part2] by MESON_TAC, hyp;
  matroid_independent m b [part3] by MESON_TAC, hyp;
  s SUBSET matroid_span m b [part4] by MESON_TAC, hyp;
  b SUBSET matroid_set m [fact] by (FIRST_ASSUM ((o) ASSUME_TAC (MATCH_MP MATROID_INDEPENDENT_IMP_SUBSET)) THEN FIRST_ASSUM ACCEPT_TAC), part, part2, part3, part4;
  s SUBSET matroid_set m /\
  b SUBSET matroid_set m /\
  matroid_span m b = matroid_span m s [sufficient3] by ASM_MESON_TAC [MATROID_SPAN_EQ; MATROID_SPAN_SUBSET; SUBSET_TRANS], part, part2, part3, part4, fact;
  s SUBSET matroid_set m /\
  b SUBSET matroid_set m /\
  b HAS_SIZE n /\
  matroid_independent m b /\
  matroid_span m b = matroid_span m s [sufficient2] by ASM_REWRITE_TAC [], part, part2, part3, part4, sufficient3;
  exists b.
      s SUBSET matroid_set m /\
      b SUBSET matroid_set m /\
      b HAS_SIZE n /\
      matroid_independent m b /\
      matroid_span m b = matroid_span m s [sufficient] by EXISTS_TAC `b:A->bool`, part, part2, part3, part4, sufficient2;
qed by MATCH_MP_TAC MATROID_DIM_UNIQUE_ALT, sufficient;
|miz}));;

let MATROID_SPAN_DIM_EQ = Miz3_inline.prove
 (`!m s t:A->bool.
        s SUBSET matroid_set m /\
        t SUBSET matroid_set m /\
        matroid_span m s = matroid_span m t
        ==> matroid_dim m s = matroid_dim m t`,
  ("@binding:Library/matroids.ml:1294:4:MATROID_SPAN_DIM_EQ:0", {miz|!(m:(A)matroid) s t. (s SUBSET matroid_set m /\
t SUBSET matroid_set m /\
matroid_span m s = matroid_span m t
==> matroid_dim m s = matroid_dim m t) by MESON_TAC [MATROID_DIM_SPAN];
|miz}));;

let MATROID_SPAN_INSERT_REFL = Miz3_inline.prove
 (`!m s x:A.
        s SUBSET matroid_set m /\ x IN matroid_span m s
        ==> matroid_span m (x INSERT s) = matroid_span m s`,
  ("@binding:Library/matroids.ml:1302:4:MATROID_SPAN_INSERT_REFL:0", {miz|!(m:(A)matroid) s x. (s SUBSET matroid_set m /\ x IN matroid_span m s
==> matroid_span m (x INSERT s) = matroid_span m s) by MESON_TAC [MATROID_SPAN_INSERT_EQ; MATROID_SPAN_SUBSET; SUBSET];
|miz}));;

let MATROID_BASIS_EXISTS_DIMENSION = Miz3_inline.prove
 (`!m:A matroid.
        matroid_finite_dimensional m <=>
        ?b. b HAS_SIZE matroid_dimension m /\ matroid_basis m b`,
  ("@binding:Library/matroids.ml:1308:4:MATROID_BASIS_EXISTS_DIMENSION:0", {miz|!(m:(A)matroid). (matroid_finite_dimensional m <=>
(exists b. b HAS_SIZE matroid_dimension m /\ matroid_basis m b)) by (REWRITE_TAC [MATROID_FINITE_DIMENSIONAL_BASIS; HAS_SIZE] THEN MESON_TAC [MATROID_DIMENSION_UNIQUE; HAS_SIZE]);
|miz}));;

let MATROID_BASIS_EXISTS_DIM = Miz3_inline.prove
 (`!m s:A->bool.
        matroid_finite_dim m s <=>
        s SUBSET matroid_set m /\
        ?b. b HAS_SIZE matroid_dim m s /\
            b SUBSET matroid_span m s /\
            matroid_independent m b /\
            matroid_span m b = matroid_span m s`,
  ("@binding:Library/matroids.ml:1315:4:MATROID_BASIS_EXISTS_DIM:0", {miz|!(m:(A)matroid) s. (matroid_finite_dim m s <=>
s SUBSET matroid_set m /\
(exists b.
     b HAS_SIZE matroid_dim m s /\
     b SUBSET matroid_span m s /\
     matroid_independent m b /\
     matroid_span m b = matroid_span m s))
proof
  let m be (A)matroid;
  let s be A->bool;
  s SUBSET matroid_set m /\ matroid_finite_dimensional (submatroid m s) <=>
  s SUBSET matroid_set m /\
  (exists b.
       b HAS_SIZE matroid_dim m s /\
       b SUBSET matroid_span m s /\
       matroid_independent m b /\
       matroid_span m b = matroid_span m s) [sufficient]
  proof
    cases;
    suppose s SUBSET matroid_set m [case_hyp];
      matroid_finite_dimensional (submatroid m s) <=>
      (exists b.
           b HAS_SIZE matroid_dim m s /\
           b SUBSET matroid_span m s /\
           matroid_independent m b /\
           matroid_span m b = matroid_span m s) [sufficient2] by (ASM_SIMP_TAC [MATROID_BASIS_EXISTS_DIMENSION; MATROID_BASIS_SUBMATROID] THEN MESON_TAC [matroid_dim]), case_hyp;
    qed by ASM_REWRITE_TAC [], case_hyp, sufficient2;
    suppose ~(s SUBSET matroid_set m) [case_hyp2];
    qed by ASM_REWRITE_TAC [], case_hyp2;
  end;
qed by REWRITE_TAC [matroid_finite_dim], sufficient;
|miz}));;

let MATROID_CONTAINS_BASIS_DIM = Miz3_inline.prove
 (`!m s:A->bool.
        matroid_finite_dim m s <=>
        s SUBSET matroid_set m /\
        ?b. b HAS_SIZE matroid_dim m s /\
            b SUBSET s /\
            matroid_independent m b /\
            matroid_span m b = matroid_span m s`,
  ("@binding:Library/matroids.ml:1328:4:MATROID_CONTAINS_BASIS_DIM:0", {miz|!(m:(A)matroid) s. (matroid_finite_dim m s <=>
s SUBSET matroid_set m /\
(exists b.
     b HAS_SIZE matroid_dim m s /\
     b SUBSET s /\
     matroid_independent m b /\
     matroid_span m b = matroid_span m s))
proof
  let m be (A)matroid;
  let s be A->bool;
  s SUBSET matroid_set m /\
  (exists b.
       FINITE b /\
       b SUBSET s /\
       matroid_independent m b /\
       matroid_span m b = matroid_span m s) <=>
  s SUBSET matroid_set m /\
  (exists b.
       (FINITE b /\ CARD b = matroid_dim m s) /\
       b SUBSET s /\
       matroid_independent m b /\
       matroid_span m b = matroid_span m s) [sufficient]
  proof
    cases;
    suppose s SUBSET matroid_set m [case_hyp];
    qed by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [MATROID_DIM_UNIQUE_ALT; HAS_SIZE; SUBSET]), case_hyp;
    suppose ~(s SUBSET matroid_set m) [case_hyp2];
    qed by ASM_REWRITE_TAC [], case_hyp2;
  end;
qed by REWRITE_TAC [MATROID_FINITE_DIM_BASIS; HAS_SIZE], sufficient;
|miz}));;

let MATROID_DIM_EQ_CARD_GEN = Miz3_inline.prove
 (`!(m:A matroid) s b.
        b SUBSET s /\ FINITE b /\
        matroid_independent m b /\ s SUBSET matroid_span m b
        ==> matroid_dim m s = CARD b`,
  ("@binding:Library/matroids.ml:1340:4:MATROID_DIM_EQ_CARD_GEN:0", {miz|!(m:(A)matroid) s b. (b SUBSET s /\
FINITE b /\
matroid_independent m b /\
s SUBSET matroid_span m b
==> matroid_dim m s = CARD b) by MESON_TAC [MATROID_DIM_UNIQUE; HAS_SIZE];
|miz}));;

let MATROID_DIM_EQ_CARD = Miz3_inline.prove
 (`!(m:A matroid) b.
        FINITE b /\ matroid_independent m b
        ==> matroid_dim m b = CARD b`,
  ("@binding:Library/matroids.ml:1347:4:MATROID_DIM_EQ_CARD:0", {miz|!(m:(A)matroid) b. (FINITE b /\ matroid_independent m b ==> matroid_dim m b = CARD b) by MESON_TAC
  [MATROID_DIM_EQ_CARD_GEN;
  MATROID_INDEPENDENT_IMP_SUBSET;
  SUBSET_REFL;
  MATROID_SPAN_SUPERSET];
|miz}));;

let MATROID_DIMENSION_LE = Miz3_inline.prove
 (`!(m:A matroid) b n.
        b SUBSET matroid_set m /\ matroid_set m SUBSET matroid_span m b /\
        FINITE b /\ CARD b <= n
        ==> matroid_dimension m <= n`,
  ("@binding:Library/matroids.ml:1354:4:MATROID_DIMENSION_LE:0", {miz|!(m:(A)matroid) b n. (b SUBSET matroid_set m /\
matroid_set m SUBSET matroid_span m b /\
FINITE b /\
CARD b <= n
==> matroid_dimension m <= n)
proof
  let m be (A)matroid;
  let b be A->bool;
  let n be num;
  assume b SUBSET matroid_set m /\
  matroid_set m SUBSET matroid_span m b /\
  FINITE b /\
  CARD b <= n [hyp];
  b SUBSET matroid_set m [part] by MESON_TAC, hyp;
  matroid_set m SUBSET matroid_span m b [part2] by MESON_TAC, hyp;
  FINITE b [part3] by MESON_TAC, hyp;
  CARD b <= n [part4] by MESON_TAC, hyp;
  exists b'.
      b' SUBSET b /\
      matroid_independent m b' /\
      matroid_span m b' = matroid_span m b [fact] by MATCH_MP MATROID_SUBSET_CONTAINS_BASIS, part;
  now [sufficient2]
    let c be A->bool;
    assume c SUBSET b [hyp2];
    assume matroid_independent m c [hyp3];
    assume matroid_span m c = matroid_span m b [hyp4];
    thus matroid_dimension m <= n
    proof
      matroid_dimension m <= CARD c /\ CARD c <= n [sufficient3]
      proof
        thus matroid_dimension m <= CARD c
        proof
          exists b. matroid_basis m b /\ b HAS_SIZE CARD c [sufficient5]
          proof
            take c;
            matroid_spanning m c /\ FINITE c [sufficient6] by (ASM_REWRITE_TAC [MATROID_SPANNING_ALT] THEN ASM_MESON_TAC [FINITE_SUBSET; SUBSET_TRANS]), part, part2, part3, part4, hyp2, hyp3, hyp4;
          qed by ASM_REWRITE_TAC [matroid_basis; HAS_SIZE], part, part2, part3, part4, hyp2, hyp3, hyp4, sufficient6;
          matroid_dimension m = CARD c [sufficient4] by MATCH_MP_TAC MATROID_DIMENSION_UNIQUE, sufficient5;
        qed by MATCH_MP_TAC EQ_IMP_LE, sufficient4;
        thus CARD c <= n by ASM_MESON_TAC [CARD_SUBSET; LE_TRANS], part, part2, part3, part4, hyp2, hyp3, hyp4;
      end;
    qed by TRANS_TAC LE_TRANS `CARD(c:A->bool)`, part, part2, part3, part4, hyp2, hyp3, hyp4, sufficient3;
  end;
  (exists b'.
       b' SUBSET b /\
       matroid_independent m b' /\
       matroid_span m b' = matroid_span m b)
  ==> matroid_dimension m <= n [sufficient] by DISCH_THEN (X_CHOOSE_THEN `c:A->bool` STRIP_ASSUME_TAC), part, part2, part3, part4, sufficient2;
qed by MATCH_MP_TAC, sufficient, fact;
|miz}));;

let MATROID_DIMENSION_FINITE_LE = Miz3_inline.prove
 (`!(m:A matroid) b n.
        b SUBSET matroid_set m /\ matroid_set m SUBSET matroid_span m b /\
        FINITE b /\ CARD b <= n
        ==> matroid_finite_dimensional m /\ matroid_dimension m <= n`,
  ("@binding:Library/matroids.ml:1369:4:MATROID_DIMENSION_FINITE_LE:0", {miz|!(m:(A)matroid) b n. (b SUBSET matroid_set m /\
matroid_set m SUBSET matroid_span m b /\
FINITE b /\
CARD b <= n
==> matroid_finite_dimensional m /\ matroid_dimension m <= n) by MESON_TAC [MATROID_DIMENSION_LE; MATROID_FINITE_DIMENSIONAL];
|miz}));;

let MATROID_DIM_LE = Miz3_inline.prove
 (`!(m:A matroid) s b n.
        FINITE b /\ CARD b <= n /\
        b SUBSET matroid_set m /\ s SUBSET matroid_span m b
        ==> matroid_dim m s <= n`,
  ("@binding:Library/matroids.ml:1376:4:MATROID_DIM_LE:0", {miz|!(m:(A)matroid) s b n. (FINITE b /\
CARD b <= n /\
b SUBSET matroid_set m /\
s SUBSET matroid_span m b
==> matroid_dim m s <= n)
proof
  let m be (A)matroid;
  let s b be A->bool;
  let n be num;
  assume FINITE b /\
  CARD b <= n /\
  b SUBSET matroid_set m /\
  s SUBSET matroid_span m b [hyp];
  s SUBSET matroid_set m [fact] by ASM_MESON_TAC [MATROID_SPAN_SUBSET; SUBSET_TRANS], hyp;
  exists b.
      b SUBSET s /\
      matroid_independent m b /\
      matroid_span m b = matroid_span m s [fact2] by MATCH_MP MATROID_SUBSET_CONTAINS_BASIS, fact;
  now [sufficient2]
    let c be A->bool;
    assume c SUBSET s [hyp2];
    assume matroid_independent m c [hyp3];
    assume matroid_span m c = matroid_span m s [hyp4];
    thus matroid_dim m s <= n
    proof
      FINITE b /\
      b SUBSET matroid_set m /\
      matroid_independent m c /\
      c SUBSET matroid_span m b [first] by ASM SET_TAC [], hyp, fact, hyp2, hyp3, hyp4;
      FINITE c /\ CARD c <= CARD b ==> matroid_dim m s <= n [second]
      proof
        assume FINITE c /\ CARD c <= CARD b [hyp5];
        (c SUBSET s /\
         FINITE c /\
         matroid_independent m c /\
         s SUBSET matroid_span m c
         ==> matroid_dim m s = CARD c)
        ==> matroid_dim m s <= n [sufficient4] by (ASM_SIMP_TAC [MATROID_SPAN_SUPERSET] THEN ASM_ARITH_TAC), hyp, fact, hyp2, hyp3, hyp4, hyp5;
      qed by MP_TAC
        (ISPECL
           [`m:A matroid`;
           `s:A->bool`;
           `c:A->bool`] MATROID_DIM_EQ_CARD_GEN), hyp, fact, hyp2, hyp3, hyp4, hyp5, sufficient4;
      (FINITE b /\
       b SUBSET matroid_set m /\
       matroid_independent m c /\
       c SUBSET matroid_span m b
       ==> FINITE c /\ CARD c <= CARD b)
      ==> matroid_dim m s <= n [sufficient3] by ANTS_TAC, hyp, fact, hyp2, hyp3, hyp4, first, second;
    qed by MP_TAC
      (ISPECL
         [`m:A matroid`;
         `c:A->bool`;
         `b:A->bool`] MATROID_INDEPENDENT_CARD_LE_SPAN_FINITE), hyp, fact, hyp2, hyp3, hyp4, sufficient3;
  end;
  (exists b.
       b SUBSET s /\
       matroid_independent m b /\
       matroid_span m b = matroid_span m s)
  ==> matroid_dim m s <= n [sufficient] by DISCH_THEN (X_CHOOSE_THEN `c:A->bool` STRIP_ASSUME_TAC), hyp, fact, sufficient2;
qed by MATCH_MP_TAC, sufficient, fact2;
|miz}));;

let MATROID_DIM_FINITE_LE = Miz3_inline.prove
 (`!(m:A matroid) s b n.
        FINITE b /\ CARD b <= n /\
        b SUBSET matroid_set m /\ s SUBSET matroid_span m b
        ==> matroid_finite_dim m s /\ matroid_dim m s <= n`,
  ("@binding:Library/matroids.ml:1393:4:MATROID_DIM_FINITE_LE:0", {miz|!(m:(A)matroid) s b n. (FINITE b /\
CARD b <= n /\
b SUBSET matroid_set m /\
s SUBSET matroid_span m b
==> matroid_finite_dim m s /\ matroid_dim m s <= n) by MESON_TAC [MATROID_DIM_LE; MATROID_FINITE_DIM];
|miz}));;

let MATROID_DIM_LE_CARD_GEN = Miz3_inline.prove
 (`!(m:A matroid) s b.
        FINITE b /\
        b SUBSET matroid_set m /\ s SUBSET matroid_span m b
        ==> matroid_dim m s <= CARD b`,
  ("@binding:Library/matroids.ml:1400:4:MATROID_DIM_LE_CARD_GEN:0", {miz|!(m:(A)matroid) s b. (FINITE b /\ b SUBSET matroid_set m /\ s SUBSET matroid_span m b
==> matroid_dim m s <= CARD b) by MESON_TAC [MATROID_DIM_LE; LE_REFL; HAS_SIZE];
|miz}));;

let MATROID_DIM_LE_CARD = Miz3_inline.prove
 (`!(m:A matroid) s.
        FINITE s /\ s SUBSET matroid_set m ==> matroid_dim m s <= CARD s`,
  ("@binding:Library/matroids.ml:1407:4:MATROID_DIM_LE_CARD:0", {miz|!(m:(A)matroid) s. (FINITE s /\ s SUBSET matroid_set m ==> matroid_dim m s <= CARD s) by MESON_TAC [MATROID_DIM_LE_CARD_GEN; MATROID_SPAN_SUPERSET];
|miz}));;

let MATROID_DIMENSION_GE_FINITE_CARD = Miz3_inline.prove
 (`!(m:A matroid) b.
        matroid_finite_dimensional m /\
        matroid_independent m b
        ==> FINITE b /\ CARD b <= matroid_dimension m`,
  ("@binding:Library/matroids.ml:1412:4:MATROID_DIMENSION_GE_FINITE_CARD:0", {miz|!(m:(A)matroid) b. (matroid_finite_dimensional m /\ matroid_independent m b
==> FINITE b /\ CARD b <= matroid_dimension m) by ASM_MESON_TAC
  [MATROID_INDEPENDENT_CARD_LE_SPAN_FINITE;
  matroid_basis;
  MATROID_FINITE_DIMENSIONAL_BASIS;
  matroid_spanning;
  MATROID_INDEPENDENT_IMP_SUBSET;
  MATROID_DIMENSION_EQ_CARD];
|miz}));;

let MATROID_DIMENSION_GE = Miz3_inline.prove
 (`!(m:A matroid) b n.
        matroid_finite_dimensional m /\
        matroid_independent m b /\
        n <= CARD b
        ==> n <= matroid_dimension m`,
  ("@binding:Library/matroids.ml:1421:4:MATROID_DIMENSION_GE:0", {miz|!(m:(A)matroid) b n. (matroid_finite_dimensional m /\ matroid_independent m b /\ n <= CARD b
==> n <= matroid_dimension m) by MESON_TAC [MATROID_DIMENSION_GE_FINITE_CARD; LE_TRANS];
|miz}));;

let MATROID_DIMENSION_GE_CARD = Miz3_inline.prove
 (`!(m:A matroid) b.
        matroid_finite_dimensional m /\ matroid_independent m b
        ==> CARD b <= matroid_dimension m`,
  ("@binding:Library/matroids.ml:1429:4:MATROID_DIMENSION_GE_CARD:0", {miz|!(m:(A)matroid) b. (matroid_finite_dimensional m /\ matroid_independent m b
==> CARD b <= matroid_dimension m) by MESON_TAC [MATROID_DIMENSION_GE_FINITE_CARD];
|miz}));;

let MATROID_DIM_GE_FINITE_CARD = Miz3_inline.prove
 (`!(m:A matroid) s b.
        matroid_finite_dim m s /\ matroid_independent m b /\ b SUBSET s
        ==> FINITE b /\ CARD b <= matroid_dim m s`,
  ("@binding:Library/matroids.ml:1435:4:MATROID_DIM_GE_FINITE_CARD:0", {miz|!(m:(A)matroid) s b. (matroid_finite_dim m s /\ matroid_independent m b /\ b SUBSET s
==> FINITE b /\ CARD b <= matroid_dim m s)
proof
  let m be (A)matroid;
  let s b be A->bool;
  assume matroid_finite_dim m s /\ matroid_independent m b /\ b SUBSET s [hyp];
  matroid_finite_dimensional (submatroid m s) /\
  matroid_independent (submatroid m s) b [sufficient2] by ASM_MESON_TAC
    [matroid_finite_dim;
    MATROID_INDEPENDENT_SUBMATROID;
    MATROID_SPAN_SUPERSET;
    SUBSET_TRANS], hyp;
  FINITE b /\ CARD b <= matroid_dimension (submatroid m s) [sufficient] by MATCH_MP_TAC MATROID_DIMENSION_GE_FINITE_CARD, sufficient2;
qed by REWRITE_TAC [matroid_dim], sufficient;
|miz}));;

let MATROID_DIM_GE = Miz3_inline.prove
 (`!(m:A matroid) s b n.
        matroid_finite_dim m s /\ matroid_independent m b /\
        b SUBSET s /\ n <= CARD b
        ==> n <= matroid_dim m s`,
  ("@binding:Library/matroids.ml:1444:4:MATROID_DIM_GE:0", {miz|!(m:(A)matroid) s b n. (matroid_finite_dim m s /\
matroid_independent m b /\
b SUBSET s /\
n <= CARD b
==> n <= matroid_dim m s) by MESON_TAC [MATROID_DIM_GE_FINITE_CARD; LE_TRANS];
|miz}));;

let MATROID_DIM_GE_CARD_GEN = Miz3_inline.prove
 (`!(m:A matroid) s b.
        matroid_finite_dim m s /\ matroid_independent m b /\ b SUBSET s
        ==> CARD b <= matroid_dim m s`,
  ("@binding:Library/matroids.ml:1451:4:MATROID_DIM_GE_CARD_GEN:0", {miz|!(m:(A)matroid) s b. (matroid_finite_dim m s /\ matroid_independent m b /\ b SUBSET s
==> CARD b <= matroid_dim m s) by MESON_TAC [MATROID_DIM_GE_FINITE_CARD; LE_TRANS];
|miz}));;

let MATROID_DIM_GE_CARD = Miz3_inline.prove
 (`!(m:A matroid) s.
        matroid_finite_dim m s /\ matroid_independent m s
        ==> CARD s <= matroid_dim m s`,
  ("@binding:Library/matroids.ml:1457:4:MATROID_DIM_GE_CARD:0", {miz|!(m:(A)matroid) s. (matroid_finite_dim m s /\ matroid_independent m s
==> CARD s <= matroid_dim m s) by MESON_TAC [MATROID_DIM_GE_CARD_GEN; SUBSET_REFL];
|miz}));;

let FINITE_IMP_MATROID_FINITE_DIM_SPAN = Miz3_inline.prove
 (`!(m:A matroid) s.
        FINITE s /\ s SUBSET matroid_set m
        ==> matroid_finite_dim m (matroid_span m s)`,
  ("@binding:Library/matroids.ml:1463:4:FINITE_IMP_MATROID_FINITE_DIM_SPAN:0", {miz|!(m:(A)matroid) s. (FINITE s /\ s SUBSET matroid_set m
==> matroid_finite_dim m (matroid_span m s)) by MESON_TAC [MATROID_FINITE_DIM_SPAN; FINITE_IMP_MATROID_FINITE_DIM];
|miz}));;

let MATROID_INDEPENDENT_IMP_FINITE = Miz3_inline.prove
 (`!(m:A matroid) s.
        matroid_finite_dim m s /\ matroid_independent m s
        ==> FINITE s`,
  ("@binding:Library/matroids.ml:1469:4:MATROID_INDEPENDENT_IMP_FINITE:0", {miz|!(m:(A)matroid) s. (matroid_finite_dim m s /\ matroid_independent m s ==> FINITE s) by MESON_TAC [MATROID_DIM_GE_FINITE_CARD; SUBSET_REFL];
|miz}));;

let MATROID_DIM_EQ_FINITE_CARD_EQ,MATROID_DIM_GE_FINITE_CARD_EQ =
 ((Miz3_inline.theorem "@binding:Library/matroids.ml:1475:4:MATROID_DIM_EQ_FINITE_CARD_EQ:0" {miz|!m (s :A->bool).
    ((s :A->bool) SUBSET matroid_set m /\
     FINITE (s :A->bool) /\
     matroid_dim m (s :A->bool) = CARD (s :A->bool)) =
    (matroid_finite_dim m (s :A->bool) /\
     matroid_independent m (s :A->bool)) [1]
proof
  !m (s :A->bool).
      ((s :A->bool) SUBSET matroid_set m /\
       FINITE (s :A->bool) /\
       matroid_dim m (s :A->bool) = CARD (s :A->bool)) =
      (matroid_finite_dim m (s :A->bool) /\
       matroid_independent m (s :A->bool)) /\
      ((s :A->bool) SUBSET matroid_set m /\
       FINITE (s :A->bool) /\
       CARD (s :A->bool) <= matroid_dim m (s :A->bool)) =
      (matroid_finite_dim m (s :A->bool) /\
       matroid_independent m (s :A->bool)) [2]
  proof
    let m be (A)matroid;
    let s be A->bool;
    matroid_finite_dim m s /\ matroid_independent m s
    ==> s SUBSET matroid_set m /\ FINITE s /\ matroid_dim m s = CARD s [3] by MESON_TAC
  [MATROID_FINITE_DIM_IMP_SUBSET;
  MATROID_INDEPENDENT_IMP_FINITE;
  SUBSET_REFL;
  MATROID_DIM_EQ_CARD];
    CARD s <= matroid_dim m s
    ==> FINITE s
    ==> s SUBSET matroid_set m
    ==> matroid_finite_dim m s /\ matroid_independent m s [4]
    proof
      assume CARD s <= matroid_dim m s [5];
      assume FINITE s [6];
      assume s SUBSET matroid_set m [7];
      !t.
          t PSUBSET s
          ==> ~(t SUBSET matroid_span m s /\
                matroid_span m t = matroid_span m s) [8]
      proof
        let t be A->bool;
        matroid_span m t = matroid_span m s
        ==> t SUBSET matroid_span m s
        ==> t PSUBSET s
        ==> F [9]
        proof
          assume matroid_span m t = matroid_span m s [10];
          assume t SUBSET matroid_span m s [11];
          assume t PSUBSET s [12];
          (FINITE t /\
           t SUBSET matroid_set m /\
           s SUBSET matroid_span m t
           ==> matroid_dim m s <= CARD t)
          ==> F [13] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [MATROID_SPAN_SUPERSET;
  SUBSET;
  PSUBSET;
  FINITE_SUBSET;
  CARD_PSUBSET;
  NOT_LT;
  LE_TRANS]),7,6,5,12,11,10;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "m:A matroid";
     parse_term "s:A->bool";
     parse_term "t:A->bool"] MATROID_DIM_LE_CARD_GEN)),7,6,5,12,11,10,13;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT STRIP_TAC),7,6,5,9;
      !s''.
          s'' PSUBSET s
          ==> ~(s'' SUBSET matroid_span m s /\
                matroid_span m s'' = matroid_span m s) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "t:A->bool")),7,6,5,8;
      matroid_independent m s =
      (!s''.
           s'' PSUBSET s
           ==> ~(s'' SUBSET matroid_span m s /\
                 matroid_span m s'' = matroid_span m s))
      ==> (!s''.
               s'' PSUBSET s
               ==> ~(s'' SUBSET matroid_span m s /\
                     matroid_span m s'' = matroid_span m s)) [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),7,6,5,14;
      matroid_basis (submatroid m s) s =
      (matroid_spanning (submatroid m s) s /\
       (!s''. s'' PSUBSET s ==> ~matroid_spanning (submatroid m s) s''))
      ==> matroid_independent m s [16] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC
  [MATROID_BASIS_SUBMATROID;
  MATROID_SPANNING_SUBMATROID;
  MATROID_SPAN_SUPERSET]),7,6,5,15;
      matroid_independent m s [17] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC
  (ISPECL [parse_term "submatroid m (s:A->bool)"; parse_term "s:A->bool"]
     MATROID_BASIS_EQ_MINIMAL_SPANNING)),7,6,5,16;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [FINITE_IMP_MATROID_FINITE_DIM]),7,6,5,17;
    s SUBSET matroid_set m /\ FINITE s /\ CARD s <= matroid_dim m s
    ==> matroid_finite_dim m s /\ matroid_independent m s [18]
      by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),4;
    (matroid_finite_dim m s /\ matroid_independent m s
    ==> s SUBSET matroid_set m /\ FINITE s /\ matroid_dim m s = CARD s) /\
    (s SUBSET matroid_set m /\ FINITE s /\ CARD s <= matroid_dim m s
    ==> matroid_finite_dim m s /\ matroid_independent m s) [19]
      by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),3,18;
    (s SUBSET matroid_set m /\ FINITE s /\ matroid_dim m s = CARD s
    ==> s SUBSET matroid_set m /\ FINITE s /\ CARD s <= matroid_dim m s) /\
    (matroid_finite_dim m s /\ matroid_independent m s
    ==> s SUBSET matroid_set m /\ FINITE s /\ matroid_dim m s = CARD s) /\
    (s SUBSET matroid_set m /\ FINITE s /\ CARD s <= matroid_dim m s
    ==> matroid_finite_dim m s /\ matroid_independent m s) [20]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [LE_REFL]),19;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term
        "(p ==> q) /\\ (r ==> p) /\\ (q ==> r) ==> (p <=> r) /\\ (q <=> r)"))),20;
  (!m (s :A->bool).
       ((s :A->bool) SUBSET matroid_set m /\
        FINITE (s :A->bool) /\
        matroid_dim m (s :A->bool) = CARD (s :A->bool)) =
       (matroid_finite_dim m (s :A->bool) /\
        matroid_independent m (s :A->bool))) /\
  (!m (s :A->bool).
       ((s :A->bool) SUBSET matroid_set m /\
        FINITE (s :A->bool) /\
        CARD (s :A->bool) <= matroid_dim m (s :A->bool)) =
       (matroid_finite_dim m (s :A->bool) /\
        matroid_independent m (s :A->bool))) [21]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!m s:A->bool.\n        s SUBSET matroid_set m /\\ FINITE s /\\ matroid_dim m s = CARD s <=>\n        matroid_finite_dim m s /\\ matroid_independent m s) /\\\n   (!m s:A->bool.\n        s SUBSET matroid_set m /\\ FINITE s /\\ CARD s <= matroid_dim m s <=>\n        matroid_finite_dim m s /\\ matroid_independent m s)") (ACCEPT_TAC o CONJUNCT1)),21;
|miz}),(Miz3_inline.theorem "@binding:Library/matroids.ml:1475:34:MATROID_DIM_GE_FINITE_CARD_EQ:0" {miz|!m (s :A->bool).
    ((s :A->bool) SUBSET matroid_set m /\
     FINITE (s :A->bool) /\
     CARD (s :A->bool) <= matroid_dim m (s :A->bool)) =
    (matroid_finite_dim m (s :A->bool) /\
     matroid_independent m (s :A->bool)) [1]
proof
  !m (s :A->bool).
      ((s :A->bool) SUBSET matroid_set m /\
       FINITE (s :A->bool) /\
       matroid_dim m (s :A->bool) = CARD (s :A->bool)) =
      (matroid_finite_dim m (s :A->bool) /\
       matroid_independent m (s :A->bool)) /\
      ((s :A->bool) SUBSET matroid_set m /\
       FINITE (s :A->bool) /\
       CARD (s :A->bool) <= matroid_dim m (s :A->bool)) =
      (matroid_finite_dim m (s :A->bool) /\
       matroid_independent m (s :A->bool)) [2]
  proof
    let m be (A)matroid;
    let s be A->bool;
    matroid_finite_dim m s /\ matroid_independent m s
    ==> s SUBSET matroid_set m /\ FINITE s /\ matroid_dim m s = CARD s [3] by MESON_TAC
  [MATROID_FINITE_DIM_IMP_SUBSET;
  MATROID_INDEPENDENT_IMP_FINITE;
  SUBSET_REFL;
  MATROID_DIM_EQ_CARD];
    CARD s <= matroid_dim m s
    ==> FINITE s
    ==> s SUBSET matroid_set m
    ==> matroid_finite_dim m s /\ matroid_independent m s [4]
    proof
      assume CARD s <= matroid_dim m s [5];
      assume FINITE s [6];
      assume s SUBSET matroid_set m [7];
      !t.
          t PSUBSET s
          ==> ~(t SUBSET matroid_span m s /\
                matroid_span m t = matroid_span m s) [8]
      proof
        let t be A->bool;
        matroid_span m t = matroid_span m s
        ==> t SUBSET matroid_span m s
        ==> t PSUBSET s
        ==> F [9]
        proof
          assume matroid_span m t = matroid_span m s [10];
          assume t SUBSET matroid_span m s [11];
          assume t PSUBSET s [12];
          (FINITE t /\
           t SUBSET matroid_set m /\
           s SUBSET matroid_span m t
           ==> matroid_dim m s <= CARD t)
          ==> F [13] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [MATROID_SPAN_SUPERSET;
  SUBSET;
  PSUBSET;
  FINITE_SUBSET;
  CARD_PSUBSET;
  NOT_LT;
  LE_TRANS]),7,6,5,12,11,10;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "m:A matroid";
     parse_term "s:A->bool";
     parse_term "t:A->bool"] MATROID_DIM_LE_CARD_GEN)),7,6,5,12,11,10,13;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT STRIP_TAC),7,6,5,9;
      !s''.
          s'' PSUBSET s
          ==> ~(s'' SUBSET matroid_span m s /\
                matroid_span m s'' = matroid_span m s) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "t:A->bool")),7,6,5,8;
      matroid_independent m s =
      (!s''.
           s'' PSUBSET s
           ==> ~(s'' SUBSET matroid_span m s /\
                 matroid_span m s'' = matroid_span m s))
      ==> (!s''.
               s'' PSUBSET s
               ==> ~(s'' SUBSET matroid_span m s /\
                     matroid_span m s'' = matroid_span m s)) [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),7,6,5,14;
      matroid_basis (submatroid m s) s =
      (matroid_spanning (submatroid m s) s /\
       (!s''. s'' PSUBSET s ==> ~matroid_spanning (submatroid m s) s''))
      ==> matroid_independent m s [16] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC
  [MATROID_BASIS_SUBMATROID;
  MATROID_SPANNING_SUBMATROID;
  MATROID_SPAN_SUPERSET]),7,6,5,15;
      matroid_independent m s [17] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC
  (ISPECL [parse_term "submatroid m (s:A->bool)"; parse_term "s:A->bool"]
     MATROID_BASIS_EQ_MINIMAL_SPANNING)),7,6,5,16;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [FINITE_IMP_MATROID_FINITE_DIM]),7,6,5,17;
    s SUBSET matroid_set m /\ FINITE s /\ CARD s <= matroid_dim m s
    ==> matroid_finite_dim m s /\ matroid_independent m s [18]
      by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),4;
    (matroid_finite_dim m s /\ matroid_independent m s
    ==> s SUBSET matroid_set m /\ FINITE s /\ matroid_dim m s = CARD s) /\
    (s SUBSET matroid_set m /\ FINITE s /\ CARD s <= matroid_dim m s
    ==> matroid_finite_dim m s /\ matroid_independent m s) [19]
      by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),3,18;
    (s SUBSET matroid_set m /\ FINITE s /\ matroid_dim m s = CARD s
    ==> s SUBSET matroid_set m /\ FINITE s /\ CARD s <= matroid_dim m s) /\
    (matroid_finite_dim m s /\ matroid_independent m s
    ==> s SUBSET matroid_set m /\ FINITE s /\ matroid_dim m s = CARD s) /\
    (s SUBSET matroid_set m /\ FINITE s /\ CARD s <= matroid_dim m s
    ==> matroid_finite_dim m s /\ matroid_independent m s) [20]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [LE_REFL]),19;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term
        "(p ==> q) /\\ (r ==> p) /\\ (q ==> r) ==> (p <=> r) /\\ (q <=> r)"))),20;
  (!m (s :A->bool).
       ((s :A->bool) SUBSET matroid_set m /\
        FINITE (s :A->bool) /\
        matroid_dim m (s :A->bool) = CARD (s :A->bool)) =
       (matroid_finite_dim m (s :A->bool) /\
        matroid_independent m (s :A->bool))) /\
  (!m (s :A->bool).
       ((s :A->bool) SUBSET matroid_set m /\
        FINITE (s :A->bool) /\
        CARD (s :A->bool) <= matroid_dim m (s :A->bool)) =
       (matroid_finite_dim m (s :A->bool) /\
        matroid_independent m (s :A->bool))) [21]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!m s:A->bool.\n        s SUBSET matroid_set m /\\ FINITE s /\\ matroid_dim m s = CARD s <=>\n        matroid_finite_dim m s /\\ matroid_independent m s) /\\\n   (!m s:A->bool.\n        s SUBSET matroid_set m /\\ FINITE s /\\ CARD s <= matroid_dim m s <=>\n        matroid_finite_dim m s /\\ matroid_independent m s)") (ACCEPT_TAC o CONJUNCT2)),21;
|miz}));;

let MATROID_DIM_EMPTY = Miz3_inline.prove
 (`!m:A matroid. matroid_dim m {} = 0`,
  ("@binding:Library/matroids.ml:1500:4:MATROID_DIM_EMPTY:0", {miz|!(m:(A)matroid). (matroid_dim m {} = 0)
proof
  let m be (A)matroid;
  exists b.
      b SUBSET {} /\
      b HAS_SIZE 0 /\
      matroid_independent m b /\
      {} SUBSET matroid_span m b [sufficient]
  proof
    take ({} :A->bool);
  qed by REWRITE_TAC
    [MATROID_INDEPENDENT_EMPTY;
    HAS_SIZE;
    FINITE_RULES;
    CARD_CLAUSES;
    EMPTY_SUBSET];
qed by MATCH_MP_TAC MATROID_DIM_UNIQUE, sufficient;
|miz}));;

let MATROID_DIM_INSERT = Miz3_inline.prove
 (`!m s x:A.
        matroid_finite_dim m s /\ x IN matroid_set m
        ==> matroid_dim m (x INSERT s) =
            if x IN matroid_span m s then matroid_dim m s
            else matroid_dim m s + 1`,
  ("@binding:Library/matroids.ml:1507:4:MATROID_DIM_INSERT:0", {miz|!(m :(A)matroid) s x.
    matroid_finite_dim (m :(A)matroid) s /\
    x IN matroid_set (m :(A)matroid)
    ==> matroid_dim (m :(A)matroid) (x INSERT s) =
        (if x IN matroid_span (m :(A)matroid) s
         then matroid_dim (m :(A)matroid) s
         else matroid_dim (m :(A)matroid) s + 1) [1]
proof
  !(x :A) m s.
      (x :A) IN matroid_set m
      ==> matroid_finite_dim m s
      ==> matroid_dim m ((x :A) INSERT s) =
          (if (x :A) IN matroid_span m s
           then matroid_dim m s
           else matroid_dim m s + 1) [2]
  proof
    let x be A;
    let m be (A)matroid;
    let s be A->bool;
    assume x IN matroid_set m [3];
    assume matroid_finite_dim m s [4];
    s SUBSET matroid_set m
    ==> matroid_dim m (x INSERT s) =
    (if x IN matroid_span m s then matroid_dim m s else matroid_dim m s + 1) [5]
    proof
      assume s SUBSET matroid_set m [6];
      x IN matroid_span m s
      ==> matroid_dim m (x INSERT s) = matroid_dim m s [7]
      proof
        assume x IN matroid_span m s [8];
      qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC
  [MATROID_SPAN_INSERT_REFL;
  MATROID_SPAN_DIM_EQ;
  INSERT_SUBSET;
  MATROID_SPAN_SUBSET;
  SUBSET]),4,3,6,8;
      ~(x IN matroid_span m s)
      ==> matroid_dim m (x INSERT s) = matroid_dim m s + 1 [9]
      proof
        assume ~(x IN matroid_span m s) [10];
        !b.
            (FINITE b /\ CARD b = matroid_dim m s) /\
            b SUBSET s /\
            matroid_independent m b /\
            matroid_span m b = matroid_span m s
            ==> matroid_dim m (x INSERT s) = matroid_dim m s + 1 [11]
        proof
          let b be A->bool;
          matroid_span m b = matroid_span m s
          ==> matroid_independent m b
          ==> b SUBSET s
          ==> CARD b = matroid_dim m s
          ==> FINITE b
          ==> matroid_dim m (x INSERT s) = matroid_dim m s + 1 [12]
          proof
            assume matroid_span m b = matroid_span m s [13];
            assume matroid_independent m b [14];
            assume b SUBSET s [15];
            assume CARD b = matroid_dim m s [16];
            assume FINITE b [17];
            x INSERT b SUBSET x INSERT s [18]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),4,3,6,10,17,16,15,14,13;
            x IN b
            ==> matroid_dim m s = matroid_dim m s + 1 /\
                (if T then T else T) /\
                x IN matroid_span m (x INSERT b) /\
                s SUBSET matroid_span m (x INSERT b) [19]
            proof
              assume x IN b [20];
              matroid_dim m s = matroid_dim m s + 1 /\
              x IN matroid_span m (x INSERT b) /\
              s SUBSET matroid_span m (x INSERT b) [21]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [MATROID_SPAN_SUPERSET; SUBSET]),4,3,6,10,17,16,15,14,13,20;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,6,10,17,16,15,14,13,20,21;
            ~(x IN b)
            ==> SUC (matroid_dim m s) = matroid_dim m s + 1 /\
                (if F then T else T) /\
                x IN matroid_span m (x INSERT b) /\
                s SUBSET matroid_span m (x INSERT b) [22]
            proof
              assume ~(x IN b) [23];
              x INSERT b SUBSET matroid_set m /\ x IN x INSERT b [24]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),4,3,6,10,17,16,15,14,13,23;
              x IN matroid_span m (x INSERT b) [25]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MATROID_SPAN_INC),4,3,6,10,17,16,15,14,13,23,24;
              s SUBSET matroid_span m b [26]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [MATROID_SPAN_SUPERSET]),4,3,6,10,17,16,15,14,13,23;
              b SUBSET x INSERT b /\ x INSERT b SUBSET matroid_set m [27]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),4,3,6,10,17,16,15,14,13,23;
              matroid_span m b SUBSET matroid_span m (x INSERT b) [28]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MATROID_SPAN_MONO),4,3,6,10,17,16,15,14,13,23,27;
              s SUBSET matroid_span m b /\
              matroid_span m b SUBSET matroid_span m (x INSERT b) [29]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,6,10,17,16,15,14,13,23,26,28;
              s SUBSET matroid_span m (x INSERT b) [30]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC SUBSET_TRANS (parse_term "matroid_span m b:A->bool")),4,3,6,10,17,16,15,14,13,23,29;
              x IN matroid_span m (x INSERT b) /\
              s SUBSET matroid_span m (x INSERT b) [31]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,6,10,17,16,15,14,13,23,25,30;
              SUC (matroid_dim m s) = matroid_dim m s + 1 /\
              x IN matroid_span m (x INSERT b) /\
              s SUBSET matroid_span m (x INSERT b) [32]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ADD1]),4,3,6,10,17,16,15,14,13,23,31;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,6,10,17,16,15,14,13,23,32;
            (if x IN b then matroid_dim m s else SUC (matroid_dim m s)) =
            matroid_dim m s + 1 /\
            (if x IN b then T else T) /\
            x IN matroid_span m (x INSERT b) /\
            s SUBSET matroid_span m (x INSERT b) [33]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),4,3,6,10,17,16,15,14,13,19,22;
            CARD (x INSERT b) = matroid_dim m s + 1 /\
            (if x IN b then T else T) /\
            x INSERT s SUBSET matroid_span m (x INSERT b) [34]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [CARD_CLAUSES; INSERT_SUBSET]),4,3,6,10,17,16,15,14,13,33;
            x INSERT b SUBSET x INSERT s /\
            CARD (x INSERT b) = matroid_dim m s + 1 /\
            (if x IN b then T else T) /\
            x INSERT s SUBSET matroid_span m (x INSERT b) [35]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,6,10,17,16,15,14,13,18,34;
            x INSERT b SUBSET x INSERT s /\
            x INSERT b HAS_SIZE matroid_dim m s + 1 /\
            matroid_independent m (x INSERT b) /\
            x INSERT s SUBSET matroid_span m (x INSERT b) [36]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [HAS_SIZE; FINITE_INSERT; MATROID_INDEPENDENT_INSERT]),4,3,6,10,17,16,15,14,13,35;
            ?b.
                b SUBSET x INSERT s /\
                b HAS_SIZE matroid_dim m s + 1 /\
                matroid_independent m b /\
                x INSERT s SUBSET matroid_span m b [37]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(x:A) INSERT b")),4,3,6,10,17,16,15,14,13,36;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MATROID_DIM_UNIQUE),4,3,6,10,17,16,15,14,13,37;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),4,3,6,10,12;
        s SUBSET matroid_set m /\
        (?b.
             b HAS_SIZE matroid_dim m s /\
             b SUBSET s /\
             matroid_independent m b /\
             matroid_span m b = matroid_span m s)
        ==> matroid_dim m (x INSERT s) = matroid_dim m s + 1 [38]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LEFT_IMP_EXISTS_THM; HAS_SIZE]),4,3,6,10,11;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [MATROID_CONTAINS_BASIS_DIM]))),4,3,6,10,38;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (COND_CASES_TAC),4,3,6,7,9;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM ((o) ASSUME_TAC (MATCH_MP MATROID_FINITE_DIM_IMP_SUBSET))),4,3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let MATROID_DIM_SUBSET = Miz3_inline.prove
 (`!m s t:A->bool.
        s SUBSET t /\ matroid_finite_dim m t
        ==> matroid_dim m s <= matroid_dim m t`,
  ("@binding:Library/matroids.ml:1534:4:MATROID_DIM_SUBSET:0", {miz|!(m:(A)matroid) s t. (s SUBSET t /\ matroid_finite_dim m t
==> matroid_dim m s <= matroid_dim m t)
proof
  let m be (A)matroid;
  let s t be A->bool;
  assume s SUBSET t /\ matroid_finite_dim m t [hyp];
  s SUBSET t [part] by MESON_TAC, hyp;
  matroid_finite_dim m t [part2] by MESON_TAC, hyp;
  now [sufficient2]
    let b be A->bool;
    assume t SUBSET matroid_set m [hyp2];
    assume FINITE b [hyp3];
    assume b SUBSET t [hyp4];
    assume matroid_independent m b [hyp5];
    assume matroid_span m t = matroid_span m b [hyp6];
    thus matroid_dim m s <= matroid_dim m t
    proof
      (t SUBSET matroid_set m
       ==> matroid_dim m (matroid_span m t) = matroid_dim m t)
      ==> (FINITE b /\ matroid_independent m b ==> matroid_dim m b = CARD b)
      ==> (FINITE b /\
           CARD b <= CARD b /\
           b SUBSET matroid_set m /\
           s SUBSET matroid_span m b
           ==> matroid_finite_dim m s /\ matroid_dim m s <= CARD b)
      ==> matroid_dim m s <= matroid_dim m t [sufficient5] by (ASM_REWRITE_TAC [LE_REFL] THEN ASM SET_TAC [MATROID_DIM_SPAN; MATROID_SPAN_SUPERSET]), part, hyp2, hyp3, hyp4, hyp5, hyp6;
      (FINITE b /\ matroid_independent m b ==> matroid_dim m b = CARD b)
      ==> (FINITE b /\
           CARD b <= CARD b /\
           b SUBSET matroid_set m /\
           s SUBSET matroid_span m b
           ==> matroid_finite_dim m s /\ matroid_dim m s <= CARD b)
      ==> matroid_dim m s <= matroid_dim m t [sufficient4] by MP_TAC
        (ISPECL [`m:A matroid`; `t:A->bool`] MATROID_DIM_SPAN), part, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient5;
      (FINITE b /\
       CARD b <= CARD b /\
       b SUBSET matroid_set m /\
       s SUBSET matroid_span m b
       ==> matroid_finite_dim m s /\ matroid_dim m s <= CARD b)
      ==> matroid_dim m s <= matroid_dim m t [sufficient3] by MP_TAC
        (ISPECL [`m:A matroid`; `b:A->bool`]
           MATROID_DIM_EQ_CARD), part, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient4;
    qed by MP_TAC
      (ISPECL
         [`m:A matroid`;
         `s:A->bool`;
         `b:A->bool`;
         `CARD(b:A->bool)`] MATROID_DIM_FINITE_LE), part, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient3;
  end;
  t SUBSET matroid_set m /\
  (exists b.
       FINITE b /\
       b SUBSET t /\
       matroid_independent m b /\
       matroid_span m b = matroid_span m t)
  ==> matroid_dim m s <= matroid_dim m t [sufficient] by DISCH_THEN
    (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `b:A->bool` ((o) STRIP_ASSUME_TAC GSYM))), part, sufficient2;
qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [MATROID_FINITE_DIM_BASIS])), part, part2, sufficient;
|miz}));;

let MATROID_DIM_SUBSET_ALT = Miz3_inline.prove
 (`!m s t:A->bool.
        s SUBSET matroid_span m t /\ matroid_finite_dim m t
        ==> matroid_dim m s <= matroid_dim m t`,
  ("@binding:Library/matroids.ml:1549:4:MATROID_DIM_SUBSET_ALT:0", {miz|!(m:(A)matroid) s t. (s SUBSET matroid_span m t /\ matroid_finite_dim m t
==> matroid_dim m s <= matroid_dim m t) by MESON_TAC
  [MATROID_DIM_SUBSET;
  MATROID_FINITE_DIM_SPAN;
  MATROID_DIM_SPAN;
  MATROID_FINITE_DIM_IMP_SUBSET];
|miz}));;

let MATROID_DIM_SPAN_SUBSET = Miz3_inline.prove
 (`!m s t:A->bool.
        s SUBSET matroid_set m /\
        matroid_span m s SUBSET matroid_span m t /\
        matroid_finite_dim m t
        ==> matroid_dim m s <= matroid_dim m t`,
  ("@binding:Library/matroids.ml:1556:4:MATROID_DIM_SPAN_SUBSET:0", {miz|!(m:(A)matroid) s t. (s SUBSET matroid_set m /\
matroid_span m s SUBSET matroid_span m t /\
matroid_finite_dim m t
==> matroid_dim m s <= matroid_dim m t) by MESON_TAC
  [MATROID_SPAN_MINIMAL;
  MATROID_DIM_SPAN;
  MATROID_DIM_SUBSET_ALT;
  MATROID_FINITE_DIM_IMP_SUBSET];
|miz}));;

let MATROID_DIM_SPAN_PSUBSET = Miz3_inline.prove
 (`!m s t:A->bool.
        s SUBSET matroid_set m /\
        matroid_span m s PSUBSET matroid_span m t /\
        matroid_finite_dim m t
        ==> matroid_dim m s < matroid_dim m t`,
  ("@binding:Library/matroids.ml:1565:4:MATROID_DIM_SPAN_PSUBSET:0", {miz|!(m:(A)matroid) s t. (s SUBSET matroid_set m /\
matroid_span m s PSUBSET matroid_span m t /\
matroid_finite_dim m t
==> matroid_dim m s < matroid_dim m t)
proof
  let m be (A)matroid;
  let s t be A->bool;
  assume s SUBSET matroid_set m /\
  matroid_span m s PSUBSET matroid_span m t /\
  matroid_finite_dim m t [hyp];
  s SUBSET matroid_set m [part] by MESON_TAC, hyp;
  matroid_span m s PSUBSET matroid_span m t [part2] by MESON_TAC, hyp;
  matroid_finite_dim m t [part3] by MESON_TAC, hyp;
  t SUBSET matroid_set m [fact] by (FIRST_ASSUM ((o) ASSUME_TAC (MATCH_MP MATROID_FINITE_DIM_IMP_SUBSET)) THEN FIRST_ASSUM ACCEPT_TAC), part, part2, part3;
  now [sufficient2]
    let a be A;
    assume matroid_span m s SUBSET matroid_span m t [hyp2];
    assume a IN matroid_span m t [hyp3];
    assume ~(a IN matroid_span m s) [hyp4];
    thus matroid_dim m s < matroid_dim m t
    proof
      matroid_finite_dim m s [fact2] by ASM_MESON_TAC [MATROID_FINITE_DIM_SPAN; MATROID_FINITE_DIM_MONO], part, part3, fact, hyp2, hyp3, hyp4;
      cases;
      suppose a IN matroid_set m [case_hyp];
        matroid_dim m s < matroid_dim m (a INSERT s) /\
        matroid_dim m (a INSERT s) <= matroid_dim m t [sufficient3]
        proof
          thus matroid_dim m s < matroid_dim m (a INSERT s) by ASM_SIMP_TAC [MATROID_DIM_INSERT; ARITH_RULE `n < n + 1`], part, part3, fact, hyp2, hyp3, hyp4, fact2, case_hyp;
          thus matroid_dim m (a INSERT s) <= matroid_dim m t
          proof
            matroid_dim m (a INSERT s) <= matroid_dim m (matroid_span m t) /\
            matroid_dim m (matroid_span m t) <= matroid_dim m t [sufficient4]
            proof
              thus matroid_dim m (a INSERT s) <= matroid_dim m (matroid_span m t)
              proof
                a INSERT s SUBSET matroid_span m t /\
                matroid_finite_dim m (matroid_span m t) [sufficient5] by (ASM_SIMP_TAC [MATROID_FINITE_DIM_SPAN; INSERT_SUBSET] THEN ASM_MESON_TAC [MATROID_SPAN_SUPERSET; SUBSET_TRANS]), part, part3, fact, hyp2, hyp3, hyp4, fact2, case_hyp;
              qed by MATCH_MP_TAC MATROID_DIM_SUBSET, sufficient5;
              thus matroid_dim m (matroid_span m t) <= matroid_dim m t by ASM_MESON_TAC [MATROID_DIM_SPAN; LE_REFL], part, part3, fact, hyp2, hyp3, hyp4, fact2, case_hyp;
            end;
          qed by TRANS_TAC LE_TRANS `matroid_dim m (matroid_span m t:A->bool)`, part, part3, fact, hyp2, hyp3, hyp4, fact2, case_hyp, sufficient4;
        end;
      qed by TRANS_TAC LTE_TRANS `matroid_dim m ((a:A) INSERT s)`, part, part3, fact, hyp2, hyp3, hyp4, fact2, case_hyp, sufficient3;
      suppose ~(a IN matroid_set m) [case_hyp2];
      qed by ASM_MESON_TAC [MATROID_SPAN_SUBSET; SUBSET], part, part3, fact, hyp2, hyp3, hyp4, fact2, case_hyp2;
    end;
  end;
  matroid_span m s SUBSET matroid_span m t /\
  (exists a. a IN matroid_span m t /\ ~(a IN matroid_span m s))
  ==> matroid_dim m s < matroid_dim m t [sufficient] by DISCH_THEN
    (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)), part, part3, fact, sufficient2;
qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [PSUBSET_ALT])), part, part2, part3, fact, sufficient;
|miz}));;

let MATROID_DIM_SPAN_EQ_GEN = Miz3_inline.prove
 (`!m s t:A->bool.
        s SUBSET matroid_set m /\ matroid_finite_dim m t /\
        matroid_span m s SUBSET matroid_span m t /\
        matroid_dim m t <= matroid_dim m s
        ==> matroid_span m s = matroid_span m t`,
  ("@binding:Library/matroids.ml:1589:4:MATROID_DIM_SPAN_EQ_GEN:0", {miz|!(m:(A)matroid) s t. (s SUBSET matroid_set m /\
matroid_finite_dim m t /\
matroid_span m s SUBSET matroid_span m t /\
matroid_dim m t <= matroid_dim m s
==> matroid_span m s = matroid_span m t) by MESON_TAC [MATROID_DIM_SPAN_PSUBSET; PSUBSET; NOT_LT];
|miz}));;

let MATROID_DIM_SPAN_EQ = Miz3_inline.prove
 (`!m s t:A->bool.
        s SUBSET matroid_set m /\ matroid_finite_dim m t /\
        matroid_span m s SUBSET matroid_span m t /\
        matroid_dim m s = matroid_dim m t
        ==> matroid_span m s = matroid_span m t`,
  ("@binding:Library/matroids.ml:1597:4:MATROID_DIM_SPAN_EQ:0", {miz|!(m:(A)matroid) s t. (s SUBSET matroid_set m /\
matroid_finite_dim m t /\
matroid_span m s SUBSET matroid_span m t /\
matroid_dim m s = matroid_dim m t
==> matroid_span m s = matroid_span m t) by MESON_TAC [MATROID_DIM_SPAN_PSUBSET; PSUBSET; LT_REFL];
|miz}));;

let MATROID_DIM_EQ_SPAN = Miz3_inline.prove
 (`!m s t:A->bool.
     matroid_finite_dim m t /\ s SUBSET t /\ matroid_dim m t <= matroid_dim m s
     ==> matroid_span m s = matroid_span m t`,
  ("@binding:Library/matroids.ml:1605:4:MATROID_DIM_EQ_SPAN:0", {miz|!(m:(A)matroid) s t. (matroid_finite_dim m t /\
s SUBSET t /\
matroid_dim m t <= matroid_dim m s
==> matroid_span m s = matroid_span m t)
proof
  let m be (A)matroid;
  let s t be A->bool;
  assume matroid_finite_dim m t /\
  s SUBSET t /\
  matroid_dim m t <= matroid_dim m s [hyp];
  s SUBSET matroid_set m /\
  matroid_finite_dim m t /\
  matroid_span m s SUBSET matroid_span m t /\
  matroid_dim m t <= matroid_dim m s [sufficient] by ASM_MESON_TAC [MATROID_SPAN_MONO; MATROID_FINITE_DIM_IMP_SUBSET; SUBSET], hyp;
qed by MATCH_MP_TAC MATROID_DIM_SPAN_EQ_GEN, sufficient;
|miz}));;

let MATROID_CHOOSE_SUBSET = Miz3_inline.prove
 (`!(m:A matroid) s n.
        s SUBSET matroid_set m /\
        (matroid_finite_dim m s ==> n <= matroid_dim m s)
        ==> ?t. t SUBSET s /\ matroid_independent m t /\ t HAS_SIZE n`,
  ("@binding:Library/matroids.ml:1612:4:MATROID_CHOOSE_SUBSET:0", {miz|!(m:(A)matroid) s n. (s SUBSET matroid_set m /\
(matroid_finite_dim m s ==> n <= matroid_dim m s)
==> (exists t. t SUBSET s /\ matroid_independent m t /\ t HAS_SIZE n))
proof
  let m be (A)matroid;
  let s be A->bool;
  let n be num;
  assume s SUBSET matroid_set m /\
  (matroid_finite_dim m s ==> n <= matroid_dim m s) [hyp];
  s SUBSET matroid_set m [part] by MESON_TAC, hyp;
  matroid_finite_dim m s ==> n <= matroid_dim m s [part2] by MESON_TAC, hyp;
  now [sufficient]
    let b be A->bool;
    assume b SUBSET s [hyp2];
    assume matroid_independent m b [hyp3];
    assume matroid_span m b = matroid_span m s [hyp4];
    thus exists t. t SUBSET s /\ matroid_independent m t /\ t HAS_SIZE n
    proof
      FINITE b ==> n <= CARD b [first]
      proof
        assume FINITE b [hyp5];
      qed by (ASM_SIMP_TAC [GSYM MATROID_DIM_EQ_CARD] THEN ASM_MESON_TAC [MATROID_FINITE_DIM_BASIS; MATROID_SPAN_DIM_EQ; SUBSET]), part, part2, hyp2, hyp3, hyp4, hyp5;
      (exists t. t SUBSET b /\ t HAS_SIZE n)
      ==> (exists t. t SUBSET s /\ matroid_independent m t /\ t HAS_SIZE n) [second] by ASM_MESON_TAC [MATROID_INDEPENDENT_MONO; SUBSET], part, part2, hyp2, hyp3, hyp4;
      ((FINITE b ==> n <= CARD b) ==> (exists t. t SUBSET b /\ t HAS_SIZE n))
      ==> (exists t. t SUBSET s /\ matroid_independent m t /\ t HAS_SIZE n) [sufficient2] by ANTS_TAC, part, part2, hyp2, hyp3, hyp4, first, second;
    qed by MP_TAC
      (ISPECL [`n:num`; `b:A->bool`] CHOOSE_SUBSET_STRONG), part, part2, hyp2, hyp3, hyp4, sufficient2;
  end;
qed by FIRST_ASSUM
  ((o) (X_CHOOSE_THEN `b:A->bool` STRIP_ASSUME_TAC)
     (MATCH_MP MATROID_SUBSET_CONTAINS_BASIS)), part, part2, sufficient;
|miz}));;

let MATROID_CHOOSE_SUBSPACE = Miz3_inline.prove
 (`!(m:A matroid) s n.
        s SUBSET matroid_set m /\
        (matroid_finite_dim m s ==> n <= matroid_dim m s)
        ==> ?t. matroid_subspace m t /\ t SUBSET matroid_span m s /\
                matroid_finite_dim m t /\ matroid_dim m t = n`,
  ("@binding:Library/matroids.ml:1625:4:MATROID_CHOOSE_SUBSPACE:0", {miz|!(m:(A)matroid) s n. (s SUBSET matroid_set m /\
(matroid_finite_dim m s ==> n <= matroid_dim m s)
==> (exists t.
         matroid_subspace m t /\
         t SUBSET matroid_span m s /\
         matroid_finite_dim m t /\
         matroid_dim m t = n))
proof
  let m be (A)matroid;
  let s be A->bool;
  let n be num;
  assume s SUBSET matroid_set m /\
  (matroid_finite_dim m s ==> n <= matroid_dim m s) [hyp];
  now [sufficient]
    let b be A->bool;
    assume b SUBSET s [hyp2];
    assume matroid_independent m b [hyp3];
    assume FINITE b [hyp4];
    assume CARD b = n [hyp5];
    thus exists t.
        matroid_subspace m t /\
        t SUBSET matroid_span m s /\
        matroid_finite_dim m t /\
        matroid_dim m t = n
    proof
      take matroid_span m b;
      b SUBSET matroid_set m [fact] by ASM SET_TAC [], hyp, hyp2, hyp3, hyp4, hyp5;
    qed by ASM_SIMP_TAC
      [MATROID_SUBSPACE_SPAN;
      MATROID_SPAN_MONO;
      MATROID_DIM_EQ_CARD;
      MATROID_FINITE_DIM_SPAN;
      MATROID_DIM_SPAN;
      FINITE_IMP_MATROID_FINITE_DIM], hyp, hyp2, hyp3, hyp4, hyp5, fact;
  end;
qed by FIRST_ASSUM
  ((o)
     ((o) (X_CHOOSE_THEN `b:A->bool` STRIP_ASSUME_TAC)
        (REWRITE_RULE [HAS_SIZE])) (MATCH_MP MATROID_CHOOSE_SUBSET)), hyp, sufficient;
|miz}));;

let MATROID_LOWDIM_EXPAND_BASIS = Miz3_inline.prove
 (`!m (s:A->bool) n.
        matroid_finite_dim m s /\ matroid_dim m s <= n /\
        (matroid_finite_dimensional m ==> n <= matroid_dimension m)
        ==> ?b. b HAS_SIZE n /\ matroid_independent m b /\
                matroid_span m s SUBSET matroid_span m b`,
  ("@binding:Library/matroids.ml:1640:4:MATROID_LOWDIM_EXPAND_BASIS:0", {miz|!(m:(A)matroid) s n. (matroid_finite_dim m s /\
matroid_dim m s <= n /\
(matroid_finite_dimensional m ==> n <= matroid_dimension m)
==> (exists b.
         b HAS_SIZE n /\
         matroid_independent m b /\
         matroid_span m s SUBSET matroid_span m b))
proof
  let m be (A)matroid;
  let s be A->bool;
  let n be num;
  assume matroid_finite_dim m s /\
  matroid_dim m s <= n /\
  (matroid_finite_dimensional m ==> n <= matroid_dimension m) [hyp];
  matroid_finite_dim m s [part] by MESON_TAC, hyp;
  matroid_dim m s <= n [part2] by MESON_TAC, hyp;
  matroid_finite_dimensional m ==> n <= matroid_dimension m [part3] by MESON_TAC, hyp;
  now [sufficient]
    assume s SUBSET matroid_set m [hyp2];
    thus (exists b.
         FINITE b /\
         b SUBSET s /\
         matroid_independent m b /\
         matroid_span m b = matroid_span m s)
    ==> (exists b.
             b HAS_SIZE n /\
             matroid_independent m b /\
             matroid_span m s SUBSET matroid_span m b)
    proof
      now [sufficient2]
        let b be A->bool;
        assume FINITE b [hyp3];
        assume b SUBSET s [hyp4];
        assume matroid_independent m b [hyp5];
        assume matroid_span m b = matroid_span m s [hyp6];
        thus exists b.
            b HAS_SIZE n /\
            matroid_independent m b /\
            matroid_span m s SUBSET matroid_span m b
        proof
          now [sufficient3]
            let d be A->bool;
            assume b SUBSET d [hyp7];
            assume matroid_basis m d [hyp8];
            thus exists b.
                b HAS_SIZE n /\
                matroid_independent m b /\
                matroid_span m s SUBSET matroid_span m b
            proof
              CARD b <= n /\ (FINITE d ==> n <= CARD d) [first]
              proof
                thus CARD b <= n by ASM_MESON_TAC [MATROID_DIM_EQ_CARD; MATROID_SPAN_DIM_EQ; SUBSET], part, part2, part3, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8;
                thus FINITE d ==> n <= CARD d
                proof
                  assume FINITE d [hyp9];
                  matroid_finite_dimensional m [first2] by ASM_MESON_TAC [matroid_finite_dimensional; matroid_basis], part, part2, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9;
                  n <= matroid_dimension m ==> n <= CARD d [second] by ASM_MESON_TAC [MATROID_DIMENSION_UNIQUE; HAS_SIZE], part, part2, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9;
                  (matroid_finite_dimensional m ==> n <= matroid_dimension m)
                  ==> n <= CARD d [sufficient6] by ANTS_TAC, part, part2, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, first2, second;
                qed by MATCH_MP_TAC, sufficient6, part3;
              end;
              (exists t. b SUBSET t /\ t SUBSET d /\ t HAS_SIZE n)
              ==> (exists b.
                       b HAS_SIZE n /\
                       matroid_independent m b /\
                       matroid_span m s SUBSET matroid_span m b) [second2]
              proof
                now [sufficient8]
                  let c be A->bool;
                  thus b SUBSET c /\ c SUBSET d /\ c HAS_SIZE n
                  ==> c HAS_SIZE n /\
                      matroid_independent m c /\
                      matroid_span m s SUBSET matroid_span m c
                  proof
                    assume b SUBSET c /\ c SUBSET d /\ c HAS_SIZE n [hyp10];
                    b SUBSET c [part4] by MESON_TAC, hyp10;
                    c SUBSET d [part5] by MESON_TAC, hyp10;
                    c HAS_SIZE n [part6] by MESON_TAC, hyp10;
                    matroid_independent m c /\ matroid_span m s SUBSET matroid_span m c [sufficient9]
                    proof
                      thus matroid_independent m c by ASM_MESON_TAC [matroid_basis; MATROID_INDEPENDENT_MONO], part, part2, part3, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, part4, part5, part6;
                      thus matroid_span m s SUBSET matroid_span m c by ASM_MESON_TAC [MATROID_SPAN_MONO; SUBSET; MATROID_BASIS_IMP_SUBSET], part, part2, part3, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, part4, part5, part6;
                    end;
                  qed by ASM_REWRITE_TAC [], part, part2, part3, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, part4, part5, part6, sufficient9;
                end;
                forall t.
                    b SUBSET t /\ t SUBSET d /\ t HAS_SIZE n
                    ==> t HAS_SIZE n /\
                        matroid_independent m t /\
                        matroid_span m s SUBSET matroid_span m t [sufficient7] by X_GEN_TAC `c:A->bool`, part, part2, part3, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, sufficient8;
              qed by MATCH_MP_TAC MONO_EXISTS, sufficient7;
              (CARD b <= n /\ (FINITE d ==> n <= CARD d)
               ==> (exists t. b SUBSET t /\ t SUBSET d /\ t HAS_SIZE n))
              ==> (exists b.
                       b HAS_SIZE n /\
                       matroid_independent m b /\
                       matroid_span m s SUBSET matroid_span m b) [sufficient5] by ANTS_TAC, part, part2, part3, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, first, second2;
              (b SUBSET d /\ FINITE b /\ CARD b <= n /\ (FINITE d ==> n <= CARD d)
               ==> (exists t. b SUBSET t /\ t SUBSET d /\ t HAS_SIZE n))
              ==> (exists b.
                       b HAS_SIZE n /\
                       matroid_independent m b /\
                       matroid_span m s SUBSET matroid_span m b) [sufficient4] by ASM_REWRITE_TAC [], part, part2, part3, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, sufficient5;
            qed by MP_TAC
              (ISPECL
                 [`n:num`; `b:A->bool`; `d:A->bool`]
                 CHOOSE_SUBSET_BETWEEN), part, part2, part3, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, sufficient4;
          end;
        qed by FIRST_ASSUM
          ((o) (X_CHOOSE_THEN `d:A->bool` STRIP_ASSUME_TAC)
             (MATCH_MP MATROID_INDEPENDENT_EXTENDS_TO_BASIS)), part, part2, part3, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient3;
      end;
    qed by DISCH_THEN (X_CHOOSE_THEN `b:A->bool` STRIP_ASSUME_TAC), part, part2, part3, hyp2, sufficient2;
  end;
qed by FIRST_ASSUM
  ((o) (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)
     (GEN_REWRITE_RULE I [MATROID_FINITE_DIM_BASIS])), part, part2, part3, sufficient;
|miz}));;

let MATROID_LOWDIM_EXPAND_DIMENSION = Miz3_inline.prove
 (`!m (s:A->bool) n.
        matroid_finite_dim m s /\ matroid_dim m s <= n /\
        (matroid_finite_dimensional m ==> n <= matroid_dimension m)
        ==> ?t. matroid_finite_dim m t /\ matroid_dim m t = n /\
                matroid_span m s SUBSET matroid_span m t`,
  ("@binding:Library/matroids.ml:1666:4:MATROID_LOWDIM_EXPAND_DIMENSION:0", {miz|!(m:(A)matroid) s n. (matroid_finite_dim m s /\
matroid_dim m s <= n /\
(matroid_finite_dimensional m ==> n <= matroid_dimension m)
==> (exists t.
         matroid_finite_dim m t /\
         matroid_dim m t = n /\
         matroid_span m s SUBSET matroid_span m t))
proof
  let m be (A)matroid;
  let s be A->bool;
  let n be num;
  assume matroid_finite_dim m s /\
  matroid_dim m s <= n /\
  (matroid_finite_dimensional m ==> n <= matroid_dimension m) [hyp];
  exists b.
      b HAS_SIZE n /\
      matroid_independent m b /\
      matroid_span m s SUBSET matroid_span m b [fact] by MATCH_MP MATROID_LOWDIM_EXPAND_BASIS, hyp;
  now [sufficient3]
    let t be A->bool;
    thus t HAS_SIZE n /\
    matroid_independent m t /\
    matroid_span m s SUBSET matroid_span m t
    ==> matroid_finite_dim m t /\
        matroid_dim m t = n /\
        matroid_span m s SUBSET matroid_span m t
    proof
      (FINITE t /\ CARD t = n) /\
      matroid_independent m t /\
      matroid_span m s SUBSET matroid_span m t
      ==> matroid_finite_dim m t /\
          matroid_dim m t = n /\
          matroid_span m s SUBSET matroid_span m t [sufficient4]
      proof
        assume (FINITE t /\ CARD t = n) /\
        matroid_independent m t /\
        matroid_span m s SUBSET matroid_span m t [hyp2];
      qed by ASM_SIMP_TAC
        [MATROID_DIM_EQ_CARD;
        FINITE_IMP_MATROID_FINITE_DIM;
        MATROID_INDEPENDENT_IMP_SUBSET], hyp2;
    qed by REWRITE_TAC [HAS_SIZE], sufficient4;
  end;
  forall b.
      b HAS_SIZE n /\
      matroid_independent m b /\
      matroid_span m s SUBSET matroid_span m b
      ==> matroid_finite_dim m b /\
          matroid_dim m b = n /\
          matroid_span m s SUBSET matroid_span m b [sufficient2] by X_GEN_TAC `t:A->bool`, hyp, sufficient3;
  (exists b.
       b HAS_SIZE n /\
       matroid_independent m b /\
       matroid_span m s SUBSET matroid_span m b)
  ==> (exists t.
           matroid_finite_dim m t /\
           matroid_dim m t = n /\
           matroid_span m s SUBSET matroid_span m t) [sufficient] by MATCH_MP_TAC MONO_EXISTS, sufficient2;
qed by MATCH_MP_TAC, sufficient, fact;
|miz}));;

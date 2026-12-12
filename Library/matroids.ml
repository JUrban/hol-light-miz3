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
   [(Miz3_inline.theorem "@binding:Library/matroids.ml:33:5:MATROID_SPAN_SUBSET:0" {miz|!(m:(A)matroid) (s:A->bool).
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
    ==> (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (s:A->bool) SUBSET
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  ((o) (map (GEN (parse_term \"m:A matroid\"))) CONJUNCTS\n     (REWRITE_RULE ((CONJUNCT1 matroid_tybij) ::\n        (map\n           ((o) ((o) (REWRITE_RULE []) (ONCE_REWRITE_RULE [FUN_EQ_THM])) SYM)\n           [matroid_set; matroid_span]))\n        (SPEC (parse_term \"dest_matroid(m:A matroid)\")\n           (CONJUNCT2 matroid_tybij)))) 0)";
|miz});(Miz3_inline.theorem "@binding:Library/matroids.ml:33:26:MATROID_SPAN_SUPERSET:0" {miz|!(m:(A)matroid) (s:A->bool).
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
    ==> (s:A->bool) SUBSET
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (s:A->bool) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  ((o) (map (GEN (parse_term \"m:A matroid\"))) CONJUNCTS\n     (REWRITE_RULE ((CONJUNCT1 matroid_tybij) ::\n        (map\n           ((o) ((o) (REWRITE_RULE []) (ONCE_REWRITE_RULE [FUN_EQ_THM])) SYM)\n           [matroid_set; matroid_span]))\n        (SPEC (parse_term \"dest_matroid(m:A matroid)\")\n           (CONJUNCT2 matroid_tybij)))) 1)";
|miz});(Miz3_inline.theorem "@binding:Library/matroids.ml:33:49:MATROID_SPAN_MONO:0" {miz|!(m:(A)matroid) (s:A->bool) (t:A->bool).
    (s:A->bool) SUBSET (t:A->bool) /\
    (t:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
    ==> (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (s:A->bool) SUBSET
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (t:A->bool) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  ((o) (map (GEN (parse_term \"m:A matroid\"))) CONJUNCTS\n     (REWRITE_RULE ((CONJUNCT1 matroid_tybij) ::\n        (map\n           ((o) ((o) (REWRITE_RULE []) (ONCE_REWRITE_RULE [FUN_EQ_THM])) SYM)\n           [matroid_set; matroid_span]))\n        (SPEC (parse_term \"dest_matroid(m:A matroid)\")\n           (CONJUNCT2 matroid_tybij)))) 2)";
|miz});(Miz3_inline.theorem "@binding:Library/matroids.ml:34:5:MATROID_SPAN_SPAN:0" {miz|!(m:(A)matroid) (s:A->bool).
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
    ==> (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        ((matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (s:A->bool)) =
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (s:A->bool) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  ((o) (map (GEN (parse_term \"m:A matroid\"))) CONJUNCTS\n     (REWRITE_RULE ((CONJUNCT1 matroid_tybij) ::\n        (map\n           ((o) ((o) (REWRITE_RULE []) (ONCE_REWRITE_RULE [FUN_EQ_THM])) SYM)\n           [matroid_set; matroid_span]))\n        (SPEC (parse_term \"dest_matroid(m:A matroid)\")\n           (CONJUNCT2 matroid_tybij)))) 3)";
|miz});(Miz3_inline.theorem "@binding:Library/matroids.ml:34:24:MATROID_SPAN_FINITARY:0" {miz|!(m:(A)matroid) (s:A->bool) (x:A).
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (x:A) IN
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (s:A->bool)
    ==> (?(s':A->bool).
             (FINITE:(A->bool)->bool) (s':A->bool) /\
             (s':A->bool) SUBSET (s:A->bool) /\
             (x:A) IN
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s':A->bool)) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  ((o) (map (GEN (parse_term \"m:A matroid\"))) CONJUNCTS\n     (REWRITE_RULE ((CONJUNCT1 matroid_tybij) ::\n        (map\n           ((o) ((o) (REWRITE_RULE []) (ONCE_REWRITE_RULE [FUN_EQ_THM])) SYM)\n           [matroid_set; matroid_span]))\n        (SPEC (parse_term \"dest_matroid(m:A matroid)\")\n           (CONJUNCT2 matroid_tybij)))) 4)";
|miz});(Miz3_inline.theorem "@binding:Library/matroids.ml:34:47:MATROID_SPAN_EXCHANGE:0" {miz|!(m:(A)matroid) (s:A->bool) (x:A) (y:A).
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (x:A) IN (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (y:A) IN
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    ((x:A) INSERT (s:A->bool)) /\
    ~((y:A) IN
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      (s:A->bool))
    ==> (x:A) IN
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        ((y:A) INSERT (s:A->bool)) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  ((o) (map (GEN (parse_term \"m:A matroid\"))) CONJUNCTS\n     (REWRITE_RULE ((CONJUNCT1 matroid_tybij) ::\n        (map\n           ((o) ((o) (REWRITE_RULE []) (ONCE_REWRITE_RULE [FUN_EQ_THM])) SYM)\n           [matroid_set; matroid_span]))\n        (SPEC (parse_term \"dest_matroid(m:A matroid)\")\n           (CONJUNCT2 matroid_tybij)))) 5)";
|miz})];;

let MATROID_SPAN_INC = Miz3_inline.prove
 (`!(m:A matroid) s x.
        s SUBSET matroid_set m /\ x IN s ==> x IN matroid_span m s`,
  ("@binding:Library/matroids.ml:41:4:MATROID_SPAN_INC:0", {miz|!(m:(A)matroid) (s:A->bool) (x:A).
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (x:A) IN (s:A->bool)
    ==> (x:A) IN
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (s:A->bool) [1] by MESON_TAC [MATROID_SPAN_SUPERSET; SUBSET];
|miz}));;

let SUBSET_MATROID_SPAN = Miz3_inline.prove
 (`!(m:A matroid) s t.
        s SUBSET matroid_set m /\ t SUBSET matroid_set m
        ==> (matroid_span m s SUBSET matroid_span m t <=>
             s SUBSET matroid_span m t)`,
  ("@binding:Library/matroids.ml:46:4:SUBSET_MATROID_SPAN:0", {miz|!(m:(A)matroid) (s:A->bool) (t:A->bool).
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (t:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
    ==> ((matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (s:A->bool) SUBSET
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (t:A->bool)) =
        ((s:A->bool) SUBSET
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (t:A->bool)) [1] by MESON_TAC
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
  ("@binding:Library/matroids.ml:54:4:MATROID_SPAN_MINIMAL:0", {miz|!(m:(A)matroid) (s:A->bool) (t:A->bool).
    (t:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (s:A->bool) SUBSET
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (t:A->bool)
    ==> (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (s:A->bool) SUBSET
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (t:A->bool) [1] by MESON_TAC [SUBSET_MATROID_SPAN; MATROID_SPAN_SUBSET; SUBSET_TRANS];
|miz}));;

let MATROID_SPAN_SET = Miz3_inline.prove
 (`!(m:A matroid). matroid_span m (matroid_set m) = matroid_set m`,
  ("@binding:Library/matroids.ml:61:4:MATROID_SPAN_SET:0", {miz|!(m:(A)matroid).
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    ((matroid_set:(A)matroid->A->bool) (m:(A)matroid)) =
    (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [1]
proof
  !(m:(A)matroid).
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      ((matroid_set:(A)matroid->A->bool) (m:(A)matroid)) SUBSET
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid) SUBSET
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      ((matroid_set:(A)matroid->A->bool) (m:(A)matroid)) [2]
    by MESON_TAC [MATROID_SPAN_SUPERSET; SUBSET_REFL; MATROID_SPAN_SUBSET];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM SUBSET_ANTISYM_EQ]),2;
|miz}));;

let MATROID_SPAN_EQ = Miz3_inline.prove
 (`!(m:A matroid) s t.
        s SUBSET matroid_set m /\ t SUBSET matroid_set m
        ==> (matroid_span m s = matroid_span m t <=>
             s SUBSET matroid_span m t /\ t SUBSET matroid_span m s)`,
  ("@binding:Library/matroids.ml:66:4:MATROID_SPAN_EQ:0", {miz|!(m:(A)matroid) (s:A->bool) (t:A->bool).
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (t:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
    ==> ((matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (s:A->bool) =
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (t:A->bool)) =
        ((s:A->bool) SUBSET
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (t:A->bool) /\
         (t:A->bool) SUBSET
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (s:A->bool)) [1] by SIMP_TAC [GSYM SUBSET_ANTISYM_EQ; SUBSET_MATROID_SPAN];
|miz}));;

let MATROID_SPAN_EQ_SET = Miz3_inline.prove
 (`!(m:A matroid) s.
        s SUBSET matroid_set m
        ==> (matroid_span m s = matroid_set m <=>
             matroid_set m SUBSET matroid_span m s)`,
  ("@binding:Library/matroids.ml:73:4:MATROID_SPAN_EQ_SET:0", {miz|!(m:(A)matroid) (s:A->bool).
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
    ==> ((matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (s:A->bool) =
         (matroid_set:(A)matroid->A->bool) (m:(A)matroid)) =
        ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) SUBSET
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (s:A->bool)) [1] by MESON_TAC [MATROID_SPAN_EQ; SUBSET_REFL; MATROID_SPAN_SET];
|miz}));;

let MATROID_SPAN_SUBSET_EQ = Miz3_inline.prove
 (`!(m:A matroid) s t.
        s SUBSET t /\ t SUBSET matroid_set m
        ==> (matroid_span m s = matroid_span m t <=>
             t SUBSET matroid_span m s)`,
  ("@binding:Library/matroids.ml:80:4:MATROID_SPAN_SUBSET_EQ:0", {miz|!(m:(A)matroid) (s:A->bool) (t:A->bool).
    (s:A->bool) SUBSET (t:A->bool) /\
    (t:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
    ==> ((matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (s:A->bool) =
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (t:A->bool)) =
        ((t:A->bool) SUBSET
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (s:A->bool)) [1] by MESON_TAC [MATROID_SPAN_EQ; SUBSET_TRANS; MATROID_SPAN_SUPERSET];
|miz}));;

let MATROID_SPAN_INTER_SUBSET = Miz3_inline.prove
 (`!(m:A matroid) s t.
        s SUBSET matroid_set m /\ t SUBSET matroid_set m
        ==> matroid_span m (s INTER t) SUBSET
            matroid_span m s INTER matroid_span m t`,
  ("@binding:Library/matroids.ml:87:4:MATROID_SPAN_INTER_SUBSET:0", {miz|!(m:(A)matroid) (s:A->bool) (t:A->bool).
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (t:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
    ==> (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        ((s:A->bool) INTER (t:A->bool)) SUBSET
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (s:A->bool) INTER
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (t:A->bool) [1]
proof
  !(t:A->bool) (s:A->bool) (m:(A)matroid).
      (t:A->bool) SUBSET
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
      ==> (s:A->bool) SUBSET
          (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
      ==> (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          ((s:A->bool) INTER (t:A->bool)) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (s:A->bool) [2]
  proof
    let t s be A->bool;
    let m be (A)matroid;
    assume (t:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [3];
    assume (s:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [4];
    (s:A->bool) INTER (t:A->bool) SUBSET (s:A->bool) /\
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM SET_TAC []),4,3;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MATROID_SPAN_MONO),4,3,5;
  !(s:A->bool) (t:A->bool) (m:(A)matroid).
      (t:A->bool) SUBSET
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
      ==> (s:A->bool) SUBSET
          (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
      ==> (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          ((s:A->bool) INTER (t:A->bool)) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (t:A->bool) [6]
  proof
    let s t be A->bool;
    let m be (A)matroid;
    assume (t:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [7];
    assume (s:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [8];
    (s:A->bool) INTER (t:A->bool) SUBSET (t:A->bool) /\
    (t:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [9]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM SET_TAC []),8,7;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MATROID_SPAN_MONO),8,7,9;
  !(m:(A)matroid) (s:A->bool) (t:A->bool).
      (s:A->bool) SUBSET
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
      (t:A->bool) SUBSET
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
      ==> (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          ((s:A->bool) INTER (t:A->bool)) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (s:A->bool) /\
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          ((s:A->bool) INTER (t:A->bool)) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (t:A->bool) [10]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SUBSET_INTER]),10;
|miz}));;

let MATROID_SPAN_UNION = Miz3_inline.prove
 (`!(m:A matroid) s t.
        s SUBSET matroid_set m /\ t SUBSET matroid_set m
        ==> matroid_span m (s UNION t) =
            matroid_span m (matroid_span m s UNION matroid_span m t)`,
  ("@binding:Library/matroids.ml:95:4:MATROID_SPAN_UNION:0", {miz|!(m:(A)matroid) (s:A->bool) (t:A->bool).
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (t:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
    ==> (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        ((s:A->bool) UNION (t:A->bool)) =
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        ((matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (s:A->bool) UNION
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (t:A->bool)) [1]
proof
  !(s:A->bool) (t:A->bool) (m:(A)matroid).
      (t:A->bool) SUBSET
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
      ==> (s:A->bool) SUBSET
          (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
      ==> (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          ((s:A->bool) UNION (t:A->bool)) =
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          ((matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (s:A->bool) UNION
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (t:A->bool)) [2]
  proof
    let s t be A->bool;
    let m be (A)matroid;
    assume (t:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [3];
    assume (s:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [4];
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (s:A->bool) UNION
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (t:A->bool) SUBSET
    (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC
  [UNION_SUBSET; MATROID_SPAN_SUBSET; MATROID_SPAN_MONO; SUBSET_UNION]),4,3;
    (s:A->bool) UNION (t:A->bool) SUBSET
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (s:A->bool) UNION
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (t:A->bool) /\
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (s:A->bool) UNION
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (t:A->bool) SUBSET
    (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC
  [MATROID_SPAN_SUPERSET;
  SET_RULE
    (parse_term
       "s SUBSET s' /\\ t SUBSET t' ==> s UNION t SUBSET s' UNION t'")]),4,3,5;
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    ((s:A->bool) UNION (t:A->bool)) SUBSET
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    ((matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
     (s:A->bool) UNION
     (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
     (t:A->bool)) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MATROID_SPAN_MONO),4,3,6;
    (s:A->bool) UNION (t:A->bool) SUBSET
    (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (s:A->bool) UNION
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (t:A->bool) SUBSET
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    ((s:A->bool) UNION (t:A->bool)) [8]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC
  [UNION_SUBSET; MATROID_SPAN_SUBSET; MATROID_SPAN_MONO; SUBSET_UNION]),4,3;
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    ((matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
     (s:A->bool) UNION
     (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
     (t:A->bool)) SUBSET
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    ((s:A->bool) UNION (t:A->bool)) [9]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MATROID_SPAN_MINIMAL),4,3,8;
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    ((s:A->bool) UNION (t:A->bool)) SUBSET
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    ((matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
     (s:A->bool) UNION
     (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
     (t:A->bool)) /\
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    ((matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
     (s:A->bool) UNION
     (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
     (t:A->bool)) SUBSET
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    ((s:A->bool) UNION (t:A->bool)) [10]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,3,7,9;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC SUBSET_ANTISYM),4,3,10;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let MATROID_SPAN_UNION_LEFT = Miz3_inline.prove
 (`!(m:A matroid) s t.
        s SUBSET matroid_set m /\ t SUBSET matroid_set m
        ==> matroid_span m (s UNION t) =
            matroid_span m (matroid_span m s UNION t)`,
  ("@binding:Library/matroids.ml:108:4:MATROID_SPAN_UNION_LEFT:0", {miz|!(m:(A)matroid) (s:A->bool) (t:A->bool).
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (t:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
    ==> (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        ((s:A->bool) UNION (t:A->bool)) =
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        ((matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (s:A->bool) UNION
         (t:A->bool)) [1] by ASM_MESON_TAC [MATROID_SPAN_UNION; MATROID_SPAN_SPAN; MATROID_SPAN_SUBSET];
|miz}));;

let MATROID_SPAN_UNION_RIGHT = Miz3_inline.prove
 (`!(m:A matroid) s t.
        s SUBSET matroid_set m /\ t SUBSET matroid_set m
        ==> matroid_span m (s UNION t) =
            matroid_span m (s UNION matroid_span m t)`,
  ("@binding:Library/matroids.ml:115:4:MATROID_SPAN_UNION_RIGHT:0", {miz|!(m:(A)matroid) (s:A->bool) (t:A->bool).
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (t:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
    ==> (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        ((s:A->bool) UNION (t:A->bool)) =
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        ((s:A->bool) UNION
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (t:A->bool)) [1] by ASM_MESON_TAC [MATROID_SPAN_UNION; MATROID_SPAN_SPAN; MATROID_SPAN_SUBSET];
|miz}));;

let MATROID_SPAN_UNION_SUBSET = Miz3_inline.prove
 (`!(m:A matroid) s t.
        s SUBSET matroid_set m /\ t SUBSET matroid_set m
        ==> matroid_span m s UNION matroid_span m t SUBSET
            matroid_span m (s UNION t)`,
  ("@binding:Library/matroids.ml:122:4:MATROID_SPAN_UNION_SUBSET:0", {miz|!(m:(A)matroid) (s:A->bool) (t:A->bool).
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (t:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
    ==> (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (s:A->bool) UNION
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (t:A->bool) SUBSET
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        ((s:A->bool) UNION (t:A->bool)) [1]
proof
  !(m:(A)matroid) (s:A->bool) (t:A->bool).
      (t:A->bool) SUBSET
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
      ==> (s:A->bool) SUBSET
          (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
      ==> (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (s:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          ((s:A->bool) UNION (t:A->bool)) [2]
  proof
    let m be (A)matroid;
    let s t be A->bool;
    assume (t:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [3];
    assume (s:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [4];
    (s:A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
    (s:A->bool) UNION (t:A->bool) SUBSET
    (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM SET_TAC []),4,3;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MATROID_SPAN_MONO),4,3,5;
  !(m:(A)matroid) (s:A->bool) (t:A->bool).
      (t:A->bool) SUBSET
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
      ==> (s:A->bool) SUBSET
          (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
      ==> (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (t:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          ((s:A->bool) UNION (t:A->bool)) [6]
  proof
    let m be (A)matroid;
    let s t be A->bool;
    assume (t:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [7];
    assume (s:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [8];
    (t:A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
    (s:A->bool) UNION (t:A->bool) SUBSET
    (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [9]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM SET_TAC []),8,7;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MATROID_SPAN_MONO),8,7,9;
  !(m:(A)matroid) (s:A->bool) (t:A->bool).
      (s:A->bool) SUBSET
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
      (t:A->bool) SUBSET
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
      ==> (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (s:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          ((s:A->bool) UNION (t:A->bool)) /\
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (t:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          ((s:A->bool) UNION (t:A->bool)) [10]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [UNION_SUBSET]),10;
|miz}));;

let MATROID_SPAN_EXCHANGE_DELETE = Miz3_inline.prove
 (`!(m:A matroid) a b s.
        s SUBSET matroid_set m /\
        b IN matroid_set m /\
        a IN matroid_span m s /\
        ~(a IN matroid_span m (s DELETE b))
        ==> b IN matroid_span m (a INSERT (s DELETE b))`,
  ("@binding:Library/matroids.ml:130:4:MATROID_SPAN_EXCHANGE_DELETE:0", {miz|!(m:(A)matroid) (a:A) (b:A) (s:A->bool).
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (b:A) IN (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (a:A) IN
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (s:A->bool) /\
    ~((a:A) IN
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      ((s:A->bool) DELETE (b:A)))
    ==> (b:A) IN
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        ((a:A) INSERT ((s:A->bool) DELETE (b:A))) [1]
proof
  !(m:(A)matroid) (a:A) (b:A) (s:A->bool).
      ~((a:A) IN
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        ((s:A->bool) DELETE (b:A)))
      ==> (a:A) IN
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (s:A->bool)
      ==> (b:A) IN (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
      ==> (s:A->bool) SUBSET
          (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
      ==> (b:A) IN
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          ((a:A) INSERT ((s:A->bool) DELETE (b:A))) [2]
  proof
    let m be (A)matroid;
    let a b be A;
    let s be A->bool;
    assume ~((a:A) IN
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             ((s:A->bool) DELETE (b:A))) [3];
    assume (a:A) IN
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (s:A->bool) [4];
    assume (b:A) IN (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [5];
    assume (s:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [6];
    (s:A->bool) DELETE (b:A) SUBSET
    (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [7]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM SET_TAC []),6,5,4,3;
    (s:A->bool) SUBSET (b:A) INSERT ((s:A->bool) DELETE (b:A)) /\
    (b:A) INSERT ((s:A->bool) DELETE (b:A)) SUBSET
    (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [8]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM SET_TAC []),6,5,3;
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (s:A->bool) SUBSET
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    ((b:A) INSERT ((s:A->bool) DELETE (b:A))) [9]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC MATROID_SPAN_MONO),6,5,3,8;
    (a:A) IN
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    ((b:A) INSERT ((s:A->bool) DELETE (b:A))) [10]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MATCH_MP_TAC
     (MATCH_MP (SET_RULE (parse_term "x IN s ==> s SUBSET t ==> x IN t"))))),6,5,4,3,9;
    (s:A->bool) DELETE (b:A) SUBSET
    (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (a:A) IN
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    ((b:A) INSERT ((s:A->bool) DELETE (b:A))) [11]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,7,10;
    (s:A->bool) DELETE (b:A) SUBSET
    (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (b:A) IN (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (a:A) IN
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    ((b:A) INSERT ((s:A->bool) DELETE (b:A))) /\
    ~((a:A) IN
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      ((s:A->bool) DELETE (b:A))) [12]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,11;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC MATROID_SPAN_EXCHANGE),6,5,4,3,12;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let MATROID_SPAN_UNION_EQ = Miz3_inline.prove
 (`!m s t:A->bool.
        s SUBSET matroid_set m /\ t SUBSET matroid_set m
        ==> (matroid_span m (s UNION t) = matroid_span m t <=>
             s SUBSET matroid_span m t)`,
  ("@binding:Library/matroids.ml:143:4:MATROID_SPAN_UNION_EQ:0", {miz|!(m:(A)matroid) (s:A->bool) (t:A->bool).
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (t:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
    ==> ((matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         ((s:A->bool) UNION (t:A->bool)) =
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (t:A->bool)) =
        ((s:A->bool) SUBSET
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (t:A->bool)) [1]
proof
  !(s:A->bool) (t:A->bool) (m:(A)matroid).
      (t:A->bool) SUBSET
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
      ==> (s:A->bool) SUBSET
          (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
      ==> ((matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           ((s:A->bool) UNION (t:A->bool)) =
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (t:A->bool)) =
          ((s:A->bool) SUBSET
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (t:A->bool)) [2]
  proof
    let s t be A->bool;
    let m be (A)matroid;
    assume (t:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [3];
    assume (s:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [4];
    ((matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
     (t:A->bool) =
     (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
     ((s:A->bool) UNION (t:A->bool))) =
    ((s:A->bool) SUBSET
     (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
     (t:A->bool) /\
     (t:A->bool) SUBSET
     (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
     (t:A->bool))
    ==> ((matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         ((s:A->bool) UNION (t:A->bool)) =
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (t:A->bool)) =
        ((s:A->bool) SUBSET
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (t:A->bool)) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [MATROID_SPAN_SUPERSET]),4,3;
    ((t:A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
     (s:A->bool) UNION (t:A->bool) SUBSET
     (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
     ==> ((matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (t:A->bool) =
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          ((s:A->bool) UNION (t:A->bool))) =
         ((s:A->bool) UNION (t:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (t:A->bool)))
    ==> ((matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         ((s:A->bool) UNION (t:A->bool)) =
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (t:A->bool)) =
        ((s:A->bool) SUBSET
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (t:A->bool)) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [UNION_SUBSET; SUBSET_UNION]),4,3,5;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "m:A matroid";
     parse_term "t:A->bool";
     parse_term "s UNION t:A->bool"] MATROID_SPAN_SUBSET_EQ)),4,3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let MATROID_SPAN_INSERT_EQ = Miz3_inline.prove
 (`!(m:A matroid) s x.
        s SUBSET matroid_set m /\ x IN matroid_set m
        ==> (matroid_span m (x INSERT s) = matroid_span m s <=>
             x IN matroid_span m s)`,
  ("@binding:Library/matroids.ml:154:4:MATROID_SPAN_INSERT_EQ:0", {miz|!(m:(A)matroid) (s:A->bool) (x:A).
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (x:A) IN (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
    ==> ((matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         ((x:A) INSERT (s:A->bool)) =
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (s:A->bool)) =
        ((x:A) IN
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (s:A->bool)) [1]
proof
  !(m:(A)matroid) (s:A->bool) (x:A).
      (s:A->bool) SUBSET
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
      (x:A) IN (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
      ==> ((matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           ({(x:A)} UNION (s:A->bool)) =
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (s:A->bool)) =
          ((x:A) IN
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (s:A->bool)) [2]
    by MESON_TAC [GSYM SING_SUBSET; MATROID_SPAN_UNION_EQ];
qed
  by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [SET_RULE (parse_term "x INSERT s = {x} UNION s")]),2;
|miz}));;

let MATROID_SPAN_DELETE_EQ = Miz3_inline.prove
 (`!(m:A matroid) s x.
        x IN s /\ s SUBSET matroid_set m
        ==> (matroid_span m (s DELETE x) = matroid_span m s <=>
             x IN matroid_span m (s DELETE x))`,
  ("@binding:Library/matroids.ml:162:4:MATROID_SPAN_DELETE_EQ:0", {miz|!(m:(A)matroid) (s:A->bool) (x:A).
    (x:A) IN (s:A->bool) /\
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
    ==> ((matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         ((s:A->bool) DELETE (x:A)) =
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (s:A->bool)) =
        ((x:A) IN
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         ((s:A->bool) DELETE (x:A))) [1]
proof
  !(m:(A)matroid) (s:A->bool) (x:A).
      (x:A) IN (s:A->bool) /\
      (s:A->bool) SUBSET
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
      ==> ((s:A->bool) SUBSET
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           ((s:A->bool) DELETE (x:A))) =
          ((x:A) IN
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           ((s:A->bool) DELETE (x:A))) [2]
    by ASM_MESON_TAC
  [MATROID_SPAN_SUPERSET;
  SET_RULE
    (parse_term "x IN s ==> (s SUBSET t <=> x IN t /\\ s DELETE x SUBSET t)")];
qed
  by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [MATROID_SPAN_SUBSET_EQ; DELETE_SUBSET]),2;
|miz}));;

let MATROID_SPAN_TRANS = Miz3_inline.prove
 (`!(m:A matroid) x y s.
        s SUBSET matroid_set m /\
        x IN matroid_span m s /\
        y IN matroid_span m (x INSERT s)
        ==> y IN matroid_span m s`,
  ("@binding:Library/matroids.ml:171:4:MATROID_SPAN_TRANS:0", {miz|!(m:(A)matroid) (x:A) (y:A) (s:A->bool).
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (x:A) IN
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (s:A->bool) /\
    (y:A) IN
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    ((x:A) INSERT (s:A->bool))
    ==> (y:A) IN
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (s:A->bool) [1] by MESON_TAC [SUBSET; MATROID_SPAN_SUBSET; MATROID_SPAN_INSERT_EQ];
|miz}));;

let MATROID_SPAN_FINITARY_GEN = Miz3_inline.prove
 (`!(m:A matroid) s k.
        s SUBSET matroid_set m /\
        FINITE k /\ k SUBSET matroid_span m s
        ==> exists s'. FINITE s' /\ s' SUBSET s /\ k SUBSET matroid_span m s'`,
  ("@binding:Library/matroids.ml:179:4:MATROID_SPAN_FINITARY_GEN:0", {miz|!(m:(A)matroid) (s:A->bool) (k:A->bool).
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (FINITE:(A->bool)->bool) (k:A->bool) /\
    (k:A->bool) SUBSET
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (s:A->bool)
    ==> (?(s':A->bool).
             (FINITE:(A->bool)->bool) (s':A->bool) /\
             (s':A->bool) SUBSET (s:A->bool) /\
             (k:A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s':A->bool)) [1]
proof
  let m be (A)matroid;
  !(s:A->bool) (k:A->bool).
      (s:A->bool) SUBSET
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
      (FINITE:(A->bool)->bool) (k:A->bool) /\
      (k:A->bool) SUBSET
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      (s:A->bool)
      ==> (?(s':A->bool).
               (FINITE:(A->bool)->bool) (s':A->bool) /\
               (s':A->bool) SUBSET (s:A->bool) /\
               (k:A->bool) SUBSET
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (s':A->bool)) [2]
  proof
    let s be A->bool;
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
    ==> (!(k:A->bool).
             (FINITE:(A->bool)->bool) (k:A->bool)
             ==> (k:A->bool) SUBSET
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s:A->bool)
             ==> (?(s':A->bool).
                      (FINITE:(A->bool)->bool) (s':A->bool) /\
                      (s':A->bool) SUBSET (s:A->bool) /\
                      (k:A->bool) SUBSET
                      (matroid_span:(A)matroid->(A->bool)->A->bool)
                      (m:(A)matroid)
                      (s':A->bool))) [3]
    proof
      assume (s:A->bool) SUBSET
             (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [4];
      ?(s':A->bool).
          (FINITE:(A->bool)->bool) (s':A->bool) /\
          (s':A->bool) SUBSET (s:A->bool) [5]
        by MIZ3_HOL_CONTEXT [""] (MESON_TAC [FINITE_EMPTY; EMPTY_SUBSET]),4;
      !(x:A) (k:A->bool).
          ((k:A->bool) SUBSET
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (s:A->bool)
           ==> (?(s':A->bool).
                    (FINITE:(A->bool)->bool) (s':A->bool) /\
                    (s':A->bool) SUBSET (s:A->bool) /\
                    (k:A->bool) SUBSET
                    (matroid_span:(A)matroid->(A->bool)->A->bool)
                    (m:(A)matroid)
                    (s':A->bool))) /\
          ~((x:A) IN (k:A->bool)) /\
          (FINITE:(A->bool)->bool) (k:A->bool) /\
          (x:A) IN
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (s:A->bool) /\
          (k:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (s:A->bool)
          ==> (?(s':A->bool).
                   (FINITE:(A->bool)->bool) (s':A->bool) /\
                   (s':A->bool) SUBSET (s:A->bool) /\
                   (x:A) IN
                   (matroid_span:(A)matroid->(A->bool)->A->bool)
                   (m:(A)matroid)
                   (s':A->bool) /\
                   (k:A->bool) SUBSET
                   (matroid_span:(A)matroid->(A->bool)->A->bool)
                   (m:(A)matroid)
                   (s':A->bool)) [6]
      proof
        let x be A;
        let k be A->bool;
        (k:A->bool) SUBSET
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (s:A->bool)
        ==> (x:A) IN
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (s:A->bool)
        ==> (FINITE:(A->bool)->bool) (k:A->bool)
        ==> ~((x:A) IN (k:A->bool))
        ==> ((k:A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s:A->bool)
             ==> (?(s':A->bool).
                      (FINITE:(A->bool)->bool) (s':A->bool) /\
                      (s':A->bool) SUBSET (s:A->bool) /\
                      (k:A->bool) SUBSET
                      (matroid_span:(A)matroid->(A->bool)->A->bool)
                      (m:(A)matroid)
                      (s':A->bool)))
        ==> (?(s':A->bool).
                 (FINITE:(A->bool)->bool) (s':A->bool) /\
                 (s':A->bool) SUBSET (s:A->bool) /\
                 (x:A) IN
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s':A->bool) /\
                 (k:A->bool) SUBSET
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s':A->bool)) [7]
        proof
          assume (k:A->bool) SUBSET
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s:A->bool) [8];
          assume (x:A) IN
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s:A->bool) [9];
          assume (FINITE:(A->bool)->bool) (k:A->bool) [10];
          assume ~((x:A) IN (k:A->bool)) [11];
          !(t:A->bool).
              (FINITE:(A->bool)->bool) (t:A->bool) /\
              (t:A->bool) SUBSET (s:A->bool) /\
              (k:A->bool) SUBSET
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (t:A->bool)
              ==> (?(s':A->bool).
                       (FINITE:(A->bool)->bool) (s':A->bool) /\
                       (s':A->bool) SUBSET (s:A->bool) /\
                       (x:A) IN
                       (matroid_span:(A)matroid->(A->bool)->A->bool)
                       (m:(A)matroid)
                       (s':A->bool) /\
                       (k:A->bool) SUBSET
                       (matroid_span:(A)matroid->(A->bool)->A->bool)
                       (m:(A)matroid)
                       (s':A->bool)) [12]
          proof
            let t be A->bool;
            (k:A->bool) SUBSET
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (t:A->bool)
            ==> (t:A->bool) SUBSET (s:A->bool)
            ==> (FINITE:(A->bool)->bool) (t:A->bool)
            ==> (?(s':A->bool).
                     (FINITE:(A->bool)->bool) (s':A->bool) /\
                     (s':A->bool) SUBSET (s:A->bool) /\
                     (x:A) IN
                     (matroid_span:(A)matroid->(A->bool)->A->bool)
                     (m:(A)matroid)
                     (s':A->bool) /\
                     (k:A->bool) SUBSET
                     (matroid_span:(A)matroid->(A->bool)->A->bool)
                     (m:(A)matroid)
                     (s':A->bool)) [13]
            proof
              assume (k:A->bool) SUBSET
                     (matroid_span:(A)matroid->(A->bool)->A->bool)
                     (m:(A)matroid)
                     (t:A->bool) [14];
              assume (t:A->bool) SUBSET (s:A->bool) [15];
              assume (FINITE:(A->bool)->bool) (t:A->bool) [16];
              !(u:A->bool).
                  (FINITE:(A->bool)->bool) (u:A->bool) /\
                  (u:A->bool) SUBSET (s:A->bool) /\
                  (x:A) IN
                  (matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                  (u:A->bool)
                  ==> (?(s':A->bool).
                           (FINITE:(A->bool)->bool) (s':A->bool) /\
                           (s':A->bool) SUBSET (s:A->bool) /\
                           (x:A) IN
                           (matroid_span:(A)matroid->(A->bool)->A->bool)
                           (m:(A)matroid)
                           (s':A->bool) /\
                           (k:A->bool) SUBSET
                           (matroid_span:(A)matroid->(A->bool)->A->bool)
                           (m:(A)matroid)
                           (s':A->bool)) [17]
              proof
                let u be A->bool;
                (x:A) IN
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                (u:A->bool)
                ==> (u:A->bool) SUBSET (s:A->bool)
                ==> (FINITE:(A->bool)->bool) (u:A->bool)
                ==> (?(s':A->bool).
                         (FINITE:(A->bool)->bool) (s':A->bool) /\
                         (s':A->bool) SUBSET (s:A->bool) /\
                         (x:A) IN
                         (matroid_span:(A)matroid->(A->bool)->A->bool)
                         (m:(A)matroid)
                         (s':A->bool) /\
                         (k:A->bool) SUBSET
                         (matroid_span:(A)matroid->(A->bool)->A->bool)
                         (m:(A)matroid)
                         (s':A->bool)) [18]
                proof
                  assume (x:A) IN
                         (matroid_span:(A)matroid->(A->bool)->A->bool)
                         (m:(A)matroid)
                         (u:A->bool) [19];
                  assume (u:A->bool) SUBSET (s:A->bool) [20];
                  assume (FINITE:(A->bool)->bool) (u:A->bool) [21];
                  (u:A->bool) SUBSET (t:A->bool) UNION (u:A->bool) /\
                  (t:A->bool) UNION (u:A->bool) SUBSET
                  (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [22]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),4,11,10,9,8,16,15,14,21,20;
                  (matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                  (u:A->bool) SUBSET
                  (matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                  ((t:A->bool) UNION (u:A->bool)) [23]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MATROID_SPAN_MONO),4,11,10,9,8,16,15,14,21,20,22;
                  (x:A) IN
                  (matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                  ((t:A->bool) UNION (u:A->bool)) [24]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MATCH_MP_TAC
     (MATCH_MP (SET_RULE (parse_term "x IN s ==> s SUBSET t ==> x IN t"))))),4,11,10,9,8,16,15,14,21,20,19,23;
                  (t:A->bool) SUBSET (t:A->bool) UNION (u:A->bool) /\
                  (t:A->bool) UNION (u:A->bool) SUBSET
                  (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [25]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),4,11,10,9,8,16,15,21,20,19;
                  (matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                  (t:A->bool) SUBSET
                  (matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                  ((t:A->bool) UNION (u:A->bool)) [26]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MATROID_SPAN_MONO),4,11,10,9,8,16,15,21,20,19,25;
                  (k:A->bool) SUBSET
                  (matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                  ((t:A->bool) UNION (u:A->bool)) [27]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MATCH_MP_TAC (MATCH_MP (REWRITE_RULE [IMP_CONJ] SUBSET_TRANS)))),4,11,10,9,8,16,15,14,21,20,19,26;
                  (x:A) IN
                  (matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                  ((t:A->bool) UNION (u:A->bool)) /\
                  (k:A->bool) SUBSET
                  (matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                  ((t:A->bool) UNION (u:A->bool)) [28]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,11,10,9,8,16,15,14,21,20,19,24,27;
                  (FINITE:(A->bool)->bool)
                  ((t:A->bool) UNION (u:A->bool)) /\
                  (t:A->bool) UNION (u:A->bool) SUBSET (s:A->bool) /\
                  (x:A) IN
                  (matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                  ((t:A->bool) UNION (u:A->bool)) /\
                  (k:A->bool) SUBSET
                  (matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                  ((t:A->bool) UNION (u:A->bool)) [29]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FINITE_UNION; UNION_SUBSET]),4,11,10,9,8,16,15,14,21,20,19,28;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "t UNION u:A->bool")),4,11,10,9,8,16,15,14,21,20,19,29;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),4,11,10,9,8,16,15,14,18;
              !(s':A->bool).
                  (FINITE:(A->bool)->bool) (s':A->bool) /\
                  (s':A->bool) SUBSET (s:A->bool) /\
                  (x:A) IN
                  (matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                  (s':A->bool)
                  ==> (?(s':A->bool).
                           (FINITE:(A->bool)->bool) (s':A->bool) /\
                           (s':A->bool) SUBSET (s:A->bool) /\
                           (x:A) IN
                           (matroid_span:(A)matroid->(A->bool)->A->bool)
                           (m:(A)matroid)
                           (s':A->bool) /\
                           (k:A->bool) SUBSET
                           (matroid_span:(A)matroid->(A->bool)->A->bool)
                           (m:(A)matroid)
                           (s':A->bool)) [30]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "u:A->bool")),4,11,10,9,8,16,15,14,17;
              ((s:A->bool) SUBSET
               (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
               (x:A) IN
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (s:A->bool)
               ==> (?(s':A->bool).
                        (FINITE:(A->bool)->bool) (s':A->bool) /\
                        (s':A->bool) SUBSET (s:A->bool) /\
                        (x:A) IN
                        (matroid_span:(A)matroid->(A->bool)->A->bool)
                        (m:(A)matroid)
                        (s':A->bool)))
              ==> (?(s':A->bool).
                       (FINITE:(A->bool)->bool) (s':A->bool) /\
                       (s':A->bool) SUBSET (s:A->bool) /\
                       (x:A) IN
                       (matroid_span:(A)matroid->(A->bool)->A->bool)
                       (m:(A)matroid)
                       (s':A->bool) /\
                       (k:A->bool) SUBSET
                       (matroid_span:(A)matroid->(A->bool)->A->bool)
                       (m:(A)matroid)
                       (s':A->bool)) [31]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LEFT_IMP_EXISTS_THM]),4,11,10,9,8,16,15,14,30;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "m:A matroid"; parse_term "s:A->bool"; parse_term "x:A"]
     MATROID_SPAN_FINITARY)),4,11,10,9,8,16,15,14,31;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),4,11,10,9,8,13;
          !(s':A->bool).
              (FINITE:(A->bool)->bool) (s':A->bool) /\
              (s':A->bool) SUBSET (s:A->bool) /\
              (k:A->bool) SUBSET
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (s':A->bool)
              ==> (?(s':A->bool).
                       (FINITE:(A->bool)->bool) (s':A->bool) /\
                       (s':A->bool) SUBSET (s:A->bool) /\
                       (x:A) IN
                       (matroid_span:(A)matroid->(A->bool)->A->bool)
                       (m:(A)matroid)
                       (s':A->bool) /\
                       (k:A->bool) SUBSET
                       (matroid_span:(A)matroid->(A->bool)->A->bool)
                       (m:(A)matroid)
                       (s':A->bool)) [32]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "t:A->bool")),4,11,10,9,8,12;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LEFT_IMP_EXISTS_THM]),4,11,10,9,8,32;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)),4,7;
      (?(s':A->bool).
           (FINITE:(A->bool)->bool) (s':A->bool) /\
           (s':A->bool) SUBSET (s:A->bool)) /\
      (!(x:A) (k:A->bool).
           ((k:A->bool) SUBSET
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (s:A->bool)
            ==> (?(s':A->bool).
                     (FINITE:(A->bool)->bool) (s':A->bool) /\
                     (s':A->bool) SUBSET (s:A->bool) /\
                     (k:A->bool) SUBSET
                     (matroid_span:(A)matroid->(A->bool)->A->bool)
                     (m:(A)matroid)
                     (s':A->bool))) /\
           ~((x:A) IN (k:A->bool)) /\
           (FINITE:(A->bool)->bool) (k:A->bool) /\
           (x:A) IN
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (s:A->bool) /\
           (k:A->bool) SUBSET
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (s:A->bool)
           ==> (?(s':A->bool).
                    (FINITE:(A->bool)->bool) (s':A->bool) /\
                    (s':A->bool) SUBSET (s:A->bool) /\
                    (x:A) IN
                    (matroid_span:(A)matroid->(A->bool)->A->bool)
                    (m:(A)matroid)
                    (s':A->bool) /\
                    (k:A->bool) SUBSET
                    (matroid_span:(A)matroid->(A->bool)->A->bool)
                    (m:(A)matroid)
                    (s':A->bool))) [33]
        by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),4,5,6;
      ({} SUBSET
       (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
       (s:A->bool)
       ==> (?(s':A->bool).
                (FINITE:(A->bool)->bool) (s':A->bool) /\
                (s':A->bool) SUBSET (s:A->bool) /\
                {} SUBSET
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                (s':A->bool))) /\
      (!(x:A) (k:A->bool).
           ((k:A->bool) SUBSET
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (s:A->bool)
            ==> (?(s':A->bool).
                     (FINITE:(A->bool)->bool) (s':A->bool) /\
                     (s':A->bool) SUBSET (s:A->bool) /\
                     (k:A->bool) SUBSET
                     (matroid_span:(A)matroid->(A->bool)->A->bool)
                     (m:(A)matroid)
                     (s':A->bool))) /\
           ~((x:A) IN (k:A->bool)) /\
           (FINITE:(A->bool)->bool) (k:A->bool)
           ==> (x:A) INSERT (k:A->bool) SUBSET
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (s:A->bool)
           ==> (?(s':A->bool).
                    (FINITE:(A->bool)->bool) (s':A->bool) /\
                    (s':A->bool) SUBSET (s:A->bool) /\
                    (x:A) INSERT (k:A->bool) SUBSET
                    (matroid_span:(A)matroid->(A->bool)->A->bool)
                    (m:(A)matroid)
                    (s':A->bool))) [34]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EMPTY_SUBSET; INSERT_SUBSET; IMP_IMP; GSYM CONJ_ASSOC]),4,33;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),4,34;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM]),3;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

let MATROID_SPAN_FINITARY_MINIMAL = Miz3_inline.prove
 (`!(m:A matroid) s x.
         s SUBSET matroid_set m /\
         x IN matroid_span m s
         ==> ?t. FINITE t /\ t SUBSET s /\ x IN matroid_span m t /\
                 !t'. t' PSUBSET t ==> ~(x IN matroid_span m t')`,
  ("@binding:Library/matroids.ml:204:4:MATROID_SPAN_FINITARY_MINIMAL:0", {miz|!(m:(A)matroid) (s:A->bool) (x:A).
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (x:A) IN
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (s:A->bool)
    ==> (?(t:A->bool).
             (FINITE:(A->bool)->bool) (t:A->bool) /\
             (t:A->bool) SUBSET (s:A->bool) /\
             (x:A) IN
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (t:A->bool) /\
             (!(t':A->bool).
                  (t':A->bool) PSUBSET (t:A->bool)
                  ==> ~((x:A) IN
                        (matroid_span:(A)matroid->(A->bool)->A->bool)
                        (m:(A)matroid)
                        (t':A->bool)))) [1]
proof
  !(s:A->bool) (x:A) (m:(A)matroid).
      (x:A) IN
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      (s:A->bool)
      ==> (s:A->bool) SUBSET
          (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
      ==> (?(t:A->bool).
               (FINITE:(A->bool)->bool) (t:A->bool) /\
               (t:A->bool) SUBSET (s:A->bool) /\
               (x:A) IN
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (t:A->bool) /\
               (!(t':A->bool).
                    (t':A->bool) PSUBSET (t:A->bool)
                    ==> ~((x:A) IN
                          (matroid_span:(A)matroid->(A->bool)->A->bool)
                          (m:(A)matroid)
                          (t':A->bool)))) [2]
  proof
    let s be A->bool;
    let x be A;
    let m be (A)matroid;
    assume (x:A) IN
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (s:A->bool) [3];
    assume (s:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [4];
    !(u:A->bool).
        (x:A) IN
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (u:A->bool)
        ==> (u:A->bool) SUBSET (s:A->bool)
        ==> (FINITE:(A->bool)->bool) (u:A->bool)
        ==> (?(t:A->bool).
                 (FINITE:(A->bool)->bool) (t:A->bool) /\
                 (t:A->bool) SUBSET (s:A->bool) /\
                 (x:A) IN
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (t:A->bool) /\
                 (!(t':A->bool).
                      (t':A->bool) PSUBSET (t:A->bool)
                      ==> ~((x:A) IN
                            (matroid_span:(A)matroid->(A->bool)->A->bool)
                            (m:(A)matroid)
                            (t':A->bool)))) [5]
    proof
      let u be A->bool;
      assume (x:A) IN
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (u:A->bool) [6];
      assume (u:A->bool) SUBSET (s:A->bool) [7];
      assume (FINITE:(A->bool)->bool) (u:A->bool) [8];
      ?(x':A->bool).
          (x':A->bool) SUBSET (u:A->bool) /\
          (x:A) IN
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (x':A->bool) [9]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [SUBSET_REFL]),4,3,8,7,6;
      !(t:A->bool).
          ((t:A->bool) SUBSET (u:A->bool) /\
           (x:A) IN
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (t:A->bool)) /\
          (!(y:A->bool).
               (y:A->bool) PSUBSET (t:A->bool) /\
               (t:A->bool) SUBSET (u:A->bool)
               ==> ~((y:A->bool) SUBSET (u:A->bool) /\
                     (x:A) IN
                     (matroid_span:(A)matroid->(A->bool)->A->bool)
                     (m:(A)matroid)
                     (y:A->bool)))
          ==> (FINITE:(A->bool)->bool) (t:A->bool) /\
              (t:A->bool) SUBSET (s:A->bool) /\
              (x:A) IN
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (t:A->bool) /\
              (!(t':A->bool).
                   (t':A->bool) PSUBSET (t:A->bool)
                   ==> ~((x:A) IN
                         (matroid_span:(A)matroid->(A->bool)->A->bool)
                         (m:(A)matroid)
                         (t':A->bool))) [10]
      proof
        let t be A->bool;
        (!(y:A->bool).
             (y:A->bool) PSUBSET (t:A->bool) /\
             (t:A->bool) SUBSET (u:A->bool)
             ==> ~((y:A->bool) SUBSET (u:A->bool) /\
                   (x:A) IN
                   (matroid_span:(A)matroid->(A->bool)->A->bool)
                   (m:(A)matroid)
                   (y:A->bool)))
        ==> (x:A) IN
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (t:A->bool)
        ==> (t:A->bool) SUBSET (u:A->bool)
        ==> (FINITE:(A->bool)->bool) (t:A->bool) /\
            (t:A->bool) SUBSET (s:A->bool) /\
            (x:A) IN
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (t:A->bool) /\
            (!(t':A->bool).
                 (t':A->bool) PSUBSET (t:A->bool)
                 ==> ~((x:A) IN
                       (matroid_span:(A)matroid->(A->bool)->A->bool)
                       (m:(A)matroid)
                       (t':A->bool))) [11]
        proof
          assume !(y:A->bool).
                     (y:A->bool) PSUBSET (t:A->bool) /\
                     (t:A->bool) SUBSET (u:A->bool)
                     ==> ~((y:A->bool) SUBSET (u:A->bool) /\
                           (x:A) IN
                           (matroid_span:(A)matroid->(A->bool)->A->bool)
                           (m:(A)matroid)
                           (y:A->bool)) [12];
          assume (x:A) IN
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (t:A->bool) [13];
          assume (t:A->bool) SUBSET (u:A->bool) [14];
          (FINITE:(A->bool)->bool) (t:A->bool) [15]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [FINITE_SUBSET]),4,3,8,7,6,14,13,12;
          (t:A->bool) SUBSET (s:A->bool) /\
          (x:A) IN
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (t:A->bool) /\
          (!(t':A->bool).
               (t':A->bool) PSUBSET (t:A->bool)
               ==> ~((x:A) IN
                     (matroid_span:(A)matroid->(A->bool)->A->bool)
                     (m:(A)matroid)
                     (t':A->bool))) [16]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),4,3,8,7,6,14,13,12;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,8,7,6,14,13,12,15,16;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),4,3,8,7,6,11;
      (?(x':A->bool).
           ((x':A->bool) SUBSET (u:A->bool) /\
            (x:A) IN
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (x':A->bool)) /\
           (!(y:A->bool).
                (y:A->bool) PSUBSET (x':A->bool) /\
                (x':A->bool) SUBSET (u:A->bool)
                ==> ~((y:A->bool) SUBSET (u:A->bool) /\
                      (x:A) IN
                      (matroid_span:(A)matroid->(A->bool)->A->bool)
                      (m:(A)matroid)
                      (y:A->bool))))
      ==> (?(t:A->bool).
               (FINITE:(A->bool)->bool) (t:A->bool) /\
               (t:A->bool) SUBSET (s:A->bool) /\
               (x:A) IN
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (t:A->bool) /\
               (!(t':A->bool).
                    (t':A->bool) PSUBSET (t:A->bool)
                    ==> ~((x:A) IN
                          (matroid_span:(A)matroid->(A->bool)->A->bool)
                          (m:(A)matroid)
                          (t':A->bool)))) [17]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),4,3,8,7,6,10;
      ((?(x':A->bool).
            (x':A->bool) SUBSET (u:A->bool) /\
            (x:A) IN
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (x':A->bool))
       ==> (?(x':A->bool).
                ((x':A->bool) SUBSET (u:A->bool) /\
                 (x:A) IN
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (x':A->bool)) /\
                (!(y:A->bool).
                     (y:A->bool) PSUBSET (x':A->bool) /\
                     (x':A->bool) SUBSET (u:A->bool)
                     ==> ~((y:A->bool) SUBSET (u:A->bool) /\
                           (x:A) IN
                           (matroid_span:(A)matroid->(A->bool)->A->bool)
                           (m:(A)matroid)
                           (y:A->bool)))))
      ==> (?(t:A->bool).
               (FINITE:(A->bool)->bool) (t:A->bool) /\
               (t:A->bool) SUBSET (s:A->bool) /\
               (x:A) IN
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (t:A->bool) /\
               (!(t':A->bool).
                    (t':A->bool) PSUBSET (t:A->bool)
                    ==> ~((x:A) IN
                          (matroid_span:(A)matroid->(A->bool)->A->bool)
                          (m:(A)matroid)
                          (t':A->bool)))) [18]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ANTS_TAC),4,3,8,7,6,9,17;
      ((?(x':A->bool).
            (\(s:A->bool).
                 (s:A->bool) SUBSET (u:A->bool) /\
                 (x:A) IN
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s:A->bool))
            (x':A->bool))
       ==> (?(x':A->bool).
                (\(s:A->bool).
                     (s:A->bool) SUBSET (u:A->bool) /\
                     (x:A) IN
                     (matroid_span:(A)matroid->(A->bool)->A->bool)
                     (m:(A)matroid)
                     (s:A->bool))
                (x':A->bool) /\
                (!(y:A->bool).
                     (y:A->bool) PSUBSET (x':A->bool) /\
                     (x':A->bool) SUBSET (u:A->bool)
                     ==> ~(\(s:A->bool).
                               (s:A->bool) SUBSET (u:A->bool) /\
                               (x:A) IN
                               (matroid_span:(A)matroid->(A->bool)->A->bool)
                               (m:(A)matroid)
                               (s:A->bool))
                          (y:A->bool))))
      ==> (?(t:A->bool).
               (FINITE:(A->bool)->bool) (t:A->bool) /\
               (t:A->bool) SUBSET (s:A->bool) /\
               (x:A) IN
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (t:A->bool) /\
               (!(t':A->bool).
                    (t':A->bool) PSUBSET (t:A->bool)
                    ==> ~((x:A) IN
                          (matroid_span:(A)matroid->(A->bool)->A->bool)
                          (m:(A)matroid)
                          (t':A->bool)))) [19]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),4,3,8,7,6,18;
      (!(P:(A->bool)->bool).
           (?(x:A->bool). (P:(A->bool)->bool) (x:A->bool))
           ==> (?(x:A->bool).
                    (P:(A->bool)->bool) (x:A->bool) /\
                    (!(y:A->bool).
                         (y:A->bool) PSUBSET (x:A->bool) /\
                         (x:A->bool) SUBSET (u:A->bool)
                         ==> ~(P:(A->bool)->bool) (y:A->bool))))
      ==> (?(t:A->bool).
               (FINITE:(A->bool)->bool) (t:A->bool) /\
               (t:A->bool) SUBSET (s:A->bool) /\
               (x:A) IN
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (t:A->bool) /\
               (!(t':A->bool).
                    (t':A->bool) PSUBSET (t:A->bool)
                    ==> ~((x:A) IN
                          (matroid_span:(A)matroid->(A->bool)->A->bool)
                          (m:(A)matroid)
                          (t':A->bool)))) [20]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (SPEC (parse_term "\\s. s SUBSET u /\\ (x:A) IN matroid_span m s")))),4,3,8,7,6,19;
      (WF:((A->bool)->(A->bool)->bool)->bool)
      (\(t1:A->bool) (t2:A->bool).
           (t1:A->bool) PSUBSET (t2:A->bool) /\
           (t2:A->bool) SUBSET (u:A->bool))
      ==> (?(t:A->bool).
               (FINITE:(A->bool)->bool) (t:A->bool) /\
               (t:A->bool) SUBSET (s:A->bool) /\
               (x:A) IN
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (t:A->bool) /\
               (!(t':A->bool).
                    (t':A->bool) PSUBSET (t:A->bool)
                    ==> ~((x:A) IN
                          (matroid_span:(A)matroid->(A->bool)->A->bool)
                          (m:(A)matroid)
                          (t':A->bool)))) [21]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [WF]),4,3,8,7,6,20;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP WF_PSUBSET))),4,3,8,7,6,21;
    (?(s':A->bool).
         (FINITE:(A->bool)->bool) (s':A->bool) /\
         (s':A->bool) SUBSET (s:A->bool) /\
         (x:A) IN
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (s':A->bool))
    ==> (?(t:A->bool).
             (FINITE:(A->bool)->bool) (t:A->bool) /\
             (t:A->bool) SUBSET (s:A->bool) /\
             (x:A) IN
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (t:A->bool) /\
             (!(t':A->bool).
                  (t':A->bool) PSUBSET (t:A->bool)
                  ==> ~((x:A) IN
                        (matroid_span:(A)matroid->(A->bool)->A->bool)
                        (m:(A)matroid)
                        (t':A->bool)))) [22]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "u:A->bool") STRIP_ASSUME_TAC)),4,3,5;
    ((s:A->bool) SUBSET
     (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
     (x:A) IN
     (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
     (s:A->bool)
     ==> (?(s':A->bool).
              (FINITE:(A->bool)->bool) (s':A->bool) /\
              (s':A->bool) SUBSET (s:A->bool) /\
              (x:A) IN
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (s':A->bool)))
    ==> (?(t:A->bool).
             (FINITE:(A->bool)->bool) (t:A->bool) /\
             (t:A->bool) SUBSET (s:A->bool) /\
             (x:A) IN
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (t:A->bool) /\
             (!(t':A->bool).
                  (t':A->bool) PSUBSET (t:A->bool)
                  ==> ~((x:A) IN
                        (matroid_span:(A)matroid->(A->bool)->A->bool)
                        (m:(A)matroid)
                        (t':A->bool)))) [23]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,3,22;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "m:A matroid"; parse_term "s:A->bool"; parse_term "x:A"]
     MATROID_SPAN_FINITARY)),4,3,23;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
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
  ("@binding:Library/matroids.ml:244:4:MATROID_SPANNING_IMP_SUBSET:0", {miz|!(m:(A)matroid) (s:A->bool).
    (matroid_spanning:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool)
    ==> (s:A->bool) SUBSET
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [1] by SIMP_TAC [matroid_spanning];
|miz}));;

let MATROID_INDEPENDENT_IMP_SUBSET = Miz3_inline.prove
 (`!(m:A matroid) s. matroid_independent m s ==> s SUBSET matroid_set m`,
  ("@binding:Library/matroids.ml:248:4:MATROID_INDEPENDENT_IMP_SUBSET:0", {miz|!(m:(A)matroid) (s:A->bool).
    (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool)
    ==> (s:A->bool) SUBSET
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [1] by SIMP_TAC [matroid_independent];
|miz}));;

let MATROID_DEPENDENT_IMP_SUBSET = Miz3_inline.prove
 (`!(m:A matroid) s. matroid_dependent m s ==> s SUBSET matroid_set m`,
  ("@binding:Library/matroids.ml:252:4:MATROID_DEPENDENT_IMP_SUBSET:0", {miz|!(m:(A)matroid) (s:A->bool).
    (matroid_dependent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool)
    ==> (s:A->bool) SUBSET
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [1] by SIMP_TAC [matroid_dependent];
|miz}));;

let MATROID_BASIS_IMP_SUBSET = Miz3_inline.prove
 (`!(m:A matroid) s. matroid_basis m s ==> s SUBSET matroid_set m`,
  ("@binding:Library/matroids.ml:256:4:MATROID_BASIS_IMP_SUBSET:0", {miz|!(m:(A)matroid) (s:A->bool).
    (matroid_basis:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool)
    ==> (s:A->bool) SUBSET
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [1] by SIMP_TAC [matroid_basis; matroid_spanning];
|miz}));;

let MATROID_SPANNING_ALT = Miz3_inline.prove
 (`!(m:A matroid) s.
        matroid_spanning m s <=>
        s SUBSET matroid_set m /\
        matroid_set m SUBSET matroid_span m s`,
  ("@binding:Library/matroids.ml:260:4:MATROID_SPANNING_ALT:0", {miz|!(m:(A)matroid) (s:A->bool).
    (matroid_spanning:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool) =
    ((s:A->bool) SUBSET
     (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
     (matroid_set:(A)matroid->A->bool) (m:(A)matroid) SUBSET
     (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
     (s:A->bool)) [1]
proof
  !(m:(A)matroid) (s:A->bool).
      ((s:A->bool) SUBSET
       (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
       (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
       (s:A->bool) =
       (matroid_set:(A)matroid->A->bool) (m:(A)matroid)) =
      ((s:A->bool) SUBSET
       (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
       (matroid_set:(A)matroid->A->bool) (m:(A)matroid) SUBSET
       (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
       (s:A->bool)) [2] by MESON_TAC [MATROID_SPAN_EQ_SET];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [matroid_spanning]),2;
|miz}));;

let MATROID_SPANNING_SET = Miz3_inline.prove
 (`!(m:A matroid).
        matroid_spanning m (matroid_set m)`,
  ("@binding:Library/matroids.ml:267:4:MATROID_SPANNING_SET:0", {miz|!(m:(A)matroid).
    (matroid_spanning:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    ((matroid_set:(A)matroid->A->bool) (m:(A)matroid)) [1] by SIMP_TAC [matroid_spanning; SUBSET_REFL; MATROID_SPAN_SET];
|miz}));;

let MATROID_INDEPENDENT = Miz3_inline.prove
 (`!(m:A matroid) s.
        matroid_independent m s <=>
        s SUBSET matroid_set m /\ ~matroid_dependent m s`,
  ("@binding:Library/matroids.ml:272:4:MATROID_INDEPENDENT:0", {miz|!(m:(A)matroid) (s:A->bool).
    (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool) =
    ((s:A->bool) SUBSET
     (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
     ~(matroid_dependent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (s:A->bool)) [1]
proof
  !(m:(A)matroid) (s:A->bool).
      ((s:A->bool) SUBSET
       (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
       (!(x:A).
            (x:A) IN (s:A->bool)
            ==> ~((x:A) IN
                  (matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                  ((s:A->bool) DELETE (x:A))))) =
      ((s:A->bool) SUBSET
       (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
       ~((s:A->bool) SUBSET
         (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
         ~((s:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
           (!(x:A).
                (x:A) IN (s:A->bool)
                ==> ~((x:A) IN
                      (matroid_span:(A)matroid->(A->bool)->A->bool)
                      (m:(A)matroid)
                      ((s:A->bool) DELETE (x:A))))))) [2] by SET_TAC [];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [matroid_dependent; matroid_independent]),2;
|miz}));;

let MATROID_DEPENDENT = Miz3_inline.prove
 (`!(m:A matroid) s.
        matroid_dependent m s <=>
        s SUBSET matroid_set m /\
        ?x. x IN s /\ x IN matroid_span m (s DELETE x)`,
  ("@binding:Library/matroids.ml:278:4:MATROID_DEPENDENT:0", {miz|!(m:(A)matroid) (s:A->bool).
    (matroid_dependent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool) =
    ((s:A->bool) SUBSET
     (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
     (?(x:A).
          (x:A) IN (s:A->bool) /\
          (x:A) IN
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          ((s:A->bool) DELETE (x:A)))) [1]
proof
  !(m:(A)matroid) (s:A->bool).
      ((s:A->bool) SUBSET
       (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
       ~((s:A->bool) SUBSET
         (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
         (!(x:A).
              (x:A) IN (s:A->bool)
              ==> ~((x:A) IN
                    (matroid_span:(A)matroid->(A->bool)->A->bool)
                    (m:(A)matroid)
                    ((s:A->bool) DELETE (x:A)))))) =
      ((s:A->bool) SUBSET
       (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
       (?(x:A).
            (x:A) IN (s:A->bool) /\
            (x:A) IN
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            ((s:A->bool) DELETE (x:A)))) [2] by SET_TAC [];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [matroid_dependent; matroid_independent]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Properties of independent sets (which in other formulations could         *)
(* be the matroid axioms).                                                   *)
(* ------------------------------------------------------------------------- *)

let MATROID_INDEPENDENT_EMPTY = Miz3_inline.prove
 (`!m:A matroid. matroid_independent m {}`,
  ("@binding:Library/matroids.ml:290:4:MATROID_INDEPENDENT_EMPTY:0", {miz|!(m:(A)matroid).
    (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid) {} [1] by REWRITE_TAC [matroid_independent; NOT_IN_EMPTY; EMPTY_SUBSET];
|miz}));;

let MATROID_INDEPENDENT_MONO = Miz3_inline.prove
 (`!(m:A matroid) s t.
        matroid_independent m t /\ s SUBSET t ==> matroid_independent m s`,
  ("@binding:Library/matroids.ml:294:4:MATROID_INDEPENDENT_MONO:0", {miz|!(m:(A)matroid) (s:A->bool) (t:A->bool).
    (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (t:A->bool) /\
    (s:A->bool) SUBSET (t:A->bool)
    ==> (matroid_independent:(A)matroid->(A->bool)->bool)
        (m:(A)matroid)
        (s:A->bool) [1]
proof
  !(t:A->bool) (s:A->bool) (m:(A)matroid).
      (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (t:A->bool) /\
      (s:A->bool) SUBSET (t:A->bool)
      ==> (matroid_independent:(A)matroid->(A->bool)->bool)
          (m:(A)matroid)
          (s:A->bool) [2]
  proof
    let t s be A->bool;
    let m be (A)matroid;
    (s:A->bool) SUBSET (t:A->bool)
    ==> (!(x:A).
             (x:A) IN (t:A->bool)
             ==> ~((x:A) IN
                   (matroid_span:(A)matroid->(A->bool)->A->bool)
                   (m:(A)matroid)
                   ((t:A->bool) DELETE (x:A))))
    ==> (t:A->bool) SUBSET
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
    ==> (s:A->bool) SUBSET
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
        (!(x:A).
             (x:A) IN (s:A->bool)
             ==> ~((x:A) IN
                   (matroid_span:(A)matroid->(A->bool)->A->bool)
                   (m:(A)matroid)
                   ((s:A->bool) DELETE (x:A)))) [3]
    proof
      assume (s:A->bool) SUBSET (t:A->bool) [4];
      assume !(x:A).
                 (x:A) IN (t:A->bool)
                 ==> ~((x:A) IN
                       (matroid_span:(A)matroid->(A->bool)->A->bool)
                       (m:(A)matroid)
                       ((t:A->bool) DELETE (x:A))) [5];
      assume (t:A->bool) SUBSET
             (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [6];
      (s:A->bool) SUBSET
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [7]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM SET_TAC []),6,5,4;
      !(x:A).
          (x:A) IN (s:A->bool)
          ==> ~((x:A) IN
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                ((s:A->bool) DELETE (x:A))) [8]
      proof
        let x be A;
        (x:A) IN (s:A->bool)
        ==> ~((x:A) IN
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              ((s:A->bool) DELETE (x:A))) [9]
        proof
          assume (x:A) IN (s:A->bool) [10];
          ((s:A->bool) DELETE (x:A) SUBSET (t:A->bool) DELETE (x:A) /\
           (t:A->bool) DELETE (x:A) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
           ==> (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               ((s:A->bool) DELETE (x:A)) SUBSET
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               ((t:A->bool) DELETE (x:A)))
          ==> ((x:A) IN (t:A->bool)
               ==> ~((x:A) IN
                     (matroid_span:(A)matroid->(A->bool)->A->bool)
                     (m:(A)matroid)
                     ((t:A->bool) DELETE (x:A))))
          ==> ~((x:A) IN
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                ((s:A->bool) DELETE (x:A))) [11]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM SET_TAC []),6,4,10;
          ((x:A) IN (t:A->bool)
           ==> ~((x:A) IN
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 ((t:A->bool) DELETE (x:A))))
          ==> ~((x:A) IN
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                ((s:A->bool) DELETE (x:A))) [12] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "m:A matroid";
     parse_term "s DELETE (x:A)";
     parse_term "t DELETE (x:A)"] MATROID_SPAN_MONO)),6,4,10,11;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "x:A")))),6,5,4,10,12;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_TAC),6,5,4,9;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),6,5,4,7,8;
    ((t:A->bool) SUBSET
     (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
     (!(x:A).
          (x:A) IN (t:A->bool)
          ==> ~((x:A) IN
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                ((t:A->bool) DELETE (x:A))))) /\
    (s:A->bool) SUBSET (t:A->bool)
    ==> (s:A->bool) SUBSET
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
        (!(x:A).
             (x:A) IN (s:A->bool)
             ==> ~((x:A) IN
                   (matroid_span:(A)matroid->(A->bool)->A->bool)
                   (m:(A)matroid)
                   ((s:A->bool) DELETE (x:A)))) [13]
      by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [matroid_independent]),13;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let MATROID_INDEPENDENT_FINITARY = Miz3_inline.prove
 (`!(m:A matroid) s.
        matroid_independent m s <=>
        s SUBSET matroid_set m /\
        !t. FINITE t /\ t SUBSET s ==> matroid_independent m t`,
  ("@binding:Library/matroids.ml:304:4:MATROID_INDEPENDENT_FINITARY:0", {miz|!(m:(A)matroid) (s:A->bool).
    (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool) =
    ((s:A->bool) SUBSET
     (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
     (!(t:A->bool).
          (FINITE:(A->bool)->bool) (t:A->bool) /\
          (t:A->bool) SUBSET (s:A->bool)
          ==> (matroid_independent:(A)matroid->(A->bool)->bool)
              (m:(A)matroid)
              (t:A->bool))) [1]
proof
  !(s:A->bool) (m:(A)matroid).
      (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (s:A->bool) =
      ((s:A->bool) SUBSET
       (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
       (!(t:A->bool).
            (FINITE:(A->bool)->bool) (t:A->bool) /\
            (t:A->bool) SUBSET (s:A->bool)
            ==> (matroid_independent:(A)matroid->(A->bool)->bool)
                (m:(A)matroid)
                (t:A->bool))) [2]
  proof
    let s be A->bool;
    let m be (A)matroid;
    (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool)
    ==> (s:A->bool) SUBSET
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
        (!(t:A->bool).
             (FINITE:(A->bool)->bool) (t:A->bool) /\
             (t:A->bool) SUBSET (s:A->bool)
             ==> (matroid_independent:(A)matroid->(A->bool)->bool)
                 (m:(A)matroid)
                 (t:A->bool)) [3]
      by ASM_MESON_TAC [MATROID_INDEPENDENT_MONO; MATROID_INDEPENDENT_IMP_SUBSET];
    (!(t:A->bool).
         (FINITE:(A->bool)->bool) (t:A->bool) /\
         (t:A->bool) SUBSET (s:A->bool)
         ==> (t:A->bool) SUBSET
             (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
             (!(x:A).
                  (x:A) IN (t:A->bool)
                  ==> ~((x:A) IN
                        (matroid_span:(A)matroid->(A->bool)->A->bool)
                        (m:(A)matroid)
                        ((t:A->bool) DELETE (x:A)))))
    ==> (s:A->bool) SUBSET
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
    ==> (s:A->bool) SUBSET
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
        (!(x:A).
             (x:A) IN (s:A->bool)
             ==> ~((x:A) IN
                   (matroid_span:(A)matroid->(A->bool)->A->bool)
                   (m:(A)matroid)
                   ((s:A->bool) DELETE (x:A)))) [4]
    proof
      assume !(t:A->bool).
                 (FINITE:(A->bool)->bool) (t:A->bool) /\
                 (t:A->bool) SUBSET (s:A->bool)
                 ==> (t:A->bool) SUBSET
                     (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
                     (!(x:A).
                          (x:A) IN (t:A->bool)
                          ==> ~((x:A) IN
                                (matroid_span:(A)matroid->(A->bool)->A->bool)
                                (m:(A)matroid)
                                ((t:A->bool) DELETE (x:A)))) [5];
      assume (s:A->bool) SUBSET
             (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [6];
      !(x:A).
          (x:A) IN (s:A->bool)
          ==> ~((x:A) IN
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                ((s:A->bool) DELETE (x:A))) [7]
      proof
        let x be A;
        (x:A) IN
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        ((s:A->bool) DELETE (x:A))
        ==> (x:A) IN (s:A->bool)
        ==> (F:bool) [8]
        proof
          assume (x:A) IN
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 ((s:A->bool) DELETE (x:A)) [9];
          assume (x:A) IN (s:A->bool) [10];
          (s:A->bool) DELETE (x:A) SUBSET
          (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
          (x:A) IN
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          ((s:A->bool) DELETE (x:A)) [11]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM SET_TAC []),6,5,10,9;
          !(t:A->bool).
              ~((FINITE:(A->bool)->bool) (t:A->bool) /\
                (t:A->bool) SUBSET (s:A->bool) DELETE (x:A) /\
                (x:A) IN
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                (t:A->bool)) [12]
          proof
            let t be A->bool;
            (t:A->bool) SUBSET (s:A->bool) DELETE (x:A)
            ==> (FINITE:(A->bool)->bool) (t:A->bool)
            ==> (x:A) IN
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                (t:A->bool)
            ==> (F:bool) [13]
            proof
              assume (t:A->bool) SUBSET (s:A->bool) DELETE (x:A) [14];
              assume (FINITE:(A->bool)->bool) (t:A->bool) [15];
              (x:A) INSERT (t:A->bool) SUBSET (s:A->bool) [16]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM SET_TAC []),6,10,9,15,14;
              (FINITE:(A->bool)->bool) ((x:A) INSERT (t:A->bool)) /\
              (x:A) INSERT (t:A->bool) SUBSET (s:A->bool) [17]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FINITE_INSERT]),6,10,9,15,14,16;
              (t:A->bool) = ((x:A) INSERT (t:A->bool)) DELETE (x:A) [18]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM SET_TAC []),6,10,9,15,14;
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (t:A->bool) =
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (((x:A) INSERT (t:A->bool)) DELETE (x:A)) [19]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_TERM_TAC),6,10,9,15,14,18;
              ((x:A) IN
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (t:A->bool)) =
              ((x:A) IN
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (((x:A) INSERT (t:A->bool)) DELETE (x:A))) [20]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_TERM_TAC),6,10,9,15,14,19;
              (x:A) IN
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (t:A->bool)
              ==> (x:A) IN
                  (matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                  (((x:A) INSERT (t:A->bool)) DELETE (x:A)) [21]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_IMP),6,10,9,15,14,20;
              ((x:A) IN (x:A) INSERT (t:A->bool)
               ==> ~((x:A) IN
                     (matroid_span:(A)matroid->(A->bool)->A->bool)
                     (m:(A)matroid)
                     (((x:A) INSERT (t:A->bool)) DELETE (x:A))))
              ==> (x:A) IN
                  (matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                  (t:A->bool)
              ==> (F:bool) [22]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_INSERT; CONTRAPOS_THM]),6,10,9,15,14,21;
              (x:A) INSERT (t:A->bool) SUBSET
              (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
              (!(x':A).
                   (x':A) IN (x:A) INSERT (t:A->bool)
                   ==> ~((x':A) IN
                         (matroid_span:(A)matroid->(A->bool)->A->bool)
                         (m:(A)matroid)
                         (((x:A) INSERT (t:A->bool)) DELETE (x':A))))
              ==> (x:A) IN
                  (matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                  (t:A->bool)
              ==> (F:bool) [23]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) ((o) MP_TAC (SPEC (parse_term "x:A"))) CONJUNCT2)),6,10,9,15,14,22;
              ((FINITE:(A->bool)->bool) ((x:A) INSERT (t:A->bool)) /\
               (x:A) INSERT (t:A->bool) SUBSET (s:A->bool)
               ==> (x:A) INSERT (t:A->bool) SUBSET
                   (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
                   (!(x':A).
                        (x':A) IN (x:A) INSERT (t:A->bool)
                        ==> ~((x':A) IN
                              (matroid_span:(A)matroid->(A->bool)->A->bool)
                              (m:(A)matroid)
                              (((x:A) INSERT (t:A->bool)) DELETE
                               (x':A)))))
              ==> (x:A) IN
                  (matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                  (t:A->bool)
              ==> (F:bool) [24]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ANTS_TAC),6,10,9,15,14,17,23;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "(x:A) INSERT t")))),6,5,10,9,15,14,24;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),6,5,10,9,13;
          !(s':A->bool).
              ~((FINITE:(A->bool)->bool) (s':A->bool) /\
                (s':A->bool) SUBSET (s:A->bool) DELETE (x:A) /\
                (x:A) IN
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                (s':A->bool)) [25]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "t:A->bool")),6,5,10,9,12;
          (?(s':A->bool).
               (FINITE:(A->bool)->bool) (s':A->bool) /\
               (s':A->bool) SUBSET (s:A->bool) DELETE (x:A) /\
               (x:A) IN
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (s':A->bool))
          ==> (F:bool) [26]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),6,5,10,9,25;
          ((s:A->bool) DELETE (x:A) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
           (x:A) IN
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           ((s:A->bool) DELETE (x:A))
           ==> (?(s':A->bool).
                    (FINITE:(A->bool)->bool) (s':A->bool) /\
                    (s':A->bool) SUBSET (s:A->bool) DELETE (x:A) /\
                    (x:A) IN
                    (matroid_span:(A)matroid->(A->bool)->A->bool)
                    (m:(A)matroid)
                    (s':A->bool)))
          ==> (F:bool) [27]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ANTS_TAC),6,5,10,9,11,26;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "m:A matroid";
     parse_term "s DELETE (x:A)";
     parse_term "x:A"] MATROID_SPAN_FINITARY)),6,5,10,9,27;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT STRIP_TAC),6,5,8;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),6,5,7;
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (!(t:A->bool).
         (FINITE:(A->bool)->bool) (t:A->bool) /\
         (t:A->bool) SUBSET (s:A->bool)
         ==> (t:A->bool) SUBSET
             (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
             (!(x:A).
                  (x:A) IN (t:A->bool)
                  ==> ~((x:A) IN
                        (matroid_span:(A)matroid->(A->bool)->A->bool)
                        (m:(A)matroid)
                        ((t:A->bool) DELETE (x:A)))))
    ==> (s:A->bool) SUBSET
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
        (!(x:A).
             (x:A) IN (s:A->bool)
             ==> ~((x:A) IN
                   (matroid_span:(A)matroid->(A->bool)->A->bool)
                   (m:(A)matroid)
                   ((s:A->bool) DELETE (x:A)))) [28]
      by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),4;
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (!(t:A->bool).
         (FINITE:(A->bool)->bool) (t:A->bool) /\
         (t:A->bool) SUBSET (s:A->bool)
         ==> (matroid_independent:(A)matroid->(A->bool)->bool)
             (m:(A)matroid)
             (t:A->bool))
    ==> (matroid_independent:(A)matroid->(A->bool)->bool)
        (m:(A)matroid)
        (s:A->bool) [29]
      by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC [matroid_independent]),28;
  qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),3,29;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let MATROID_DEPENDENT_FINITARY = Miz3_inline.prove
 (`!(m:A matroid) s.
         matroid_dependent m s <=>
         s SUBSET matroid_set m /\
         ?t. FINITE t /\ t SUBSET s /\ matroid_dependent m t`,
  ("@binding:Library/matroids.ml:324:4:MATROID_DEPENDENT_FINITARY:0", {miz|!(m:(A)matroid) (s:A->bool).
    (matroid_dependent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool) =
    ((s:A->bool) SUBSET
     (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
     (?(t:A->bool).
          (FINITE:(A->bool)->bool) (t:A->bool) /\
          (t:A->bool) SUBSET (s:A->bool) /\
          (matroid_dependent:(A)matroid->(A->bool)->bool)
          (m:(A)matroid)
          (t:A->bool))) [1]
proof
  !(s:A->bool) (m:(A)matroid).
      (matroid_dependent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (s:A->bool) =
      ((s:A->bool) SUBSET
       (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
       (?(t:A->bool).
            (FINITE:(A->bool)->bool) (t:A->bool) /\
            (t:A->bool) SUBSET (s:A->bool) /\
            (matroid_dependent:(A)matroid->(A->bool)->bool)
            (m:(A)matroid)
            (t:A->bool))) [2]
  proof
    let s be A->bool;
    let m be (A)matroid;
    ((s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    ~((s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (!(t:A->bool).
        (FINITE:(A->bool)->bool) (t:A->bool) /\
        (t:A->bool) SUBSET (s:A->bool)
        ==> (matroid_independent:(A)matroid->(A->bool)->bool)
            (m:(A)matroid)
            (t:A->bool)))) =
    ((s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (?(t:A->bool).
      (FINITE:(A->bool)->bool) (t:A->bool) /\
      (t:A->bool) SUBSET (s:A->bool) /\
      (t:A->bool) SUBSET
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
      ~(matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
       (t:A->bool))) [3] by SET_TAC [];
    ((s:A->bool) SUBSET
     (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
     ~(matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (s:A->bool)) =
    ((s:A->bool) SUBSET
     (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
     (?(t:A->bool).
          (FINITE:(A->bool)->bool) (t:A->bool) /\
          (t:A->bool) SUBSET (s:A->bool) /\
          (t:A->bool) SUBSET
          (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
          ~(matroid_independent:(A)matroid->(A->bool)->bool)
           (m:(A)matroid)
           (t:A->bool))) [4] by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV)
  [MATROID_INDEPENDENT_FINITARY]),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [matroid_dependent]),4;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let MATROID_INDEPENDENT_INSERT = Miz3_inline.prove
 (`!(m:A matroid) s a.
        matroid_independent m (a INSERT s) <=>
        if a IN s then matroid_independent m s
        else a IN matroid_set m /\
             matroid_independent m s /\
             ~(a IN matroid_span m s)`,
  ("@binding:Library/matroids.ml:334:4:MATROID_INDEPENDENT_INSERT:0", {miz|!(m:(A)matroid) (s:A->bool) (a:A).
    (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    ((a:A) INSERT (s:A->bool)) =
    (if (a:A) IN (s:A->bool)
     then (matroid_independent:(A)matroid->(A->bool)->bool)
          (m:(A)matroid)
          (s:A->bool)
     else (a:A) IN (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
          (matroid_independent:(A)matroid->(A->bool)->bool)
          (m:(A)matroid)
          (s:A->bool) /\
          ~((a:A) IN
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (s:A->bool))) [1]
proof
  !(a:A) (m:(A)matroid) (s:A->bool).
      (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      ((a:A) INSERT (s:A->bool)) =
      (if (a:A) IN (s:A->bool)
       then (matroid_independent:(A)matroid->(A->bool)->bool)
            (m:(A)matroid)
            (s:A->bool)
       else (a:A) IN (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
            (matroid_independent:(A)matroid->(A->bool)->bool)
            (m:(A)matroid)
            (s:A->bool) /\
            ~((a:A) IN
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (s:A->bool))) [2]
  proof
    let a be A;
    let m be (A)matroid;
    let s be A->bool;
    (a:A) IN (s:A->bool)
    ==> (matroid_independent:(A)matroid->(A->bool)->bool)
        (m:(A)matroid)
        ((a:A) INSERT (s:A->bool)) =
        (matroid_independent:(A)matroid->(A->bool)->bool)
        (m:(A)matroid)
        (s:A->bool) [3]
    proof
      assume (a:A) IN (s:A->bool) [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [SET_RULE (parse_term "a IN s ==> a INSERT s = s")]),4;
    ~((a:A) IN (s:A->bool))
    ==> (matroid_independent:(A)matroid->(A->bool)->bool)
        (m:(A)matroid)
        ((a:A) INSERT (s:A->bool)) =
        ((a:A) IN (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
         (matroid_independent:(A)matroid->(A->bool)->bool)
         (m:(A)matroid)
         (s:A->bool) /\
         ~((a:A) IN
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (s:A->bool))) [5]
    proof
      assume ~((a:A) IN (s:A->bool)) [6];
      (a:A) IN (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
      ==> (((a:A) IN (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
            (s:A->bool) SUBSET
            (matroid_set:(A)matroid->A->bool) (m:(A)matroid)) /\
           ~((a:A) IN
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (((a:A) INSERT (s:A->bool)) DELETE (a:A))) /\
           (!(x:A).
                (x:A) IN (s:A->bool)
                ==> ~((x:A) IN
                      (matroid_span:(A)matroid->(A->bool)->A->bool)
                      (m:(A)matroid)
                      (((a:A) INSERT (s:A->bool)) DELETE (x:A))))) =
          ((a:A) IN (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
           ((s:A->bool) SUBSET
            (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
            (!(x:A).
                 (x:A) IN (s:A->bool)
                 ==> ~((x:A) IN
                       (matroid_span:(A)matroid->(A->bool)->A->bool)
                       (m:(A)matroid)
                       ((s:A->bool) DELETE (x:A))))) /\
           ~((a:A) IN
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s:A->bool))) [7]
      proof
        assume (a:A) IN
               (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [8];
        (s:A->bool) SUBSET
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
        ==> ((s:A->bool) SUBSET
             (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
             ~((a:A) IN
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (((a:A) INSERT (s:A->bool)) DELETE (a:A))) /\
             (!(x:A).
                  (x:A) IN (s:A->bool)
                  ==> ~((x:A) IN
                        (matroid_span:(A)matroid->(A->bool)->A->bool)
                        (m:(A)matroid)
                        (((a:A) INSERT (s:A->bool)) DELETE (x:A))))) =
            (((s:A->bool) SUBSET
              (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
              (!(x:A).
                   (x:A) IN (s:A->bool)
                   ==> ~((x:A) IN
                         (matroid_span:(A)matroid->(A->bool)->A->bool)
                         (m:(A)matroid)
                         ((s:A->bool) DELETE (x:A))))) /\
             ~((a:A) IN
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (s:A->bool))) [9]
        proof
          assume (s:A->bool) SUBSET
                 (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [10];
          ~((a:A) IN
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (s:A->bool))
          ==> (!(x:A).
                   (x:A) IN (s:A->bool)
                   ==> ~((x:A) IN
                         (matroid_span:(A)matroid->(A->bool)->A->bool)
                         (m:(A)matroid)
                         (((a:A) INSERT (s:A->bool)) DELETE (x:A)))) =
              (!(x:A).
                   (x:A) IN (s:A->bool)
                   ==> ~((x:A) IN
                         (matroid_span:(A)matroid->(A->bool)->A->bool)
                         (m:(A)matroid)
                         ((s:A->bool) DELETE (x:A)))) [11]
          proof
            assume ~((a:A) IN
                     (matroid_span:(A)matroid->(A->bool)->A->bool)
                     (m:(A)matroid)
                     (s:A->bool)) [12];
            !(b:A).
                (b:A) IN (s:A->bool)
                ==> ((b:A) IN
                     (matroid_span:(A)matroid->(A->bool)->A->bool)
                     (m:(A)matroid)
                     (((a:A) INSERT (s:A->bool)) DELETE (b:A))) =
                    ((b:A) IN
                     (matroid_span:(A)matroid->(A->bool)->A->bool)
                     (m:(A)matroid)
                     ((s:A->bool) DELETE (b:A))) [13]
            proof
              let b be A;
              (b:A) IN (s:A->bool)
              ==> ((b:A) IN
                   (matroid_span:(A)matroid->(A->bool)->A->bool)
                   (m:(A)matroid)
                   (((a:A) INSERT (s:A->bool)) DELETE (b:A))) =
                  ((b:A) IN
                   (matroid_span:(A)matroid->(A->bool)->A->bool)
                   (m:(A)matroid)
                   ((s:A->bool) DELETE (b:A))) [14]
              proof
                assume (b:A) IN (s:A->bool) [15];
                (b:A) = (a:A)
                ==> (b:A) IN
                    (matroid_span:(A)matroid->(A->bool)->A->bool)
                    (m:(A)matroid)
                    (((a:A) INSERT (s:A->bool)) DELETE (b:A))
                ==> (b:A) IN
                    (matroid_span:(A)matroid->(A->bool)->A->bool)
                    (m:(A)matroid)
                    ((s:A->bool) DELETE (b:A)) [16]
                proof
                  assume (b:A) = (a:A) [17];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC
  [SET_RULE (parse_term "~(a IN s) ==> (a INSERT s) DELETE a = s")]),6,8,10,12,15,17;
                ~((b:A) = (a:A))
                ==> (b:A) IN
                    (matroid_span:(A)matroid->(A->bool)->A->bool)
                    (m:(A)matroid)
                    (((a:A) INSERT (s:A->bool)) DELETE (b:A))
                ==> (b:A) IN
                    (matroid_span:(A)matroid->(A->bool)->A->bool)
                    (m:(A)matroid)
                    ((s:A->bool) DELETE (b:A)) [18]
                proof
                  assume ~((b:A) = (a:A)) [19];
                  ~((s:A->bool) DELETE (b:A) SUBSET
                    (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
                    (b:A) IN
                    (matroid_span:(A)matroid->(A->bool)->A->bool)
                    (m:(A)matroid)
                    ((a:A) INSERT ((s:A->bool) DELETE (b:A))) /\
                    ~((b:A) IN
                      (matroid_span:(A)matroid->(A->bool)->A->bool)
                      (m:(A)matroid)
                      ((s:A->bool) DELETE (b:A))))
                  ==> (b:A) IN
                      (matroid_span:(A)matroid->(A->bool)->A->bool)
                      (m:(A)matroid)
                      ((a:A) INSERT ((s:A->bool) DELETE (b:A)))
                  ==> (b:A) IN
                      (matroid_span:(A)matroid->(A->bool)->A->bool)
                      (m:(A)matroid)
                      ((s:A->bool) DELETE (b:A)) [20]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM SET_TAC []),6,8,10,12,15,19;
                  ((s:A->bool) DELETE (b:A) SUBSET
                   (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
                   (a:A) IN
                   (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
                   (b:A) IN
                   (matroid_span:(A)matroid->(A->bool)->A->bool)
                   (m:(A)matroid)
                   ((a:A) INSERT ((s:A->bool) DELETE (b:A))) /\
                   ~((b:A) IN
                     (matroid_span:(A)matroid->(A->bool)->A->bool)
                     (m:(A)matroid)
                     ((s:A->bool) DELETE (b:A)))
                   ==> (a:A) IN
                       (matroid_span:(A)matroid->(A->bool)->A->bool)
                       (m:(A)matroid)
                       ((b:A) INSERT ((s:A->bool) DELETE (b:A))))
                  ==> (b:A) IN
                      (matroid_span:(A)matroid->(A->bool)->A->bool)
                      (m:(A)matroid)
                      ((a:A) INSERT ((s:A->bool) DELETE (b:A)))
                  ==> (b:A) IN
                      (matroid_span:(A)matroid->(A->bool)->A->bool)
                      (m:(A)matroid)
                      ((s:A->bool) DELETE (b:A)) [21]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [SET_RULE (parse_term "b IN s ==> b INSERT (s DELETE b) = s")]),6,8,10,12,15,19,20;
                  (b:A) IN
                  (matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                  ((a:A) INSERT ((s:A->bool) DELETE (b:A)))
                  ==> (b:A) IN
                      (matroid_span:(A)matroid->(A->bool)->A->bool)
                      (m:(A)matroid)
                      ((s:A->bool) DELETE (b:A)) [22] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "m:A matroid";
     parse_term "s DELETE (b:A)";
     parse_term "a:A";
     parse_term "b:A"] MATROID_SPAN_EXCHANGE)),6,8,10,12,15,19,21;
                  (b:A) IN
                  (matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                  (((a:A) INSERT (s:A->bool)) DELETE (b:A))
                  ==> (b:A) IN
                      (matroid_span:(A)matroid->(A->bool)->A->bool)
                      (m:(A)matroid)
                      ((s:A->bool) DELETE (b:A)) [23]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [SET_RULE
     (parse_term
        "~(a IN s) /\\ ~(b = a)\n     ==> ((a INSERT s) DELETE b = a INSERT (s DELETE b))")]),6,8,10,12,15,19,22;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [SET_RULE (parse_term "~(a IN s) ==> (a INSERT s) DELETE a = s")]),6,8,10,12,15,19,23;
                (b:A) IN
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                (((a:A) INSERT (s:A->bool)) DELETE (b:A))
                ==> (b:A) IN
                    (matroid_span:(A)matroid->(A->bool)->A->bool)
                    (m:(A)matroid)
                    ((s:A->bool) DELETE (b:A)) [24]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "b:A = a")),6,8,10,12,15,16,18;
                (s:A->bool) DELETE (b:A) SUBSET
                ((a:A) INSERT (s:A->bool)) DELETE (b:A) /\
                ((a:A) INSERT (s:A->bool)) DELETE (b:A) SUBSET
                (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [25]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM SET_TAC []),6,8,10,12,15;
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                ((s:A->bool) DELETE (b:A)) SUBSET
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                (((a:A) INSERT (s:A->bool)) DELETE (b:A)) [26]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MATROID_SPAN_MONO),6,8,10,12,15,25;
                (b:A) IN
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                ((s:A->bool) DELETE (b:A))
                ==> (b:A) IN
                    (matroid_span:(A)matroid->(A->bool)->A->bool)
                    (m:(A)matroid)
                    (((a:A) INSERT (s:A->bool)) DELETE (b:A)) [27]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (SET_RULE (parse_term "s SUBSET t ==> a IN s ==> a IN t"))),6,8,10,12,15,26;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (EQ_TAC),6,8,10,12,15,24,27;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_TAC),6,8,10,12,14;
            !(x:A).
                (x:A) IN (s:A->bool)
                ==> ((x:A) IN
                     (matroid_span:(A)matroid->(A->bool)->A->bool)
                     (m:(A)matroid)
                     (((a:A) INSERT (s:A->bool)) DELETE (x:A))) =
                    ((x:A) IN
                     (matroid_span:(A)matroid->(A->bool)->A->bool)
                     (m:(A)matroid)
                     ((s:A->bool) DELETE (x:A))) [28]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "b:A")),6,8,10,12,13;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC
  (SET_RULE
     (parse_term
        "(!x. p x ==> (q x <=> r x))\n    ==> ((!x. p x ==> ~q x) <=> (!x. p x ==> ~r x))"))),6,8,10,12,28;
          (~((a:A) IN
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s:A->bool)) /\
           (!(x:A).
                (x:A) IN (s:A->bool)
                ==> ~((x:A) IN
                      (matroid_span:(A)matroid->(A->bool)->A->bool)
                      (m:(A)matroid)
                      (((a:A) INSERT (s:A->bool)) DELETE (x:A))))) =
          ((!(x:A).
                (x:A) IN (s:A->bool)
                ==> ~((x:A) IN
                      (matroid_span:(A)matroid->(A->bool)->A->bool)
                      (m:(A)matroid)
                      ((s:A->bool) DELETE (x:A)))) /\
           ~((a:A) IN
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s:A->bool))) [29]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC
  [TAUT (parse_term "(~p /\\ q <=> q' /\\ ~p) <=> ~p ==> (q <=> q')")]),6,8,10,11;
          (~((a:A) IN
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (((a:A) INSERT (s:A->bool)) DELETE (a:A))) /\
           (!(x:A).
                (x:A) IN (s:A->bool)
                ==> ~((x:A) IN
                      (matroid_span:(A)matroid->(A->bool)->A->bool)
                      (m:(A)matroid)
                      (((a:A) INSERT (s:A->bool)) DELETE (x:A))))) =
          ((!(x:A).
                (x:A) IN (s:A->bool)
                ==> ~((x:A) IN
                      (matroid_span:(A)matroid->(A->bool)->A->bool)
                      (m:(A)matroid)
                      ((s:A->bool) DELETE (x:A)))) /\
           ~((a:A) IN
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s:A->bool))) [30]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC
  [SET_RULE (parse_term "~(a IN s) ==> (a INSERT s) DELETE a = s")]),6,8,10,29;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),6,8,10,30;
        ~((s:A->bool) SUBSET
          (matroid_set:(A)matroid->A->bool) (m:(A)matroid))
        ==> ((s:A->bool) SUBSET
             (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
             ~((a:A) IN
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (((a:A) INSERT (s:A->bool)) DELETE (a:A))) /\
             (!(x:A).
                  (x:A) IN (s:A->bool)
                  ==> ~((x:A) IN
                        (matroid_span:(A)matroid->(A->bool)->A->bool)
                        (m:(A)matroid)
                        (((a:A) INSERT (s:A->bool)) DELETE (x:A))))) =
            (((s:A->bool) SUBSET
              (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
              (!(x:A).
                   (x:A) IN (s:A->bool)
                   ==> ~((x:A) IN
                         (matroid_span:(A)matroid->(A->bool)->A->bool)
                         (m:(A)matroid)
                         ((s:A->bool) DELETE (x:A))))) /\
             ~((a:A) IN
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (s:A->bool))) [31]
        proof
          assume ~((s:A->bool) SUBSET
                   (matroid_set:(A)matroid->A->bool) (m:(A)matroid)) [32];
        qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),6,8,32;
        ((s:A->bool) SUBSET
         (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
         ~((a:A) IN
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (((a:A) INSERT (s:A->bool)) DELETE (a:A))) /\
         (!(x:A).
              (x:A) IN (s:A->bool)
              ==> ~((x:A) IN
                    (matroid_span:(A)matroid->(A->bool)->A->bool)
                    (m:(A)matroid)
                    (((a:A) INSERT (s:A->bool)) DELETE (x:A))))) =
        (((s:A->bool) SUBSET
          (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
          (!(x:A).
               (x:A) IN (s:A->bool)
               ==> ~((x:A) IN
                     (matroid_span:(A)matroid->(A->bool)->A->bool)
                     (m:(A)matroid)
                     ((s:A->bool) DELETE (x:A))))) /\
         ~((a:A) IN
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (s:A->bool))) [33]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "(s:A->bool) SUBSET matroid_set m")),6,8,9,31;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),6,8,33;
      ~((a:A) IN (matroid_set:(A)matroid->A->bool) (m:(A)matroid))
      ==> (((a:A) IN (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
            (s:A->bool) SUBSET
            (matroid_set:(A)matroid->A->bool) (m:(A)matroid)) /\
           ~((a:A) IN
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (((a:A) INSERT (s:A->bool)) DELETE (a:A))) /\
           (!(x:A).
                (x:A) IN (s:A->bool)
                ==> ~((x:A) IN
                      (matroid_span:(A)matroid->(A->bool)->A->bool)
                      (m:(A)matroid)
                      (((a:A) INSERT (s:A->bool)) DELETE (x:A))))) =
          ((a:A) IN (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
           ((s:A->bool) SUBSET
            (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
            (!(x:A).
                 (x:A) IN (s:A->bool)
                 ==> ~((x:A) IN
                       (matroid_span:(A)matroid->(A->bool)->A->bool)
                       (m:(A)matroid)
                       ((s:A->bool) DELETE (x:A))))) /\
           ~((a:A) IN
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s:A->bool))) [34]
      proof
        assume ~((a:A) IN
                 (matroid_set:(A)matroid->A->bool) (m:(A)matroid)) [35];
      qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),6,35;
      (((a:A) IN (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
        (s:A->bool) SUBSET
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid)) /\
       ~((a:A) IN
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (((a:A) INSERT (s:A->bool)) DELETE (a:A))) /\
       (!(x:A).
            (x:A) IN (s:A->bool)
            ==> ~((x:A) IN
                  (matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                  (((a:A) INSERT (s:A->bool)) DELETE (x:A))))) =
      ((a:A) IN (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
       ((s:A->bool) SUBSET
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
        (!(x:A).
             (x:A) IN (s:A->bool)
             ==> ~((x:A) IN
                   (matroid_span:(A)matroid->(A->bool)->A->bool)
                   (m:(A)matroid)
                   ((s:A->bool) DELETE (x:A))))) /\
       ~((a:A) IN
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (s:A->bool))) [36]
        by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "(a:A) IN matroid_set m")),6,7,34;
      (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      ((a:A) INSERT (s:A->bool)) =
      ((a:A) IN (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
       (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
       (s:A->bool) /\
       ~((a:A) IN
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (s:A->bool))) [37]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [matroid_independent; INSERT_SUBSET; FORALL_IN_INSERT]),6,36;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [SET_RULE (parse_term "a IN s ==> a INSERT s = s")]),6,37;
  qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let MATROID_SPAN_PSUBSET_INDEPENDENT = Miz3_inline.prove
 (`!(m:A matroid) s t.
        s PSUBSET t /\ matroid_independent m t
        ==> matroid_span m s PSUBSET matroid_span m t`,
  ("@binding:Library/matroids.ml:365:4:MATROID_SPAN_PSUBSET_INDEPENDENT:0", {miz|!(m:(A)matroid) (s:A->bool) (t:A->bool).
    (s:A->bool) PSUBSET (t:A->bool) /\
    (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (t:A->bool)
    ==> (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (s:A->bool) PSUBSET
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (t:A->bool) [1]
proof
  !(s:A->bool) (t:A->bool) (m:(A)matroid).
      (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (t:A->bool)
      ==> (s:A->bool) PSUBSET (t:A->bool)
      ==> (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (s:A->bool) PSUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (t:A->bool) [2]
  proof
    let s t be A->bool;
    let m be (A)matroid;
    assume (matroid_independent:(A)matroid->(A->bool)->bool)
           (m:(A)matroid)
           (t:A->bool) [3];
    assume (s:A->bool) PSUBSET (t:A->bool) [4];
    !(x:A).
        ~((x:A) IN (s:A->bool))
        ==> (x:A) IN (t:A->bool)
        ==> (s:A->bool) SUBSET (t:A->bool)
        ==> (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (s:A->bool) PSUBSET
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (t:A->bool) [5]
    proof
      let x be A;
      assume ~((x:A) IN (s:A->bool)) [6];
      assume (x:A) IN (t:A->bool) [7];
      assume (s:A->bool) SUBSET (t:A->bool) [8];
      (t:A->bool) SUBSET
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
      ==> ((x:A) IN (t:A->bool)
           ==> ~((x:A) IN
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 ((t:A->bool) DELETE (x:A))))
      ==> (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (s:A->bool) PSUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (t:A->bool) [9]
      proof
        assume (t:A->bool) SUBSET
               (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [10];
        ~((x:A) IN
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          ((t:A->bool) DELETE (x:A)))
        ==> (?(a:A).
                 (a:A) IN
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (t:A->bool) /\
                 ~((a:A) IN
                   (matroid_span:(A)matroid->(A->bool)->A->bool)
                   (m:(A)matroid)
                   (s:A->bool))) [11]
        proof
          assume ~((x:A) IN
                   (matroid_span:(A)matroid->(A->bool)->A->bool)
                   (m:(A)matroid)
                   ((t:A->bool) DELETE (x:A))) [12];
          ((s:A->bool) SUBSET (t:A->bool) DELETE (x:A) /\
           (t:A->bool) DELETE (x:A) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
           ==> (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (s:A->bool) SUBSET
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               ((t:A->bool) DELETE (x:A)))
          ==> (x:A) IN
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (t:A->bool) /\
              ~((x:A) IN
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                (s:A->bool)) [13]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM SET_TAC [MATROID_SPAN_INC]),3,8,7,6,10,12;
          (x:A) IN
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (t:A->bool) /\
          ~((x:A) IN
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (s:A->bool)) [14] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "m:A matroid";
     parse_term "s:A->bool";
     parse_term "t DELETE (x:A)"] MATROID_SPAN_MONO)),3,8,7,6,10,12,13;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(x:A)")),3,8,7,6,10,12,14;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [PSUBSET_ALT; MATROID_SPAN_MONO]),3,8,7,6,10,11;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) (CONJUNCTS_THEN2 ASSUME_TAC ((o) MP_TAC (SPEC (parse_term "x:A"))))
     (GEN_REWRITE_RULE I [matroid_independent]))),3,8,7,6,9;
    (s:A->bool) SUBSET (t:A->bool) /\
    (?(a:A). (a:A) IN (t:A->bool) /\ ~((a:A) IN (s:A->bool)))
    ==> (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (s:A->bool) PSUBSET
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (t:A->bool) [15] by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN (parse_term "x:A") STRIP_ASSUME_TAC))),3,5;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [PSUBSET_ALT]))),4,3,15;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let MATROID_SPAN_PSUBSET_EXPLICIT = Miz3_inline.prove
 (`!(m:A matroid) s t.
        s PSUBSET t /\ matroid_independent m t
        ==> ?a. a IN t /\ ~(a IN matroid_span m s)`,
  ("@binding:Library/matroids.ml:381:4:MATROID_SPAN_PSUBSET_EXPLICIT:0", {miz|!(m:(A)matroid) (s:A->bool) (t:A->bool).
    (s:A->bool) PSUBSET (t:A->bool) /\
    (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (t:A->bool)
    ==> (?(a:A).
             (a:A) IN (t:A->bool) /\
             ~((a:A) IN
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (s:A->bool))) [1]
proof
  !(t:A->bool) (s:A->bool) (m:(A)matroid).
      (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (t:A->bool)
      ==> (s:A->bool) PSUBSET (t:A->bool)
      ==> (?(a:A).
               (a:A) IN (t:A->bool) /\
               ~((a:A) IN
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s:A->bool))) [2]
  proof
    let t s be A->bool;
    let m be (A)matroid;
    assume (matroid_independent:(A)matroid->(A->bool)->bool)
           (m:(A)matroid)
           (t:A->bool) [3];
    assume (s:A->bool) PSUBSET (t:A->bool) [4];
    (t:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
    ==> ((t:A->bool) SUBSET
         (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
         (s:A->bool) SUBSET
         (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
         ==> ((matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (t:A->bool) SUBSET
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (s:A->bool)) =
             ((t:A->bool) SUBSET
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (s:A->bool)))
    ==> ((s:A->bool) PSUBSET (t:A->bool) /\
         (matroid_independent:(A)matroid->(A->bool)->bool)
         (m:(A)matroid)
         (t:A->bool)
         ==> (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s:A->bool) PSUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (t:A->bool))
    ==> (?(a:A).
             (a:A) IN (t:A->bool) /\
             ~((a:A) IN
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (s:A->bool))) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM SET_TAC []),4,3;
    ((t:A->bool) SUBSET
     (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
     (s:A->bool) SUBSET
     (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
     ==> ((matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (t:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (s:A->bool)) =
         ((t:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (s:A->bool)))
    ==> ((s:A->bool) PSUBSET (t:A->bool) /\
         (matroid_independent:(A)matroid->(A->bool)->bool)
         (m:(A)matroid)
         (t:A->bool)
         ==> (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s:A->bool) PSUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (t:A->bool))
    ==> (?(a:A).
             (a:A) IN (t:A->bool) /\
             ~((a:A) IN
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (s:A->bool))) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP MATROID_INDEPENDENT_IMP_SUBSET))),4,3,5;
    ((s:A->bool) PSUBSET (t:A->bool) /\
     (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
     (t:A->bool)
     ==> (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (s:A->bool) PSUBSET
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (t:A->bool))
    ==> (?(a:A).
             (a:A) IN (t:A->bool) /\
             ~((a:A) IN
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (s:A->bool))) [7] by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "m:A matroid";
     parse_term "t:A->bool";
     parse_term "s:A->bool"] SUBSET_MATROID_SPAN)),4,3,6;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "m:A matroid";
     parse_term "s:A->bool";
     parse_term "t:A->bool"] MATROID_SPAN_PSUBSET_INDEPENDENT)),4,3,7;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let MATROID_SPANNING_SUBSET_INDEPENDENT = Miz3_inline.prove
 (`!(m:A matroid) s t.
        t SUBSET s /\ matroid_independent m s /\ s SUBSET matroid_span m t
        ==> s = t`,
  ("@binding:Library/matroids.ml:393:4:MATROID_SPANNING_SUBSET_INDEPENDENT:0", {miz|!(m:(A)matroid) (s:A->bool) (t:A->bool).
    (t:A->bool) SUBSET (s:A->bool) /\
    (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool) /\
    (s:A->bool) SUBSET
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (t:A->bool)
    ==> (s:A->bool) = (t:A->bool) [1]
proof
  !(m:(A)matroid) (s:A->bool) (t:A->bool).
      (s:A->bool) SUBSET
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      (t:A->bool)
      ==> (matroid_independent:(A)matroid->(A->bool)->bool)
          (m:(A)matroid)
          (s:A->bool)
      ==> (t:A->bool) SUBSET (s:A->bool)
      ==> (s:A->bool) SUBSET (t:A->bool) [2]
  proof
    let m be (A)matroid;
    let s t be A->bool;
    assume (s:A->bool) SUBSET
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (t:A->bool) [3];
    assume (matroid_independent:(A)matroid->(A->bool)->bool)
           (m:(A)matroid)
           (s:A->bool) [4];
    assume (t:A->bool) SUBSET (s:A->bool) [5];
    !(a:A). (a:A) IN (s:A->bool) ==> (a:A) IN (t:A->bool) [6]
    proof
      let a be A;
      (a:A) IN (s:A->bool) ==> (a:A) IN (t:A->bool) [7]
      proof
        assume (a:A) IN (s:A->bool) [8];
        (s:A->bool) SUBSET
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
        ==> ((a:A) IN (s:A->bool)
             ==> ~((a:A) IN
                   (matroid_span:(A)matroid->(A->bool)->A->bool)
                   (m:(A)matroid)
                   ((s:A->bool) DELETE (a:A))))
        ==> (a:A) IN (t:A->bool) [9]
        proof
          assume (s:A->bool) SUBSET
                 (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [10];
          ((t:A->bool) SUBSET (s:A->bool) DELETE (a:A) /\
           (s:A->bool) DELETE (a:A) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
           ==> (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (t:A->bool) SUBSET
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               ((s:A->bool) DELETE (a:A)))
          ==> ((a:A) IN (s:A->bool)
               ==> ~((a:A) IN
                     (matroid_span:(A)matroid->(A->bool)->A->bool)
                     (m:(A)matroid)
                     ((s:A->bool) DELETE (a:A))))
          ==> (a:A) IN (t:A->bool) [11]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM SET_TAC []),5,3,8,10;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "m:A matroid";
     parse_term "t:A->bool";
     parse_term "s DELETE (a:A)"] MATROID_SPAN_MONO)),5,3,8,10,11;
        (s:A->bool) SUBSET
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
        (!(x:A).
             (x:A) IN (s:A->bool)
             ==> ~((x:A) IN
                   (matroid_span:(A)matroid->(A->bool)->A->bool)
                   (m:(A)matroid)
                   ((s:A->bool) DELETE (x:A))))
        ==> (a:A) IN (t:A->bool) [12]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 ASSUME_TAC ((o) MP_TAC (SPEC (parse_term "a:A"))))),5,3,8,9;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [matroid_independent]))),5,4,3,8,12;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_TAC),5,4,3,7;
    !(x:A). (x:A) IN (s:A->bool) ==> (x:A) IN (t:A->bool) [13]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "a:A")),5,4,3,6;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [SUBSET]),5,4,3,13;
  !(m:(A)matroid) (s:A->bool) (t:A->bool).
      (t:A->bool) SUBSET (s:A->bool) /\
      (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (s:A->bool) /\
      (s:A->bool) SUBSET
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      (t:A->bool)
      ==> (s:A->bool) SUBSET (t:A->bool) [14]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [GSYM SUBSET_ANTISYM_EQ]),14;
|miz}));;

let MATROID_SPANNING_PSUBSET_INDEPENDENT = Miz3_inline.prove
 (`!(m:A matroid) s t.
        ~(s PSUBSET t /\ matroid_spanning m s /\ matroid_independent m t)`,
  ("@binding:Library/matroids.ml:405:4:MATROID_SPANNING_PSUBSET_INDEPENDENT:0", {miz|!(m:(A)matroid) (s:A->bool) (t:A->bool).
    ~((s:A->bool) PSUBSET (t:A->bool) /\
      (matroid_spanning:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (s:A->bool) /\
      (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (t:A->bool)) [1]
proof
  !(m:(A)matroid) (s:A->bool) (t:A->bool).
      (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (t:A->bool)
      ==> (matroid_spanning:(A)matroid->(A->bool)->bool) (m:(A)matroid)
          (s:A->bool)
      ==> (s:A->bool) PSUBSET (t:A->bool)
      ==> (F:bool) [2]
  proof
    let m be (A)matroid;
    let s t be A->bool;
    assume (matroid_independent:(A)matroid->(A->bool)->bool)
           (m:(A)matroid)
           (t:A->bool) [3];
    assume (matroid_spanning:(A)matroid->(A->bool)->bool)
           (m:(A)matroid)
           (s:A->bool) [4];
    assume (s:A->bool) PSUBSET (t:A->bool) [5];
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (t:A->bool) SUBSET
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (s:A->bool) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [MATROID_SPAN_SUBSET; matroid_spanning; matroid_independent]),5,4,3;
    ~((matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      (s:A->bool) PSUBSET
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      (t:A->bool)) [7]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC (SET_RULE (parse_term "s SUBSET t ==> ~(t PSUBSET s)"))),5,4,3,6;
    ((s:A->bool) PSUBSET (t:A->bool) /\
     (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
     (t:A->bool)
     ==> (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (s:A->bool) PSUBSET
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (t:A->bool))
    ==> (F:bool) [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,7;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "m:A matroid";
     parse_term "s:A->bool";
     parse_term "t:A->bool"] MATROID_SPAN_PSUBSET_INDEPENDENT)),5,4,3,8;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let MATROID_MAXIMAL_INDEPENDENT_SUBSET_SPAN = Miz3_inline.prove
 (`!(m:A matroid) s t.
        s SUBSET t /\ t SUBSET matroid_set m /\
        matroid_independent m s /\
        (!s'. s PSUBSET s' /\ s' SUBSET t ==> ~matroid_independent m s')
        ==> matroid_span m s = matroid_span m t`,
  ("@binding:Library/matroids.ml:415:4:MATROID_MAXIMAL_INDEPENDENT_SUBSET_SPAN:0", {miz|!(m:(A)matroid) (s:A->bool) (t:A->bool).
    (s:A->bool) SUBSET (t:A->bool) /\
    (t:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool) /\
    (!(s':A->bool).
         (s:A->bool) PSUBSET (s':A->bool) /\
         (s':A->bool) SUBSET (t:A->bool)
         ==> ~(matroid_independent:(A)matroid->(A->bool)->bool)
              (m:(A)matroid)
              (s':A->bool))
    ==> (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (s:A->bool) =
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (t:A->bool) [1]
proof
  !(s:A->bool) (t:A->bool) (m:(A)matroid).
      (!(s':A->bool).
           (s:A->bool) PSUBSET (s':A->bool) /\
           (s':A->bool) SUBSET (t:A->bool)
           ==> ~(matroid_independent:(A)matroid->(A->bool)->bool)
                (m:(A)matroid)
                (s':A->bool))
      ==> (matroid_independent:(A)matroid->(A->bool)->bool)
          (m:(A)matroid)
          (s:A->bool)
      ==> (t:A->bool) SUBSET
          (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
      ==> (s:A->bool) SUBSET (t:A->bool)
      ==> (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (s:A->bool) =
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (t:A->bool) [2]
  proof
    let s t be A->bool;
    let m be (A)matroid;
    assume !(s':A->bool).
               (s:A->bool) PSUBSET (s':A->bool) /\
               (s':A->bool) SUBSET (t:A->bool)
               ==> ~(matroid_independent:(A)matroid->(A->bool)->bool)
                    (m:(A)matroid)
                    (s':A->bool) [3];
    assume (matroid_independent:(A)matroid->(A->bool)->bool)
           (m:(A)matroid)
           (s:A->bool) [4];
    assume (t:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [5];
    assume (s:A->bool) SUBSET (t:A->bool) [6];
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
    ==> (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (s:A->bool) =
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (t:A->bool) [7]
    proof
      assume (s:A->bool) SUBSET
             (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [8];
      !(x:A).
          (x:A) IN (t:A->bool)
          ==> (x:A) IN
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (s:A->bool) [9]
      proof
        let x be A;
        (x:A) IN (t:A->bool)
        ==> (x:A) IN
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (s:A->bool) [10]
        proof
          assume (x:A) IN (t:A->bool) [11];
          (x:A) IN (s:A->bool)
          ==> ((s:A->bool) PSUBSET (x:A) INSERT (s:A->bool) /\
               (x:A) INSERT (s:A->bool) SUBSET (t:A->bool)
               ==> ~(T:bool))
          ==> (x:A) IN
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (s:A->bool) [12]
          proof
            assume (x:A) IN (s:A->bool) [13];
            (x:A) IN
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (s:A->bool) [14]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SUBSET; INSERT_SUBSET; MATROID_SPAN_SUPERSET]),6,5,4,8,11,13;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [SET_RULE (parse_term "s PSUBSET x INSERT s <=> ~(x IN s)")]),6,5,4,8,11,13,14;
          ~((x:A) IN (s:A->bool))
          ==> ((s:A->bool) PSUBSET (x:A) INSERT (s:A->bool) /\
               (x:A) INSERT (s:A->bool) SUBSET (t:A->bool)
               ==> ~((x:A) IN
                     (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
                     ~((x:A) IN
                       (matroid_span:(A)matroid->(A->bool)->A->bool)
                       (m:(A)matroid)
                       (s:A->bool))))
          ==> (x:A) IN
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (s:A->bool) [15]
          proof
            assume ~((x:A) IN (s:A->bool)) [16];
            ((x:A) INSERT (s:A->bool) SUBSET (t:A->bool)
             ==> ~((x:A) IN
                   (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
                   ~((x:A) IN
                     (matroid_span:(A)matroid->(A->bool)->A->bool)
                     (m:(A)matroid)
                     (s:A->bool))))
            ==> (x:A) IN
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                (s:A->bool) [17]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SUBSET; INSERT_SUBSET; MATROID_SPAN_SUPERSET]),6,5,4,8,11,16;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [SET_RULE (parse_term "s PSUBSET x INSERT s <=> ~(x IN s)")]),6,5,4,8,11,16,17;
          ((s:A->bool) PSUBSET (x:A) INSERT (s:A->bool) /\
           (x:A) INSERT (s:A->bool) SUBSET (t:A->bool)
           ==> ~(if (x:A) IN (s:A->bool)
                 then (T:bool)
                 else (x:A) IN
                      (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
                      ~((x:A) IN
                        (matroid_span:(A)matroid->(A->bool)->A->bool)
                        (m:(A)matroid)
                        (s:A->bool))))
          ==> (x:A) IN
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (s:A->bool) [18]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (COND_CASES_TAC),6,5,4,8,11,12,15;
          ((s:A->bool) PSUBSET (x:A) INSERT (s:A->bool) /\
           (x:A) INSERT (s:A->bool) SUBSET (t:A->bool)
           ==> ~(matroid_independent:(A)matroid->(A->bool)->bool)
                (m:(A)matroid)
                ((x:A) INSERT (s:A->bool)))
          ==> (x:A) IN
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (s:A->bool) [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [MATROID_INDEPENDENT_INSERT]),6,5,4,8,11,18;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "(x:A) INSERT s")))),6,5,4,3,8,11,19;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_TAC),6,5,4,3,8,10;
      (t:A->bool) SUBSET
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      (s:A->bool) [20]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET]),6,5,4,3,8,9;
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      (t:A->bool) SUBSET
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      (s:A->bool) [21]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [SUBSET_MATROID_SPAN]),6,5,4,3,8,20;
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      (s:A->bool) SUBSET
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      (t:A->bool) /\
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      (t:A->bool) SUBSET
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      (s:A->bool) [22]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [MATROID_SPAN_MONO]),6,5,4,3,8,21;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSET_ANTISYM),6,5,4,3,8,22;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ASSUME_TAC (MATCH_MP MATROID_INDEPENDENT_IMP_SUBSET))),6,5,4,3,7;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let MATROID_BASIS_EQ_MAXIMAL_INDEPENDENT = Miz3_inline.prove
 (`!(m:A matroid) s.
        matroid_basis m s <=>
        matroid_independent m s /\
        !s'. s PSUBSET s' ==> ~matroid_independent m s'`,
  ("@binding:Library/matroids.ml:431:4:MATROID_BASIS_EQ_MAXIMAL_INDEPENDENT:0", {miz|!(m:(A)matroid) (s:A->bool).
    (matroid_basis:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool) =
    ((matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
     (s:A->bool) /\
     (!(s':A->bool).
          (s:A->bool) PSUBSET (s':A->bool)
          ==> ~(matroid_independent:(A)matroid->(A->bool)->bool)
               (m:(A)matroid)
               (s':A->bool))) [1]
proof
  !(s:A->bool) (m:(A)matroid).
      (matroid_basis:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (s:A->bool) =
      ((matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
       (s:A->bool) /\
       (!(s':A->bool).
            (s:A->bool) PSUBSET (s':A->bool)
            ==> ~(matroid_independent:(A)matroid->(A->bool)->bool)
                 (m:(A)matroid)
                 (s':A->bool))) [2]
  proof
    let s be A->bool;
    let m be (A)matroid;
    (matroid_basis:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool)
    ==> (matroid_independent:(A)matroid->(A->bool)->bool)
        (m:(A)matroid)
        (s:A->bool) /\
        (!(s':A->bool).
             (s:A->bool) PSUBSET (s':A->bool)
             ==> ~(matroid_independent:(A)matroid->(A->bool)->bool)
                  (m:(A)matroid)
                  (s':A->bool)) [3]
      by ASM_MESON_TAC [MATROID_SPANNING_PSUBSET_INDEPENDENT; matroid_basis];
    (!(s':A->bool).
         (s:A->bool) PSUBSET (s':A->bool)
         ==> ~(matroid_independent:(A)matroid->(A->bool)->bool)
              (m:(A)matroid)
              (s':A->bool))
    ==> (matroid_independent:(A)matroid->(A->bool)->bool)
        (m:(A)matroid)
        (s:A->bool)
    ==> (matroid_basis:(A)matroid->(A->bool)->bool) (m:(A)matroid)
        (s:A->bool) [4]
    proof
      assume !(s':A->bool).
                 (s:A->bool) PSUBSET (s':A->bool)
                 ==> ~(matroid_independent:(A)matroid->(A->bool)->bool)
                      (m:(A)matroid)
                      (s':A->bool) [5];
      assume (matroid_independent:(A)matroid->(A->bool)->bool)
             (m:(A)matroid)
             (s:A->bool) [6];
      (s:A->bool) SUBSET
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
      ==> (matroid_spanning:(A)matroid->(A->bool)->bool) (m:(A)matroid)
          (s:A->bool) [7]
      proof
        assume (s:A->bool) SUBSET
               (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [8];
        (s:A->bool) SUBSET
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid) SUBSET
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
        (matroid_independent:(A)matroid->(A->bool)->bool)
        (m:(A)matroid)
        (s:A->bool) /\
        (!(s':A->bool).
             (s:A->bool) PSUBSET (s':A->bool) /\
             (s':A->bool) SUBSET
             (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
             ==> ~(matroid_independent:(A)matroid->(A->bool)->bool)
                  (m:(A)matroid)
                  (s':A->bool)) [9]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [SUBSET_REFL]),6,5,8;
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (s:A->bool) =
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        ((matroid_set:(A)matroid->A->bool) (m:(A)matroid)) [10]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC MATROID_MAXIMAL_INDEPENDENT_SUBSET_SPAN),6,5,8,9;
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (s:A->bool) =
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [11]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM MATROID_SPAN_SET]),6,5,8,10;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [matroid_spanning]),6,5,8,11;
      (matroid_spanning:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (s:A->bool) [12]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM ((o) ASSUME_TAC (MATCH_MP MATROID_INDEPENDENT_IMP_SUBSET))),6,5,7;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [matroid_basis]),6,5,12;
    (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool) /\
    (!(s':A->bool).
         (s:A->bool) PSUBSET (s':A->bool)
         ==> ~(matroid_independent:(A)matroid->(A->bool)->bool)
              (m:(A)matroid)
              (s':A->bool))
    ==> (matroid_basis:(A)matroid->(A->bool)->bool) (m:(A)matroid)
        (s:A->bool) [13] by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),4;
  qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),3,13;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let MATROID_BASIS_EQ_MINIMAL_SPANNING = Miz3_inline.prove
 (`!(m:A matroid) s.
        matroid_basis m s <=>
        matroid_spanning m s /\
        !s'. s' PSUBSET s ==> ~matroid_spanning m s'`,
  ("@binding:Library/matroids.ml:445:4:MATROID_BASIS_EQ_MINIMAL_SPANNING:0", {miz|!(m:(A)matroid) (s:A->bool).
    (matroid_basis:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool) =
    ((matroid_spanning:(A)matroid->(A->bool)->bool) (m:(A)matroid)
     (s:A->bool) /\
     (!(s':A->bool).
          (s':A->bool) PSUBSET (s:A->bool)
          ==> ~(matroid_spanning:(A)matroid->(A->bool)->bool)
               (m:(A)matroid)
               (s':A->bool))) [1]
proof
  !(s:A->bool) (m:(A)matroid).
      (matroid_basis:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (s:A->bool) =
      ((matroid_spanning:(A)matroid->(A->bool)->bool) (m:(A)matroid)
       (s:A->bool) /\
       (!(s':A->bool).
            (s':A->bool) PSUBSET (s:A->bool)
            ==> ~(matroid_spanning:(A)matroid->(A->bool)->bool)
                 (m:(A)matroid)
                 (s':A->bool))) [2]
  proof
    let s be A->bool;
    let m be (A)matroid;
    (matroid_basis:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool)
    ==> (matroid_spanning:(A)matroid->(A->bool)->bool) (m:(A)matroid)
        (s:A->bool) /\
        (!(s':A->bool).
             (s':A->bool) PSUBSET (s:A->bool)
             ==> ~(matroid_spanning:(A)matroid->(A->bool)->bool)
                  (m:(A)matroid)
                  (s':A->bool)) [3]
      by ASM_MESON_TAC [MATROID_SPANNING_PSUBSET_INDEPENDENT; matroid_basis];
    (!(s':A->bool).
         (s':A->bool) PSUBSET (s:A->bool)
         ==> ~(matroid_spanning:(A)matroid->(A->bool)->bool)
              (m:(A)matroid)
              (s':A->bool))
    ==> (matroid_spanning:(A)matroid->(A->bool)->bool) (m:(A)matroid)
        (s:A->bool)
    ==> (matroid_basis:(A)matroid->(A->bool)->bool) (m:(A)matroid)
        (s:A->bool) [4]
    proof
      assume !(s':A->bool).
                 (s':A->bool) PSUBSET (s:A->bool)
                 ==> ~(matroid_spanning:(A)matroid->(A->bool)->bool)
                      (m:(A)matroid)
                      (s':A->bool) [5];
      assume (matroid_spanning:(A)matroid->(A->bool)->bool)
             (m:(A)matroid)
             (s:A->bool) [6];
      (s:A->bool) SUBSET
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
      ==> (matroid_independent:(A)matroid->(A->bool)->bool)
          (m:(A)matroid)
          (s:A->bool) [7]
      proof
        assume (s:A->bool) SUBSET
               (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [8];
        !(x:A).
            (x:A) IN (s:A->bool)
            ==> ~((x:A) IN
                  (matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                  ((s:A->bool) DELETE (x:A))) [9]
        proof
          let x be A;
          (x:A) IN
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          ((s:A->bool) DELETE (x:A))
          ==> (x:A) IN (s:A->bool)
          ==> (F:bool) [10]
          proof
            assume (x:A) IN
                   (matroid_span:(A)matroid->(A->bool)->A->bool)
                   (m:(A)matroid)
                   ((s:A->bool) DELETE (x:A)) [11];
            assume (x:A) IN (s:A->bool) [12];
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            ((s:A->bool) DELETE (x:A)) =
            (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [13]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [MATROID_SPAN_DELETE_EQ; matroid_spanning]),6,8,12,11;
            (s:A->bool) DELETE (x:A) PSUBSET (s:A->bool) /\
            (s:A->bool) DELETE (x:A) SUBSET
            (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            ((s:A->bool) DELETE (x:A)) =
            (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [14]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (thenl_ CONJ_TAC [ASM SET_TAC []; ALL_TAC])),6,8,12,11,13;
            ((s:A->bool) DELETE (x:A) PSUBSET (s:A->bool)
             ==> ~(matroid_spanning:(A)matroid->(A->bool)->bool)
                  (m:(A)matroid)
                  ((s:A->bool) DELETE (x:A)))
            ==> (F:bool) [15]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [matroid_spanning; NOT_IMP]),6,8,12,11,14;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "s DELETE (x:A)")))),6,5,8,12,11,15;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT STRIP_TAC),6,5,8,10;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [matroid_independent]),6,5,8,9;
      (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (s:A->bool) [16]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM ((o) ASSUME_TAC (MATCH_MP MATROID_SPANNING_IMP_SUBSET))),6,5,7;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [matroid_basis]),6,5,16;
    (matroid_spanning:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool) /\
    (!(s':A->bool).
         (s':A->bool) PSUBSET (s:A->bool)
         ==> ~(matroid_spanning:(A)matroid->(A->bool)->bool)
              (m:(A)matroid)
              (s':A->bool))
    ==> (matroid_basis:(A)matroid->(A->bool)->bool) (m:(A)matroid)
        (s:A->bool) [17] by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),4;
  qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),3,17;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let MATROID_INDEPENDENT_CHAIN = Miz3_inline.prove
 (`!(m:A matroid) c.
        (!s. s IN c ==> matroid_independent m s) /\
        (!s t. s IN c /\ t IN c ==> s SUBSET t \/ t SUBSET s)
        ==> matroid_independent m (UNIONS c)`,
  ("@binding:Library/matroids.ml:461:4:MATROID_INDEPENDENT_CHAIN:0", {miz|!(m:(A)matroid) (c:(A->bool)->bool).
    (!(s:A->bool).
         (s:A->bool) IN (c:(A->bool)->bool)
         ==> (matroid_independent:(A)matroid->(A->bool)->bool)
             (m:(A)matroid)
             (s:A->bool)) /\
    (!(s:A->bool) (t:A->bool).
         (s:A->bool) IN (c:(A->bool)->bool) /\
         (t:A->bool) IN (c:(A->bool)->bool)
         ==> (s:A->bool) SUBSET (t:A->bool) \/
             (t:A->bool) SUBSET (s:A->bool))
    ==> (matroid_independent:(A)matroid->(A->bool)->bool)
        (m:(A)matroid)
        ((UNIONS:((A->bool)->bool)->A->bool) (c:(A->bool)->bool)) [1]
proof
  !(m:(A)matroid) (c:(A->bool)->bool).
      (!(s:A->bool) (t:A->bool).
           (s:A->bool) IN (c:(A->bool)->bool) /\
           (t:A->bool) IN (c:(A->bool)->bool)
           ==> (s:A->bool) SUBSET (t:A->bool) \/
               (t:A->bool) SUBSET (s:A->bool))
      ==> (!(s:A->bool).
               (s:A->bool) IN (c:(A->bool)->bool)
               ==> (matroid_independent:(A)matroid->(A->bool)->bool)
                   (m:(A)matroid)
                   (s:A->bool))
      ==> (matroid_independent:(A)matroid->(A->bool)->bool)
          (m:(A)matroid)
          ((UNIONS:((A->bool)->bool)->A->bool) (c:(A->bool)->bool)) [2]
  proof
    let m be (A)matroid;
    let c be (A->bool)->bool;
    assume !(s:A->bool) (t:A->bool).
               (s:A->bool) IN (c:(A->bool)->bool) /\
               (t:A->bool) IN (c:(A->bool)->bool)
               ==> (s:A->bool) SUBSET (t:A->bool) \/
                   (t:A->bool) SUBSET (s:A->bool) [3];
    assume !(s:A->bool).
               (s:A->bool) IN (c:(A->bool)->bool)
               ==> (matroid_independent:(A)matroid->(A->bool)->bool)
                   (m:(A)matroid)
                   (s:A->bool) [4];
    (c:(A->bool)->bool) = {}
    ==> (matroid_independent:(A)matroid->(A->bool)->bool)
        (m:(A)matroid)
        ((UNIONS:((A->bool)->bool)->A->bool) (c:(A->bool)->bool)) [5]
    proof
      assume (c:(A->bool)->bool) = {} [6];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [UNIONS_0; MATROID_INDEPENDENT_EMPTY]),4,3,6;
    ~((c:(A->bool)->bool) = {})
    ==> (matroid_independent:(A)matroid->(A->bool)->bool)
        (m:(A)matroid)
        ((UNIONS:((A->bool)->bool)->A->bool) (c:(A->bool)->bool)) [7]
    proof
      assume ~((c:(A->bool)->bool) = {}) [8];
      ~((c:(A->bool)->bool) = {})
      ==> (!(s:A->bool) (t:A->bool).
               (s:A->bool) IN (c:(A->bool)->bool) /\
               (t:A->bool) IN (c:(A->bool)->bool)
               ==> (s:A->bool) SUBSET (t:A->bool) \/
                   (t:A->bool) SUBSET (s:A->bool))
      ==> (!(s:A->bool).
               (s:A->bool) IN (c:(A->bool)->bool)
               ==> (s:A->bool) SUBSET
                   (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
                   (!(x:A).
                        (x:A) IN (s:A->bool)
                        ==> ~((x:A) IN
                              (matroid_span:(A)matroid->(A->bool)->A->bool)
                              (m:(A)matroid)
                              ((s:A->bool) DELETE (x:A)))))
      ==> (UNIONS:((A->bool)->bool)->A->bool) (c:(A->bool)->bool) SUBSET
          (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [9]
      proof
        assume ~((c:(A->bool)->bool) = {}) [10];
        assume !(s:A->bool) (t:A->bool).
                   (s:A->bool) IN (c:(A->bool)->bool) /\
                   (t:A->bool) IN (c:(A->bool)->bool)
                   ==> (s:A->bool) SUBSET (t:A->bool) \/
                       (t:A->bool) SUBSET (s:A->bool) [11];
        assume !(s:A->bool).
                   (s:A->bool) IN (c:(A->bool)->bool)
                   ==> (s:A->bool) SUBSET
                       (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
                       (!(x:A).
                            (x:A) IN (s:A->bool)
                            ==> ~((x:A) IN
                                  (matroid_span:(A)matroid->(A->bool)->A->bool)
                                  (m:(A)matroid)
                                  ((s:A->bool) DELETE (x:A)))) [12];
      qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM SET_TAC []),12,11,10;
      (UNIONS:((A->bool)->bool)->A->bool) (c:(A->bool)->bool) SUBSET
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [matroid_independent])),4,3,8,9;
      !(s:A->bool).
          (FINITE:(A->bool)->bool) (s:A->bool) /\
          (s:A->bool) SUBSET
          (UNIONS:((A->bool)->bool)->A->bool) (c:(A->bool)->bool)
          ==> (matroid_independent:(A)matroid->(A->bool)->bool)
              (m:(A)matroid)
              (s:A->bool) [14]
      proof
        let s be A->bool;
        (s:A->bool) SUBSET
        (UNIONS:((A->bool)->bool)->A->bool) (c:(A->bool)->bool)
        ==> (FINITE:(A->bool)->bool) (s:A->bool)
        ==> (matroid_independent:(A)matroid->(A->bool)->bool)
            (m:(A)matroid)
            (s:A->bool) [15]
        proof
          assume (s:A->bool) SUBSET
                 (UNIONS:((A->bool)->bool)->A->bool)
                 (c:(A->bool)->bool) [16];
          assume (FINITE:(A->bool)->bool) (s:A->bool) [17];
          ((FINITE:(A->bool)->bool) (s:A->bool) /\
           (s:A->bool) SUBSET
           (UNIONS:((A->bool)->bool)->A->bool) (c:(A->bool)->bool) /\
           ~((c:(A->bool)->bool) = {}) /\
           (!(t:A->bool) (u:A->bool).
                (t:A->bool) IN (c:(A->bool)->bool) /\
                (u:A->bool) IN (c:(A->bool)->bool)
                ==> (t:A->bool) SUBSET (u:A->bool) \/
                    (u:A->bool) SUBSET (t:A->bool))
           ==> (?(t:A->bool).
                    (t:A->bool) IN (c:(A->bool)->bool) /\
                    (s:A->bool) SUBSET (t:A->bool)))
          ==> (matroid_independent:(A)matroid->(A->bool)->bool)
              (m:(A)matroid)
              (s:A->bool) [18]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [MATROID_INDEPENDENT_MONO]),4,3,8,17,16;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL [parse_term "c:(A->bool)->bool"; parse_term "s:A->bool"]
     FINITE_SUBSET_UNIONS_CHAIN)),4,3,8,17,16,18;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),4,3,8,15;
      !(t:A->bool).
          (FINITE:(A->bool)->bool) (t:A->bool) /\
          (t:A->bool) SUBSET
          (UNIONS:((A->bool)->bool)->A->bool) (c:(A->bool)->bool)
          ==> (matroid_independent:(A)matroid->(A->bool)->bool)
              (m:(A)matroid)
              (t:A->bool) [19]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "s:A->bool")),4,3,8,14;
      (UNIONS:((A->bool)->bool)->A->bool) (c:(A->bool)->bool) SUBSET
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
      (!(t:A->bool).
           (FINITE:(A->bool)->bool) (t:A->bool) /\
           (t:A->bool) SUBSET
           (UNIONS:((A->bool)->bool)->A->bool) (c:(A->bool)->bool)
           ==> (matroid_independent:(A)matroid->(A->bool)->bool)
               (m:(A)matroid)
               (t:A->bool)) [20]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),4,3,8,13,19;
      (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      ((UNIONS:((A->bool)->bool)->A->bool) (c:(A->bool)->bool)) [21]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [MATROID_INDEPENDENT_FINITARY]),4,3,8,20;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [UNIONS_0; MATROID_INDEPENDENT_EMPTY]),4,3,8,21;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "c:(A->bool)->bool = {}")),4,3,5,7;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let MATROID_SPAN_CHAIN = Miz3_inline.prove
 (`!(m:A matroid) c.
        ~(c = {}) /\
        (!s. s IN c ==> s SUBSET matroid_set m) /\
        (!s t. s IN c /\ t IN c ==> s SUBSET t \/ t SUBSET s)
        ==> matroid_span m (UNIONS c) = UNIONS {matroid_span m s | s IN c}`,
  ("@binding:Library/matroids.ml:476:4:MATROID_SPAN_CHAIN:0", {miz|!(m:(A)matroid) (c:(A->bool)->bool).
    ~((c:(A->bool)->bool) = {}) /\
    (!(s:A->bool).
         (s:A->bool) IN (c:(A->bool)->bool)
         ==> (s:A->bool) SUBSET
             (matroid_set:(A)matroid->A->bool) (m:(A)matroid)) /\
    (!(s:A->bool) (t:A->bool).
         (s:A->bool) IN (c:(A->bool)->bool) /\
         (t:A->bool) IN (c:(A->bool)->bool)
         ==> (s:A->bool) SUBSET (t:A->bool) \/
             (t:A->bool) SUBSET (s:A->bool))
    ==> (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        ((UNIONS:((A->bool)->bool)->A->bool) (c:(A->bool)->bool)) =
        (UNIONS:((A->bool)->bool)->A->bool)
        {(matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (s:A->bool) | (s:A->bool) IN (c:(A->bool)->bool)} [1]
proof
  !(c:(A->bool)->bool) (m:(A)matroid).
      (!(s:A->bool) (t:A->bool).
           (s:A->bool) IN (c:(A->bool)->bool) /\
           (t:A->bool) IN (c:(A->bool)->bool)
           ==> (s:A->bool) SUBSET (t:A->bool) \/
               (t:A->bool) SUBSET (s:A->bool))
      ==> (!(s:A->bool).
               (s:A->bool) IN (c:(A->bool)->bool)
               ==> (s:A->bool) SUBSET
                   (matroid_set:(A)matroid->A->bool) (m:(A)matroid))
      ==> ~((c:(A->bool)->bool) = {})
      ==> (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          ((UNIONS:((A->bool)->bool)->A->bool) (c:(A->bool)->bool)) =
          (UNIONS:((A->bool)->bool)->A->bool)
          {(matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (s:A->bool) | (s:A->bool) IN (c:(A->bool)->bool)} [2]
  proof
    let c be (A->bool)->bool;
    let m be (A)matroid;
    assume !(s:A->bool) (t:A->bool).
               (s:A->bool) IN (c:(A->bool)->bool) /\
               (t:A->bool) IN (c:(A->bool)->bool)
               ==> (s:A->bool) SUBSET (t:A->bool) \/
                   (t:A->bool) SUBSET (s:A->bool) [3];
    assume !(s:A->bool).
               (s:A->bool) IN (c:(A->bool)->bool)
               ==> (s:A->bool) SUBSET
                   (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [4];
    assume ~((c:(A->bool)->bool) = {}) [5];
    !(a:A).
        (a:A) IN
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        ((UNIONS:((A->bool)->bool)->A->bool) (c:(A->bool)->bool))
        ==> (a:A) IN
            (UNIONS:((A->bool)->bool)->A->bool)
            {(matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s:A->bool) | (s:A->bool) IN (c:(A->bool)->bool)} [6]
    proof
      let a be A;
      (a:A) IN
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      ((UNIONS:((A->bool)->bool)->A->bool) (c:(A->bool)->bool))
      ==> (a:A) IN
          (UNIONS:((A->bool)->bool)->A->bool)
          {(matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (s:A->bool) | (s:A->bool) IN (c:(A->bool)->bool)} [7]
      proof
        assume (a:A) IN
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               ((UNIONS:((A->bool)->bool)->A->bool)
               (c:(A->bool)->bool)) [8];
        !(t:A->bool).
            (a:A) IN
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (t:A->bool)
            ==> (t:A->bool) SUBSET
                (UNIONS:((A->bool)->bool)->A->bool) (c:(A->bool)->bool)
            ==> (FINITE:(A->bool)->bool) (t:A->bool)
            ==> (a:A) IN
                (UNIONS:((A->bool)->bool)->A->bool)
                {(matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s:A->bool) | (s:A->bool) IN (c:(A->bool)->bool)} [9]
        proof
          let t be A->bool;
          assume (a:A) IN
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (t:A->bool) [10];
          assume (t:A->bool) SUBSET
                 (UNIONS:((A->bool)->bool)->A->bool)
                 (c:(A->bool)->bool) [11];
          assume (FINITE:(A->bool)->bool) (t:A->bool) [12];
          ((FINITE:(A->bool)->bool) (t:A->bool) /\
           (t:A->bool) SUBSET
           (UNIONS:((A->bool)->bool)->A->bool) (c:(A->bool)->bool) /\
           ~((c:(A->bool)->bool) = {}) /\
           (!(t:A->bool) (u:A->bool).
                (t:A->bool) IN (c:(A->bool)->bool) /\
                (u:A->bool) IN (c:(A->bool)->bool)
                ==> (t:A->bool) SUBSET (u:A->bool) \/
                    (u:A->bool) SUBSET (t:A->bool))
           ==> (?(t':A->bool).
                    (t':A->bool) IN (c:(A->bool)->bool) /\
                    (t:A->bool) SUBSET (t':A->bool)))
          ==> (a:A) IN
              (UNIONS:((A->bool)->bool)->A->bool)
              {(matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (s:A->bool) | (s:A->bool) IN (c:(A->bool)->bool)} [13]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM SET_TAC [MATROID_SPAN_MONO]),5,4,3,12,11,10;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL [parse_term "c:(A->bool)->bool"; parse_term "t:A->bool"]
     FINITE_SUBSET_UNIONS_CHAIN)),5,4,3,12,11,10,13;
        (?(s':A->bool).
             (FINITE:(A->bool)->bool) (s':A->bool) /\
             (s':A->bool) SUBSET
             (UNIONS:((A->bool)->bool)->A->bool) (c:(A->bool)->bool) /\
             (a:A) IN
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s':A->bool))
        ==> (a:A) IN
            (UNIONS:((A->bool)->bool)->A->bool)
            {(matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s:A->bool) | (s:A->bool) IN (c:(A->bool)->bool)} [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "t:A->bool") STRIP_ASSUME_TAC)),5,4,3,9;
        ((UNIONS:((A->bool)->bool)->A->bool) (c:(A->bool)->bool) SUBSET
         (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
         ==> (?(s':A->bool).
                  (FINITE:(A->bool)->bool) (s':A->bool) /\
                  (s':A->bool) SUBSET
                  (UNIONS:((A->bool)->bool)->A->bool)
                  (c:(A->bool)->bool) /\
                  (a:A) IN
                  (matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                  (s':A->bool)))
        ==> (a:A) IN
            (UNIONS:((A->bool)->bool)->A->bool)
            {(matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s:A->bool) | (s:A->bool) IN (c:(A->bool)->bool)} [15]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [UNIONS_SUBSET]),5,4,3,14;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC (MATCH_MP (REWRITE_RULE [IMP_CONJ_ALT] MATROID_SPAN_FINITARY)))),5,4,3,8,15;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_TAC),5,4,3,7;
    !(x:A).
        (x:A) IN
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        ((UNIONS:((A->bool)->bool)->A->bool) (c:(A->bool)->bool))
        ==> (x:A) IN
            (UNIONS:((A->bool)->bool)->A->bool)
            {(matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s:A->bool) | (s:A->bool) IN (c:(A->bool)->bool)} [16]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "a:A")),5,4,3,6;
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    ((UNIONS:((A->bool)->bool)->A->bool) (c:(A->bool)->bool)) SUBSET
    (UNIONS:((A->bool)->bool)->A->bool)
    {(matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
     (s:A->bool) | (s:A->bool) IN (c:(A->bool)->bool)} [17]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [SUBSET]),5,4,3,16;
    !(s:A->bool).
        (s:A->bool) IN (c:(A->bool)->bool)
        ==> (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (s:A->bool) SUBSET
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            ((UNIONS:((A->bool)->bool)->A->bool) (c:(A->bool)->bool)) [18]
    proof
      let s be A->bool;
      assume (s:A->bool) IN (c:(A->bool)->bool) [19];
      (s:A->bool) SUBSET
      (UNIONS:((A->bool)->bool)->A->bool) (c:(A->bool)->bool) /\
      (UNIONS:((A->bool)->bool)->A->bool) (c:(A->bool)->bool) SUBSET
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [20]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM SET_TAC []),5,4,3,19;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC MATROID_SPAN_MONO),5,4,3,19,20;
    (UNIONS:((A->bool)->bool)->A->bool)
    {(matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
     (s:A->bool) | (s:A->bool) IN (c:(A->bool)->bool)} SUBSET
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    ((UNIONS:((A->bool)->bool)->A->bool) (c:(A->bool)->bool)) [21]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [UNIONS_SUBSET; FORALL_IN_GSPEC]),5,4,3,18;
    ((((/\) :bool->bool->bool)
    ((((SUBSET) :(A->bool)->(A->bool)->bool)
      (((matroid_span :(A)matroid->(A->bool)->A->bool) (m :(A)matroid))
       ((UNIONS :((A->bool)->bool)->A->bool) (c :(A->bool)->bool))))
     ((UNIONS :((A->bool)->bool)->A->bool)
      ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
       (\(v :A->bool).
        (((?) :((A->bool)->bool)->bool)
         (\(s :A->bool).
          ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
            ((((IN) :(A->bool)->((A->bool)->bool)->bool) (s :A->bool))
             (c :(A->bool)->bool)))
           (((matroid_span :(A)matroid->(A->bool)->A->bool)
             (m :(A)matroid)) (s :A->bool))))))))))
    ((((SUBSET) :(A->bool)->(A->bool)->bool)
     ((UNIONS :((A->bool)->bool)->A->bool)
      ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
       (\(v :A->bool).
        (((?) :((A->bool)->bool)->bool)
         (\(s :A->bool).
          ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
            ((((IN) :(A->bool)->((A->bool)->bool)->bool) (s :A->bool))
             (c :(A->bool)->bool)))
           (((matroid_span :(A)matroid->(A->bool)->A->bool)
             (m :(A)matroid)) (s :A->bool)))))))))
    (((matroid_span :(A)matroid->(A->bool)->A->bool) (m :(A)matroid))
     ((UNIONS :((A->bool)->bool)->A->bool) (c :(A->bool)->bool))))) [22]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),5,4,3,17,21;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC SUBSET_ANTISYM),5,4,3,22;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let MATROID_INTERMEDIATE_SPAN = Miz3_inline.prove
 (`!(m:A matroid) s t.
        matroid_independent m s /\
        t SUBSET matroid_set m /\
        s SUBSET matroid_span m t
        ==> ?b. s SUBSET b /\ b SUBSET (s UNION t) /\
                matroid_independent m b /\
                matroid_span m b = matroid_span m t`,
  ("@binding:Library/matroids.ml:495:4:MATROID_INTERMEDIATE_SPAN:0", {miz|!(m:(A)matroid) (s:A->bool) (t:A->bool).
    (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool) /\
    (t:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (s:A->bool) SUBSET
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (t:A->bool)
    ==> (?(b:A->bool).
             (s:A->bool) SUBSET (b:A->bool) /\
             (b:A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
             (matroid_independent:(A)matroid->(A->bool)->bool)
             (m:(A)matroid)
             (b:A->bool) /\
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (b:A->bool) =
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (t:A->bool)) [1]
proof
  !(s:A->bool) (t:A->bool) (m:(A)matroid).
      (s:A->bool) SUBSET
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      (t:A->bool)
      ==> (t:A->bool) SUBSET
          (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
      ==> (matroid_independent:(A)matroid->(A->bool)->bool)
          (m:(A)matroid)
          (s:A->bool)
      ==> (?(b:A->bool).
               (s:A->bool) SUBSET (b:A->bool) /\
               (b:A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
               (matroid_independent:(A)matroid->(A->bool)->bool)
               (m:(A)matroid)
               (b:A->bool) /\
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (b:A->bool) =
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (t:A->bool)) [2]
  proof
    let s t be A->bool;
    let m be (A)matroid;
    assume (s:A->bool) SUBSET
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (t:A->bool) [3];
    assume (t:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [4];
    assume (matroid_independent:(A)matroid->(A->bool)->bool)
           (m:(A)matroid)
           (s:A->bool) [5];
    (s:A->bool) SUBSET (s:A->bool) /\
    (s:A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
    (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM SET_TAC []),5,4,3;
    ?(x:A->bool).
        (s:A->bool) SUBSET (x:A->bool) /\
        (x:A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
        (matroid_independent:(A)matroid->(A->bool)->bool)
        (m:(A)matroid)
        (x:A->bool) [7]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "s:A->bool")),5,4,3,6;
    !(c:(A->bool)->bool).
        (?(x:A->bool). (x:A->bool) IN (c:(A->bool)->bool)) /\
        (!(x:A->bool).
             (x:A->bool) IN (c:(A->bool)->bool)
             ==> (s:A->bool) SUBSET (x:A->bool) /\
                 (x:A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
                 (matroid_independent:(A)matroid->(A->bool)->bool)
                 (m:(A)matroid)
                 (x:A->bool)) /\
        (!(x:A->bool) (y:A->bool).
             (x:A->bool) IN (c:(A->bool)->bool) /\
             (y:A->bool) IN (c:(A->bool)->bool)
             ==> (x:A->bool) SUBSET (y:A->bool) \/
                 (y:A->bool) SUBSET (x:A->bool))
        ==> (s:A->bool) SUBSET
            (UNIONS:((A->bool)->bool)->A->bool) (c:(A->bool)->bool) /\
            (UNIONS:((A->bool)->bool)->A->bool) (c:(A->bool)->bool) SUBSET
            (s:A->bool) UNION (t:A->bool) /\
            (matroid_independent:(A)matroid->(A->bool)->bool)
            (m:(A)matroid)
            ((UNIONS:((A->bool)->bool)->A->bool) (c:(A->bool)->bool)) [8]
    proof
      let c be (A->bool)->bool;
      !(x:A->bool).
          (!(x:A->bool) (y:A->bool).
               (x:A->bool) IN (c:(A->bool)->bool) /\
               (y:A->bool) IN (c:(A->bool)->bool)
               ==> (x:A->bool) SUBSET (y:A->bool) \/
                   (y:A->bool) SUBSET (x:A->bool))
          ==> (!(x:A->bool).
                   (x:A->bool) IN (c:(A->bool)->bool)
                   ==> (s:A->bool) SUBSET (x:A->bool) /\
                       (x:A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
                       (matroid_independent:(A)matroid->(A->bool)->bool)
                       (m:(A)matroid)
                       (x:A->bool))
          ==> (x:A->bool) IN (c:(A->bool)->bool)
          ==> (s:A->bool) SUBSET
              (UNIONS:((A->bool)->bool)->A->bool) (c:(A->bool)->bool) /\
              (UNIONS:((A->bool)->bool)->A->bool) (c:(A->bool)->bool) SUBSET
              (s:A->bool) UNION (t:A->bool) /\
              (matroid_independent:(A)matroid->(A->bool)->bool)
              (m:(A)matroid)
              ((UNIONS:((A->bool)->bool)->A->bool) (c:(A->bool)->bool)) [9]
      proof
        let x be A->bool;
        assume !(x:A->bool) (y:A->bool).
                   (x:A->bool) IN (c:(A->bool)->bool) /\
                   (y:A->bool) IN (c:(A->bool)->bool)
                   ==> (x:A->bool) SUBSET (y:A->bool) \/
                       (y:A->bool) SUBSET (x:A->bool) [10];
        assume !(x:A->bool).
                   (x:A->bool) IN (c:(A->bool)->bool)
                   ==> (s:A->bool) SUBSET (x:A->bool) /\
                       (x:A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
                       (matroid_independent:(A)matroid->(A->bool)->bool)
                       (m:(A)matroid)
                       (x:A->bool) [11];
        assume (x:A->bool) IN (c:(A->bool)->bool) [12];
        (s:A->bool) SUBSET
        (UNIONS:((A->bool)->bool)->A->bool) (c:(A->bool)->bool) /\
        (UNIONS:((A->bool)->bool)->A->bool) (c:(A->bool)->bool) SUBSET
        (s:A->bool) UNION (t:A->bool) [13]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM SET_TAC []),5,4,3,12,11,10;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [MATROID_INDEPENDENT_CHAIN; UNION_SUBSET]),5,4,3,12,11,10,13;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),5,4,3,9;
    (?(x:A->bool).
         (s:A->bool) SUBSET (x:A->bool) /\
         (x:A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
         (matroid_independent:(A)matroid->(A->bool)->bool)
         (m:(A)matroid)
         (x:A->bool)) /\
    (!(c:(A->bool)->bool).
         (?(x:A->bool). (x:A->bool) IN (c:(A->bool)->bool)) /\
         (!(x:A->bool).
              (x:A->bool) IN (c:(A->bool)->bool)
              ==> (s:A->bool) SUBSET (x:A->bool) /\
                  (x:A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
                  (matroid_independent:(A)matroid->(A->bool)->bool)
                  (m:(A)matroid)
                  (x:A->bool)) /\
         (!(x:A->bool) (y:A->bool).
              (x:A->bool) IN (c:(A->bool)->bool) /\
              (y:A->bool) IN (c:(A->bool)->bool)
              ==> (x:A->bool) SUBSET (y:A->bool) \/
                  (y:A->bool) SUBSET (x:A->bool))
         ==> (s:A->bool) SUBSET
             (UNIONS:((A->bool)->bool)->A->bool) (c:(A->bool)->bool) /\
             (UNIONS:((A->bool)->bool)->A->bool) (c:(A->bool)->bool) SUBSET
             (s:A->bool) UNION (t:A->bool) /\
             (matroid_independent:(A)matroid->(A->bool)->bool)
             (m:(A)matroid)
             ((UNIONS:((A->bool)->bool)->A->bool) (c:(A->bool)->bool))) [14]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),5,4,3,7,8;
    !(b:A->bool).
        ((s:A->bool) SUBSET (b:A->bool) /\
         (b:A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
         (matroid_independent:(A)matroid->(A->bool)->bool)
         (m:(A)matroid)
         (b:A->bool)) /\
        (!(x:A->bool).
             ((s:A->bool) SUBSET (x:A->bool) /\
              (x:A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
              (matroid_independent:(A)matroid->(A->bool)->bool)
              (m:(A)matroid)
              (x:A->bool)) /\
             (b:A->bool) SUBSET (x:A->bool)
             ==> (b:A->bool) = (x:A->bool))
        ==> (s:A->bool) SUBSET (b:A->bool) /\
            (b:A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
            (matroid_independent:(A)matroid->(A->bool)->bool)
            (m:(A)matroid)
            (b:A->bool) /\
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (b:A->bool) =
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (t:A->bool) [15]
    proof
      let b be A->bool;
      (!(x:A->bool).
           ((s:A->bool) SUBSET (x:A->bool) /\
            (x:A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
            (matroid_independent:(A)matroid->(A->bool)->bool)
            (m:(A)matroid)
            (x:A->bool)) /\
           (b:A->bool) SUBSET (x:A->bool)
           ==> (b:A->bool) = (x:A->bool))
      ==> (matroid_independent:(A)matroid->(A->bool)->bool)
          (m:(A)matroid)
          (b:A->bool)
      ==> (b:A->bool) SUBSET (s:A->bool) UNION (t:A->bool)
      ==> (s:A->bool) SUBSET (b:A->bool)
      ==> (s:A->bool) SUBSET (b:A->bool) /\
          (b:A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
          (matroid_independent:(A)matroid->(A->bool)->bool)
          (m:(A)matroid)
          (b:A->bool) /\
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool) =
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (t:A->bool) [16]
      proof
        assume !(x:A->bool).
                   ((s:A->bool) SUBSET (x:A->bool) /\
                    (x:A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
                    (matroid_independent:(A)matroid->(A->bool)->bool)
                    (m:(A)matroid)
                    (x:A->bool)) /\
                   (b:A->bool) SUBSET (x:A->bool)
                   ==> (b:A->bool) = (x:A->bool) [17];
        assume (matroid_independent:(A)matroid->(A->bool)->bool)
               (m:(A)matroid)
               (b:A->bool) [18];
        assume (b:A->bool) SUBSET (s:A->bool) UNION (t:A->bool) [19];
        assume (s:A->bool) SUBSET (b:A->bool) [20];
        (b:A->bool) SUBSET
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
        ==> (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (b:A->bool) =
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (t:A->bool) [21]
        proof
          assume (b:A->bool) SUBSET
                 (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [22];
          (t:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (t:A->bool) [23]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [MATROID_SPAN_SUPERSET]),5,4,3,20,19,18,17,22;
          (b:A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
          (s:A->bool) UNION (t:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (t:A->bool) [24]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [UNION_SUBSET]),5,4,3,20,19,18,17,22,23;
          (b:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (t:A->bool) [25]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC SUBSET_TRANS (parse_term "s UNION t:A->bool")),5,4,3,20,19,18,17,22,24;
          (t:A->bool) SUBSET
          (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
          (b:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (t:A->bool) [26]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (thenl_ CONJ_TAC [ASM SET_TAC []; ALL_TAC]),5,4,3,20,19,18,17,22,25;
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (t:A->bool) [27]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MATROID_SPAN_MINIMAL),5,4,3,20,19,18,17,22,26;
          !(x:A).
              (x:A) IN (t:A->bool)
              ==> (x:A) IN
                  (matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                  (b:A->bool) [28]
          proof
            let x be A;
            (x:A) IN (t:A->bool)
            ==> (x:A) IN
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                (b:A->bool) [29]
            proof
              assume (x:A) IN (t:A->bool) [30];
              (x:A) IN (b:A->bool)
              ==> (((s:A->bool) SUBSET (x:A) INSERT (b:A->bool) /\
                    (x:A) INSERT (b:A->bool) SUBSET
                    (s:A->bool) UNION (t:A->bool) /\
                    (T:bool)) /\
                   (b:A->bool) SUBSET (x:A) INSERT (b:A->bool)
                   ==> (b:A->bool) = (x:A) INSERT (b:A->bool))
              ==> (x:A) IN
                  (matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                  (b:A->bool) [31]
              proof
                assume (x:A) IN (b:A->bool) [32];
                (((s:A->bool) SUBSET (x:A) INSERT (b:A->bool) /\
                  (x:A) INSERT (b:A->bool) SUBSET
                  (s:A->bool) UNION (t:A->bool)) /\
                 (b:A->bool) SUBSET (x:A) INSERT (b:A->bool)
                 ==> (b:A->bool) = (x:A) INSERT (b:A->bool))
                ==> (x:A) IN
                    (matroid_span:(A)matroid->(A->bool)->A->bool)
                    (m:(A)matroid)
                    (b:A->bool) [33]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [MATROID_SPAN_INC]),5,4,3,20,19,18,22,30,32;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,20,19,18,22,30,32,33;
              ~((x:A) IN (b:A->bool))
              ==> (((s:A->bool) SUBSET (x:A) INSERT (b:A->bool) /\
                    (x:A) INSERT (b:A->bool) SUBSET
                    (s:A->bool) UNION (t:A->bool) /\
                    (x:A) IN
                    (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
                    ~((x:A) IN
                      (matroid_span:(A)matroid->(A->bool)->A->bool)
                      (m:(A)matroid)
                      (b:A->bool))) /\
                   (b:A->bool) SUBSET (x:A) INSERT (b:A->bool)
                   ==> (b:A->bool) = (x:A) INSERT (b:A->bool))
              ==> (x:A) IN
                  (matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                  (b:A->bool) [34]
              proof
                assume ~((x:A) IN (b:A->bool)) [35];
                (((s:A->bool) SUBSET (x:A) INSERT (b:A->bool) /\
                  (x:A) INSERT (b:A->bool) SUBSET
                  (s:A->bool) UNION (t:A->bool) /\
                  (x:A) IN
                  (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
                  ~((x:A) IN
                    (matroid_span:(A)matroid->(A->bool)->A->bool)
                    (m:(A)matroid)
                    (b:A->bool))) /\
                 (b:A->bool) SUBSET (x:A) INSERT (b:A->bool)
                 ==> (b:A->bool) = (x:A) INSERT (b:A->bool))
                ==> (x:A) IN
                    (matroid_span:(A)matroid->(A->bool)->A->bool)
                    (m:(A)matroid)
                    (b:A->bool) [36]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),5,4,3,20,19,18,22,30,35;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,20,19,18,22,30,35,36;
              (((s:A->bool) SUBSET (x:A) INSERT (b:A->bool) /\
                (x:A) INSERT (b:A->bool) SUBSET
                (s:A->bool) UNION (t:A->bool) /\
                (if (x:A) IN (b:A->bool)
                 then (T:bool)
                 else (x:A) IN
                      (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
                      ~((x:A) IN
                        (matroid_span:(A)matroid->(A->bool)->A->bool)
                        (m:(A)matroid)
                        (b:A->bool)))) /\
               (b:A->bool) SUBSET (x:A) INSERT (b:A->bool)
               ==> (b:A->bool) = (x:A) INSERT (b:A->bool))
              ==> (x:A) IN
                  (matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                  (b:A->bool) [37]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),5,4,3,20,19,18,22,30,31,34;
              (((s:A->bool) SUBSET (x:A) INSERT (b:A->bool) /\
                (x:A) INSERT (b:A->bool) SUBSET
                (s:A->bool) UNION (t:A->bool) /\
                (matroid_independent:(A)matroid->(A->bool)->bool)
                (m:(A)matroid)
                ((x:A) INSERT (b:A->bool))) /\
               (b:A->bool) SUBSET (x:A) INSERT (b:A->bool)
               ==> (b:A->bool) = (x:A) INSERT (b:A->bool))
              ==> (x:A) IN
                  (matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                  (b:A->bool) [38]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [MATROID_INDEPENDENT_INSERT]),5,4,3,20,19,18,22,30,37;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "(x:A) INSERT b")))),5,4,3,20,19,18,17,22,30,38;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),5,4,3,20,19,18,17,22,29;
          (t:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool) [39]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET]),5,4,3,20,19,18,17,22,28;
          (b:A->bool) SUBSET
          (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
          (t:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool) [40]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (thenl_ CONJ_TAC [ASM SET_TAC []; ALL_TAC]),5,4,3,20,19,18,17,22,39;
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (t:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool) [41]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MATROID_SPAN_MINIMAL),5,4,3,20,19,18,17,22,40;
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (t:A->bool) /\
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (t:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool) [42]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,20,19,18,17,22,27,41;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSET_ANTISYM),5,4,3,20,19,18,17,22,42;
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (b:A->bool) =
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (t:A->bool) [43]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ASSUME_TAC (MATCH_MP MATROID_INDEPENDENT_IMP_SUBSET))),5,4,3,20,19,18,17,21;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,20,19,18,17,43;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),5,4,3,16;
    !(a:A->bool).
        ((s:A->bool) SUBSET (a:A->bool) /\
         (a:A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
         (matroid_independent:(A)matroid->(A->bool)->bool)
         (m:(A)matroid)
         (a:A->bool)) /\
        (!(x:A->bool).
             ((s:A->bool) SUBSET (x:A->bool) /\
              (x:A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
              (matroid_independent:(A)matroid->(A->bool)->bool)
              (m:(A)matroid)
              (x:A->bool)) /\
             (a:A->bool) SUBSET (x:A->bool)
             ==> (a:A->bool) = (x:A->bool))
        ==> (s:A->bool) SUBSET (a:A->bool) /\
            (a:A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
            (matroid_independent:(A)matroid->(A->bool)->bool)
            (m:(A)matroid)
            (a:A->bool) /\
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (a:A->bool) =
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (t:A->bool) [44]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "b:A->bool")),5,4,3,15;
    (?(a:A->bool).
         ((s:A->bool) SUBSET (a:A->bool) /\
          (a:A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
          (matroid_independent:(A)matroid->(A->bool)->bool)
          (m:(A)matroid)
          (a:A->bool)) /\
         (!(x:A->bool).
              ((s:A->bool) SUBSET (x:A->bool) /\
               (x:A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
               (matroid_independent:(A)matroid->(A->bool)->bool)
               (m:(A)matroid)
               (x:A->bool)) /\
              (a:A->bool) SUBSET (x:A->bool)
              ==> (a:A->bool) = (x:A->bool)))
    ==> (?(b:A->bool).
             (s:A->bool) SUBSET (b:A->bool) /\
             (b:A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
             (matroid_independent:(A)matroid->(A->bool)->bool)
             (m:(A)matroid)
             (b:A->bool) /\
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (b:A->bool) =
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (t:A->bool)) [45]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),5,4,3,44;
    ((?(x:A->bool).
          (s:A->bool) SUBSET (x:A->bool) /\
          (x:A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
          (matroid_independent:(A)matroid->(A->bool)->bool)
          (m:(A)matroid)
          (x:A->bool)) /\
     (!(c:(A->bool)->bool).
          (?(x:A->bool). (x:A->bool) IN (c:(A->bool)->bool)) /\
          (!(x:A->bool).
               (x:A->bool) IN (c:(A->bool)->bool)
               ==> (s:A->bool) SUBSET (x:A->bool) /\
                   (x:A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
                   (matroid_independent:(A)matroid->(A->bool)->bool)
                   (m:(A)matroid)
                   (x:A->bool)) /\
          (!(x:A->bool) (y:A->bool).
               (x:A->bool) IN (c:(A->bool)->bool) /\
               (y:A->bool) IN (c:(A->bool)->bool)
               ==> (x:A->bool) SUBSET (y:A->bool) \/
                   (y:A->bool) SUBSET (x:A->bool))
          ==> (s:A->bool) SUBSET
              (UNIONS:((A->bool)->bool)->A->bool) (c:(A->bool)->bool) /\
              (UNIONS:((A->bool)->bool)->A->bool) (c:(A->bool)->bool) SUBSET
              (s:A->bool) UNION (t:A->bool) /\
              (matroid_independent:(A)matroid->(A->bool)->bool)
              (m:(A)matroid)
              ((UNIONS:((A->bool)->bool)->A->bool) (c:(A->bool)->bool)))
     ==> (?(a:A->bool).
              ((s:A->bool) SUBSET (a:A->bool) /\
               (a:A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
               (matroid_independent:(A)matroid->(A->bool)->bool)
               (m:(A)matroid)
               (a:A->bool)) /\
              (!(x:A->bool).
                   ((s:A->bool) SUBSET (x:A->bool) /\
                    (x:A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
                    (matroid_independent:(A)matroid->(A->bool)->bool)
                    (m:(A)matroid)
                    (x:A->bool)) /\
                   (a:A->bool) SUBSET (x:A->bool)
                   ==> (a:A->bool) = (x:A->bool))))
    ==> (?(b:A->bool).
             (s:A->bool) SUBSET (b:A->bool) /\
             (b:A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
             (matroid_independent:(A)matroid->(A->bool)->bool)
             (m:(A)matroid)
             (b:A->bool) /\
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (b:A->bool) =
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (t:A->bool)) [46]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ANTS_TAC),5,4,3,14,45;
    ((?(x:A->bool).
          (\(u:A->bool).
               (s:A->bool) SUBSET (u:A->bool) /\
               (u:A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
               (matroid_independent:(A)matroid->(A->bool)->bool)
               (m:(A)matroid)
               (u:A->bool))
          (x:A->bool)) /\
     (!(c:(A->bool)->bool).
          (?(x:A->bool). (x:A->bool) IN (c:(A->bool)->bool)) /\
          (!(x:A->bool).
               (x:A->bool) IN (c:(A->bool)->bool)
               ==> (\(u:A->bool).
                        (s:A->bool) SUBSET (u:A->bool) /\
                        (u:A->bool) SUBSET
                        (s:A->bool) UNION (t:A->bool) /\
                        (matroid_independent:(A)matroid->(A->bool)->bool)
                        (m:(A)matroid)
                        (u:A->bool))
                   (x:A->bool)) /\
          (!(x:A->bool) (y:A->bool).
               (x:A->bool) IN (c:(A->bool)->bool) /\
               (y:A->bool) IN (c:(A->bool)->bool)
               ==> (x:A->bool) SUBSET (y:A->bool) \/
                   (y:A->bool) SUBSET (x:A->bool))
          ==> (\(u:A->bool).
                   (s:A->bool) SUBSET (u:A->bool) /\
                   (u:A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
                   (matroid_independent:(A)matroid->(A->bool)->bool)
                   (m:(A)matroid)
                   (u:A->bool))
              ((UNIONS:((A->bool)->bool)->A->bool) (c:(A->bool)->bool)))
     ==> (?(a:A->bool).
              (\(u:A->bool).
                   (s:A->bool) SUBSET (u:A->bool) /\
                   (u:A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
                   (matroid_independent:(A)matroid->(A->bool)->bool)
                   (m:(A)matroid)
                   (u:A->bool))
              (a:A->bool) /\
              (!(x:A->bool).
                   (\(u:A->bool).
                        (s:A->bool) SUBSET (u:A->bool) /\
                        (u:A->bool) SUBSET
                        (s:A->bool) UNION (t:A->bool) /\
                        (matroid_independent:(A)matroid->(A->bool)->bool)
                        (m:(A)matroid)
                        (u:A->bool))
                   (x:A->bool) /\
                   (a:A->bool) SUBSET (x:A->bool)
                   ==> (a:A->bool) = (x:A->bool))))
    ==> (?(b:A->bool).
             (s:A->bool) SUBSET (b:A->bool) /\
             (b:A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
             (matroid_independent:(A)matroid->(A->bool)->bool)
             (m:(A)matroid)
             (b:A->bool) /\
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (b:A->bool) =
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (t:A->bool)) [47]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [])),5,4,3,46;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC
  (ISPEC
     (parse_term
        "\\u:A->bool. s SUBSET u /\\ u SUBSET (s UNION t) /\\\n                            matroid_independent m u")
     ZL_SUBSETS_UNIONS_NONEMPTY)),5,4,3,47;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let MATROID_INTERMEDIATE_BASIS = Miz3_inline.prove
 (`!(m:A matroid) s t.
        matroid_independent m s /\ matroid_spanning m t
        ==> ?b. s SUBSET b /\ b SUBSET (s UNION t) /\ matroid_basis m b`,
  ("@binding:Library/matroids.ml:525:4:MATROID_INTERMEDIATE_BASIS:0", {miz|!(m:(A)matroid) (s:A->bool) (t:A->bool).
    (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool) /\
    (matroid_spanning:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (t:A->bool)
    ==> (?(b:A->bool).
             (s:A->bool) SUBSET (b:A->bool) /\
             (b:A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
             (matroid_basis:(A)matroid->(A->bool)->bool) (m:(A)matroid)
             (b:A->bool)) [1]
proof
  !(s:A->bool) (t:A->bool) (m:(A)matroid).
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      (t:A->bool) =
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
      ==> (t:A->bool) SUBSET
          (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
      ==> (matroid_independent:(A)matroid->(A->bool)->bool)
          (m:(A)matroid)
          (s:A->bool)
      ==> (?(b:A->bool).
               (s:A->bool) SUBSET (b:A->bool) /\
               (b:A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
               ((b:A->bool) SUBSET
                (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                (b:A->bool) =
                (matroid_set:(A)matroid->A->bool) (m:(A)matroid)) /\
               (matroid_independent:(A)matroid->(A->bool)->bool)
               (m:(A)matroid)
               (b:A->bool)) [2]
  proof
    let s t be A->bool;
    let m be (A)matroid;
    assume (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (t:A->bool) =
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [3];
    assume (t:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [4];
    assume (matroid_independent:(A)matroid->(A->bool)->bool)
           (m:(A)matroid)
           (s:A->bool) [5];
    ((matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
     (s:A->bool) /\
     (t:A->bool) SUBSET
     (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
     (s:A->bool) SUBSET
     (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
     (t:A->bool)
     ==> (?(b:A->bool).
              (s:A->bool) SUBSET (b:A->bool) /\
              (b:A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
              (matroid_independent:(A)matroid->(A->bool)->bool)
              (m:(A)matroid)
              (b:A->bool) /\
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (b:A->bool) =
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (t:A->bool)))
    ==> (?(b:A->bool).
             (s:A->bool) SUBSET (b:A->bool) /\
             (b:A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
             ((b:A->bool) SUBSET
              (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (b:A->bool) =
              (matroid_set:(A)matroid->A->bool) (m:(A)matroid)) /\
             (matroid_independent:(A)matroid->(A->bool)->bool)
             (m:(A)matroid)
             (b:A->bool)) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [matroid_independent]),5,4,3;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "m:A matroid";
     parse_term "s:A->bool";
     parse_term "t:A->bool"] MATROID_INTERMEDIATE_SPAN)),5,4,3,6;
  !(m:(A)matroid) (s:A->bool) (t:A->bool).
      (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (s:A->bool) /\
      (t:A->bool) SUBSET
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      (t:A->bool) =
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
      ==> (?(b:A->bool).
               (s:A->bool) SUBSET (b:A->bool) /\
               (b:A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
               ((b:A->bool) SUBSET
                (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                (b:A->bool) =
                (matroid_set:(A)matroid->A->bool) (m:(A)matroid)) /\
               (matroid_independent:(A)matroid->(A->bool)->bool)
               (m:(A)matroid)
               (b:A->bool)) [7]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [matroid_spanning; matroid_basis]),7;
|miz}));;

let MATROID_INDEPENDENT_EXTENDS_TO_BASIS = Miz3_inline.prove
 (`!(m:A matroid) s.
        matroid_independent m s ==> ?b. s SUBSET b /\ matroid_basis m b`,
  ("@binding:Library/matroids.ml:534:4:MATROID_INDEPENDENT_EXTENDS_TO_BASIS:0", {miz|!(m:(A)matroid) (s:A->bool).
    (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool)
    ==> (?(b:A->bool).
             (s:A->bool) SUBSET (b:A->bool) /\
             (matroid_basis:(A)matroid->(A->bool)->bool) (m:(A)matroid)
             (b:A->bool)) [1]
proof
  !(s:A->bool) (m:(A)matroid).
      (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (s:A->bool)
      ==> (?(b:A->bool).
               (s:A->bool) SUBSET (b:A->bool) /\
               (matroid_basis:(A)matroid->(A->bool)->bool)
               (m:(A)matroid)
               (b:A->bool)) [2]
  proof
    let s be A->bool;
    let m be (A)matroid;
    assume (matroid_independent:(A)matroid->(A->bool)->bool)
           (m:(A)matroid)
           (s:A->bool) [3];
    (?(b:A->bool).
         (s:A->bool) SUBSET (b:A->bool) /\
         (b:A->bool) SUBSET
         (s:A->bool) UNION
         (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
         (matroid_basis:(A)matroid->(A->bool)->bool) (m:(A)matroid)
         (b:A->bool))
    ==> (?(b:A->bool).
             (s:A->bool) SUBSET (b:A->bool) /\
             (matroid_basis:(A)matroid->(A->bool)->bool) (m:(A)matroid)
             (b:A->bool)) [4] by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),3;
    ((matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
     (s:A->bool) /\
     (matroid_spanning:(A)matroid->(A->bool)->bool) (m:(A)matroid)
     ((matroid_set:(A)matroid->A->bool) (m:(A)matroid))
     ==> (?(b:A->bool).
              (s:A->bool) SUBSET (b:A->bool) /\
              (b:A->bool) SUBSET
              (s:A->bool) UNION
              (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
              (matroid_basis:(A)matroid->(A->bool)->bool)
              (m:(A)matroid)
              (b:A->bool)))
    ==> (?(b:A->bool).
             (s:A->bool) SUBSET (b:A->bool) /\
             (matroid_basis:(A)matroid->(A->bool)->bool) (m:(A)matroid)
             (b:A->bool)) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [MATROID_SPANNING_SET]),3,4;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (ISPECL
     [parse_term "m:A matroid";
     parse_term "s:A->bool";
     parse_term "matroid_set m:A->bool"] MATROID_INTERMEDIATE_BASIS)),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let MATROID_BASIS_EXISTS = Miz3_inline.prove
 (`!(m:A matroid). ?b. matroid_basis m b`,
  ("@binding:Library/matroids.ml:542:4:MATROID_BASIS_EXISTS:0", {miz|!(m:(A)matroid).
    ?(b:A->bool).
        (matroid_basis:(A)matroid->(A->bool)->bool) (m:(A)matroid)
        (b:A->bool) [1] by MESON_TAC [MATROID_INDEPENDENT_EXTENDS_TO_BASIS; MATROID_INDEPENDENT_EMPTY];
|miz}));;

let MATROID_SPANNING_CONTAINS_BASIS = Miz3_inline.prove
 (`!(m:A matroid) s.
        matroid_spanning m s ==> ?b. b SUBSET s /\ matroid_basis m b`,
  ("@binding:Library/matroids.ml:546:4:MATROID_SPANNING_CONTAINS_BASIS:0", {miz|!(m:(A)matroid) (s:A->bool).
    (matroid_spanning:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool)
    ==> (?(b:A->bool).
             (b:A->bool) SUBSET (s:A->bool) /\
             (matroid_basis:(A)matroid->(A->bool)->bool) (m:(A)matroid)
             (b:A->bool)) [1]
proof
  !(s:A->bool) (m:(A)matroid).
      (matroid_spanning:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (s:A->bool)
      ==> (?(b:A->bool).
               (b:A->bool) SUBSET (s:A->bool) /\
               (matroid_basis:(A)matroid->(A->bool)->bool)
               (m:(A)matroid)
               (b:A->bool)) [2]
  proof
    let s be A->bool;
    let m be (A)matroid;
    assume (matroid_spanning:(A)matroid->(A->bool)->bool)
           (m:(A)matroid)
           (s:A->bool) [3];
    (?(b:A->bool).
         {} SUBSET (b:A->bool) /\
         (b:A->bool) SUBSET (s:A->bool) /\
         (matroid_basis:(A)matroid->(A->bool)->bool) (m:(A)matroid)
         (b:A->bool))
    ==> (?(b:A->bool).
             (b:A->bool) SUBSET (s:A->bool) /\
             (matroid_basis:(A)matroid->(A->bool)->bool) (m:(A)matroid)
             (b:A->bool)) [4] by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),3;
    ((matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
     {} /\
     (matroid_spanning:(A)matroid->(A->bool)->bool) (m:(A)matroid)
     (s:A->bool)
     ==> (?(b:A->bool).
              {} SUBSET (b:A->bool) /\
              (b:A->bool) SUBSET {} UNION (s:A->bool) /\
              (matroid_basis:(A)matroid->(A->bool)->bool)
              (m:(A)matroid)
              (b:A->bool)))
    ==> (?(b:A->bool).
             (b:A->bool) SUBSET (s:A->bool) /\
             (matroid_basis:(A)matroid->(A->bool)->bool) (m:(A)matroid)
             (b:A->bool)) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [MATROID_INDEPENDENT_EMPTY; UNION_EMPTY]),3,4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (ISPECL
     [parse_term "m:A matroid";
     parse_term "{}:A->bool";
     parse_term "s:A->bool"] MATROID_INTERMEDIATE_BASIS)),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let MATROID_SPAN_DEPENDENCE = Miz3_inline.prove
 (`!(m:A matroid) s x.
        x IN matroid_set m /\ s SUBSET matroid_set m
        ==> (x IN matroid_span m s <=>
             x IN s \/
             ?t. t SUBSET s /\
                 matroid_independent m t /\
                 matroid_dependent m (x INSERT t))`,
  ("@binding:Library/matroids.ml:554:4:MATROID_SPAN_DEPENDENCE:0", {miz|!(m:(A)matroid) (s:A->bool) (x:A).
    (x:A) IN (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
    ==> ((x:A) IN
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (s:A->bool)) =
        ((x:A) IN (s:A->bool) \/
         (?(t:A->bool).
              (t:A->bool) SUBSET (s:A->bool) /\
              (matroid_independent:(A)matroid->(A->bool)->bool)
              (m:(A)matroid)
              (t:A->bool) /\
              (matroid_dependent:(A)matroid->(A->bool)->bool)
              (m:(A)matroid)
              ((x:A) INSERT (t:A->bool)))) [1]
proof
  !(s:A->bool) (m:(A)matroid) (x:A).
      (s:A->bool) SUBSET
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
      ==> (x:A) IN (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
      ==> ((x:A) IN
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (s:A->bool)) =
          ((x:A) IN (s:A->bool) \/
           (?(t:A->bool).
                (t:A->bool) SUBSET (s:A->bool) /\
                (matroid_independent:(A)matroid->(A->bool)->bool)
                (m:(A)matroid)
                (t:A->bool) /\
                (matroid_dependent:(A)matroid->(A->bool)->bool)
                (m:(A)matroid)
                ((x:A) INSERT (t:A->bool)))) [2]
  proof
    let s be A->bool;
    let m be (A)matroid;
    let x be A;
    assume (s:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [3];
    assume (x:A) IN (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [4];
    (x:A) IN
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (s:A->bool)
    ==> (x:A) IN (s:A->bool) \/
        (?(t:A->bool).
             (matroid_independent:(A)matroid->(A->bool)->bool)
             (m:(A)matroid)
             (t:A->bool) /\
             (t:A->bool) SUBSET (s:A->bool) /\
             (t:A->bool) SUBSET
             (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
             ~((x:A) IN (t:A->bool)) /\
             (x:A) IN
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (t:A->bool)) [5]
    proof
      assume (x:A) IN
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s:A->bool) [6];
      (x:A) IN (s:A->bool)
      ==> (x:A) IN (s:A->bool) \/
          (?(t:A->bool).
               (matroid_independent:(A)matroid->(A->bool)->bool)
               (m:(A)matroid)
               (t:A->bool) /\
               (t:A->bool) SUBSET (s:A->bool) /\
               (t:A->bool) SUBSET
               (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
               ~((x:A) IN (t:A->bool)) /\
               (x:A) IN
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (t:A->bool)) [7]
      proof
        assume (x:A) IN (s:A->bool) [8];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),4,3,6,8;
      ~((x:A) IN (s:A->bool))
      ==> (x:A) IN (s:A->bool) \/
          (?(t:A->bool).
               (matroid_independent:(A)matroid->(A->bool)->bool)
               (m:(A)matroid)
               (t:A->bool) /\
               (t:A->bool) SUBSET (s:A->bool) /\
               (t:A->bool) SUBSET
               (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
               ~((x:A) IN (t:A->bool)) /\
               (x:A) IN
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (t:A->bool)) [9]
      proof
        assume ~((x:A) IN (s:A->bool)) [10];
        !(b:A->bool).
            (b:A->bool) SUBSET (s:A->bool) /\
            (matroid_independent:(A)matroid->(A->bool)->bool)
            (m:(A)matroid)
            (b:A->bool) /\
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (b:A->bool) =
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (s:A->bool)
            ==> (matroid_independent:(A)matroid->(A->bool)->bool)
                (m:(A)matroid)
                (b:A->bool) /\
                (b:A->bool) SUBSET (s:A->bool) /\
                (b:A->bool) SUBSET
                (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
                ~((x:A) IN (b:A->bool)) /\
                (x:A) IN
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                (b:A->bool) [11]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM SET_TAC []),4,3,6,10;
        (?(b:A->bool).
             (b:A->bool) SUBSET (s:A->bool) /\
             (matroid_independent:(A)matroid->(A->bool)->bool)
             (m:(A)matroid)
             (b:A->bool) /\
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (b:A->bool) =
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s:A->bool))
        ==> (?(t:A->bool).
                 (matroid_independent:(A)matroid->(A->bool)->bool)
                 (m:(A)matroid)
                 (t:A->bool) /\
                 (t:A->bool) SUBSET (s:A->bool) /\
                 (t:A->bool) SUBSET
                 (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
                 ~((x:A) IN (t:A->bool)) /\
                 (x:A) IN
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (t:A->bool)) [12]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),4,3,6,10,11;
        ((matroid_independent:(A)matroid->(A->bool)->bool)
         (m:(A)matroid)
         {} /\
         (s:A->bool) SUBSET
         (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
         {} SUBSET
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (s:A->bool)
         ==> (?(b:A->bool).
                  {} SUBSET (b:A->bool) /\
                  (b:A->bool) SUBSET {} UNION (s:A->bool) /\
                  (matroid_independent:(A)matroid->(A->bool)->bool)
                  (m:(A)matroid)
                  (b:A->bool) /\
                  (matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                  (b:A->bool) =
                  (matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                  (s:A->bool)))
        ==> (?(t:A->bool).
                 (matroid_independent:(A)matroid->(A->bool)->bool)
                 (m:(A)matroid)
                 (t:A->bool) /\
                 (t:A->bool) SUBSET (s:A->bool) /\
                 (t:A->bool) SUBSET
                 (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
                 ~((x:A) IN (t:A->bool)) /\
                 (x:A) IN
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (t:A->bool)) [13]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [MATROID_INDEPENDENT_EMPTY; EMPTY_SUBSET; UNION_EMPTY]),4,3,6,10,12;
        ?(t:A->bool).
            (matroid_independent:(A)matroid->(A->bool)->bool)
            (m:(A)matroid)
            (t:A->bool) /\
            (t:A->bool) SUBSET (s:A->bool) /\
            (t:A->bool) SUBSET
            (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
            ~((x:A) IN (t:A->bool)) /\
            (x:A) IN
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (t:A->bool) [14] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "m:A matroid";
     parse_term "{}:A->bool";
     parse_term "s:A->bool"] MATROID_INTERMEDIATE_SPAN)),4,3,6,10,13;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,6,10,14;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(x:A) IN s")),4,3,6,7,9;
    (x:A) IN (s:A->bool) \/
    (?(t:A->bool).
         (matroid_independent:(A)matroid->(A->bool)->bool)
         (m:(A)matroid)
         (t:A->bool) /\
         (t:A->bool) SUBSET (s:A->bool) /\
         (t:A->bool) SUBSET
         (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
         ~((x:A) IN (t:A->bool)) /\
         (x:A) IN
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (t:A->bool))
    ==> (x:A) IN
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (s:A->bool) [15]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [MATROID_SPAN_MONO; MATROID_SPAN_INC; SUBSET]),4,3;
    ((x:A) IN
     (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
     (s:A->bool)) =
    ((x:A) IN (s:A->bool) \/
     (?(t:A->bool).
          (matroid_independent:(A)matroid->(A->bool)->bool)
          (m:(A)matroid)
          (t:A->bool) /\
          (t:A->bool) SUBSET (s:A->bool) /\
          (t:A->bool) SUBSET
          (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
          ~((x:A) IN (t:A->bool)) /\
          (x:A) IN
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (t:A->bool))) [16]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (EQ_TAC),4,3,5,15;
    ((x:A) IN
     (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
     (s:A->bool)) =
    ((x:A) IN (s:A->bool) \/
     (?(t:A->bool).
          ~((matroid_independent:(A)matroid->(A->bool)->bool)
            (m:(A)matroid)
            (t:A->bool)
            ==> ~((t:A->bool) SUBSET (s:A->bool) /\
                  (t:A->bool) SUBSET
                  (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
                  ~((x:A) IN (t:A->bool)) /\
                  (x:A) IN
                  (matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                  (t:A->bool))))) [17]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [NOT_IMP; GSYM CONJ_ASSOC]),4,3,16;
    ((x:A) IN
     (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
     (s:A->bool)) =
    ((x:A) IN (s:A->bool) \/
     (?(t:A->bool).
          ~((matroid_independent:(A)matroid->(A->bool)->bool)
            (m:(A)matroid)
            (t:A->bool)
            ==> ~((t:A->bool) SUBSET (s:A->bool) /\
                  (t:A->bool) SUBSET
                  (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
                  ~(if (x:A) IN (t:A->bool)
                    then (matroid_independent:(A)matroid->(A->bool)->bool)
                         (m:(A)matroid)
                         (t:A->bool)
                    else (matroid_independent:(A)matroid->(A->bool)->bool)
                         (m:(A)matroid)
                         (t:A->bool) /\
                         ~((x:A) IN
                           (matroid_span:(A)matroid->(A->bool)->A->bool)
                           (m:(A)matroid)
                           (t:A->bool))))))) [18]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [MESON [] (parse_term "~(if p then T else ~x) <=> ~p /\\ x")]),4,3,17;
    ((x:A) IN
     (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
     (s:A->bool)) =
    ((x:A) IN (s:A->bool) \/
     (?(t:A->bool).
          (t:A->bool) SUBSET (s:A->bool) /\
          (matroid_independent:(A)matroid->(A->bool)->bool)
          (m:(A)matroid)
          (t:A->bool) /\
          (t:A->bool) SUBSET
          (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
          ~(if (x:A) IN (t:A->bool)
            then (matroid_independent:(A)matroid->(A->bool)->bool)
                 (m:(A)matroid)
                 (t:A->bool)
            else (matroid_independent:(A)matroid->(A->bool)->bool)
                 (m:(A)matroid)
                 (t:A->bool) /\
                 ~((x:A) IN
                   (matroid_span:(A)matroid->(A->bool)->A->bool)
                   (m:(A)matroid)
                   (t:A->bool))))) [19]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "p /\\ q /\\ r <=> ~(q ==> ~(p /\\ r))")]),4,3,18;
    ((x:A) IN
     (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
     (s:A->bool)) =
    ((x:A) IN (s:A->bool) \/
     (?(t:A->bool).
          (t:A->bool) SUBSET (s:A->bool) /\
          (matroid_independent:(A)matroid->(A->bool)->bool)
          (m:(A)matroid)
          (t:A->bool) /\
          (x:A) INSERT (t:A->bool) SUBSET
          (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
          ~(if (x:A) IN (t:A->bool)
            then (matroid_independent:(A)matroid->(A->bool)->bool)
                 (m:(A)matroid)
                 (t:A->bool)
            else (x:A) IN
                 (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
                 (matroid_independent:(A)matroid->(A->bool)->bool)
                 (m:(A)matroid)
                 (t:A->bool) /\
                 ~((x:A) IN
                   (matroid_span:(A)matroid->(A->bool)->A->bool)
                   (m:(A)matroid)
                   (t:A->bool))))) [20]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [INSERT_SUBSET]),4,3,19;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [MATROID_INDEPENDENT_INSERT; matroid_dependent]),4,3,20;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let MATROID_STEINITZ_EXCHANGE = Miz3_inline.prove
 (`!(m:A matroid) s t.
      t SUBSET matroid_set m /\
      FINITE s /\ matroid_independent m s /\ s SUBSET matroid_span m t
      ==> ?t'. t' SUBSET t /\ t' HAS_SIZE (CARD s) /\
               matroid_span m ((t DIFF t') UNION s) = matroid_span m t`,
  ("@binding:Library/matroids.ml:575:4:MATROID_STEINITZ_EXCHANGE:0", {miz|!(m:(A)matroid) (s:A->bool) (t:A->bool).
    (t:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool) /\
    (s:A->bool) SUBSET
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (t:A->bool)
    ==> (?(t':A->bool).
             (t':A->bool) SUBSET (t:A->bool) /\
             (t':A->bool) HAS_SIZE (CARD:(A->bool)->num) (s:A->bool) /\
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             ((t:A->bool) DIFF (t':A->bool) UNION (s:A->bool)) =
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (t:A->bool)) [1]
proof
  let m be (A)matroid;
  !(t:A->bool) (s:A->bool).
      (t:A->bool) SUBSET
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
      (FINITE:(A->bool)->bool) (s:A->bool) /\
      (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (s:A->bool) /\
      (s:A->bool) SUBSET
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      (t:A->bool)
      ==> (?(t':A->bool).
               (t':A->bool) SUBSET (t:A->bool) /\
               (t':A->bool) HAS_SIZE (CARD:(A->bool)->num) (s:A->bool) /\
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               ((t:A->bool) DIFF (t':A->bool) UNION (s:A->bool)) =
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (t:A->bool)) [2]
  proof
    let t be A->bool;
    (t:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
    ==> (!(s:A->bool).
             (FINITE:(A->bool)->bool) (s:A->bool)
             ==> (matroid_independent:(A)matroid->(A->bool)->bool)
                 (m:(A)matroid)
                 (s:A->bool)
             ==> (s:A->bool) SUBSET
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (t:A->bool)
             ==> (?(t':A->bool).
                      (t':A->bool) SUBSET (t:A->bool) /\
                      (t':A->bool) HAS_SIZE
                      (CARD:(A->bool)->num) (s:A->bool) /\
                      (matroid_span:(A)matroid->(A->bool)->A->bool)
                      (m:(A)matroid)
                      ((t:A->bool) DIFF (t':A->bool) UNION (s:A->bool)) =
                      (matroid_span:(A)matroid->(A->bool)->A->bool)
                      (m:(A)matroid)
                      (t:A->bool))) [3]
    proof
      assume (t:A->bool) SUBSET
             (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [4];
      {} SUBSET
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      (t:A->bool)
      ==> (matroid_independent:(A)matroid->(A->bool)->bool)
          (m:(A)matroid)
          {}
      ==> (?(t':A->bool).
               (t':A->bool) SUBSET (t:A->bool) /\
               (t':A->bool) HAS_SIZE (CARD:(A->bool)->num) {} /\
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               ((t:A->bool) DIFF (t':A->bool) UNION {}) =
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (t:A->bool)) [5]
      proof
        assume {} SUBSET
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (t:A->bool) [6];
        assume (matroid_independent:(A)matroid->(A->bool)->bool)
               (m:(A)matroid)
               {} [7];
        (t:A->bool) DIFF {} UNION {} = (t:A->bool) [8]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (SET_TAC []),4,7,6;
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        ((t:A->bool) DIFF {} UNION {}) =
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (t:A->bool) [9]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_TERM_TAC),4,7,6,8;
        ((((/\) :bool->bool->bool)
          ((((SUBSET) :(A->bool)->(A->bool)->bool) (EMPTY :A->bool))
           (t :A->bool)))
         ((((/\) :bool->bool->bool)
           ((((HAS_SIZE) :(A->bool)->num->bool) (EMPTY :A->bool))
            ((CARD :(A->bool)->num) (EMPTY :A->bool))))
          ((((=) :(A->bool)->(A->bool)->bool)
            (((matroid_span :(A)matroid->(A->bool)->A->bool)
              (m :(A)matroid))
             ((((UNION) :(A->bool)->(A->bool)->A->bool)
               ((((DIFF) :(A->bool)->(A->bool)->A->bool) (t :A->bool))
                (EMPTY :A->bool))) (EMPTY :A->bool))))
           (((matroid_span :(A)matroid->(A->bool)->A->bool)
             (m :(A)matroid)) (t :A->bool))))) [10]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [HAS_SIZE; FINITE_EMPTY; EMPTY_SUBSET]),4,7,6,9;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "{}:A->bool")),4,7,6,10;
      (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      {}
      ==> {} SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (t:A->bool)
      ==> (?(t':A->bool).
               (t':A->bool) SUBSET (t:A->bool) /\
               (t':A->bool) HAS_SIZE (CARD:(A->bool)->num) {} /\
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               ((t:A->bool) DIFF (t':A->bool) UNION {}) =
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (t:A->bool)) [11]
        by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),4,5;
      !(x:A) (s:A->bool).
          ((matroid_independent:(A)matroid->(A->bool)->bool)
           (m:(A)matroid)
           (s:A->bool)
           ==> (s:A->bool) SUBSET
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (t:A->bool)
           ==> (?(t':A->bool).
                    (t':A->bool) SUBSET (t:A->bool) /\
                    (t':A->bool) HAS_SIZE
                    (CARD:(A->bool)->num) (s:A->bool) /\
                    (matroid_span:(A)matroid->(A->bool)->A->bool)
                    (m:(A)matroid)
                    ((t:A->bool) DIFF (t':A->bool) UNION (s:A->bool)) =
                    (matroid_span:(A)matroid->(A->bool)->A->bool)
                    (m:(A)matroid)
                    (t:A->bool))) /\
          ~((x:A) IN (s:A->bool)) /\
          (FINITE:(A->bool)->bool) (s:A->bool)
          ==> (matroid_independent:(A)matroid->(A->bool)->bool)
              (m:(A)matroid)
              ((x:A) INSERT (s:A->bool))
          ==> (x:A) INSERT (s:A->bool) SUBSET
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (t:A->bool)
          ==> (?(t':A->bool).
                   (t':A->bool) SUBSET (t:A->bool) /\
                   (t':A->bool) HAS_SIZE
                   (CARD:(A->bool)->num) ((x:A) INSERT (s:A->bool)) /\
                   (matroid_span:(A)matroid->(A->bool)->A->bool)
                   (m:(A)matroid)
                   ((t:A->bool) DIFF (t':A->bool) UNION
                    (x:A) INSERT (s:A->bool)) =
                   (matroid_span:(A)matroid->(A->bool)->A->bool)
                   (m:(A)matroid)
                   (t:A->bool)) [12]
      proof
        let x be A;
        let s be A->bool;
        (s:A->bool) SUBSET
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (t:A->bool)
        ==> (x:A) IN
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (t:A->bool)
        ==> (matroid_independent:(A)matroid->(A->bool)->bool)
            (m:(A)matroid)
            ((x:A) INSERT (s:A->bool))
        ==> (FINITE:(A->bool)->bool) (s:A->bool)
        ==> ~((x:A) IN (s:A->bool))
        ==> ((matroid_independent:(A)matroid->(A->bool)->bool)
             (m:(A)matroid)
             (s:A->bool) /\
             (s:A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (t:A->bool)
             ==> (?(t':A->bool).
                      (t':A->bool) SUBSET (t:A->bool) /\
                      (t':A->bool) HAS_SIZE
                      (CARD:(A->bool)->num) (s:A->bool) /\
                      (matroid_span:(A)matroid->(A->bool)->A->bool)
                      (m:(A)matroid)
                      ((t:A->bool) DIFF (t':A->bool) UNION (s:A->bool)) =
                      (matroid_span:(A)matroid->(A->bool)->A->bool)
                      (m:(A)matroid)
                      (t:A->bool)))
        ==> (?(t':A->bool).
                 (t':A->bool) SUBSET (t:A->bool) /\
                 (t':A->bool) HAS_SIZE
                 (CARD:(A->bool)->num) ((x:A) INSERT (s:A->bool)) /\
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 ((t:A->bool) DIFF (t':A->bool) UNION
                  (x:A) INSERT (s:A->bool)) =
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (t:A->bool)) [13]
        proof
          assume (s:A->bool) SUBSET
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (t:A->bool) [14];
          assume (x:A) IN
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (t:A->bool) [15];
          assume (matroid_independent:(A)matroid->(A->bool)->bool)
                 (m:(A)matroid)
                 ((x:A) INSERT (s:A->bool)) [16];
          assume (FINITE:(A->bool)->bool) (s:A->bool) [17];
          assume ~((x:A) IN (s:A->bool)) [18];
          assume (matroid_independent:(A)matroid->(A->bool)->bool)
                 (m:(A)matroid)
                 (s:A->bool) /\
                 (s:A->bool) SUBSET
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (t:A->bool)
                 ==> (?(t':A->bool).
                          (t':A->bool) SUBSET (t:A->bool) /\
                          (t':A->bool) HAS_SIZE
                          (CARD:(A->bool)->num) (s:A->bool) /\
                          (matroid_span:(A)matroid->(A->bool)->A->bool)
                          (m:(A)matroid)
                          ((t:A->bool) DIFF (t':A->bool) UNION
                           (s:A->bool)) =
                          (matroid_span:(A)matroid->(A->bool)->A->bool)
                          (m:(A)matroid)
                          (t:A->bool)) [19];
          (matroid_independent:(A)matroid->(A->bool)->bool)
          (m:(A)matroid)
          (s:A->bool) /\
          (s:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (t:A->bool) [20]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [MATROID_INDEPENDENT_MONO; SET_RULE (parse_term "s SUBSET x INSERT s")]),4,18,17,16,15,14;
          !(u:A->bool).
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              ((t:A->bool) DIFF (u:A->bool) UNION (s:A->bool)) =
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (t:A->bool)
              ==> (u:A->bool) HAS_SIZE
                  (CARD:(A->bool)->num) (s:A->bool)
              ==> (u:A->bool) SUBSET (t:A->bool)
              ==> (?(t':A->bool).
                       (t':A->bool) SUBSET (t:A->bool) /\
                       (t':A->bool) HAS_SIZE
                       (CARD:(A->bool)->num) ((x:A) INSERT (s:A->bool)) /\
                       (matroid_span:(A)matroid->(A->bool)->A->bool)
                       (m:(A)matroid)
                       ((t:A->bool) DIFF (t':A->bool) UNION
                        (x:A) INSERT (s:A->bool)) =
                       (matroid_span:(A)matroid->(A->bool)->A->bool)
                       (m:(A)matroid)
                       (t:A->bool)) [21]
          proof
            let u be A->bool;
            assume (matroid_span:(A)matroid->(A->bool)->A->bool)
                   (m:(A)matroid)
                   ((t:A->bool) DIFF (u:A->bool) UNION (s:A->bool)) =
                   (matroid_span:(A)matroid->(A->bool)->A->bool)
                   (m:(A)matroid)
                   (t:A->bool) [22];
            assume (u:A->bool) HAS_SIZE
                   (CARD:(A->bool)->num) (s:A->bool) [23];
            assume (u:A->bool) SUBSET (t:A->bool) [24];
            (t:A->bool) DIFF (u:A->bool) UNION (s:A->bool) SUBSET
            (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [25]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC [MATROID_SPAN_SUBSET]),4,18,17,16,15,14,24,23,22;
            !(v:A->bool).
                (FINITE:(A->bool)->bool) (v:A->bool) /\
                (v:A->bool) SUBSET
                (t:A->bool) DIFF (u:A->bool) UNION (s:A->bool) /\
                (x:A) IN
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                (v:A->bool) /\
                (!(t'':A->bool).
                     (t'':A->bool) PSUBSET (v:A->bool)
                     ==> ~((x:A) IN
                           (matroid_span:(A)matroid->(A->bool)->A->bool)
                           (m:(A)matroid)
                           (t'':A->bool)))
                ==> (?(t':A->bool).
                         (t':A->bool) SUBSET (t:A->bool) /\
                         (t':A->bool) HAS_SIZE
                         (CARD:(A->bool)->num)
                         ((x:A) INSERT (s:A->bool)) /\
                         (matroid_span:(A)matroid->(A->bool)->A->bool)
                         (m:(A)matroid)
                         ((t:A->bool) DIFF (t':A->bool) UNION
                          (x:A) INSERT (s:A->bool)) =
                         (matroid_span:(A)matroid->(A->bool)->A->bool)
                         (m:(A)matroid)
                         (t:A->bool)) [26]
            proof
              let v be A->bool;
              (!(t'':A->bool).
                   (t'':A->bool) PSUBSET (v:A->bool)
                   ==> ~((x:A) IN
                         (matroid_span:(A)matroid->(A->bool)->A->bool)
                         (m:(A)matroid)
                         (t'':A->bool)))
              ==> (x:A) IN
                  (matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                  (v:A->bool)
              ==> (v:A->bool) SUBSET
                  (t:A->bool) DIFF (u:A->bool) UNION (s:A->bool)
              ==> (FINITE:(A->bool)->bool) (v:A->bool)
              ==> (?(t':A->bool).
                       (t':A->bool) SUBSET (t:A->bool) /\
                       (t':A->bool) HAS_SIZE
                       (CARD:(A->bool)->num) ((x:A) INSERT (s:A->bool)) /\
                       (matroid_span:(A)matroid->(A->bool)->A->bool)
                       (m:(A)matroid)
                       ((t:A->bool) DIFF (t':A->bool) UNION
                        (x:A) INSERT (s:A->bool)) =
                       (matroid_span:(A)matroid->(A->bool)->A->bool)
                       (m:(A)matroid)
                       (t:A->bool)) [27]
              proof
                assume !(t'':A->bool).
                           (t'':A->bool) PSUBSET (v:A->bool)
                           ==> ~((x:A) IN
                                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                                 (m:(A)matroid)
                                 (t'':A->bool)) [28];
                assume (x:A) IN
                       (matroid_span:(A)matroid->(A->bool)->A->bool)
                       (m:(A)matroid)
                       (v:A->bool) [29];
                assume (v:A->bool) SUBSET
                       (t:A->bool) DIFF (u:A->bool) UNION (s:A->bool) [30];
                assume (FINITE:(A->bool)->bool) (v:A->bool) [31];
                ((x:A) IN
                 (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
                 (s:A->bool) SUBSET
                 (matroid_set:(A)matroid->A->bool) (m:(A)matroid)) /\
                ~((x:A) IN
                  (matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                  (s:A->bool)) /\
                (!(x':A).
                     (x':A) IN (s:A->bool)
                     ==> ~((x':A) IN
                           (matroid_span:(A)matroid->(A->bool)->A->bool)
                           (m:(A)matroid)
                           (((x:A) INSERT (s:A->bool)) DELETE (x':A))))
                ==> (v:A->bool) SUBSET (s:A->bool)
                ==> (?(t':A->bool).
                         (t':A->bool) SUBSET (t:A->bool) /\
                         (t':A->bool) HAS_SIZE
                         (CARD:(A->bool)->num)
                         ((x:A) INSERT (s:A->bool)) /\
                         (matroid_span:(A)matroid->(A->bool)->A->bool)
                         (m:(A)matroid)
                         ((t:A->bool) DIFF (t':A->bool) UNION
                          (x:A) INSERT (s:A->bool)) =
                         (matroid_span:(A)matroid->(A->bool)->A->bool)
                         (m:(A)matroid)
                         (t:A->bool)) [32]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [MATROID_SPAN_MONO; SUBSET]),4,18,17,15,14,24,23,22,31,30,29,28;
                ((x:A) IN
                 (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
                 (s:A->bool) SUBSET
                 (matroid_set:(A)matroid->A->bool) (m:(A)matroid)) /\
                ~((x:A) IN
                  (matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                  (((x:A) INSERT (s:A->bool)) DELETE (x:A))) /\
                (!(x':A).
                     (x':A) IN (s:A->bool)
                     ==> ~((x':A) IN
                           (matroid_span:(A)matroid->(A->bool)->A->bool)
                           (m:(A)matroid)
                           (((x:A) INSERT (s:A->bool)) DELETE (x':A))))
                ==> (v:A->bool) SUBSET (s:A->bool)
                ==> (?(t':A->bool).
                         (t':A->bool) SUBSET (t:A->bool) /\
                         (t':A->bool) HAS_SIZE
                         (CARD:(A->bool)->num)
                         ((x:A) INSERT (s:A->bool)) /\
                         (matroid_span:(A)matroid->(A->bool)->A->bool)
                         (m:(A)matroid)
                         ((t:A->bool) DIFF (t':A->bool) UNION
                          (x:A) INSERT (s:A->bool)) =
                         (matroid_span:(A)matroid->(A->bool)->A->bool)
                         (m:(A)matroid)
                         (t:A->bool)) [33]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [SET_RULE (parse_term "~(x IN s) ==> (x INSERT s) DELETE x = s")]),4,18,17,15,14,24,23,22,31,30,29,28,32;
                (x:A) INSERT (s:A->bool) SUBSET
                (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
                (!(x':A).
                     (x':A) IN (x:A) INSERT (s:A->bool)
                     ==> ~((x':A) IN
                           (matroid_span:(A)matroid->(A->bool)->A->bool)
                           (m:(A)matroid)
                           (((x:A) INSERT (s:A->bool)) DELETE (x':A))))
                ==> (v:A->bool) SUBSET (s:A->bool)
                ==> (?(t':A->bool).
                         (t':A->bool) SUBSET (t:A->bool) /\
                         (t':A->bool) HAS_SIZE
                         (CARD:(A->bool)->num)
                         ((x:A) INSERT (s:A->bool)) /\
                         (matroid_span:(A)matroid->(A->bool)->A->bool)
                         (m:(A)matroid)
                         ((t:A->bool) DIFF (t':A->bool) UNION
                          (x:A) INSERT (s:A->bool)) =
                         (matroid_span:(A)matroid->(A->bool)->A->bool)
                         (m:(A)matroid)
                         (t:A->bool)) [34]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_IN_INSERT; INSERT_SUBSET]),4,18,17,15,14,24,23,22,31,30,29,28,33;
                (v:A->bool) SUBSET (s:A->bool)
                ==> (?(t':A->bool).
                         (t':A->bool) SUBSET (t:A->bool) /\
                         (t':A->bool) HAS_SIZE
                         (CARD:(A->bool)->num)
                         ((x:A) INSERT (s:A->bool)) /\
                         (matroid_span:(A)matroid->(A->bool)->A->bool)
                         (m:(A)matroid)
                         ((t:A->bool) DIFF (t':A->bool) UNION
                          (x:A) INSERT (s:A->bool)) =
                         (matroid_span:(A)matroid->(A->bool)->A->bool)
                         (m:(A)matroid)
                         (t:A->bool)) [35]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [matroid_independent]))),4,18,17,16,15,14,24,23,22,31,30,29,28,34;
                !(y:A).
                    (y:A) IN (v:A->bool) /\
                    (y:A) IN (t:A->bool) /\
                    ~((y:A) IN (u:A->bool))
                    ==> (?(t':A->bool).
                             (t':A->bool) SUBSET (t:A->bool) /\
                             (t':A->bool) HAS_SIZE
                             (CARD:(A->bool)->num)
                             ((x:A) INSERT (s:A->bool)) /\
                             (matroid_span:(A)matroid->(A->bool)->A->bool)
                             (m:(A)matroid)
                             ((t:A->bool) DIFF (t':A->bool) UNION
                              (x:A) INSERT (s:A->bool)) =
                             (matroid_span:(A)matroid->(A->bool)->A->bool)
                             (m:(A)matroid)
                             (t:A->bool)) [36]
                proof
                  let y be A;
                  ~((y:A) IN (u:A->bool))
                  ==> (y:A) IN (t:A->bool)
                  ==> (y:A) IN (v:A->bool)
                  ==> (?(t':A->bool).
                           (t':A->bool) SUBSET (t:A->bool) /\
                           (t':A->bool) HAS_SIZE
                           (CARD:(A->bool)->num)
                           ((x:A) INSERT (s:A->bool)) /\
                           (matroid_span:(A)matroid->(A->bool)->A->bool)
                           (m:(A)matroid)
                           ((t:A->bool) DIFF (t':A->bool) UNION
                            (x:A) INSERT (s:A->bool)) =
                           (matroid_span:(A)matroid->(A->bool)->A->bool)
                           (m:(A)matroid)
                           (t:A->bool)) [37]
                  proof
                    assume ~((y:A) IN (u:A->bool)) [38];
                    assume (y:A) IN (t:A->bool) [39];
                    assume (y:A) IN (v:A->bool) [40];
                    (CARD:(A->bool)->num) (u:A->bool) =
                    (CARD:(A->bool)->num) (s:A->bool)
                    ==> (FINITE:(A->bool)->bool) (u:A->bool)
                    ==> (y:A) INSERT (u:A->bool) SUBSET (t:A->bool) /\
                        (y:A) INSERT (u:A->bool) HAS_SIZE
                        (CARD:(A->bool)->num)
                        ((x:A) INSERT (s:A->bool)) /\
                        (matroid_span:(A)matroid->(A->bool)->A->bool)
                        (m:(A)matroid)
                        ((t:A->bool) DIFF (y:A) INSERT (u:A->bool) UNION
                         (x:A) INSERT (s:A->bool)) =
                        (matroid_span:(A)matroid->(A->bool)->A->bool)
                        (m:(A)matroid)
                        (t:A->bool) [41]
                    proof
                      assume (CARD:(A->bool)->num) (u:A->bool) =
                             (CARD:(A->bool)->num) (s:A->bool) [42];
                      assume (FINITE:(A->bool)->bool) (u:A->bool) [43];
                      !(n:num).
                          (CARD:(A->bool)->num) (s:A->bool) = (n:num)
                          ==> (CARD:(A->bool)->num) (u:A->bool) =
                              (n:num)
                          ==> (y:A) INSERT (u:A->bool) SUBSET
                              (t:A->bool) /\
                              (y:A) INSERT (u:A->bool) HAS_SIZE
                              (CARD:(A->bool)->num)
                              ((x:A) INSERT (s:A->bool)) /\
                              (matroid_span:(A)matroid->(A->bool)->A->bool)
                              (m:(A)matroid)
                              ((t:A->bool) DIFF
                               (y:A) INSERT (u:A->bool) UNION
                               (x:A) INSERT (s:A->bool)) =
                              (matroid_span:(A)matroid->(A->bool)->A->bool)
                              (m:(A)matroid)
                              (t:A->bool) [44]
                      proof
                        let n be num;
                        assume (CARD:(A->bool)->num) (s:A->bool) =
                               (n:num) [45];
                        assume (CARD:(A->bool)->num) (u:A->bool) =
                               (n:num) [46];
                        (t:A->bool) SUBSET
                        (matroid_set:(A)matroid->A->bool)
                        (m:(A)matroid) /\
                        (t:A->bool) DIFF (y:A) INSERT (u:A->bool) UNION
                        (x:A) INSERT (s:A->bool) SUBSET
                        (matroid_span:(A)matroid->(A->bool)->A->bool)
                        (m:(A)matroid)
                        (t:A->bool) [47]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC [MATROID_SPAN_SUPERSET]),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45;
                        (matroid_span:(A)matroid->(A->bool)->A->bool)
                        (m:(A)matroid)
                        ((t:A->bool) DIFF (y:A) INSERT (u:A->bool) UNION
                         (x:A) INSERT (s:A->bool)) SUBSET
                        (matroid_span:(A)matroid->(A->bool)->A->bool)
                        (m:(A)matroid)
                        (t:A->bool) [48]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MATROID_SPAN_MINIMAL),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45,47;
                        (t:A->bool) DIFF (y:A) INSERT (u:A->bool) UNION
                        (x:A) INSERT (s:A->bool) SUBSET
                        (matroid_set:(A)matroid->A->bool)
                        (m:(A)matroid) [49]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC [MATROID_SPAN_SUBSET]),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45;
                        (t:A->bool) SUBSET
                        (matroid_span:(A)matroid->(A->bool)->A->bool)
                        (m:(A)matroid)
                        ((t:A->bool) DIFF (u:A->bool) UNION
                         (s:A->bool)) [50]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [MATROID_SPAN_SUPERSET]),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45;
                        (t:A->bool) DIFF (u:A->bool) UNION (s:A->bool) SUBSET
                        {(y:A)} UNION
                        (t:A->bool) DIFF (y:A) INSERT (u:A->bool) UNION
                        (x:A) INSERT (s:A->bool) [51]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SET_TAC []),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45;
                        (v:A->bool) DELETE (y:A) PSUBSET (v:A->bool) [52]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),4,18,17,16,15,14,24,22,31,30,29,40,39,38,43,46,45;
                        ~((x:A) IN
                          (matroid_span:(A)matroid->(A->bool)->A->bool)
                          (m:(A)matroid)
                          ((v:A->bool) DELETE (y:A))) [53]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45,52;
                        (v:A->bool) DELETE (y:A) SUBSET
                        (matroid_set:(A)matroid->A->bool)
                        (m:(A)matroid) /\
                        (y:A) IN
                        (matroid_set:(A)matroid->A->bool)
                        (m:(A)matroid) /\
                        ~((x:A) IN
                          (matroid_span:(A)matroid->(A->bool)->A->bool)
                          (m:(A)matroid)
                          ((v:A->bool) DELETE (y:A))) [54]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (thenl_ CONJ_TAC [ASM SET_TAC [MATROID_SPAN_SUBSET]; ALL_TAC])),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45,53;
                        (v:A->bool) DELETE (y:A) SUBSET
                        (matroid_set:(A)matroid->A->bool)
                        (m:(A)matroid) /\
                        (y:A) IN
                        (matroid_set:(A)matroid->A->bool)
                        (m:(A)matroid) /\
                        (x:A) IN
                        (matroid_span:(A)matroid->(A->bool)->A->bool)
                        (m:(A)matroid)
                        ((y:A) INSERT ((v:A->bool) DELETE (y:A))) /\
                        ~((x:A) IN
                          (matroid_span:(A)matroid->(A->bool)->A->bool)
                          (m:(A)matroid)
                          ((v:A->bool) DELETE (y:A))) [55]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [SET_RULE (parse_term "y IN v ==> y INSERT (v DELETE y) = v")]),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45,54;
                        (y:A) IN
                        (matroid_span:(A)matroid->(A->bool)->A->bool)
                        (m:(A)matroid)
                        ((x:A) INSERT ((v:A->bool) DELETE (y:A))) [56]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MATROID_SPAN_EXCHANGE),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45,55;
                        {(y:A)} SUBSET
                        (matroid_span:(A)matroid->(A->bool)->A->bool)
                        (m:(A)matroid)
                        ((x:A) INSERT ((v:A->bool) DELETE (y:A))) [57]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SING_SUBSET]),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45,56;
                        (x:A) INSERT ((v:A->bool) DELETE (y:A)) SUBSET
                        (t:A->bool) DIFF (y:A) INSERT (u:A->bool) UNION
                        (x:A) INSERT (s:A->bool) /\
                        (t:A->bool) DIFF (y:A) INSERT (u:A->bool) UNION
                        (x:A) INSERT (s:A->bool) SUBSET
                        (matroid_set:(A)matroid->A->bool)
                        (m:(A)matroid) [58]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC [MATROID_SPAN_SUBSET]),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45;
                        (matroid_span:(A)matroid->(A->bool)->A->bool)
                        (m:(A)matroid)
                        ((x:A) INSERT ((v:A->bool) DELETE (y:A))) SUBSET
                        (matroid_span:(A)matroid->(A->bool)->A->bool)
                        (m:(A)matroid)
                        ((t:A->bool) DIFF (y:A) INSERT (u:A->bool) UNION
                         (x:A) INSERT (s:A->bool)) [59]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MATROID_SPAN_MONO),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45,58;
                        {(y:A)} SUBSET
                        (matroid_span:(A)matroid->(A->bool)->A->bool)
                        (m:(A)matroid)
                        ((x:A) INSERT ((v:A->bool) DELETE (y:A))) /\
                        (matroid_span:(A)matroid->(A->bool)->A->bool)
                        (m:(A)matroid)
                        ((x:A) INSERT ((v:A->bool) DELETE (y:A))) SUBSET
                        (matroid_span:(A)matroid->(A->bool)->A->bool)
                        (m:(A)matroid)
                        ((t:A->bool) DIFF (y:A) INSERT (u:A->bool) UNION
                         (x:A) INSERT (s:A->bool)) [60]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45,57,59;
                        {(y:A)} SUBSET
                        (matroid_span:(A)matroid->(A->bool)->A->bool)
                        (m:(A)matroid)
                        ((t:A->bool) DIFF (y:A) INSERT (u:A->bool) UNION
                         (x:A) INSERT (s:A->bool)) [61]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC SUBSET_TRANS
  (parse_term "matroid_span m ((x:A) INSERT (v DELETE y))")),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45,60;
                        (t:A->bool) DIFF (y:A) INSERT (u:A->bool) UNION
                        (x:A) INSERT (s:A->bool) SUBSET
                        (matroid_span:(A)matroid->(A->bool)->A->bool)
                        (m:(A)matroid)
                        ((t:A->bool) DIFF (y:A) INSERT (u:A->bool) UNION
                         (x:A) INSERT (s:A->bool)) [62]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MATROID_SPAN_SUPERSET),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45,49;
                        {(y:A)} SUBSET
                        (matroid_span:(A)matroid->(A->bool)->A->bool)
                        (m:(A)matroid)
                        ((t:A->bool) DIFF (y:A) INSERT (u:A->bool) UNION
                         (x:A) INSERT (s:A->bool)) /\
                        (t:A->bool) DIFF (y:A) INSERT (u:A->bool) UNION
                        (x:A) INSERT (s:A->bool) SUBSET
                        (matroid_span:(A)matroid->(A->bool)->A->bool)
                        (m:(A)matroid)
                        ((t:A->bool) DIFF (y:A) INSERT (u:A->bool) UNION
                         (x:A) INSERT (s:A->bool)) [63]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45,61,62;
                        {(y:A)} UNION
                        (t:A->bool) DIFF (y:A) INSERT (u:A->bool) UNION
                        (x:A) INSERT (s:A->bool) SUBSET
                        (matroid_span:(A)matroid->(A->bool)->A->bool)
                        (m:(A)matroid)
                        ((t:A->bool) DIFF (y:A) INSERT (u:A->bool) UNION
                         (x:A) INSERT (s:A->bool)) [64]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [UNION_SUBSET]),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45,63;
                        (t:A->bool) DIFF (u:A->bool) UNION (s:A->bool) SUBSET
                        {(y:A)} UNION
                        (t:A->bool) DIFF (y:A) INSERT (u:A->bool) UNION
                        (x:A) INSERT (s:A->bool) /\
                        {(y:A)} UNION
                        (t:A->bool) DIFF (y:A) INSERT (u:A->bool) UNION
                        (x:A) INSERT (s:A->bool) SUBSET
                        (matroid_span:(A)matroid->(A->bool)->A->bool)
                        (m:(A)matroid)
                        ((t:A->bool) DIFF (y:A) INSERT (u:A->bool) UNION
                         (x:A) INSERT (s:A->bool)) [65]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45,51,64;
                        (t:A->bool) DIFF (u:A->bool) UNION (s:A->bool) SUBSET
                        (matroid_span:(A)matroid->(A->bool)->A->bool)
                        (m:(A)matroid)
                        ((t:A->bool) DIFF (y:A) INSERT (u:A->bool) UNION
                         (x:A) INSERT (s:A->bool)) [66]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC SUBSET_TRANS
  (parse_term "{y:A} UNION (t DIFF (y INSERT u) UNION (x INSERT s))")),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45,65;
                        (t:A->bool) DIFF (y:A) INSERT (u:A->bool) UNION
                        (x:A) INSERT (s:A->bool) SUBSET
                        (matroid_set:(A)matroid->A->bool)
                        (m:(A)matroid) /\
                        (t:A->bool) DIFF (u:A->bool) UNION (s:A->bool) SUBSET
                        (matroid_span:(A)matroid->(A->bool)->A->bool)
                        (m:(A)matroid)
                        ((t:A->bool) DIFF (y:A) INSERT (u:A->bool) UNION
                         (x:A) INSERT (s:A->bool)) [67]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45,49,66;
                        (matroid_span:(A)matroid->(A->bool)->A->bool)
                        (m:(A)matroid)
                        ((t:A->bool) DIFF (u:A->bool) UNION
                         (s:A->bool)) SUBSET
                        (matroid_span:(A)matroid->(A->bool)->A->bool)
                        (m:(A)matroid)
                        ((t:A->bool) DIFF (y:A) INSERT (u:A->bool) UNION
                         (x:A) INSERT (s:A->bool)) [68]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MATROID_SPAN_MINIMAL),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45,67;
                        (t:A->bool) SUBSET
                        (matroid_span:(A)matroid->(A->bool)->A->bool)
                        (m:(A)matroid)
                        ((t:A->bool) DIFF (u:A->bool) UNION
                         (s:A->bool)) /\
                        (matroid_span:(A)matroid->(A->bool)->A->bool)
                        (m:(A)matroid)
                        ((t:A->bool) DIFF (u:A->bool) UNION
                         (s:A->bool)) SUBSET
                        (matroid_span:(A)matroid->(A->bool)->A->bool)
                        (m:(A)matroid)
                        ((t:A->bool) DIFF (y:A) INSERT (u:A->bool) UNION
                         (x:A) INSERT (s:A->bool)) [69]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45,50,68;
                        (t:A->bool) SUBSET
                        (matroid_span:(A)matroid->(A->bool)->A->bool)
                        (m:(A)matroid)
                        ((t:A->bool) DIFF (y:A) INSERT (u:A->bool) UNION
                         (x:A) INSERT (s:A->bool)) [70]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC SUBSET_TRANS
  (parse_term "matroid_span (m:A matroid) (t DIFF u UNION s)")),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45,69;
                        (t:A->bool) DIFF (y:A) INSERT (u:A->bool) UNION
                        (x:A) INSERT (s:A->bool) SUBSET
                        (matroid_set:(A)matroid->A->bool)
                        (m:(A)matroid) /\
                        (t:A->bool) SUBSET
                        (matroid_span:(A)matroid->(A->bool)->A->bool)
                        (m:(A)matroid)
                        ((t:A->bool) DIFF (y:A) INSERT (u:A->bool) UNION
                         (x:A) INSERT (s:A->bool)) [71]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45,49,70;
                        (matroid_span:(A)matroid->(A->bool)->A->bool)
                        (m:(A)matroid)
                        (t:A->bool) SUBSET
                        (matroid_span:(A)matroid->(A->bool)->A->bool)
                        (m:(A)matroid)
                        ((t:A->bool) DIFF (y:A) INSERT (u:A->bool) UNION
                         (x:A) INSERT (s:A->bool)) [72]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MATROID_SPAN_MINIMAL),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45,71;
                        (matroid_span:(A)matroid->(A->bool)->A->bool)
                        (m:(A)matroid)
                        ((t:A->bool) DIFF (y:A) INSERT (u:A->bool) UNION
                         (x:A) INSERT (s:A->bool)) SUBSET
                        (matroid_span:(A)matroid->(A->bool)->A->bool)
                        (m:(A)matroid)
                        (t:A->bool) /\
                        (matroid_span:(A)matroid->(A->bool)->A->bool)
                        (m:(A)matroid)
                        (t:A->bool) SUBSET
                        (matroid_span:(A)matroid->(A->bool)->A->bool)
                        (m:(A)matroid)
                        ((t:A->bool) DIFF (y:A) INSERT (u:A->bool) UNION
                         (x:A) INSERT (s:A->bool)) [73]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45,48,72;
                        (matroid_span:(A)matroid->(A->bool)->A->bool)
                        (m:(A)matroid)
                        ((t:A->bool) DIFF (y:A) INSERT (u:A->bool) UNION
                         (x:A) INSERT (s:A->bool)) =
                        (matroid_span:(A)matroid->(A->bool)->A->bool)
                        (m:(A)matroid)
                        (t:A->bool) [74]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSET_ANTISYM),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45,73;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [INSERT_SUBSET; HAS_SIZE; CARD_CLAUSES; FINITE_INSERT]),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,46,45,74;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "n = CARD(s:A->bool)")),4,18,17,16,15,14,24,22,31,30,29,28,40,39,38,43,42,44;
                    (y:A) INSERT (u:A->bool) SUBSET (t:A->bool) /\
                    (y:A) INSERT (u:A->bool) HAS_SIZE
                    (CARD:(A->bool)->num) ((x:A) INSERT (s:A->bool)) /\
                    (matroid_span:(A)matroid->(A->bool)->A->bool)
                    (m:(A)matroid)
                    ((t:A->bool) DIFF (y:A) INSERT (u:A->bool) UNION
                     (x:A) INSERT (s:A->bool)) =
                    (matroid_span:(A)matroid->(A->bool)->A->bool)
                    (m:(A)matroid)
                    (t:A->bool) [75]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) STRIP_ASSUME_TAC (GEN_REWRITE_RULE I [HAS_SIZE]))),4,18,17,16,15,14,24,23,22,31,30,29,28,40,39,38,41;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(y:A) INSERT u")),4,18,17,16,15,14,24,23,22,31,30,29,28,40,39,38,75;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),4,18,17,16,15,14,24,23,22,31,30,29,28,37;
                !(a:A).
                    (a:A) IN (v:A->bool) /\
                    (a:A) IN (t:A->bool) /\
                    ~((a:A) IN (u:A->bool))
                    ==> (?(t':A->bool).
                             (t':A->bool) SUBSET (t:A->bool) /\
                             (t':A->bool) HAS_SIZE
                             (CARD:(A->bool)->num)
                             ((x:A) INSERT (s:A->bool)) /\
                             (matroid_span:(A)matroid->(A->bool)->A->bool)
                             (m:(A)matroid)
                             ((t:A->bool) DIFF (t':A->bool) UNION
                              (x:A) INSERT (s:A->bool)) =
                             (matroid_span:(A)matroid->(A->bool)->A->bool)
                             (m:(A)matroid)
                             (t:A->bool)) [76]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "y:A")),4,18,17,16,15,14,24,23,22,31,30,29,28,36;
                (?(a:A).
                     (a:A) IN (v:A->bool) /\
                     (a:A) IN (t:A->bool) DIFF (u:A->bool))
                ==> (?(t':A->bool).
                         (t':A->bool) SUBSET (t:A->bool) /\
                         (t':A->bool) HAS_SIZE
                         (CARD:(A->bool)->num)
                         ((x:A) INSERT (s:A->bool)) /\
                         (matroid_span:(A)matroid->(A->bool)->A->bool)
                         (m:(A)matroid)
                         ((t:A->bool) DIFF (t':A->bool) UNION
                          (x:A) INSERT (s:A->bool)) =
                         (matroid_span:(A)matroid->(A->bool)->A->bool)
                         (m:(A)matroid)
                         (t:A->bool)) [77]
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
            !(t':A->bool).
                (FINITE:(A->bool)->bool) (t':A->bool) /\
                (t':A->bool) SUBSET
                (t:A->bool) DIFF (u:A->bool) UNION (s:A->bool) /\
                (x:A) IN
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                (t':A->bool) /\
                (!(t'':A->bool).
                     (t'':A->bool) PSUBSET (t':A->bool)
                     ==> ~((x:A) IN
                           (matroid_span:(A)matroid->(A->bool)->A->bool)
                           (m:(A)matroid)
                           (t'':A->bool)))
                ==> (?(t':A->bool).
                         (t':A->bool) SUBSET (t:A->bool) /\
                         (t':A->bool) HAS_SIZE
                         (CARD:(A->bool)->num)
                         ((x:A) INSERT (s:A->bool)) /\
                         (matroid_span:(A)matroid->(A->bool)->A->bool)
                         (m:(A)matroid)
                         ((t:A->bool) DIFF (t':A->bool) UNION
                          (x:A) INSERT (s:A->bool)) =
                         (matroid_span:(A)matroid->(A->bool)->A->bool)
                         (m:(A)matroid)
                         (t:A->bool)) [78]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "v:A->bool")),4,18,17,16,15,14,24,23,22,26;
            (?(t':A->bool).
                 (FINITE:(A->bool)->bool) (t':A->bool) /\
                 (t':A->bool) SUBSET
                 (t:A->bool) DIFF (u:A->bool) UNION (s:A->bool) /\
                 (x:A) IN
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (t':A->bool) /\
                 (!(t'':A->bool).
                      (t'':A->bool) PSUBSET (t':A->bool)
                      ==> ~((x:A) IN
                            (matroid_span:(A)matroid->(A->bool)->A->bool)
                            (m:(A)matroid)
                            (t'':A->bool))))
            ==> (?(t':A->bool).
                     (t':A->bool) SUBSET (t:A->bool) /\
                     (t':A->bool) HAS_SIZE
                     (CARD:(A->bool)->num) ((x:A) INSERT (s:A->bool)) /\
                     (matroid_span:(A)matroid->(A->bool)->A->bool)
                     (m:(A)matroid)
                     ((t:A->bool) DIFF (t':A->bool) UNION
                      (x:A) INSERT (s:A->bool)) =
                     (matroid_span:(A)matroid->(A->bool)->A->bool)
                     (m:(A)matroid)
                     (t:A->bool)) [79]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LEFT_IMP_EXISTS_THM]),4,18,17,16,15,14,24,23,22,78;
            ((t:A->bool) DIFF (u:A->bool) UNION (s:A->bool) SUBSET
             (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
             ==> (?(t':A->bool).
                      (FINITE:(A->bool)->bool) (t':A->bool) /\
                      (t':A->bool) SUBSET
                      (t:A->bool) DIFF (u:A->bool) UNION (s:A->bool) /\
                      (x:A) IN
                      (matroid_span:(A)matroid->(A->bool)->A->bool)
                      (m:(A)matroid)
                      (t':A->bool) /\
                      (!(t'':A->bool).
                           (t'':A->bool) PSUBSET (t':A->bool)
                           ==> ~((x:A) IN
                                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                                 (m:(A)matroid)
                                 (t'':A->bool)))))
            ==> (?(t':A->bool).
                     (t':A->bool) SUBSET (t:A->bool) /\
                     (t':A->bool) HAS_SIZE
                     (CARD:(A->bool)->num) ((x:A) INSERT (s:A->bool)) /\
                     (matroid_span:(A)matroid->(A->bool)->A->bool)
                     (m:(A)matroid)
                     ((t:A->bool) DIFF (t':A->bool) UNION
                      (x:A) INSERT (s:A->bool)) =
                     (matroid_span:(A)matroid->(A->bool)->A->bool)
                     (m:(A)matroid)
                     (t:A->bool)) [80]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),4,18,17,16,15,14,24,23,22,25,79;
            ((t:A->bool) DIFF (u:A->bool) UNION (s:A->bool) SUBSET
             (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
             (x:A) IN
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             ((t:A->bool) DIFF (u:A->bool) UNION (s:A->bool))
             ==> (?(t':A->bool).
                      (FINITE:(A->bool)->bool) (t':A->bool) /\
                      (t':A->bool) SUBSET
                      (t:A->bool) DIFF (u:A->bool) UNION (s:A->bool) /\
                      (x:A) IN
                      (matroid_span:(A)matroid->(A->bool)->A->bool)
                      (m:(A)matroid)
                      (t':A->bool) /\
                      (!(t'':A->bool).
                           (t'':A->bool) PSUBSET (t':A->bool)
                           ==> ~((x:A) IN
                                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                                 (m:(A)matroid)
                                 (t'':A->bool)))))
            ==> (?(t':A->bool).
                     (t':A->bool) SUBSET (t:A->bool) /\
                     (t':A->bool) HAS_SIZE
                     (CARD:(A->bool)->num) ((x:A) INSERT (s:A->bool)) /\
                     (matroid_span:(A)matroid->(A->bool)->A->bool)
                     (m:(A)matroid)
                     ((t:A->bool) DIFF (t':A->bool) UNION
                      (x:A) INSERT (s:A->bool)) =
                     (matroid_span:(A)matroid->(A->bool)->A->bool)
                     (m:(A)matroid)
                     (t:A->bool)) [81]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,18,17,16,15,14,24,23,22,80;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "m:A matroid";
     parse_term "t DIFF u UNION s:A->bool";
     parse_term "x:A"] MATROID_SPAN_FINITARY_MINIMAL)),4,18,17,16,15,14,24,23,22,81;
          (?(t':A->bool).
               (t':A->bool) SUBSET (t:A->bool) /\
               (t':A->bool) HAS_SIZE (CARD:(A->bool)->num) (s:A->bool) /\
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               ((t:A->bool) DIFF (t':A->bool) UNION (s:A->bool)) =
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (t:A->bool))
          ==> (?(t':A->bool).
                   (t':A->bool) SUBSET (t:A->bool) /\
                   (t':A->bool) HAS_SIZE
                   (CARD:(A->bool)->num) ((x:A) INSERT (s:A->bool)) /\
                   (matroid_span:(A)matroid->(A->bool)->A->bool)
                   (m:(A)matroid)
                   ((t:A->bool) DIFF (t':A->bool) UNION
                    (x:A) INSERT (s:A->bool)) =
                   (matroid_span:(A)matroid->(A->bool)->A->bool)
                   (m:(A)matroid)
                   (t:A->bool)) [82]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "u:A->bool") STRIP_ASSUME_TAC)),4,18,17,16,15,14,21;
          ((matroid_independent:(A)matroid->(A->bool)->bool)
           (m:(A)matroid)
           (s:A->bool) /\
           (s:A->bool) SUBSET
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (t:A->bool)
           ==> (?(t':A->bool).
                    (t':A->bool) SUBSET (t:A->bool) /\
                    (t':A->bool) HAS_SIZE
                    (CARD:(A->bool)->num) (s:A->bool) /\
                    (matroid_span:(A)matroid->(A->bool)->A->bool)
                    (m:(A)matroid)
                    ((t:A->bool) DIFF (t':A->bool) UNION (s:A->bool)) =
                    (matroid_span:(A)matroid->(A->bool)->A->bool)
                    (m:(A)matroid)
                    (t:A->bool)))
          ==> (?(t':A->bool).
                   (t':A->bool) SUBSET (t:A->bool) /\
                   (t':A->bool) HAS_SIZE
                   (CARD:(A->bool)->num) ((x:A) INSERT (s:A->bool)) /\
                   (matroid_span:(A)matroid->(A->bool)->A->bool)
                   (m:(A)matroid)
                   ((t:A->bool) DIFF (t':A->bool) UNION
                    (x:A) INSERT (s:A->bool)) =
                   (matroid_span:(A)matroid->(A->bool)->A->bool)
                   (m:(A)matroid)
                   (t:A->bool)) [83]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),4,18,17,16,15,14,20,82;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (check ((o) is_imp concl)))),4,19,18,17,16,15,14,83;
        ((((matroid_independent:(A)matroid->(A->bool)->bool)
           (m:(A)matroid)
           (s:A->bool) /\
           (s:A->bool) SUBSET
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (t:A->bool)
           ==> (?(t':A->bool).
                    (t':A->bool) SUBSET (t:A->bool) /\
                    (t':A->bool) HAS_SIZE
                    (CARD:(A->bool)->num) (s:A->bool) /\
                    (matroid_span:(A)matroid->(A->bool)->A->bool)
                    (m:(A)matroid)
                    ((t:A->bool) DIFF (t':A->bool) UNION (s:A->bool)) =
                    (matroid_span:(A)matroid->(A->bool)->A->bool)
                    (m:(A)matroid)
                    (t:A->bool))) /\
          ~((x:A) IN (s:A->bool)) /\
          (FINITE:(A->bool)->bool) (s:A->bool)) /\
         (matroid_independent:(A)matroid->(A->bool)->bool)
         (m:(A)matroid)
         ((x:A) INSERT (s:A->bool))) /\
        (x:A) IN
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (t:A->bool) /\
        (s:A->bool) SUBSET
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (t:A->bool)
        ==> (?(t':A->bool).
                 (t':A->bool) SUBSET (t:A->bool) /\
                 (t':A->bool) HAS_SIZE
                 (CARD:(A->bool)->num) ((x:A) INSERT (s:A->bool)) /\
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 ((t:A->bool) DIFF (t':A->bool) UNION
                  (x:A) INSERT (s:A->bool)) =
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (t:A->bool)) [84]
          by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),4,13;
        ((((matroid_independent:(A)matroid->(A->bool)->bool)
           (m:(A)matroid)
           (s:A->bool) /\
           (s:A->bool) SUBSET
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (t:A->bool)
           ==> (?(t':A->bool).
                    (t':A->bool) SUBSET (t:A->bool) /\
                    (t':A->bool) HAS_SIZE
                    (CARD:(A->bool)->num) (s:A->bool) /\
                    (matroid_span:(A)matroid->(A->bool)->A->bool)
                    (m:(A)matroid)
                    ((t:A->bool) DIFF (t':A->bool) UNION (s:A->bool)) =
                    (matroid_span:(A)matroid->(A->bool)->A->bool)
                    (m:(A)matroid)
                    (t:A->bool))) /\
          ~((x:A) IN (s:A->bool)) /\
          (FINITE:(A->bool)->bool) (s:A->bool)) /\
         (matroid_independent:(A)matroid->(A->bool)->bool)
         (m:(A)matroid)
         ((x:A) INSERT (s:A->bool))) /\
        (x:A) INSERT (s:A->bool) SUBSET
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (t:A->bool)
        ==> (?(t':A->bool).
                 (t':A->bool) SUBSET (t:A->bool) /\
                 (t':A->bool) HAS_SIZE
                 (CARD:(A->bool)->num) ((x:A) INSERT (s:A->bool)) /\
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 ((t:A->bool) DIFF (t':A->bool) UNION
                  (x:A) INSERT (s:A->bool)) =
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (t:A->bool)) [85]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [INSERT_SUBSET]),4,84;
      qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IMP_IMP]),4,85;
      ((matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
       {}
       ==> {} SUBSET
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (t:A->bool)
       ==> (?(t':A->bool).
                (t':A->bool) SUBSET (t:A->bool) /\
                (t':A->bool) HAS_SIZE (CARD:(A->bool)->num) {} /\
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                ((t:A->bool) DIFF (t':A->bool) UNION {}) =
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                (t:A->bool))) /\
      (!(x:A) (s:A->bool).
           ((matroid_independent:(A)matroid->(A->bool)->bool)
            (m:(A)matroid)
            (s:A->bool)
            ==> (s:A->bool) SUBSET
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                (t:A->bool)
            ==> (?(t':A->bool).
                     (t':A->bool) SUBSET (t:A->bool) /\
                     (t':A->bool) HAS_SIZE
                     (CARD:(A->bool)->num) (s:A->bool) /\
                     (matroid_span:(A)matroid->(A->bool)->A->bool)
                     (m:(A)matroid)
                     ((t:A->bool) DIFF (t':A->bool) UNION (s:A->bool)) =
                     (matroid_span:(A)matroid->(A->bool)->A->bool)
                     (m:(A)matroid)
                     (t:A->bool))) /\
           ~((x:A) IN (s:A->bool)) /\
           (FINITE:(A->bool)->bool) (s:A->bool)
           ==> (matroid_independent:(A)matroid->(A->bool)->bool)
               (m:(A)matroid)
               ((x:A) INSERT (s:A->bool))
           ==> (x:A) INSERT (s:A->bool) SUBSET
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (t:A->bool)
           ==> (?(t':A->bool).
                    (t':A->bool) SUBSET (t:A->bool) /\
                    (t':A->bool) HAS_SIZE
                    (CARD:(A->bool)->num) ((x:A) INSERT (s:A->bool)) /\
                    (matroid_span:(A)matroid->(A->bool)->A->bool)
                    (m:(A)matroid)
                    ((t:A->bool) DIFF (t':A->bool) UNION
                     (x:A) INSERT (s:A->bool)) =
                    (matroid_span:(A)matroid->(A->bool)->A->bool)
                    (m:(A)matroid)
                    (t:A->bool))) [86]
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
  ("@binding:Library/matroids.ml:634:4:MATROID_INDEPENDENT_CARD_LE_SPAN_FINITE:0", {miz|!(m:(A)matroid) (s:A->bool) (t:A->bool).
    (FINITE:(A->bool)->bool) (t:A->bool) /\
    (t:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool) /\
    (s:A->bool) SUBSET
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (t:A->bool)
    ==> (FINITE:(A->bool)->bool) (s:A->bool) /\
        (CARD:(A->bool)->num) (s:A->bool) <=
        (CARD:(A->bool)->num) (t:A->bool) [1]
proof
  let m be (A)matroid;
  let s t be A->bool;
  (s:A->bool) SUBSET
  (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
  (t:A->bool)
  ==> (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (s:A->bool)
  ==> (t:A->bool) SUBSET
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
  ==> (FINITE:(A->bool)->bool) (t:A->bool)
  ==> (FINITE:(A->bool)->bool) (s:A->bool) /\
      (CARD:(A->bool)->num) (s:A->bool) <=
      (CARD:(A->bool)->num) (t:A->bool) [2]
  proof
    assume (s:A->bool) SUBSET
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (t:A->bool) [3];
    assume (matroid_independent:(A)matroid->(A->bool)->bool)
           (m:(A)matroid)
           (s:A->bool) [4];
    assume (t:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [5];
    assume (FINITE:(A->bool)->bool) (t:A->bool) [6];
    ((FINITE:(A->bool)->bool) (s:A->bool)
     ==> (CARD:(A->bool)->num) (t:A->bool) + 1 <=
         (CARD:(A->bool)->num) (s:A->bool))
    ==> (F:bool) [7]
    proof
      assume (FINITE:(A->bool)->bool) (s:A->bool)
             ==> (CARD:(A->bool)->num) (t:A->bool) + 1 <=
                 (CARD:(A->bool)->num) (s:A->bool) [8];
      !(u:A->bool).
          (CARD:(A->bool)->num) (u:A->bool) =
          (CARD:(A->bool)->num) (t:A->bool) + 1
          ==> (FINITE:(A->bool)->bool) (u:A->bool)
          ==> (u:A->bool) SUBSET (s:A->bool)
          ==> (F:bool) [9]
      proof
        let u be A->bool;
        assume (CARD:(A->bool)->num) (u:A->bool) =
               (CARD:(A->bool)->num) (t:A->bool) + 1 [10];
        assume (FINITE:(A->bool)->bool) (u:A->bool) [11];
        assume (u:A->bool) SUBSET (s:A->bool) [12];
        (matroid_independent:(A)matroid->(A->bool)->bool)
        (m:(A)matroid)
        (u:A->bool) [13]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [MATROID_INDEPENDENT_MONO]),6,5,4,3,8,12,11,10;
        (u:A->bool) SUBSET
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (t:A->bool) [14]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),6,5,4,3,8,12,11,10;
        ~(?(t':A->bool).
              (t':A->bool) SUBSET (t:A->bool) /\
              ((FINITE:(A->bool)->bool) (t':A->bool) /\
               (CARD:(A->bool)->num) (t':A->bool) =
               (CARD:(A->bool)->num) (t:A->bool) + 1) /\
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              ((t:A->bool) DIFF (t':A->bool) UNION (u:A->bool)) =
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (t:A->bool)) [15] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [FINITE_SUBSET;
  CARD_SUBSET;
  ARITH_RULE (parse_term "m <= n ==> ~(n + 1 = m)")]),6,5,4,3,8,12,11,10;
        ((matroid_independent:(A)matroid->(A->bool)->bool)
         (m:(A)matroid)
         (u:A->bool) /\
         (u:A->bool) SUBSET
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (t:A->bool)) /\
        ~(?(t':A->bool).
              (t':A->bool) SUBSET (t:A->bool) /\
              ((FINITE:(A->bool)->bool) (t':A->bool) /\
               (CARD:(A->bool)->num) (t':A->bool) =
               (CARD:(A->bool)->num) (t:A->bool) + 1) /\
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              ((t:A->bool) DIFF (t':A->bool) UNION (u:A->bool)) =
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (t:A->bool)) [16]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),6,5,4,3,8,12,11,10,13,14,15;
        ((t:A->bool) SUBSET
         (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
         (FINITE:(A->bool)->bool) (u:A->bool) /\
         (matroid_independent:(A)matroid->(A->bool)->bool)
         (m:(A)matroid)
         (u:A->bool) /\
         (u:A->bool) SUBSET
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (t:A->bool)
         ==> (?(t':A->bool).
                  (t':A->bool) SUBSET (t:A->bool) /\
                  (t':A->bool) HAS_SIZE
                  (CARD:(A->bool)->num) (u:A->bool) /\
                  (matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                  ((t:A->bool) DIFF (t':A->bool) UNION (u:A->bool)) =
                  (matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                  (t:A->bool)))
        ==> (F:bool) [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [NOT_IMP; HAS_SIZE]),6,5,4,3,8,12,11,10,16;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "m:A matroid";
     parse_term "u:A->bool";
     parse_term "t:A->bool"] MATROID_STEINITZ_EXCHANGE)),6,5,4,3,8,12,11,10,17;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o)
     ((o) (X_CHOOSE_THEN (parse_term "u:A->bool") STRIP_ASSUME_TAC)
        (REWRITE_RULE [HAS_SIZE])) (MATCH_MP CHOOSE_SUBSET_STRONG))),6,5,4,3,8,9;
    ~((FINITE:(A->bool)->bool) (s:A->bool)
      ==> (CARD:(A->bool)->num) (t:A->bool) + 1 <=
          (CARD:(A->bool)->num) (s:A->bool)) [18]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_TAC),6,5,4,3,7;
    ~((FINITE:(A->bool)->bool) (s:A->bool)
      ==> ~((CARD:(A->bool)->num) (s:A->bool) <=
            (CARD:(A->bool)->num) (t:A->bool))) [19]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "~(a <= b) <=> b + 1 <= a")]),6,5,4,3,18;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "p /\\ q <=> ~(p ==> ~q)")]),6,5,4,3,19;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

let MATROID_EQ_SPANS_FINITE = Miz3_inline.prove
 (`!(m:A matroid) s t.
        matroid_independent m s /\ matroid_independent m t /\
        matroid_span m s = matroid_span m t
        ==> (FINITE s <=> FINITE t)`,
  ("@binding:Library/matroids.ml:652:4:MATROID_EQ_SPANS_FINITE:0", {miz|!(m:(A)matroid) (s:A->bool) (t:A->bool).
    (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool) /\
    (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (t:A->bool) /\
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (s:A->bool) =
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (t:A->bool)
    ==> (FINITE:(A->bool)->bool) (s:A->bool) =
        (FINITE:(A->bool)->bool) (t:A->bool) [1] by MESON_TAC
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
  ("@binding:Library/matroids.ml:660:4:MATROID_EQ_SPANS_SIZE:0", {miz|!(m:(A)matroid) (s:A->bool) (t:A->bool) (n:num).
    (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool) /\
    (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (t:A->bool) /\
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (s:A->bool) =
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (t:A->bool)
    ==> ((s:A->bool) HAS_SIZE (n:num)) = ((t:A->bool) HAS_SIZE (n:num)) [1]
proof
  !(m:(A)matroid) (s:A->bool) (t:A->bool) (n:num).
      (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (s:A->bool) /\
      (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (t:A->bool) /\
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      (s:A->bool) =
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      (t:A->bool)
      ==> ((FINITE:(A->bool)->bool) (s:A->bool) /\
           (CARD:(A->bool)->num) (s:A->bool) = (n:num)) =
          ((FINITE:(A->bool)->bool) (t:A->bool) /\
           (CARD:(A->bool)->num) (t:A->bool) = (n:num)) [2] by MESON_TAC
  [SUBSET_MATROID_SPAN;
  SUBSET_REFL;
  matroid_independent;
  MATROID_INDEPENDENT_CARD_LE_SPAN_FINITE;
  LE_ANTISYM];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [HAS_SIZE]),2;
|miz}));;

let MATROID_BASES_FINITE = Miz3_inline.prove
 (`!(m:A matroid) s t.
        matroid_basis m s /\ matroid_basis m t ==> (FINITE s <=> FINITE t)`,
  ("@binding:Library/matroids.ml:669:4:MATROID_BASES_FINITE:0", {miz|!(m:(A)matroid) (s:A->bool) (t:A->bool).
    (matroid_basis:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool) /\
    (matroid_basis:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (t:A->bool)
    ==> (FINITE:(A->bool)->bool) (s:A->bool) =
        (FINITE:(A->bool)->bool) (t:A->bool) [1]
proof
  !(m:(A)matroid) (s:A->bool) (t:A->bool).
      (((s:A->bool) SUBSET
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (s:A->bool) =
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid)) /\
       (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
       (s:A->bool)) /\
      ((t:A->bool) SUBSET
       (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
       (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
       (t:A->bool) =
       (matroid_set:(A)matroid->A->bool) (m:(A)matroid)) /\
      (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (t:A->bool)
      ==> (FINITE:(A->bool)->bool) (s:A->bool) =
          (FINITE:(A->bool)->bool) (t:A->bool) [2]
    by MESON_TAC [MATROID_EQ_SPANS_FINITE];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [matroid_basis; matroid_spanning]),2;
|miz}));;

let MATROID_BASES_SIZE = Miz3_inline.prove
 (`!(m:A matroid) s t n.
        matroid_basis m s /\ matroid_basis m t
        ==> (s HAS_SIZE n <=> t HAS_SIZE n)`,
  ("@binding:Library/matroids.ml:675:4:MATROID_BASES_SIZE:0", {miz|!(m:(A)matroid) (s:A->bool) (t:A->bool) (n:num).
    (matroid_basis:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool) /\
    (matroid_basis:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (t:A->bool)
    ==> ((s:A->bool) HAS_SIZE (n:num)) = ((t:A->bool) HAS_SIZE (n:num)) [1]
proof
  !(m:(A)matroid) (s:A->bool) (t:A->bool) (n:num).
      (((s:A->bool) SUBSET
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (s:A->bool) =
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid)) /\
       (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
       (s:A->bool)) /\
      ((t:A->bool) SUBSET
       (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
       (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
       (t:A->bool) =
       (matroid_set:(A)matroid->A->bool) (m:(A)matroid)) /\
      (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (t:A->bool)
      ==> ((s:A->bool) HAS_SIZE (n:num)) =
          ((t:A->bool) HAS_SIZE (n:num)) [2]
    by MESON_TAC [MATROID_EQ_SPANS_SIZE];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [matroid_basis; matroid_spanning]),2;
|miz}));;

let MATROID_INDEPENDENT_CARD_LE_SPAN = Miz3_inline.prove
 (`!(m:A matroid) s t.
        t SUBSET matroid_set m /\
        matroid_independent m s /\ s SUBSET matroid_span m t
        ==> s <=_c t`,
  ("@binding:Library/matroids.ml:682:4:MATROID_INDEPENDENT_CARD_LE_SPAN:0", {miz|!(m:(A)matroid) (s:A->bool) (t:A->bool).
    (t:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool) /\
    (s:A->bool) SUBSET
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (t:A->bool)
    ==> (s:A->bool) <=_c (t:A->bool) [1]
proof
  !(m:(A)matroid) (s:A->bool) (t:A->bool).
      (s:A->bool) SUBSET
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      (t:A->bool)
      ==> (matroid_independent:(A)matroid->(A->bool)->bool)
          (m:(A)matroid)
          (s:A->bool)
      ==> (t:A->bool) SUBSET
          (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
      ==> (s:A->bool) <=_c (t:A->bool) [2]
  proof
    let m be (A)matroid;
    let s t be A->bool;
    assume (s:A->bool) SUBSET
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (t:A->bool) [3];
    assume (matroid_independent:(A)matroid->(A->bool)->bool)
           (m:(A)matroid)
           (s:A->bool) [4];
    assume (t:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [5];
    (FINITE:(A->bool)->bool) (t:A->bool)
    ==> (s:A->bool) <=_c (t:A->bool) [6]
    proof
      assume (FINITE:(A->bool)->bool) (t:A->bool) [7];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [MATROID_INDEPENDENT_CARD_LE_SPAN_FINITE; CARD_LE_CARD]),5,4,3,7;
    ~(FINITE:(A->bool)->bool) (t:A->bool)
    ==> (s:A->bool) <=_c (t:A->bool) [8]
    proof
      assume ~(FINITE:(A->bool)->bool) (t:A->bool) [9];
      (INFINITE:(A->bool)->bool) (t:A->bool)
      ==> (s:A->bool) <=_c (t:A->bool) [10]
      proof
        assume (INFINITE:(A->bool)->bool) (t:A->bool) [11];
        !(b:A->bool).
            (s:A->bool) SUBSET (b:A->bool) /\
            (b:A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
            (matroid_independent:(A)matroid->(A->bool)->bool)
            (m:(A)matroid)
            (b:A->bool) /\
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (b:A->bool) =
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (t:A->bool)
            ==> (s:A->bool) <=_c (t:A->bool) [12]
        proof
          let b be A->bool;
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool) =
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (t:A->bool)
          ==> (matroid_independent:(A)matroid->(A->bool)->bool)
              (m:(A)matroid)
              (b:A->bool)
          ==> (b:A->bool) SUBSET (s:A->bool) UNION (t:A->bool)
          ==> (s:A->bool) SUBSET (b:A->bool)
          ==> (s:A->bool) <=_c (t:A->bool) [13]
          proof
            assume (matroid_span:(A)matroid->(A->bool)->A->bool)
                   (m:(A)matroid)
                   (b:A->bool) =
                   (matroid_span:(A)matroid->(A->bool)->A->bool)
                   (m:(A)matroid)
                   (t:A->bool) [14];
            assume (matroid_independent:(A)matroid->(A->bool)->bool)
                   (m:(A)matroid)
                   (b:A->bool) [15];
            assume (b:A->bool) SUBSET (s:A->bool) UNION (t:A->bool) [16];
            assume (s:A->bool) SUBSET (b:A->bool) [17];
            ?(m:(A)matroid).
                (matroid_independent:(A)matroid->(A->bool)->bool)
                (m:(A)matroid)
                (b:A->bool) /\
                (INFINITE:(A->bool)->bool) (t:A->bool) /\
                (t:A->bool) SUBSET
                (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                (t:A->bool) =
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                (b:A->bool) [18]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),5,4,3,11,17,16,15,14;
            (b:A->bool) <=_c (t:A->bool) [19]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"!(m:A matroid) s t.\\n          matroid_independent m s /\\\\\\n          INFINITE t /\\\\ t SUBSET matroid_set m /\\\\\\n          matroid_span m t = matroid_span m s\\n          ==> s <=_c t\"),\n      (thenl_\n         (then_\n            (thenl_\n               (then_\n                  (then_\n                     (then_\n                        (then_\n                           (then_\n                              (thenl_\n                                 (then_ (REPEAT STRIP_TAC)\n                                    (SUBGOAL_THEN\n                                       (parse_term\n                                          \"!x:A. x IN t\\n            ==> ?k. FINITE k /\\\\ k SUBSET s /\\\\ x IN matroid_span m k\")\n                                       MP_TAC))\n                                 [then_\n                                    (then_ (REPEAT STRIP_TAC)\n                                       (MATCH_MP_TAC MATROID_SPAN_FINITARY))\n                                    (ASM_MESON_TAC\n                                       [MATROID_SPAN_SUPERSET;\n                                       matroid_independent;\n                                       SUBSET]);\n                                 REWRITE_TAC\n                                   [RIGHT_IMP_EXISTS_THM; SKOLEM_THM]])\n                              (DISCH_THEN\n                                 (X_CHOOSE_TAC (parse_term \"k:A->A->bool\"))))\n                           (MP_TAC\n                              (ISPECL\n                                 [parse_term \"m:A matroid\";\n                                 parse_term\n                                   \"UNIONS {(k:A->A->bool) x | x IN t}\";\n                                 parse_term \"s:A->bool\"]\n                                 MATROID_SPAN_PSUBSET_INDEPENDENT)))\n                        (ASM_REWRITE_TAC []))\n                     (MATCH_MP_TAC\n                        (SET_RULE\n                           (parse_term\n                              \"t SUBSET s /\\\\ (t SUBSET s ==> s' SUBSET t' /\\\\ (s SUBSET t ==> P))\\n      ==> (t PSUBSET s ==> t' PSUBSET s') ==> P\"))))\n                  CONJ_TAC)\n               [then_ (REWRITE_TAC [UNIONS_SUBSET; FORALL_IN_GSPEC])\n                  (ASM_MESON_TAC [MATROID_SPAN_SUPERSET; SUBSET]);\n               STRIP_TAC]) CONJ_TAC)\n         [then_\n            (then_\n               (then_\n                  (then_\n                     (then_\n                        (then_\n                           (then_\n                              (then_\n                                 (then_\n                                    (then_\n                                       (thenl_\n                                          (then_\n                                             (then_\n                                                (FIRST_X_ASSUM\n                                                   ((o) SUBST1_TAC SYM))\n                                                (MATCH_MP_TAC\n                                                   MATROID_SPAN_MINIMAL))\n                                             CONJ_TAC)\n                                          [ASM SET_TAC [matroid_independent];\n                                          ALL_TAC]) (REWRITE_TAC [SUBSET]))\n                                    (X_GEN_TAC (parse_term \"x:A\"))) DISCH_TAC)\n                              (FIRST_X_ASSUM\n                                 ((o) MP_TAC (SPEC (parse_term \"x:A\")))))\n                           (ASM_REWRITE_TAC [])) STRIP_TAC)\n                     (FIRST_X_ASSUM\n                        ((o) MATCH_MP_TAC\n                           (MATCH_MP\n                              (SET_RULE\n                                 (parse_term\n                                    \"x IN t ==> t SUBSET s ==> x IN s\"))))))\n                  (MATCH_MP_TAC MATROID_SPAN_MONO))\n               (RULE_ASSUM_TAC (REWRITE_RULE [matroid_independent])))\n            (ASM SET_TAC []);\n         then_\n           (then_\n              (then_\n                 (then_ (DISCH_THEN ((o) MP_TAC (MATCH_MP CARD_LE_SUBSET)))\n                    (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] CARD_LE_TRANS)))\n                 (MATCH_MP_TAC CARD_LE_UNIONS))\n              (ASM_SIMP_TAC [SIMPLE_IMAGE; CARD_LE_IMAGE; FORALL_IN_IMAGE]))\n           (ASM_SIMP_TAC [CARD_LE_FINITE_INFINITE])])) in\nMATCH_MP_TAC lemma"),5,4,3,11,17,16,15,14,18;
            (s:A->bool) <=_c (b:A->bool) /\
            (b:A->bool) <=_c (t:A->bool) [20]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [CARD_LE_SUBSET]),5,4,3,11,17,16,15,14,19;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC CARD_LE_TRANS (parse_term "b:A->bool")),5,4,3,11,17,16,15,14,20;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),5,4,3,11,13;
        ((matroid_independent:(A)matroid->(A->bool)->bool)
         (m:(A)matroid)
         (s:A->bool) /\
         (t:A->bool) SUBSET
         (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
         (s:A->bool) SUBSET
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (t:A->bool)
         ==> (?(b:A->bool).
                  (s:A->bool) SUBSET (b:A->bool) /\
                  (b:A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
                  (matroid_independent:(A)matroid->(A->bool)->bool)
                  (m:(A)matroid)
                  (b:A->bool) /\
                  (matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                  (b:A->bool) =
                  (matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                  (t:A->bool)))
        ==> (s:A->bool) <=_c (t:A->bool) [21]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LEFT_IMP_EXISTS_THM]),5,4,3,11,12;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "m:A matroid";
     parse_term "s:A->bool";
     parse_term "t:A->bool"] MATROID_INTERMEDIATE_SPAN)),5,4,3,11,21;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [GSYM INFINITE])),5,4,3,9,10;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "FINITE(t:A->bool)")),5,4,3,6,8;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let MATROID_INDEPENDENT_CARD_LE_SPANNING = Miz3_inline.prove
 (`!(m:A matroid) s t.
        matroid_independent m s /\ matroid_spanning m t
        ==> s <=_c t`,
  ("@binding:Library/matroids.ml:739:4:MATROID_INDEPENDENT_CARD_LE_SPANNING:0", {miz|!(m:(A)matroid) (s:A->bool) (t:A->bool).
    (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool) /\
    (matroid_spanning:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (t:A->bool)
    ==> (s:A->bool) <=_c (t:A->bool) [1]
proof
  !(m:(A)matroid) (s:A->bool) (t:A->bool).
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      (t:A->bool) =
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
      ==> (t:A->bool) SUBSET
          (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
      ==> (matroid_independent:(A)matroid->(A->bool)->bool)
          (m:(A)matroid)
          (s:A->bool)
      ==> (s:A->bool) <=_c (t:A->bool) [2]
  proof
    let m be (A)matroid;
    let s t be A->bool;
    assume (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (t:A->bool) =
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [3];
    assume (t:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [4];
    assume (matroid_independent:(A)matroid->(A->bool)->bool)
           (m:(A)matroid)
           (s:A->bool) [5];
    ?(m:(A)matroid).
        (t:A->bool) SUBSET
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
        (matroid_independent:(A)matroid->(A->bool)->bool)
        (m:(A)matroid)
        (s:A->bool) /\
        (s:A->bool) SUBSET
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (t:A->bool) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [matroid_independent]),5,4,3;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC MATROID_INDEPENDENT_CARD_LE_SPAN),5,4,3,6;
  !(m:(A)matroid) (s:A->bool) (t:A->bool).
      (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (s:A->bool) /\
      (t:A->bool) SUBSET
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      (t:A->bool) =
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
      ==> (s:A->bool) <=_c (t:A->bool) [7]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [matroid_spanning]),7;
|miz}));;

let MATROID_EQ_SPANS_CARD_EQ = Miz3_inline.prove
 (`!(m:A matroid) s t.
        matroid_independent m s /\ matroid_independent m t /\
        matroid_span m s = matroid_span m t
        ==> s =_c t`,
  ("@binding:Library/matroids.ml:747:4:MATROID_EQ_SPANS_CARD_EQ:0", {miz|!(m:(A)matroid) (s:A->bool) (t:A->bool).
    (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool) /\
    (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (t:A->bool) /\
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (s:A->bool) =
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (t:A->bool)
    ==> (s:A->bool) =_c (t:A->bool) [1]
proof
  let m be (A)matroid;
  !(s:A->bool) (t:A->bool).
      (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (s:A->bool) /\
      (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (t:A->bool) /\
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      (s:A->bool) =
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      (t:A->bool)
      ==> (s:A->bool) <=_c (t:A->bool) /\ (t:A->bool) <=_c (s:A->bool) [2] by MESON_TAC
  [MATROID_INDEPENDENT_CARD_LE_SPAN;
  matroid_independent;
  MATROID_SPAN_SUPERSET];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM CARD_LE_ANTISYM]),2;
|miz}));;

let MATROID_BASES_CARD_EQ = Miz3_inline.prove
 (`!(m:A matroid) s t.
        matroid_basis m s /\ matroid_basis m t ==> s =_c t`,
  ("@binding:Library/matroids.ml:756:4:MATROID_BASES_CARD_EQ:0", {miz|!(m:(A)matroid) (s:A->bool) (t:A->bool).
    (matroid_basis:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool) /\
    (matroid_basis:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (t:A->bool)
    ==> (s:A->bool) =_c (t:A->bool) [1]
proof
  !(m:(A)matroid) (s:A->bool) (t:A->bool).
      (((s:A->bool) SUBSET
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (s:A->bool) =
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid)) /\
       (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
       (s:A->bool)) /\
      ((t:A->bool) SUBSET
       (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
       (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
       (t:A->bool) =
       (matroid_set:(A)matroid->A->bool) (m:(A)matroid)) /\
      (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (t:A->bool)
      ==> (s:A->bool) =_c (t:A->bool) [2]
    by MESON_TAC [MATROID_EQ_SPANS_CARD_EQ];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [matroid_basis; matroid_spanning]),2;
|miz}));;

let MATROID_INDEPENDENT_SPANNING_FINITE = Miz3_inline.prove
 (`!(m:A matroid) s t.
        matroid_independent m s /\ matroid_spanning m t /\ FINITE t
        ==> FINITE s`,
  ("@binding:Library/matroids.ml:762:4:MATROID_INDEPENDENT_SPANNING_FINITE:0", {miz|!(m:(A)matroid) (s:A->bool) (t:A->bool).
    (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool) /\
    (matroid_spanning:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (t:A->bool) /\
    (FINITE:(A->bool)->bool) (t:A->bool)
    ==> (FINITE:(A->bool)->bool) (s:A->bool) [1] by MESON_TAC [CARD_LE_FINITE; MATROID_INDEPENDENT_CARD_LE_SPANNING];
|miz}));;

let MATROID_DEPENDENT_FINITARY_MINIMAL = Miz3_inline.prove
 (`!(m:A matroid) s.
        matroid_dependent m s
        ==> ?t. FINITE t /\ t SUBSET s /\ matroid_dependent m t /\
                forall t'. t' PSUBSET t ==> matroid_independent m t'`,
  ("@binding:Library/matroids.ml:768:4:MATROID_DEPENDENT_FINITARY_MINIMAL:0", {miz|!(m:(A)matroid) (s:A->bool).
    (matroid_dependent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool)
    ==> (?(t:A->bool).
             (FINITE:(A->bool)->bool) (t:A->bool) /\
             (t:A->bool) SUBSET (s:A->bool) /\
             (matroid_dependent:(A)matroid->(A->bool)->bool)
             (m:(A)matroid)
             (t:A->bool) /\
             (!(t':A->bool).
                  (t':A->bool) PSUBSET (t:A->bool)
                  ==> (matroid_independent:(A)matroid->(A->bool)->bool)
                      (m:(A)matroid)
                      (t':A->bool))) [1]
proof
  !(s:A->bool) (m:(A)matroid).
      (matroid_dependent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (s:A->bool)
      ==> (?(t:A->bool).
               (FINITE:(A->bool)->bool) (t:A->bool) /\
               (t:A->bool) SUBSET (s:A->bool) /\
               (matroid_dependent:(A)matroid->(A->bool)->bool)
               (m:(A)matroid)
               (t:A->bool) /\
               (!(t':A->bool).
                    (t':A->bool) PSUBSET (t:A->bool)
                    ==> (matroid_independent:(A)matroid->(A->bool)->bool)
                        (m:(A)matroid)
                        (t':A->bool))) [2]
  proof
    let s be A->bool;
    let m be (A)matroid;
    assume (matroid_dependent:(A)matroid->(A->bool)->bool)
           (m:(A)matroid)
           (s:A->bool) [3];
    !(u:A->bool).
        (matroid_dependent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
        (u:A->bool)
        ==> (u:A->bool) SUBSET (s:A->bool)
        ==> (FINITE:(A->bool)->bool) (u:A->bool)
        ==> (s:A->bool) SUBSET
            (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
        ==> (?(t:A->bool).
                 (FINITE:(A->bool)->bool) (t:A->bool) /\
                 (t:A->bool) SUBSET (s:A->bool) /\
                 (matroid_dependent:(A)matroid->(A->bool)->bool)
                 (m:(A)matroid)
                 (t:A->bool) /\
                 (!(t':A->bool).
                      (t':A->bool) PSUBSET (t:A->bool)
                      ==> (matroid_independent:(A)matroid->(A->bool)->bool)
                          (m:(A)matroid)
                          (t':A->bool))) [4]
    proof
      let u be A->bool;
      assume (matroid_dependent:(A)matroid->(A->bool)->bool)
             (m:(A)matroid)
             (u:A->bool) [5];
      assume (u:A->bool) SUBSET (s:A->bool) [6];
      assume (FINITE:(A->bool)->bool) (u:A->bool) [7];
      assume (s:A->bool) SUBSET
             (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [8];
      ?(x:A->bool).
          (x:A->bool) SUBSET (u:A->bool) /\
          (matroid_dependent:(A)matroid->(A->bool)->bool)
          (m:(A)matroid)
          (x:A->bool) [9]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [SUBSET_REFL]),3,8,7,6,5;
      !(t:A->bool).
          ((t:A->bool) SUBSET (u:A->bool) /\
           (matroid_dependent:(A)matroid->(A->bool)->bool)
           (m:(A)matroid)
           (t:A->bool)) /\
          (!(y:A->bool).
               (y:A->bool) PSUBSET (t:A->bool) /\
               (t:A->bool) SUBSET (u:A->bool)
               ==> ~((y:A->bool) SUBSET (u:A->bool) /\
                     (matroid_dependent:(A)matroid->(A->bool)->bool)
                     (m:(A)matroid)
                     (y:A->bool)))
          ==> (FINITE:(A->bool)->bool) (t:A->bool) /\
              (t:A->bool) SUBSET (s:A->bool) /\
              (matroid_dependent:(A)matroid->(A->bool)->bool)
              (m:(A)matroid)
              (t:A->bool) /\
              (!(t':A->bool).
                   (t':A->bool) PSUBSET (t:A->bool)
                   ==> (matroid_independent:(A)matroid->(A->bool)->bool)
                       (m:(A)matroid)
                       (t':A->bool)) [10]
      proof
        let t be A->bool;
        (!(y:A->bool).
             (y:A->bool) PSUBSET (t:A->bool) /\
             (t:A->bool) SUBSET (u:A->bool)
             ==> ~((y:A->bool) SUBSET (u:A->bool) /\
                   (matroid_dependent:(A)matroid->(A->bool)->bool)
                   (m:(A)matroid)
                   (y:A->bool)))
        ==> (matroid_dependent:(A)matroid->(A->bool)->bool)
            (m:(A)matroid)
            (t:A->bool)
        ==> (t:A->bool) SUBSET (u:A->bool)
        ==> (FINITE:(A->bool)->bool) (t:A->bool) /\
            (t:A->bool) SUBSET (s:A->bool) /\
            (matroid_dependent:(A)matroid->(A->bool)->bool)
            (m:(A)matroid)
            (t:A->bool) /\
            (!(t':A->bool).
                 (t':A->bool) PSUBSET (t:A->bool)
                 ==> (matroid_independent:(A)matroid->(A->bool)->bool)
                     (m:(A)matroid)
                     (t':A->bool)) [11]
        proof
          assume !(y:A->bool).
                     (y:A->bool) PSUBSET (t:A->bool) /\
                     (t:A->bool) SUBSET (u:A->bool)
                     ==> ~((y:A->bool) SUBSET (u:A->bool) /\
                           (matroid_dependent:(A)matroid->(A->bool)->bool)
                           (m:(A)matroid)
                           (y:A->bool)) [12];
          assume (matroid_dependent:(A)matroid->(A->bool)->bool)
                 (m:(A)matroid)
                 (t:A->bool) [13];
          assume (t:A->bool) SUBSET (u:A->bool) [14];
          !(v:A->bool).
              (v:A->bool) PSUBSET (t:A->bool)
              ==> (matroid_independent:(A)matroid->(A->bool)->bool)
                  (m:(A)matroid)
                  (v:A->bool) [15]
          proof
            let v be A->bool;
            (v:A->bool) PSUBSET (t:A->bool)
            ==> (matroid_independent:(A)matroid->(A->bool)->bool)
                (m:(A)matroid)
                (v:A->bool) [16]
            proof
              assume (v:A->bool) PSUBSET (t:A->bool) [17];
              ((v:A->bool) PSUBSET (t:A->bool) /\
               (t:A->bool) SUBSET (u:A->bool)
               ==> ~((v:A->bool) SUBSET (u:A->bool) /\
                     (v:A->bool) SUBSET
                     (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
                     ~(matroid_independent:(A)matroid->(A->bool)->bool)
                      (m:(A)matroid)
                      (v:A->bool)))
              ==> (matroid_independent:(A)matroid->(A->bool)->bool)
                  (m:(A)matroid)
                  (v:A->bool) [18]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),3,8,7,6,5,14,13,17;
              ((v:A->bool) PSUBSET (t:A->bool) /\
               (t:A->bool) SUBSET (u:A->bool)
               ==> ~((v:A->bool) SUBSET (u:A->bool) /\
                     (matroid_dependent:(A)matroid->(A->bool)->bool)
                     (m:(A)matroid)
                     (v:A->bool)))
              ==> (matroid_independent:(A)matroid->(A->bool)->bool)
                  (m:(A)matroid)
                  (v:A->bool) [19]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [matroid_dependent]),3,8,7,6,5,14,13,17,18;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "v:A->bool")))),3,8,7,6,5,14,13,12,17,19;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),3,8,7,6,5,14,13,12,16;
          !(t':A->bool).
              (t':A->bool) PSUBSET (t:A->bool)
              ==> (matroid_independent:(A)matroid->(A->bool)->bool)
                  (m:(A)matroid)
                  (t':A->bool) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "v:A->bool")),3,8,7,6,5,14,13,12,15;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (thenl_ CONJ_TAC [ASM_MESON_TAC [FINITE_SUBSET; SUBSET]; ALL_TAC])),3,8,7,6,5,14,13,12,20;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),3,8,7,6,5,11;
      (?(x:A->bool).
           ((x:A->bool) SUBSET (u:A->bool) /\
            (matroid_dependent:(A)matroid->(A->bool)->bool)
            (m:(A)matroid)
            (x:A->bool)) /\
           (!(y:A->bool).
                (y:A->bool) PSUBSET (x:A->bool) /\
                (x:A->bool) SUBSET (u:A->bool)
                ==> ~((y:A->bool) SUBSET (u:A->bool) /\
                      (matroid_dependent:(A)matroid->(A->bool)->bool)
                      (m:(A)matroid)
                      (y:A->bool))))
      ==> (?(t:A->bool).
               (FINITE:(A->bool)->bool) (t:A->bool) /\
               (t:A->bool) SUBSET (s:A->bool) /\
               (matroid_dependent:(A)matroid->(A->bool)->bool)
               (m:(A)matroid)
               (t:A->bool) /\
               (!(t':A->bool).
                    (t':A->bool) PSUBSET (t:A->bool)
                    ==> (matroid_independent:(A)matroid->(A->bool)->bool)
                        (m:(A)matroid)
                        (t':A->bool))) [21]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),3,8,7,6,5,10;
      ((?(x:A->bool).
            (x:A->bool) SUBSET (u:A->bool) /\
            (matroid_dependent:(A)matroid->(A->bool)->bool)
            (m:(A)matroid)
            (x:A->bool))
       ==> (?(x:A->bool).
                ((x:A->bool) SUBSET (u:A->bool) /\
                 (matroid_dependent:(A)matroid->(A->bool)->bool)
                 (m:(A)matroid)
                 (x:A->bool)) /\
                (!(y:A->bool).
                     (y:A->bool) PSUBSET (x:A->bool) /\
                     (x:A->bool) SUBSET (u:A->bool)
                     ==> ~((y:A->bool) SUBSET (u:A->bool) /\
                           (matroid_dependent:(A)matroid->(A->bool)->bool)
                           (m:(A)matroid)
                           (y:A->bool)))))
      ==> (?(t:A->bool).
               (FINITE:(A->bool)->bool) (t:A->bool) /\
               (t:A->bool) SUBSET (s:A->bool) /\
               (matroid_dependent:(A)matroid->(A->bool)->bool)
               (m:(A)matroid)
               (t:A->bool) /\
               (!(t':A->bool).
                    (t':A->bool) PSUBSET (t:A->bool)
                    ==> (matroid_independent:(A)matroid->(A->bool)->bool)
                        (m:(A)matroid)
                        (t':A->bool))) [22]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ANTS_TAC),3,8,7,6,5,9,21;
      ((?(x:A->bool).
            (\(s:A->bool).
                 (s:A->bool) SUBSET (u:A->bool) /\
                 (matroid_dependent:(A)matroid->(A->bool)->bool)
                 (m:(A)matroid)
                 (s:A->bool))
            (x:A->bool))
       ==> (?(x:A->bool).
                (\(s:A->bool).
                     (s:A->bool) SUBSET (u:A->bool) /\
                     (matroid_dependent:(A)matroid->(A->bool)->bool)
                     (m:(A)matroid)
                     (s:A->bool))
                (x:A->bool) /\
                (!(y:A->bool).
                     (y:A->bool) PSUBSET (x:A->bool) /\
                     (x:A->bool) SUBSET (u:A->bool)
                     ==> ~(\(s:A->bool).
                               (s:A->bool) SUBSET (u:A->bool) /\
                               (matroid_dependent:(A)matroid->(A->bool)->bool)
                               (m:(A)matroid)
                               (s:A->bool))
                          (y:A->bool))))
      ==> (?(t:A->bool).
               (FINITE:(A->bool)->bool) (t:A->bool) /\
               (t:A->bool) SUBSET (s:A->bool) /\
               (matroid_dependent:(A)matroid->(A->bool)->bool)
               (m:(A)matroid)
               (t:A->bool) /\
               (!(t':A->bool).
                    (t':A->bool) PSUBSET (t:A->bool)
                    ==> (matroid_independent:(A)matroid->(A->bool)->bool)
                        (m:(A)matroid)
                        (t':A->bool))) [23]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),3,8,7,6,5,22;
      (!(P:(A->bool)->bool).
           (?(x:A->bool). (P:(A->bool)->bool) (x:A->bool))
           ==> (?(x:A->bool).
                    (P:(A->bool)->bool) (x:A->bool) /\
                    (!(y:A->bool).
                         (y:A->bool) PSUBSET (x:A->bool) /\
                         (x:A->bool) SUBSET (u:A->bool)
                         ==> ~(P:(A->bool)->bool) (y:A->bool))))
      ==> (?(t:A->bool).
               (FINITE:(A->bool)->bool) (t:A->bool) /\
               (t:A->bool) SUBSET (s:A->bool) /\
               (matroid_dependent:(A)matroid->(A->bool)->bool)
               (m:(A)matroid)
               (t:A->bool) /\
               (!(t':A->bool).
                    (t':A->bool) PSUBSET (t:A->bool)
                    ==> (matroid_independent:(A)matroid->(A->bool)->bool)
                        (m:(A)matroid)
                        (t':A->bool))) [24]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (SPEC (parse_term "\\s:A->bool. s SUBSET u /\\ matroid_dependent m s")))),3,8,7,6,5,23;
      (WF:((A->bool)->(A->bool)->bool)->bool)
      (\(t1:A->bool) (t2:A->bool).
           (t1:A->bool) PSUBSET (t2:A->bool) /\
           (t2:A->bool) SUBSET (u:A->bool))
      ==> (?(t:A->bool).
               (FINITE:(A->bool)->bool) (t:A->bool) /\
               (t:A->bool) SUBSET (s:A->bool) /\
               (matroid_dependent:(A)matroid->(A->bool)->bool)
               (m:(A)matroid)
               (t:A->bool) /\
               (!(t':A->bool).
                    (t':A->bool) PSUBSET (t:A->bool)
                    ==> (matroid_independent:(A)matroid->(A->bool)->bool)
                        (m:(A)matroid)
                        (t':A->bool))) [25]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [WF]),3,8,7,6,5,24;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP WF_PSUBSET))),3,8,7,6,5,25;
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (?(t:A->bool).
         (FINITE:(A->bool)->bool) (t:A->bool) /\
         (t:A->bool) SUBSET (s:A->bool) /\
         (matroid_dependent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
         (t:A->bool))
    ==> (?(t:A->bool).
             (FINITE:(A->bool)->bool) (t:A->bool) /\
             (t:A->bool) SUBSET (s:A->bool) /\
             (matroid_dependent:(A)matroid->(A->bool)->bool)
             (m:(A)matroid)
             (t:A->bool) /\
             (!(t':A->bool).
                  (t':A->bool) PSUBSET (t:A->bool)
                  ==> (matroid_independent:(A)matroid->(A->bool)->bool)
                      (m:(A)matroid)
                      (t':A->bool))) [26] by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN (parse_term "u:A->bool") STRIP_ASSUME_TAC))),3,4;
    (matroid_dependent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool) =
    ((s:A->bool) SUBSET
     (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
     (?(t:A->bool).
          (FINITE:(A->bool)->bool) (t:A->bool) /\
          (t:A->bool) SUBSET (s:A->bool) /\
          (matroid_dependent:(A)matroid->(A->bool)->bool)
          (m:(A)matroid)
          (t:A->bool)))
    ==> (?(t:A->bool).
             (FINITE:(A->bool)->bool) (t:A->bool) /\
             (t:A->bool) SUBSET (s:A->bool) /\
             (matroid_dependent:(A)matroid->(A->bool)->bool)
             (m:(A)matroid)
             (t:A->bool) /\
             (!(t':A->bool).
                  (t':A->bool) PSUBSET (t:A->bool)
                  ==> (matroid_independent:(A)matroid->(A->bool)->bool)
                      (m:(A)matroid)
                      (t':A->bool))) [27]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,26;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (ISPECL [parse_term "m:A matroid"; parse_term "s:A->bool"]
     MATROID_DEPENDENT_FINITARY)),3,27;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let MATROID_MINIMALLY_DEPENDENT = Miz3_inline.prove
 (`!(m:A matroid) s.
        (!t. t PSUBSET s ==> matroid_independent m t)
        ==> (matroid_dependent m s <=>
             ~(s = {}) /\ s SUBSET matroid_set m /\
             !a. a IN s ==> a IN matroid_span m (s DELETE a))`,
  ("@binding:Library/matroids.ml:788:4:MATROID_MINIMALLY_DEPENDENT:0", {miz|!(m:(A)matroid) (s:A->bool).
    (!(t:A->bool).
         (t:A->bool) PSUBSET (s:A->bool)
         ==> (matroid_independent:(A)matroid->(A->bool)->bool)
             (m:(A)matroid)
             (t:A->bool))
    ==> (matroid_dependent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
        (s:A->bool) =
        (~((s:A->bool) = {}) /\
         (s:A->bool) SUBSET
         (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
         (!(a:A).
              (a:A) IN (s:A->bool)
              ==> (a:A) IN
                  (matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                  ((s:A->bool) DELETE (a:A)))) [1]
proof
  let m be (A)matroid;
  let s be A->bool;
  assume !(t:A->bool).
             (t:A->bool) PSUBSET (s:A->bool)
             ==> (matroid_independent:(A)matroid->(A->bool)->bool)
                 (m:(A)matroid)
                 (t:A->bool) [2];
  (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
  ==> ((s:A->bool) SUBSET
       (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
       (?(x:A).
            (x:A) IN (s:A->bool) /\
            (x:A) IN
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            ((s:A->bool) DELETE (x:A)))) =
      (~((s:A->bool) = {}) /\
       (s:A->bool) SUBSET
       (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
       (!(a:A).
            (a:A) IN (s:A->bool)
            ==> (a:A) IN
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                ((s:A->bool) DELETE (a:A)))) [3]
  proof
    assume (s:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [4];
    (s:A->bool) = {}
    ==> (?(x:A).
             (x:A) IN (s:A->bool) /\
             (x:A) IN
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             ((s:A->bool) DELETE (x:A))) =
        (~((s:A->bool) = {}) /\
         (!(a:A).
              (a:A) IN (s:A->bool)
              ==> (a:A) IN
                  (matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                  ((s:A->bool) DELETE (a:A)))) [5]
    proof
      assume (s:A->bool) = {} [6];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [NOT_IN_EMPTY]),2,4,6;
    ~((s:A->bool) = {})
    ==> (?(x:A).
             (x:A) IN (s:A->bool) /\
             (x:A) IN
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             ((s:A->bool) DELETE (x:A))) =
        (~((s:A->bool) = {}) /\
         (!(a:A).
              (a:A) IN (s:A->bool)
              ==> (a:A) IN
                  (matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                  ((s:A->bool) DELETE (a:A)))) [7]
    proof
      assume ~((s:A->bool) = {}) [8];
      !(b:A).
          (b:A) IN
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          ((s:A->bool) DELETE (b:A))
          ==> (b:A) IN (s:A->bool)
          ==> (!(a:A).
                   (a:A) IN (s:A->bool)
                   ==> (a:A) IN
                       (matroid_span:(A)matroid->(A->bool)->A->bool)
                       (m:(A)matroid)
                       ((s:A->bool) DELETE (a:A))) [9]
      proof
        let b be A;
        assume (b:A) IN
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               ((s:A->bool) DELETE (b:A)) [10];
        assume (b:A) IN (s:A->bool) [11];
        !(a:A).
            (a:A) IN (s:A->bool)
            ==> (a:A) IN
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                ((s:A->bool) DELETE (a:A)) [12]
        proof
          let a be A;
          (a:A) IN (s:A->bool)
          ==> (a:A) IN
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              ((s:A->bool) DELETE (a:A)) [13]
          proof
            assume (a:A) IN (s:A->bool) [14];
            (a:A) = (b:A)
            ==> (a:A) IN
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                ((s:A->bool) DELETE (a:A)) [15]
            proof
              assume (a:A) = (b:A) [16];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),2,4,8,11,10,14,16;
            ~((a:A) = (b:A))
            ==> (a:A) IN
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                ((s:A->bool) DELETE (a:A)) [17]
            proof
              assume ~((a:A) = (b:A)) [18];
              ~((b:A) IN
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                ((s:A->bool) DIFF {(a:A), (b:A)}))
              ==> ((s:A->bool) DIFF {(a:A), (b:A)} SUBSET
                   (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
                   (a:A) IN
                   (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
                   ~((b:A) IN
                     (matroid_span:(A)matroid->(A->bool)->A->bool)
                     (m:(A)matroid)
                     ((s:A->bool) DIFF {(a:A), (b:A)}))
                   ==> (a:A) IN
                       (matroid_span:(A)matroid->(A->bool)->A->bool)
                       (m:(A)matroid)
                       ((s:A->bool) DELETE (a:A)))
              ==> (a:A) IN
                  (matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                  ((s:A->bool) DELETE (a:A)) [19]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM SET_TAC []),4,8,11,10,14,18;
              ~((b:A) IN
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                ((s:A->bool) DELETE (a:A) DELETE (b:A)))
              ==> ((s:A->bool) DIFF {(a:A), (b:A)} SUBSET
                   (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
                   (a:A) IN
                   (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
                   ~((b:A) IN
                     (matroid_span:(A)matroid->(A->bool)->A->bool)
                     (m:(A)matroid)
                     ((s:A->bool) DIFF {(a:A), (b:A)}))
                   ==> (a:A) IN
                       (matroid_span:(A)matroid->(A->bool)->A->bool)
                       (m:(A)matroid)
                       ((s:A->bool) DELETE (a:A)))
              ==> (a:A) IN
                  (matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                  ((s:A->bool) DELETE (a:A)) [20]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SET_RULE (parse_term "s DELETE a DELETE b = s DIFF {a,b}")]),4,8,11,10,14,18,19;
              ((b:A) IN (s:A->bool) DELETE (a:A)
               ==> ~((b:A) IN
                     (matroid_span:(A)matroid->(A->bool)->A->bool)
                     (m:(A)matroid)
                     ((s:A->bool) DELETE (a:A) DELETE (b:A))))
              ==> ((s:A->bool) DIFF {(a:A), (b:A)} SUBSET
                   (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
                   (a:A) IN
                   (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
                   (b:A) IN
                   (matroid_span:(A)matroid->(A->bool)->A->bool)
                   (m:(A)matroid)
                   ((a:A) INSERT ((s:A->bool) DIFF {(a:A), (b:A)})) /\
                   ~((b:A) IN
                     (matroid_span:(A)matroid->(A->bool)->A->bool)
                     (m:(A)matroid)
                     ((s:A->bool) DIFF {(a:A), (b:A)}))
                   ==> (a:A) IN
                       (matroid_span:(A)matroid->(A->bool)->A->bool)
                       (m:(A)matroid)
                       ((b:A) INSERT ((s:A->bool) DIFF {(a:A), (b:A)})))
              ==> (a:A) IN
                  (matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                  ((s:A->bool) DELETE (a:A)) [21]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [IN_DELETE;
  SET_RULE
    (parse_term
       "a IN s /\\ b IN s /\\ ~(a = b)\n    ==> a INSERT (s DIFF {a, b}) = s DELETE b /\\\n        b INSERT  (s DIFF {a, b}) = s DELETE a")]),4,8,11,10,14,18,20;
              (s:A->bool) DELETE (a:A) SUBSET
              (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
              (!(x:A).
                   (x:A) IN (s:A->bool) DELETE (a:A)
                   ==> ~((x:A) IN
                         (matroid_span:(A)matroid->(A->bool)->A->bool)
                         (m:(A)matroid)
                         ((s:A->bool) DELETE (a:A) DELETE (x:A))))
              ==> ((s:A->bool) DIFF {(a:A), (b:A)} SUBSET
                   (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
                   (a:A) IN
                   (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
                   (b:A) IN
                   (matroid_span:(A)matroid->(A->bool)->A->bool)
                   (m:(A)matroid)
                   ((a:A) INSERT ((s:A->bool) DIFF {(a:A), (b:A)})) /\
                   ~((b:A) IN
                     (matroid_span:(A)matroid->(A->bool)->A->bool)
                     (m:(A)matroid)
                     ((s:A->bool) DIFF {(a:A), (b:A)}))
                   ==> (a:A) IN
                       (matroid_span:(A)matroid->(A->bool)->A->bool)
                       (m:(A)matroid)
                       ((b:A) INSERT ((s:A->bool) DIFF {(a:A), (b:A)})))
              ==> (a:A) IN
                  (matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                  ((s:A->bool) DELETE (a:A)) [22]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) ((o) MP_TAC (SPEC (parse_term "b:A"))) CONJUNCT2)),4,8,11,10,14,18,21;
              ((s:A->bool) DELETE (a:A) PSUBSET (s:A->bool)
               ==> (matroid_independent:(A)matroid->(A->bool)->bool)
                   (m:(A)matroid)
                   ((s:A->bool) DELETE (a:A)))
              ==> ((s:A->bool) DIFF {(a:A), (b:A)} SUBSET
                   (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
                   (a:A) IN
                   (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
                   (b:A) IN
                   (matroid_span:(A)matroid->(A->bool)->A->bool)
                   (m:(A)matroid)
                   ((a:A) INSERT ((s:A->bool) DIFF {(a:A), (b:A)})) /\
                   ~((b:A) IN
                     (matroid_span:(A)matroid->(A->bool)->A->bool)
                     (m:(A)matroid)
                     ((s:A->bool) DIFF {(a:A), (b:A)}))
                   ==> (a:A) IN
                       (matroid_span:(A)matroid->(A->bool)->A->bool)
                       (m:(A)matroid)
                       ((b:A) INSERT ((s:A->bool) DIFF {(a:A), (b:A)})))
              ==> (a:A) IN
                  (matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                  ((s:A->bool) DELETE (a:A)) [23]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [matroid_independent;
  SET_RULE (parse_term "s DELETE a PSUBSET s <=> a IN s")]),4,8,11,10,14,18,22;
              ((s:A->bool) DIFF {(a:A), (b:A)} SUBSET
               (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
               (a:A) IN
               (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
               (b:A) IN
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               ((a:A) INSERT ((s:A->bool) DIFF {(a:A), (b:A)})) /\
               ~((b:A) IN
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 ((s:A->bool) DIFF {(a:A), (b:A)}))
               ==> (a:A) IN
                   (matroid_span:(A)matroid->(A->bool)->A->bool)
                   (m:(A)matroid)
                   ((b:A) INSERT ((s:A->bool) DIFF {(a:A), (b:A)})))
              ==> (a:A) IN
                  (matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                  ((s:A->bool) DELETE (a:A)) [24]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "s DELETE (a:A)")))),2,4,8,11,10,14,18,23;
              (a:A) IN
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              ((s:A->bool) DELETE (a:A)) [25] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "m:A matroid";
     parse_term "s DIFF {a:A,b}";
     parse_term "a:A";
     parse_term "b:A"] MATROID_SPAN_EXCHANGE)),2,4,8,11,10,14,18,24;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),2,4,8,11,10,14,18,25;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "a:A = b")),2,4,8,11,10,14,15,17;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_TAC),2,4,8,11,10,13;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "a:A")),2,4,8,11,10,12;
      (?(x:A).
           (x:A) IN (s:A->bool) /\
           (x:A) IN
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           ((s:A->bool) DELETE (x:A)))
      ==> (!(a:A).
               (a:A) IN (s:A->bool)
               ==> (a:A) IN
                   (matroid_span:(A)matroid->(A->bool)->A->bool)
                   (m:(A)matroid)
                   ((s:A->bool) DELETE (a:A))) [26]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "b:A") STRIP_ASSUME_TAC)),2,4,8,9;
      (!(a:A).
           (a:A) IN (s:A->bool)
           ==> (a:A) IN
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               ((s:A->bool) DELETE (a:A)))
      ==> (?(x:A).
               (x:A) IN (s:A->bool) /\
               (x:A) IN
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               ((s:A->bool) DELETE (x:A))) [27]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM SET_TAC []),2,4,8;
      (?(x:A).
           (x:A) IN (s:A->bool) /\
           (x:A) IN
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           ((s:A->bool) DELETE (x:A))) =
      (!(a:A).
           (a:A) IN (s:A->bool)
           ==> (a:A) IN
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               ((s:A->bool) DELETE (a:A))) [28]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (EQ_TAC),2,4,8,26,27;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [NOT_IN_EMPTY]),2,4,8,28;
    (?(x:A).
         (x:A) IN (s:A->bool) /\
         (x:A) IN
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         ((s:A->bool) DELETE (x:A))) =
    (~((s:A->bool) = {}) /\
     (!(a:A).
          (a:A) IN (s:A->bool)
          ==> (a:A) IN
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              ((s:A->bool) DELETE (a:A)))) [29]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "s:A->bool = {}")),2,4,5,7;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),2,4,29;
  ~((s:A->bool) SUBSET
    (matroid_set:(A)matroid->A->bool) (m:(A)matroid))
  ==> ((s:A->bool) SUBSET
       (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
       (?(x:A).
            (x:A) IN (s:A->bool) /\
            (x:A) IN
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            ((s:A->bool) DELETE (x:A)))) =
      (~((s:A->bool) = {}) /\
       (s:A->bool) SUBSET
       (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
       (!(a:A).
            (a:A) IN (s:A->bool)
            ==> (a:A) IN
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                ((s:A->bool) DELETE (a:A)))) [30]
  proof
    assume ~((s:A->bool) SUBSET
             (matroid_set:(A)matroid->A->bool) (m:(A)matroid)) [31];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),2,31;
  ((s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
   (?(x:A).
        (x:A) IN (s:A->bool) /\
        (x:A) IN
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        ((s:A->bool) DELETE (x:A)))) =
  (~((s:A->bool) = {}) /\
   (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
   (!(a:A).
        (a:A) IN (s:A->bool)
        ==> (a:A) IN
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            ((s:A->bool) DELETE (a:A)))) [32]
    by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "(s:A->bool) SUBSET matroid_set m")),2,3,30;
qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MATROID_DEPENDENT]),2,32;
|miz}));;

let MATROID_MINIMALLY_DEPENDENT_SUBSET = Miz3_inline.prove
 (`!(m:A matroid) s.
        matroid_dependent m s
        ==> ?t. FINITE t /\ t SUBSET s /\
                matroid_dependent m t /\ ~(t = {}) /\
                !a. a IN t ==> a IN matroid_span m (t DELETE a)`,
  ("@binding:Library/matroids.ml:815:4:MATROID_MINIMALLY_DEPENDENT_SUBSET:0", {miz|!(m:(A)matroid) (s:A->bool).
    (matroid_dependent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool)
    ==> (?(t:A->bool).
             (FINITE:(A->bool)->bool) (t:A->bool) /\
             (t:A->bool) SUBSET (s:A->bool) /\
             (matroid_dependent:(A)matroid->(A->bool)->bool)
             (m:(A)matroid)
             (t:A->bool) /\
             ~((t:A->bool) = {}) /\
             (!(a:A).
                  (a:A) IN (t:A->bool)
                  ==> (a:A) IN
                      (matroid_span:(A)matroid->(A->bool)->A->bool)
                      (m:(A)matroid)
                      ((t:A->bool) DELETE (a:A)))) [1]
proof
  !(s:A->bool) (m:(A)matroid).
      (matroid_dependent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (s:A->bool)
      ==> (?(t:A->bool).
               (FINITE:(A->bool)->bool) (t:A->bool) /\
               (t:A->bool) SUBSET (s:A->bool) /\
               (matroid_dependent:(A)matroid->(A->bool)->bool)
               (m:(A)matroid)
               (t:A->bool) /\
               ~((t:A->bool) = {}) /\
               (!(a:A).
                    (a:A) IN (t:A->bool)
                    ==> (a:A) IN
                        (matroid_span:(A)matroid->(A->bool)->A->bool)
                        (m:(A)matroid)
                        ((t:A->bool) DELETE (a:A)))) [2]
  proof
    let s be A->bool;
    let m be (A)matroid;
    assume (matroid_dependent:(A)matroid->(A->bool)->bool)
           (m:(A)matroid)
           (s:A->bool) [3];
    (?(t:A->bool).
         (FINITE:(A->bool)->bool) (t:A->bool) /\
         (t:A->bool) SUBSET (s:A->bool) /\
         (matroid_dependent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
         (t:A->bool) /\
         (!(t':A->bool).
              (t':A->bool) PSUBSET (t:A->bool)
              ==> (matroid_independent:(A)matroid->(A->bool)->bool)
                  (m:(A)matroid)
                  (t':A->bool)))
    ==> (?(t:A->bool).
             (FINITE:(A->bool)->bool) (t:A->bool) /\
             (t:A->bool) SUBSET (s:A->bool) /\
             (matroid_dependent:(A)matroid->(A->bool)->bool)
             (m:(A)matroid)
             (t:A->bool) /\
             ~((t:A->bool) = {}) /\
             (!(a:A).
                  (a:A) IN (t:A->bool)
                  ==> (a:A) IN
                      (matroid_span:(A)matroid->(A->bool)->A->bool)
                      (m:(A)matroid)
                      ((t:A->bool) DELETE (a:A)))) [4]
      by MIZ3_HOL_CONTEXT [""] (MESON_TAC [MATROID_MINIMALLY_DEPENDENT]),3;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP MATROID_DEPENDENT_FINITARY_MINIMAL))),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Subspaces, i.e. sets closed under the matroid span operation.             *)
(* ------------------------------------------------------------------------- *)

let matroid_subspace = new_definition
 `matroid_subspace (m:A matroid) s <=>
        s SUBSET matroid_set m /\ matroid_span m s = s`;;

let MATROID_SUBSPACE_IMP_SUBSET = Miz3_inline.prove
 (`!(m:A matroid) s. matroid_subspace m s ==> s SUBSET matroid_set m`,
  ("@binding:Library/matroids.ml:833:4:MATROID_SUBSPACE_IMP_SUBSET:0", {miz|!(m:(A)matroid) (s:A->bool).
    (matroid_subspace:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool)
    ==> (s:A->bool) SUBSET
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [1] by SIMP_TAC [matroid_subspace];
|miz}));;

let MATROID_SUBSPACE_SET = Miz3_inline.prove
 (`!m:A matroid. matroid_subspace m (matroid_set m)`,
  ("@binding:Library/matroids.ml:837:4:MATROID_SUBSPACE_SET:0", {miz|!(m:(A)matroid).
    (matroid_subspace:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    ((matroid_set:(A)matroid->A->bool) (m:(A)matroid)) [1] by REWRITE_TAC [matroid_subspace; SUBSET_REFL; MATROID_SPAN_SET];
|miz}));;

let MATROID_SUBSPACE_SPAN = Miz3_inline.prove
 (`!(m:A matroid) s.
        s SUBSET matroid_set m
        ==> matroid_subspace m (matroid_span m s)`,
  ("@binding:Library/matroids.ml:841:4:MATROID_SUBSPACE_SPAN:0", {miz|!(m:(A)matroid) (s:A->bool).
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
    ==> (matroid_subspace:(A)matroid->(A->bool)->bool) (m:(A)matroid)
        ((matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (s:A->bool)) [1] by SIMP_TAC [matroid_subspace; MATROID_SPAN_SUBSET; MATROID_SPAN_SPAN];
|miz}));;

let MATROID_SUBSPACE = Miz3_inline.prove
 (`!(m:A matroid) s.
        matroid_subspace m s <=>
        s SUBSET matroid_set m /\ matroid_span m s SUBSET s`,
  ("@binding:Library/matroids.ml:847:4:MATROID_SUBSPACE:0", {miz|!(m:(A)matroid) (s:A->bool).
    (matroid_subspace:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool) =
    ((s:A->bool) SUBSET
     (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
     (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
     (s:A->bool) SUBSET
     (s:A->bool)) [1]
proof
  !(m:(A)matroid) (s:A->bool).
      ((s:A->bool) SUBSET
       (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
       (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
       (s:A->bool) SUBSET
       (s:A->bool) /\
       (s:A->bool) SUBSET
       (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
       (s:A->bool)) =
      ((s:A->bool) SUBSET
       (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
       (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
       (s:A->bool) SUBSET
       (s:A->bool)) [2] by MESON_TAC [MATROID_SPAN_SUPERSET];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [matroid_subspace; GSYM SUBSET_ANTISYM_EQ]),2;
|miz}));;

let MATROID_SUBSPACE_INTERS = Miz3_inline.prove
 (`!(m:A matroid) f.
        ~(f = {}) /\ (!s. s IN f ==> matroid_subspace m s)
        ==> matroid_subspace m (INTERS f)`,
  ("@binding:Library/matroids.ml:854:4:MATROID_SUBSPACE_INTERS:0", {miz|!(m:(A)matroid) (f:(A->bool)->bool).
    ~((f:(A->bool)->bool) = {}) /\
    (!(s:A->bool).
         (s:A->bool) IN (f:(A->bool)->bool)
         ==> (matroid_subspace:(A)matroid->(A->bool)->bool)
             (m:(A)matroid)
             (s:A->bool))
    ==> (matroid_subspace:(A)matroid->(A->bool)->bool) (m:(A)matroid)
        ((INTERS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool)) [1]
proof
  !(m:(A)matroid) (f:(A->bool)->bool).
      (!(s:A->bool).
           (s:A->bool) IN (f:(A->bool)->bool)
           ==> (matroid_subspace:(A)matroid->(A->bool)->bool)
               (m:(A)matroid)
               (s:A->bool))
      ==> ~((f:(A->bool)->bool) = {})
      ==> (matroid_subspace:(A)matroid->(A->bool)->bool) (m:(A)matroid)
          ((INTERS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool)) [2]
  proof
    let m be (A)matroid;
    let f be (A->bool)->bool;
    assume !(s:A->bool).
               (s:A->bool) IN (f:(A->bool)->bool)
               ==> (matroid_subspace:(A)matroid->(A->bool)->bool)
                   (m:(A)matroid)
                   (s:A->bool) [3];
    assume ~((f:(A->bool)->bool) = {}) [4];
    (!(s:A->bool).
         (s:A->bool) IN (f:(A->bool)->bool)
         ==> (s:A->bool) SUBSET
             (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s:A->bool) =
             (s:A->bool))
    ==> (INTERS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) SUBSET
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
        (!(t:A->bool).
             (t:A->bool) IN (f:(A->bool)->bool)
             ==> (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 ((INTERS:((A->bool)->bool)->A->bool)
                 (f:(A->bool)->bool)) SUBSET
                 (t:A->bool)) [5]
    proof
      assume !(s:A->bool).
                 (s:A->bool) IN (f:(A->bool)->bool)
                 ==> (s:A->bool) SUBSET
                     (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
                     (matroid_span:(A)matroid->(A->bool)->A->bool)
                     (m:(A)matroid)
                     (s:A->bool) =
                     (s:A->bool) [6];
      (INTERS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) SUBSET
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [7]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM SET_TAC []),4,6;
      !(s:A->bool).
          (s:A->bool) IN (f:(A->bool)->bool)
          ==> (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              ((INTERS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool)) SUBSET
              (s:A->bool) [8]
      proof
        let s be A->bool;
        (s:A->bool) IN (f:(A->bool)->bool)
        ==> (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            ((INTERS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool)) SUBSET
            (s:A->bool) [9]
        proof
          assume (s:A->bool) IN (f:(A->bool)->bool) [10];
          (s:A->bool) SUBSET
          (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
          ==> (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              ((INTERS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool)) SUBSET
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (s:A->bool) [11]
          proof
            assume (s:A->bool) SUBSET
                   (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [12];
            (INTERS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) SUBSET
            (s:A->bool) /\
            (s:A->bool) SUBSET
            (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [13]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM SET_TAC []),4,10,12;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC MATROID_SPAN_MONO),4,10,12,13;
          (s:A->bool) SUBSET
          (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (s:A->bool) =
          (s:A->bool)
          ==> (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              ((INTERS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool)) SUBSET
              (s:A->bool) [14]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ((o) SUBST1_TAC SYM))),4,10,11;
          ((s:A->bool) IN (f:(A->bool)->bool)
           ==> (s:A->bool) SUBSET
               (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (s:A->bool) =
               (s:A->bool))
          ==> (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              ((INTERS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool)) SUBSET
              (s:A->bool) [15]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,10,14;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "s:A->bool")))),4,6,10,15;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),4,6,9;
      !(t:A->bool).
          (t:A->bool) IN (f:(A->bool)->bool)
          ==> (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              ((INTERS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool)) SUBSET
              (t:A->bool) [16]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "s:A->bool")),4,6,8;
    qed by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,6,7,16;
    (INTERS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) SUBSET
    (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (!(t:A->bool).
         (t:A->bool) IN (f:(A->bool)->bool)
         ==> (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             ((INTERS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool)) SUBSET
             (t:A->bool)) [17]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [matroid_subspace])),4,3,5;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [MATROID_SUBSPACE; SUBSET_INTERS]),4,3,17;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let MATROID_SUBSPACE_INTER = Miz3_inline.prove
 (`!(m:A matroid) s t.
        matroid_subspace m s /\ matroid_subspace m t
        ==> matroid_subspace m (s INTER t)`,
  ("@binding:Library/matroids.ml:865:4:MATROID_SUBSPACE_INTER:0", {miz|!(m:(A)matroid) (s:A->bool) (t:A->bool).
    (matroid_subspace:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool) /\
    (matroid_subspace:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (t:A->bool)
    ==> (matroid_subspace:(A)matroid->(A->bool)->bool) (m:(A)matroid)
        ((s:A->bool) INTER (t:A->bool)) [1]
proof
  !(m:(A)matroid) (s:A->bool) (t:A->bool).
      (matroid_subspace:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (t:A->bool)
      ==> (matroid_subspace:(A)matroid->(A->bool)->bool) (m:(A)matroid)
          (s:A->bool)
      ==> (matroid_subspace:(A)matroid->(A->bool)->bool) (m:(A)matroid)
          ((s:A->bool) INTER (t:A->bool)) [2]
  proof
    let m be (A)matroid;
    let s t be A->bool;
    assume (matroid_subspace:(A)matroid->(A->bool)->bool)
           (m:(A)matroid)
           (t:A->bool) [3];
    assume (matroid_subspace:(A)matroid->(A->bool)->bool)
           (m:(A)matroid)
           (s:A->bool) [4];
    ~({(s:A->bool), (t:A->bool)} = {}) /\
    (!(s':A->bool).
         (s':A->bool) IN {(s:A->bool), (t:A->bool)}
         ==> (matroid_subspace:(A)matroid->(A->bool)->bool)
             (m:(A)matroid)
             (s':A->bool)) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM SET_TAC []),4,3;
    (matroid_subspace:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    ((INTERS:((A->bool)->bool)->A->bool) {(s:A->bool), (t:A->bool)}) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MATROID_SUBSPACE_INTERS),4,3,5;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM INTERS_2]),4,3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let MATROID_SPAN_INTER_SPANS = Miz3_inline.prove
 (`!(m:A matroid) s t.
        s SUBSET matroid_set m /\ t SUBSET matroid_set m
        ==> matroid_span m (matroid_span m s INTER matroid_span m t) =
            matroid_span m s INTER matroid_span m t`,
  ("@binding:Library/matroids.ml:872:4:MATROID_SPAN_INTER_SPANS:0", {miz|!(m:(A)matroid) (s:A->bool) (t:A->bool).
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (t:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
    ==> (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        ((matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (s:A->bool) INTER
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (t:A->bool)) =
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (s:A->bool) INTER
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (t:A->bool) [1] by MESON_TAC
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
  ("@binding:Library/matroids.ml:880:4:MATROID_SUBSPACE_CHAIN:0", {miz|!(m:(A)matroid) (c:(A->bool)->bool).
    ~((c:(A->bool)->bool) = {}) /\
    (!(s:A->bool).
         (s:A->bool) IN (c:(A->bool)->bool)
         ==> (matroid_subspace:(A)matroid->(A->bool)->bool)
             (m:(A)matroid)
             (s:A->bool)) /\
    (!(s:A->bool) (t:A->bool).
         (s:A->bool) IN (c:(A->bool)->bool) /\
         (t:A->bool) IN (c:(A->bool)->bool)
         ==> (s:A->bool) SUBSET (t:A->bool) \/
             (t:A->bool) SUBSET (s:A->bool))
    ==> (matroid_subspace:(A)matroid->(A->bool)->bool) (m:(A)matroid)
        ((UNIONS:((A->bool)->bool)->A->bool) (c:(A->bool)->bool)) [1]
proof
  !(m:(A)matroid) (c:(A->bool)->bool).
      ~((c:(A->bool)->bool) = {}) /\
      (!(s:A->bool).
           (s:A->bool) IN (c:(A->bool)->bool)
           ==> (s:A->bool) SUBSET
               (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (s:A->bool) =
               (s:A->bool)) /\
      (!(s:A->bool) (t:A->bool).
           (s:A->bool) IN (c:(A->bool)->bool) /\
           (t:A->bool) IN (c:(A->bool)->bool)
           ==> (s:A->bool) SUBSET (t:A->bool) \/
               (t:A->bool) SUBSET (s:A->bool))
      ==> (UNIONS:((A->bool)->bool)->A->bool) (c:(A->bool)->bool) SUBSET
          (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
          (UNIONS:((A->bool)->bool)->A->bool)
          {(matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (s:A->bool) | (s:A->bool) IN (c:(A->bool)->bool)} =
          (UNIONS:((A->bool)->bool)->A->bool) (c:(A->bool)->bool) [2]
    by SET_TAC [];
  !(m:(A)matroid) (c:(A->bool)->bool).
      ~((c:(A->bool)->bool) = {}) /\
      (!(s:A->bool).
           (s:A->bool) IN (c:(A->bool)->bool)
           ==> (s:A->bool) SUBSET
               (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (s:A->bool) =
               (s:A->bool)) /\
      (!(s:A->bool) (t:A->bool).
           (s:A->bool) IN (c:(A->bool)->bool) /\
           (t:A->bool) IN (c:(A->bool)->bool)
           ==> (s:A->bool) SUBSET (t:A->bool) \/
               (t:A->bool) SUBSET (s:A->bool))
      ==> (UNIONS:((A->bool)->bool)->A->bool) (c:(A->bool)->bool) SUBSET
          (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          ((UNIONS:((A->bool)->bool)->A->bool) (c:(A->bool)->bool)) =
          (UNIONS:((A->bool)->bool)->A->bool) (c:(A->bool)->bool) [3]
    by MIZ3_HOL_BRANCHES [] 1 (ASM_SIMP_TAC [MATROID_SPAN_CHAIN]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [matroid_subspace]),3;
|miz}));;

let MATROID_SPAN_SUBSPACE = Miz3_inline.prove
 (`!(m:A matroid) s b.
        b SUBSET s /\ s SUBSET matroid_span m b /\ matroid_subspace m s
        ==> matroid_span m b = s`,
  ("@binding:Library/matroids.ml:889:4:MATROID_SPAN_SUBSPACE:0", {miz|!(m:(A)matroid) (s:A->bool) (b:A->bool).
    (b:A->bool) SUBSET (s:A->bool) /\
    (s:A->bool) SUBSET
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (b:A->bool) /\
    (matroid_subspace:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool)
    ==> (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (b:A->bool) =
        (s:A->bool) [1]
proof
  !(m:(A)matroid) (s:A->bool) (b:A->bool).
      (b:A->bool) SUBSET (s:A->bool) /\
      (s:A->bool) SUBSET
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      (b:A->bool) /\
      (matroid_subspace:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (s:A->bool)
      ==> (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool) SUBSET
          (s:A->bool) [2]
    by MESON_TAC [MATROID_SPAN_MINIMAL; matroid_subspace];
qed by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [GSYM SUBSET_ANTISYM_EQ]),2;
|miz}));;

let MATROID_SPAN_EQ_SELF = Miz3_inline.prove
 (`!(m:A matroid) s.
        s SUBSET matroid_set m
        ==> (matroid_span m s = s <=> matroid_subspace m s)`,
  ("@binding:Library/matroids.ml:896:4:MATROID_SPAN_EQ_SELF:0", {miz|!(m:(A)matroid) (s:A->bool).
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
    ==> ((matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (s:A->bool) =
         (s:A->bool)) =
        (matroid_subspace:(A)matroid->(A->bool)->bool) (m:(A)matroid)
        (s:A->bool) [1] by SIMP_TAC [matroid_subspace];
|miz}));;

let MATROID_SPAN_OF_SUBSPACE = Miz3_inline.prove
 (`!(m:A matroid) s.
        matroid_subspace m s ==> matroid_span m s = s`,
  ("@binding:Library/matroids.ml:902:4:MATROID_SPAN_OF_SUBSPACE:0", {miz|!(m:(A)matroid) (s:A->bool).
    (matroid_subspace:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool)
    ==> (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (s:A->bool) =
        (s:A->bool) [1] by SIMP_TAC [matroid_subspace];
|miz}));;

let MATROID_SPAN_SUBSET_SUBSPACE = Miz3_inline.prove
 (`!(m:A matroid) s t.
        s SUBSET t /\ matroid_subspace m t ==> matroid_span m s SUBSET t`,
  ("@binding:Library/matroids.ml:907:4:MATROID_SPAN_SUBSET_SUBSPACE:0", {miz|!(m:(A)matroid) (s:A->bool) (t:A->bool).
    (s:A->bool) SUBSET (t:A->bool) /\
    (matroid_subspace:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (t:A->bool)
    ==> (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (s:A->bool) SUBSET
        (t:A->bool) [1] by MESON_TAC [matroid_subspace; MATROID_SPAN_MONO];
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
  ("@binding:Library/matroids.ml:920:4:SUBMATROID_GEN:0", {miz|(!(m:(A)matroid) (s:A->bool).
     (matroid_set:(A)matroid->A->bool)
     ((submatroid:(A)matroid->(A->bool)->(A)matroid) (m:(A)matroid)
     (s:A->bool)) =
     (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
     ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
      (s:A->bool))) /\
(!(m:(A)matroid) (s:A->bool).
     (matroid_span:(A)matroid->(A->bool)->A->bool)
     ((submatroid:(A)matroid->(A->bool)->(A)matroid) (m:(A)matroid)
     (s:A->bool)) =
     (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)) [1]
proof
  !(s:A->bool) (m:(A)matroid).
      (matroid_set:(A)matroid->A->bool)
      ((submatroid:(A)matroid->(A->bool)->(A)matroid) (m:(A)matroid)
      (s:A->bool)) =
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
       (s:A->bool)) /\
      (matroid_span:(A)matroid->(A->bool)->A->bool)
      ((submatroid:(A)matroid->(A->bool)->(A)matroid) (m:(A)matroid)
      (s:A->bool)) =
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid) [2]
  proof
    let s be A->bool;
    let m be (A)matroid;
    !(s':A->bool).
        (s':A->bool) SUBSET
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
         (s:A->bool))
        ==> (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
             (s:A->bool)) SUBSET
            (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
        ==> (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (s':A->bool) SUBSET
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
             (s:A->bool)) [3]
    proof
      let s' be A->bool;
      assume (s':A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
              (s:A->bool)) [4];
      assume (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
              (s:A->bool)) SUBSET
             (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [5];
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
      (s:A->bool) SUBSET
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
      (s':A->bool) SUBSET
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
       (s:A->bool)) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM SET_TAC []),5,4;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MATROID_SPAN_MINIMAL),5,4,6;
    !(s':A->bool).
        (s':A->bool) SUBSET
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
         (s:A->bool))
        ==> (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
             (s:A->bool)) SUBSET
            (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
        ==> (s':A->bool) SUBSET
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (s':A->bool) [7]
    proof
      let s' be A->bool;
      assume (s':A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
              (s:A->bool)) [8];
      assume (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
              (s:A->bool)) SUBSET
             (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [9];
      (s':A->bool) SUBSET
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [10]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM SET_TAC []),9,8;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MATROID_SPAN_SUPERSET),9,8,10;
    !(s':A->bool) (t:A->bool).
        (t:A->bool) SUBSET
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
         (s:A->bool))
        ==> (s':A->bool) SUBSET (t:A->bool)
        ==> (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
             (s:A->bool)) SUBSET
            (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
        ==> (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (s':A->bool) SUBSET
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (t:A->bool) [11]
    proof
      let s' t be A->bool;
      assume (t:A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
              (s:A->bool)) [12];
      assume (s':A->bool) SUBSET (t:A->bool) [13];
      assume (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
              (s:A->bool)) SUBSET
             (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [14];
      (s':A->bool) SUBSET (t:A->bool) /\
      (t:A->bool) SUBSET
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [15]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM SET_TAC []),14,13,12;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC MATROID_SPAN_MONO),14,13,12,15;
    !(s':A->bool).
        (s':A->bool) SUBSET
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
         (s:A->bool))
        ==> (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
             (s:A->bool)) SUBSET
            (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
        ==> (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            ((matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
            (s':A->bool)) =
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (s':A->bool) [16]
    proof
      let s' be A->bool;
      assume (s':A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
              (s:A->bool)) [17];
      assume (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
              (s:A->bool)) SUBSET
             (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [18];
      (s':A->bool) SUBSET
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [19]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM SET_TAC []),18,17;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MATROID_SPAN_SPAN),18,17,19;
    !(s':A->bool) (x:A).
        (x:A) IN
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (s':A->bool)
        ==> (s':A->bool) SUBSET
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
             (s:A->bool))
        ==> (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
             (s:A->bool)) SUBSET
            (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
        ==> (?(s'':A->bool).
                 (FINITE:(A->bool)->bool) (s'':A->bool) /\
                 (s'':A->bool) SUBSET (s':A->bool) /\
                 (x:A) IN
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s'':A->bool)) [20]
    proof
      let s' be A->bool;
      let x be A;
      assume (x:A) IN
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s':A->bool) [21];
      assume (s':A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
              (s:A->bool)) [22];
      assume (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
              (s:A->bool)) SUBSET
             (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [23];
      (s':A->bool) SUBSET
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
      (x:A) IN
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      (s':A->bool) [24]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM SET_TAC []),23,22,21;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC MATROID_SPAN_FINITARY),23,22,21,24;
    !(x:A) (y:A) (s':A->bool).
        ~((y:A) IN
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (s':A->bool))
        ==> (y:A) IN
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            ((x:A) INSERT (s':A->bool))
        ==> (x:A) IN
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
             (s:A->bool))
        ==> (s':A->bool) SUBSET
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
             (s:A->bool))
        ==> (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
             (s:A->bool)) SUBSET
            (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
        ==> (x:A) IN
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            ((y:A) INSERT (s':A->bool)) [25]
    proof
      let x y be A;
      let s' be A->bool;
      assume ~((y:A) IN
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (s':A->bool)) [26];
      assume (y:A) IN
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             ((x:A) INSERT (s':A->bool)) [27];
      assume (x:A) IN
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
              (s:A->bool)) [28];
      assume (s':A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
              (s:A->bool)) [29];
      assume (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
              (s:A->bool)) SUBSET
             (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [30];
      (s':A->bool) SUBSET
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
      (x:A) IN (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
      (y:A) IN
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      ((x:A) INSERT (s':A->bool)) /\
      ~((y:A) IN
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (s':A->bool)) [31]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM SET_TAC []),30,29,28,27,26;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MATROID_SPAN_EXCHANGE),30,29,28,27,26,31;
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
     (s:A->bool)) SUBSET
    (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
    ==> (!(s':A->bool).
             (s':A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
              (s:A->bool))
             ==> (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s':A->bool) SUBSET
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
                  (s:A->bool))) /\
        (!(s':A->bool).
             (s':A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
              (s:A->bool))
             ==> (s':A->bool) SUBSET
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s':A->bool)) /\
        (!(s':A->bool) (t:A->bool).
             (s':A->bool) SUBSET (t:A->bool) /\
             (t:A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
              (s:A->bool))
             ==> (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s':A->bool) SUBSET
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (t:A->bool)) /\
        (!(s':A->bool).
             (s':A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
              (s:A->bool))
             ==> (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 ((matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                 (s':A->bool)) =
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s':A->bool)) /\
        (!(s':A->bool) (x:A).
             (s':A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
              (s:A->bool)) /\
             (x:A) IN
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s':A->bool)
             ==> (?(s'':A->bool).
                      (FINITE:(A->bool)->bool) (s'':A->bool) /\
                      (s'':A->bool) SUBSET (s':A->bool) /\
                      (x:A) IN
                      (matroid_span:(A)matroid->(A->bool)->A->bool)
                      (m:(A)matroid)
                      (s'':A->bool))) /\
        (!(s':A->bool) (x:A) (y:A).
             (s':A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
              (s:A->bool)) /\
             (x:A) IN
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
              (s:A->bool)) /\
             (y:A) IN
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             ((x:A) INSERT (s':A->bool)) /\
             ~((y:A) IN
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (s':A->bool))
             ==> (x:A) IN
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 ((y:A) INSERT (s':A->bool))) [32]
      by MIZ3_HOL_BRANCHES [] 6 (REPEAT STRIP_TAC),3,7,11,16,20,25;
    ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER (s:A->bool) SUBSET
     (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
     ==> (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
          (s:A->bool)) SUBSET
         (matroid_set:(A)matroid->A->bool) (m:(A)matroid))
    ==> (!(s':A->bool).
             (s':A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
              (s:A->bool))
             ==> (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s':A->bool) SUBSET
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
                  (s:A->bool))) /\
        (!(s':A->bool).
             (s':A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
              (s:A->bool))
             ==> (s':A->bool) SUBSET
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s':A->bool)) /\
        (!(s':A->bool) (t:A->bool).
             (s':A->bool) SUBSET (t:A->bool) /\
             (t:A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
              (s:A->bool))
             ==> (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s':A->bool) SUBSET
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (t:A->bool)) /\
        (!(s':A->bool).
             (s':A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
              (s:A->bool))
             ==> (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 ((matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                 (s':A->bool)) =
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s':A->bool)) /\
        (!(s':A->bool) (x:A).
             (s':A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
              (s:A->bool)) /\
             (x:A) IN
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s':A->bool)
             ==> (?(s'':A->bool).
                      (FINITE:(A->bool)->bool) (s'':A->bool) /\
                      (s'':A->bool) SUBSET (s':A->bool) /\
                      (x:A) IN
                      (matroid_span:(A)matroid->(A->bool)->A->bool)
                      (m:(A)matroid)
                      (s'':A->bool))) /\
        (!(s':A->bool) (x:A) (y:A).
             (s':A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
              (s:A->bool)) /\
             (x:A) IN
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
              (s:A->bool)) /\
             (y:A) IN
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             ((x:A) INSERT (s':A->bool)) /\
             ~((y:A) IN
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (s':A->bool))
             ==> (x:A) IN
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 ((y:A) INSERT (s':A->bool))) [33]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INTER_SUBSET]),32;
    (!(s':A->bool).
         (s':A->bool) SUBSET
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
          (s:A->bool))
         ==> (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s':A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
              (s:A->bool))) /\
    (!(s':A->bool).
         (s':A->bool) SUBSET
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
          (s:A->bool))
         ==> (s':A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s':A->bool)) /\
    (!(s':A->bool) (t:A->bool).
         (s':A->bool) SUBSET (t:A->bool) /\
         (t:A->bool) SUBSET
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
          (s:A->bool))
         ==> (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s':A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (t:A->bool)) /\
    (!(s':A->bool).
         (s':A->bool) SUBSET
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
          (s:A->bool))
         ==> (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             ((matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
             (s':A->bool)) =
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s':A->bool)) /\
    (!(s':A->bool) (x:A).
         (s':A->bool) SUBSET
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
          (s:A->bool)) /\
         (x:A) IN
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (s':A->bool)
         ==> (?(s'':A->bool).
                  (FINITE:(A->bool)->bool) (s'':A->bool) /\
                  (s'':A->bool) SUBSET (s':A->bool) /\
                  (x:A) IN
                  (matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                  (s'':A->bool))) /\
    (!(s':A->bool) (x:A) (y:A).
         (s':A->bool) SUBSET
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
          (s:A->bool)) /\
         (x:A) IN
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
          (s:A->bool)) /\
         (y:A) IN
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         ((x:A) INSERT (s':A->bool)) /\
         ~((y:A) IN
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (s':A->bool))
         ==> (x:A) IN
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             ((y:A) INSERT (s':A->bool))) [34] by MIZ3_HOL_BRANCHES [] 1 (MP_TAC
  (ISPECL
     [parse_term "m:A matroid"; parse_term "matroid_set m INTER s:A->bool"]
     MATROID_SPAN_SUBSET)),33;
    (dest_matroid:(A)matroid->(A->bool)#((A->bool)->A->bool))
    ((matroid:(A->bool)#((A->bool)->A->bool)->(A)matroid)
    ((matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
     ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
      (s:A->bool)),
     (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid))) =
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
     (s:A->bool)),
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid) [35]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM (CONJUNCT2 matroid_tybij)]),34;
    (\(m:(A)matroid).
         (FST:(A->bool)#((A->bool)->A->bool)->A->bool)
         ((dest_matroid:(A)matroid->(A->bool)#((A->bool)->A->bool))
         (m:(A)matroid)))
    ((submatroid:(A)matroid->(A->bool)->(A)matroid) (m:(A)matroid)
    (s:A->bool)) =
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
     (s:A->bool)) /\
    (\(m:(A)matroid).
         (SND:(A->bool)#((A->bool)->A->bool)->(A->bool)->A->bool)
         ((dest_matroid:(A)matroid->(A->bool)#((A->bool)->A->bool))
         (m:(A)matroid)))
    ((submatroid:(A)matroid->(A->bool)->(A)matroid) (m:(A)matroid)
    (s:A->bool)) =
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid) [36]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM PAIR_EQ; submatroid])),35;
  qed by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) ((o) BINOP_CONV LAND_CONV) ONCE_DEPTH_CONV)
  [matroid_set; matroid_span]),36;
  !(m:(A)matroid) (s:A->bool).
      (matroid_set:(A)matroid->A->bool)
      ((submatroid:(A)matroid->(A->bool)->(A)matroid) (m:(A)matroid)
      (s:A->bool)) =
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
       (s:A->bool)) /\
      (matroid_span:(A)matroid->(A->bool)->A->bool)
      ((submatroid:(A)matroid->(A->bool)->(A)matroid) (m:(A)matroid)
      (s:A->bool)) =
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid) [37]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),37;
|miz}));;

let SUBMATROID = Miz3_inline.prove
 (`(!m s:A->bool.
        matroid_subspace m s ==> matroid_set (submatroid m s) = s) /\
   (!m s:A->bool. matroid_span (submatroid m s) = matroid_span m)`,
  ("@binding:Library/matroids.ml:940:4:SUBMATROID:0", {miz|(!(m:(A)matroid) (s:A->bool).
     (matroid_subspace:(A)matroid->(A->bool)->bool) (m:(A)matroid)
     (s:A->bool)
     ==> (matroid_set:(A)matroid->A->bool)
         ((submatroid:(A)matroid->(A->bool)->(A)matroid) (m:(A)matroid)
         (s:A->bool)) =
         (s:A->bool)) /\
(!(m:(A)matroid) (s:A->bool).
     (matroid_span:(A)matroid->(A->bool)->A->bool)
     ((submatroid:(A)matroid->(A->bool)->(A)matroid) (m:(A)matroid)
     (s:A->bool)) =
     (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)) [1]
proof
  !(m:(A)matroid) (s:A->bool).
      (matroid_subspace:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (s:A->bool)
      ==> (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          ((matroid_set:(A)matroid->A->bool) (m:(A)matroid) INTER
           (s:A->bool)) =
          (s:A->bool) [2]
    by SIMP_TAC
  [matroid_subspace; SET_RULE (parse_term "s SUBSET u ==> u INTER s = s")];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SUBMATROID_GEN]),2;
|miz}));;

let SUBMATROID_SPAN = Miz3_inline.prove
 (`!m s:A->bool.
        s SUBSET matroid_set m
        ==> submatroid m (matroid_span m s) = submatroid m s`,
  ("@binding:Library/matroids.ml:947:4:SUBMATROID_SPAN:0", {miz|!(m:(A)matroid) (s:A->bool).
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
    ==> (submatroid:(A)matroid->(A->bool)->(A)matroid) (m:(A)matroid)
        ((matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (s:A->bool)) =
        (submatroid:(A)matroid->(A->bool)->(A)matroid) (m:(A)matroid)
        (s:A->bool) [1] by SIMP_TAC
  [submatroid;
  MATROID_SPAN_SPAN;
  MATROID_SPAN_SUBSET;
  SET_RULE (parse_term "t SUBSET s ==> s INTER t = t")];
|miz}));;

let SUBMATROID_SUBSET = Miz3_inline.prove
 (`(!m s:A->bool.
        s SUBSET matroid_set m
        ==> matroid_set (submatroid m s) = matroid_span m s) /\
   (!m s:A->bool. matroid_span (submatroid m s) = matroid_span m)`,
  ("@binding:Library/matroids.ml:954:4:SUBMATROID_SUBSET:0", {miz|(!(m:(A)matroid) (s:A->bool).
     (s:A->bool) SUBSET
     (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
     ==> (matroid_set:(A)matroid->A->bool)
         ((submatroid:(A)matroid->(A->bool)->(A)matroid) (m:(A)matroid)
         (s:A->bool)) =
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (s:A->bool)) /\
(!(m:(A)matroid) (s:A->bool).
     (matroid_span:(A)matroid->(A->bool)->A->bool)
     ((submatroid:(A)matroid->(A->bool)->(A)matroid) (m:(A)matroid)
     (s:A->bool)) =
     (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)) [1] by MESON_TAC [SUBMATROID_SPAN; SUBMATROID; MATROID_SUBSPACE_SPAN];
|miz}));;

let SUBMATROID_SET = Miz3_inline.prove
 (`!m:A matroid. submatroid m (matroid_set m) = m`,
  ("@binding:Library/matroids.ml:961:4:SUBMATROID_SET:0", {miz|!(m:(A)matroid).
    (submatroid:(A)matroid->(A->bool)->(A)matroid) (m:(A)matroid)
    ((matroid_set:(A)matroid->A->bool) (m:(A)matroid)) =
    (m:(A)matroid) [1]
proof
  !(m:(A)matroid).
      (matroid:(A->bool)#((A->bool)->A->bool)->(A)matroid)
      ((matroid_set:(A)matroid->A->bool) (m:(A)matroid),
       (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)) =
      (m:(A)matroid) [2]
    by REWRITE_TAC [matroid_set; matroid_span; PAIR; CONJUNCT1 matroid_tybij];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [submatroid; INTER_IDEMPOT; MATROID_SPAN_SET]),2;
|miz}));;

let MATROID_INDEPENDENT_SUBMATROID = Miz3_inline.prove
 (`!(m:A matroid) s b.
        s SUBSET matroid_set m
        ==> (matroid_independent (submatroid m s) b <=>
             b SUBSET matroid_span m s /\ matroid_independent m b)`,
  ("@binding:Library/matroids.ml:966:4:MATROID_INDEPENDENT_SUBMATROID:0", {miz|!(m:(A)matroid) (s:A->bool) (b:A->bool).
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
    ==> (matroid_independent:(A)matroid->(A->bool)->bool)
        ((submatroid:(A)matroid->(A->bool)->(A)matroid) (m:(A)matroid)
        (s:A->bool))
        (b:A->bool) =
        ((b:A->bool) SUBSET
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (s:A->bool) /\
         (matroid_independent:(A)matroid->(A->bool)->bool)
         (m:(A)matroid)
         (b:A->bool)) [1]
proof
  !(m:(A)matroid) (s:A->bool) (b:A->bool).
      (s:A->bool) SUBSET
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
      ==> ((b:A->bool) SUBSET
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (s:A->bool) /\
           (!(x:A).
                (x:A) IN (b:A->bool)
                ==> ~((x:A) IN
                      (matroid_span:(A)matroid->(A->bool)->A->bool)
                      (m:(A)matroid)
                      ((b:A->bool) DELETE (x:A))))) =
          ((b:A->bool) SUBSET
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (s:A->bool) /\
           (b:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
           (!(x:A).
                (x:A) IN (b:A->bool)
                ==> ~((x:A) IN
                      (matroid_span:(A)matroid->(A->bool)->A->bool)
                      (m:(A)matroid)
                      ((b:A->bool) DELETE (x:A))))) [2]
    by MESON_TAC [MATROID_SPAN_SUBSET; SUBSET_TRANS];
qed
  by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [matroid_independent; SUBMATROID_SUBSET]),2;
|miz}));;

let MATROID_SPANNING_SUBMATROID = Miz3_inline.prove
 (`!(m:A matroid) s b.
       s SUBSET matroid_set m
       ==> (matroid_spanning (submatroid m s) b <=>
            b SUBSET matroid_span m s /\ matroid_span m b = matroid_span m s)`,
  ("@binding:Library/matroids.ml:974:4:MATROID_SPANNING_SUBMATROID:0", {miz|!(m:(A)matroid) (s:A->bool) (b:A->bool).
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
    ==> (matroid_spanning:(A)matroid->(A->bool)->bool)
        ((submatroid:(A)matroid->(A->bool)->(A)matroid) (m:(A)matroid)
        (s:A->bool))
        (b:A->bool) =
        ((b:A->bool) SUBSET
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (s:A->bool) /\
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (b:A->bool) =
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (s:A->bool)) [1] by SIMP_TAC [matroid_spanning; SUBMATROID_SUBSET];
|miz}));;

let MATROID_SPANNING_SUBMATROID_SELF = Miz3_inline.prove
 (`!(m:A matroid) s.
       s SUBSET matroid_set m ==> matroid_spanning (submatroid m s) s`,
  ("@binding:Library/matroids.ml:981:4:MATROID_SPANNING_SUBMATROID_SELF:0", {miz|!(m:(A)matroid) (s:A->bool).
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
    ==> (matroid_spanning:(A)matroid->(A->bool)->bool)
        ((submatroid:(A)matroid->(A->bool)->(A)matroid) (m:(A)matroid)
        (s:A->bool))
        (s:A->bool) [1] by SIMP_TAC [MATROID_SPANNING_SUBMATROID; MATROID_SPAN_SUPERSET];
|miz}));;

let MATROID_BASIS_SUBMATROID = Miz3_inline.prove
 (`!(m:A matroid) s b.
       s SUBSET matroid_set m
       ==> (matroid_basis (submatroid m s) b <=>
            b SUBSET matroid_span m s /\
            matroid_independent m b /\
            matroid_span m b = matroid_span m s)`,
  ("@binding:Library/matroids.ml:986:4:MATROID_BASIS_SUBMATROID:0", {miz|!(m:(A)matroid) (s:A->bool) (b:A->bool).
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
    ==> (matroid_basis:(A)matroid->(A->bool)->bool)
        ((submatroid:(A)matroid->(A->bool)->(A)matroid) (m:(A)matroid)
        (s:A->bool))
        (b:A->bool) =
        ((b:A->bool) SUBSET
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (s:A->bool) /\
         (matroid_independent:(A)matroid->(A->bool)->bool)
         (m:(A)matroid)
         (b:A->bool) /\
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (b:A->bool) =
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (s:A->bool)) [1]
proof
  !(m:(A)matroid) (s:A->bool) (b:A->bool).
      (s:A->bool) SUBSET
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
      ==> (((b:A->bool) SUBSET
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (s:A->bool) /\
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (b:A->bool) =
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (s:A->bool)) /\
           (b:A->bool) SUBSET
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (s:A->bool) /\
           (matroid_independent:(A)matroid->(A->bool)->bool)
           (m:(A)matroid)
           (b:A->bool)) =
          ((b:A->bool) SUBSET
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (s:A->bool) /\
           (matroid_independent:(A)matroid->(A->bool)->bool)
           (m:(A)matroid)
           (b:A->bool) /\
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (b:A->bool) =
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (s:A->bool)) [2] by MESON_TAC [];
  !(m:(A)matroid) (s:A->bool) (b:A->bool).
      (s:A->bool) SUBSET
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
      ==> ((matroid_spanning:(A)matroid->(A->bool)->bool)
           ((submatroid:(A)matroid->(A->bool)->(A)matroid)
            (m:(A)matroid)
           (s:A->bool))
           (b:A->bool) /\
           (matroid_independent:(A)matroid->(A->bool)->bool)
           ((submatroid:(A)matroid->(A->bool)->(A)matroid)
            (m:(A)matroid)
           (s:A->bool))
           (b:A->bool)) =
          ((b:A->bool) SUBSET
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (s:A->bool) /\
           (matroid_independent:(A)matroid->(A->bool)->bool)
           (m:(A)matroid)
           (b:A->bool) /\
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (b:A->bool) =
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (s:A->bool)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [MATROID_INDEPENDENT_SUBMATROID; MATROID_SPANNING_SUBMATROID]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [matroid_basis]),3;
|miz}));;

let MATROID_SUBSET_CONTAINS_BASIS = Miz3_inline.prove
 (`!(m:A matroid) s.
        s SUBSET matroid_set m
        ==> ?b. b SUBSET s /\
                matroid_independent m b /\
                matroid_span m b = matroid_span m s`,
  ("@binding:Library/matroids.ml:997:4:MATROID_SUBSET_CONTAINS_BASIS:0", {miz|!(m:(A)matroid) (s:A->bool).
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
    ==> (?(b:A->bool).
             (b:A->bool) SUBSET (s:A->bool) /\
             (matroid_independent:(A)matroid->(A->bool)->bool)
             (m:(A)matroid)
             (b:A->bool) /\
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (b:A->bool) =
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s:A->bool)) [1]
proof
  let m be (A)matroid;
  let s be A->bool;
  assume (s:A->bool) SUBSET
         (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [2];
  (?(b:A->bool).
       (b:A->bool) SUBSET (s:A->bool) /\
       (b:A->bool) SUBSET
       (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
       (s:A->bool) /\
       (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
       (b:A->bool) /\
       (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
       (b:A->bool) =
       (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
       (s:A->bool))
  ==> (?(b:A->bool).
           (b:A->bool) SUBSET (s:A->bool) /\
           (matroid_independent:(A)matroid->(A->bool)->bool)
           (m:(A)matroid)
           (b:A->bool) /\
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (b:A->bool) =
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (s:A->bool)) [3] by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),2;
  (?(b:A->bool).
       (b:A->bool) SUBSET (s:A->bool) /\
       (matroid_basis:(A)matroid->(A->bool)->bool)
       ((submatroid:(A)matroid->(A->bool)->(A)matroid) (m:(A)matroid)
       (s:A->bool))
       (b:A->bool))
  ==> (?(b:A->bool).
           (b:A->bool) SUBSET (s:A->bool) /\
           (matroid_independent:(A)matroid->(A->bool)->bool)
           (m:(A)matroid)
           (b:A->bool) /\
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (b:A->bool) =
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (s:A->bool)) [4]
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [MATROID_BASIS_SUBMATROID]),2,3;
  (matroid_spanning:(A)matroid->(A->bool)->bool)
  ((submatroid:(A)matroid->(A->bool)->(A)matroid) (m:(A)matroid)
  (s:A->bool))
  (s:A->bool)
  ==> (?(b:A->bool).
           (b:A->bool) SUBSET (s:A->bool) /\
           (matroid_independent:(A)matroid->(A->bool)->bool)
           (m:(A)matroid)
           (b:A->bool) /\
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (b:A->bool) =
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (s:A->bool)) [5]
    by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP MATROID_SPANNING_CONTAINS_BASIS))),2,4;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP MATROID_SPANNING_SUBMATROID_SELF))),2,5;
|miz}));;

let MATROID_STEINITZ_EXCHANGE_FINITE = Miz3_inline.prove
 (`!(m:A matroid) s t.
        FINITE t /\ t SUBSET matroid_set m /\
        matroid_independent m s /\ s SUBSET matroid_span m t
        ==> ?t'. t' HAS_SIZE (CARD t) /\
                 s SUBSET t' /\
                 t' SUBSET (s UNION t) /\
                 matroid_span m t' = matroid_span m t`,
  ("@binding:Library/matroids.ml:1008:4:MATROID_STEINITZ_EXCHANGE_FINITE:0", {miz|!(m:(A)matroid) (s:A->bool) (t:A->bool).
    (FINITE:(A->bool)->bool) (t:A->bool) /\
    (t:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool) /\
    (s:A->bool) SUBSET
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (t:A->bool)
    ==> (?(t':A->bool).
             (t':A->bool) HAS_SIZE (CARD:(A->bool)->num) (t:A->bool) /\
             (s:A->bool) SUBSET (t':A->bool) /\
             (t':A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (t':A->bool) =
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (t:A->bool)) [1]
proof
  !(s:A->bool) (t:A->bool) (m:(A)matroid).
      (s:A->bool) SUBSET
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      (t:A->bool)
      ==> (matroid_independent:(A)matroid->(A->bool)->bool)
          (m:(A)matroid)
          (s:A->bool)
      ==> (t:A->bool) SUBSET
          (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
      ==> (FINITE:(A->bool)->bool) (t:A->bool)
      ==> (?(t':A->bool).
               (t':A->bool) HAS_SIZE (CARD:(A->bool)->num) (t:A->bool) /\
               (s:A->bool) SUBSET (t':A->bool) /\
               (t':A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (t':A->bool) =
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (t:A->bool)) [2]
  proof
    let s t be A->bool;
    let m be (A)matroid;
    assume (s:A->bool) SUBSET
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (t:A->bool) [3];
    assume (matroid_independent:(A)matroid->(A->bool)->bool)
           (m:(A)matroid)
           (s:A->bool) [4];
    assume (t:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [5];
    assume (FINITE:(A->bool)->bool) (t:A->bool) [6];
    !(b:A->bool).
        (matroid_independent:(A)matroid->(A->bool)->bool)
        (m:(A)matroid)
        (b:A->bool)
        ==> (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (b:A->bool) =
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (t:A->bool)
        ==> (b:A->bool) SUBSET
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (t:A->bool)
        ==> (b:A->bool) SUBSET (s:A->bool) UNION (t:A->bool)
        ==> (s:A->bool) SUBSET (b:A->bool)
        ==> (?(t':A->bool).
                 (t':A->bool) HAS_SIZE
                 (CARD:(A->bool)->num) (t:A->bool) /\
                 (s:A->bool) SUBSET (t':A->bool) /\
                 (t':A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (t':A->bool) =
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (t:A->bool)) [7]
    proof
      let b be A->bool;
      assume (matroid_independent:(A)matroid->(A->bool)->bool)
             (m:(A)matroid)
             (b:A->bool) [8];
      assume (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (b:A->bool) =
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (t:A->bool) [9];
      assume (b:A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (t:A->bool) [10];
      assume (b:A->bool) SUBSET (s:A->bool) UNION (t:A->bool) [11];
      assume (s:A->bool) SUBSET (b:A->bool) [12];
      (FINITE:(A->bool)->bool) (b:A->bool) /\
      (CARD:(A->bool)->num) (b:A->bool) <=
      (CARD:(A->bool)->num) (t:A->bool) [13]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [MATROID_INDEPENDENT_CARD_LE_SPAN_FINITE]),6,5,4,3,12,11,10,9,8;
      !(u:A->bool).
          (b:A->bool) SUBSET (u:A->bool) /\
          (u:A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
          (u:A->bool) HAS_SIZE (CARD:(A->bool)->num) (t:A->bool)
          ==> (u:A->bool) HAS_SIZE (CARD:(A->bool)->num) (t:A->bool) /\
              (s:A->bool) SUBSET (u:A->bool) /\
              (u:A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (u:A->bool) =
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (t:A->bool) [14]
      proof
        let u be A->bool;
        (u:A->bool) HAS_SIZE (CARD:(A->bool)->num) (t:A->bool)
        ==> (u:A->bool) SUBSET (s:A->bool) UNION (t:A->bool)
        ==> (b:A->bool) SUBSET (u:A->bool)
        ==> (u:A->bool) HAS_SIZE (CARD:(A->bool)->num) (t:A->bool) /\
            (s:A->bool) SUBSET (u:A->bool) /\
            (u:A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (u:A->bool) =
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (t:A->bool) [15]
        proof
          assume (u:A->bool) HAS_SIZE (CARD:(A->bool)->num) (t:A->bool) [16];
          assume (u:A->bool) SUBSET (s:A->bool) UNION (t:A->bool) [17];
          assume (b:A->bool) SUBSET (u:A->bool) [18];
          (s:A->bool) SUBSET (u:A->bool) [19]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),6,5,4,3,12,11,10,9,8,18,17,16;
          (u:A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
          (s:A->bool) UNION (t:A->bool) SUBSET
          (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [20]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC [MATROID_SPAN_SUBSET]),6,5,4,3,12,11,10,9,8,18,17,16;
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (u:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          ((s:A->bool) UNION (t:A->bool)) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MATROID_SPAN_MONO),6,5,4,3,12,11,10,9,8,18,17,16,20;
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          ((s:A->bool) UNION (t:A->bool)) =
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (t:A->bool)
          ==> (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (u:A->bool) SUBSET
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (t:A->bool) [22]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),6,5,4,3,12,11,10,9,8,18,17,16,21;
          ((s:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
           (t:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
           ==> ((matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                ((s:A->bool) UNION (t:A->bool)) =
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                (t:A->bool)) =
               ((s:A->bool) SUBSET
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                (t:A->bool)))
          ==> (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (u:A->bool) SUBSET
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (t:A->bool) [23]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [MATROID_INDEPENDENT_IMP_SUBSET]),6,5,4,3,12,11,10,9,8,18,17,16,22;
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (u:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (t:A->bool) [24]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "m:A matroid";
     parse_term "s:A->bool";
     parse_term "t:A->bool"] MATROID_SPAN_UNION_EQ)),6,5,4,3,12,11,10,9,8,18,17,16,23;
          (b:A->bool) SUBSET (u:A->bool) /\
          (u:A->bool) SUBSET
          (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [25]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC [MATROID_SPAN_SUBSET]),6,5,4,3,12,11,10,8,18,17,16;
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (u:A->bool) [26]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MATROID_SPAN_MONO),6,5,4,3,12,11,10,8,18,17,16,25;
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (t:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (u:A->bool) [27]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM (fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th])),6,5,4,3,12,11,10,9,8,18,17,16,26;
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (u:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (t:A->bool) /\
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (t:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (u:A->bool) [28]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,12,11,10,9,8,18,17,16,24,27;
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (u:A->bool) =
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (t:A->bool) [29]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSET_ANTISYM),6,5,4,3,12,11,10,9,8,18,17,16,28;
          (s:A->bool) SUBSET (u:A->bool) /\
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (u:A->bool) =
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (t:A->bool) [30]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,12,11,10,9,8,18,17,16,19,29;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,12,11,10,9,8,18,17,16,30;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,3,12,11,10,9,8,15;
      !(t':A->bool).
          (b:A->bool) SUBSET (t':A->bool) /\
          (t':A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
          (t':A->bool) HAS_SIZE (CARD:(A->bool)->num) (t:A->bool)
          ==> (t':A->bool) HAS_SIZE (CARD:(A->bool)->num) (t:A->bool) /\
              (s:A->bool) SUBSET (t':A->bool) /\
              (t':A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (t':A->bool) =
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (t:A->bool) [31]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "u:A->bool")),6,5,4,3,12,11,10,9,8,14;
      (?(t':A->bool).
           (b:A->bool) SUBSET (t':A->bool) /\
           (t':A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
           (t':A->bool) HAS_SIZE (CARD:(A->bool)->num) (t:A->bool))
      ==> (?(t':A->bool).
               (t':A->bool) HAS_SIZE (CARD:(A->bool)->num) (t:A->bool) /\
               (s:A->bool) SUBSET (t':A->bool) /\
               (t':A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (t':A->bool) =
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (t:A->bool)) [32]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),6,5,4,3,12,11,10,9,8,31;
      ((FINITE:(A->bool)->bool) (b:A->bool) /\
       (CARD:(A->bool)->num) (b:A->bool) <=
       (CARD:(A->bool)->num) (t:A->bool)
       ==> (?(t':A->bool).
                (b:A->bool) SUBSET (t':A->bool) /\
                (t':A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
                (t':A->bool) HAS_SIZE (CARD:(A->bool)->num) (t:A->bool)))
      ==> (?(t':A->bool).
               (t':A->bool) HAS_SIZE (CARD:(A->bool)->num) (t:A->bool) /\
               (s:A->bool) SUBSET (t':A->bool) /\
               (t':A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (t':A->bool) =
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (t:A->bool)) [33]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),6,5,4,3,12,11,10,9,8,13,32;
      ((b:A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
       (FINITE:(A->bool)->bool) (b:A->bool) /\
       (CARD:(A->bool)->num) (b:A->bool) <=
       (CARD:(A->bool)->num) (t:A->bool) /\
       ((FINITE:(A->bool)->bool) ((s:A->bool) UNION (t:A->bool))
        ==> (CARD:(A->bool)->num) (t:A->bool) <=
            (CARD:(A->bool)->num) ((s:A->bool) UNION (t:A->bool)))
       ==> (?(t':A->bool).
                (b:A->bool) SUBSET (t':A->bool) /\
                (t':A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
                (t':A->bool) HAS_SIZE (CARD:(A->bool)->num) (t:A->bool)))
      ==> (?(t':A->bool).
               (t':A->bool) HAS_SIZE (CARD:(A->bool)->num) (t:A->bool) /\
               (s:A->bool) SUBSET (t':A->bool) /\
               (t':A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (t':A->bool) =
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (t:A->bool)) [34]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [CARD_SUBSET; SUBSET_UNION]),6,5,4,3,12,11,10,9,8,33;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "CARD(t:A->bool)";
     parse_term "b:A->bool";
     parse_term "s UNION t:A->bool"] CHOOSE_SUBSET_BETWEEN)),6,5,4,3,12,11,10,9,8,34;
    (?(b:A->bool).
         (s:A->bool) SUBSET (b:A->bool) /\
         (b:A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
         ((b:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (t:A->bool) /\
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool) =
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (t:A->bool)) /\
         (b:A->bool) SUBSET
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (t:A->bool) /\
         (matroid_independent:(A)matroid->(A->bool)->bool)
         (m:(A)matroid)
         (b:A->bool))
    ==> (?(t':A->bool).
             (t':A->bool) HAS_SIZE (CARD:(A->bool)->num) (t:A->bool) /\
             (s:A->bool) SUBSET (t':A->bool) /\
             (t':A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (t':A->bool) =
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (t:A->bool)) [35]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "b:A->bool") STRIP_ASSUME_TAC)),6,5,4,3,7;
    ((matroid_independent:(A)matroid->(A->bool)->bool)
     ((submatroid:(A)matroid->(A->bool)->(A)matroid) (m:(A)matroid)
     (t:A->bool))
     (s:A->bool) /\
     (matroid_spanning:(A)matroid->(A->bool)->bool)
     ((submatroid:(A)matroid->(A->bool)->(A)matroid) (m:(A)matroid)
     (t:A->bool))
     (t:A->bool)
     ==> (?(b:A->bool).
              (s:A->bool) SUBSET (b:A->bool) /\
              (b:A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
              (matroid_basis:(A)matroid->(A->bool)->bool)
              ((submatroid:(A)matroid->(A->bool)->(A)matroid)
               (m:(A)matroid)
              (t:A->bool))
              (b:A->bool)))
    ==> (?(t':A->bool).
             (t':A->bool) HAS_SIZE (CARD:(A->bool)->num) (t:A->bool) /\
             (s:A->bool) SUBSET (t':A->bool) /\
             (t':A->bool) SUBSET (s:A->bool) UNION (t:A->bool) /\
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (t':A->bool) =
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (t:A->bool)) [36] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [MATROID_INDEPENDENT_SUBMATROID;
  SUBMATROID;
  matroid_basis;
  MATROID_SPANNING_SUBMATROID;
  MATROID_SPAN_SUPERSET]),6,5,4,3,35;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "submatroid m (t:A->bool)";
     parse_term "s:A->bool";
     parse_term "t:A->bool"] MATROID_INTERMEDIATE_BASIS)),6,5,4,3,36;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let MATROID_STEINITZ_EXCHANGE_ALT = Miz3_inline.prove
 (`!(m:A matroid) s t.
        FINITE t /\ t SUBSET matroid_set m /\
        matroid_independent m s /\ s SUBSET matroid_span m t
        ==> ?t'. t' SUBSET t /\ CARD(t') + CARD s = CARD t /\
                 matroid_span m (s UNION t') = matroid_span m t`,
  ("@binding:Library/matroids.ml:1036:4:MATROID_STEINITZ_EXCHANGE_ALT:0", {miz|!(m:(A)matroid) (s:A->bool) (t:A->bool).
    (FINITE:(A->bool)->bool) (t:A->bool) /\
    (t:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool) /\
    (s:A->bool) SUBSET
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (t:A->bool)
    ==> (?(t':A->bool).
             (t':A->bool) SUBSET (t:A->bool) /\
             (CARD:(A->bool)->num) (t':A->bool) +
             (CARD:(A->bool)->num) (s:A->bool) =
             (CARD:(A->bool)->num) (t:A->bool) /\
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             ((s:A->bool) UNION (t':A->bool)) =
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (t:A->bool)) [1]
proof
  !(s:A->bool) (t:A->bool) (m:(A)matroid).
      (s:A->bool) SUBSET
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      (t:A->bool)
      ==> (matroid_independent:(A)matroid->(A->bool)->bool)
          (m:(A)matroid)
          (s:A->bool)
      ==> (t:A->bool) SUBSET
          (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
      ==> (FINITE:(A->bool)->bool) (t:A->bool)
      ==> (?(t':A->bool).
               (t':A->bool) SUBSET (t:A->bool) /\
               (CARD:(A->bool)->num) (t':A->bool) +
               (CARD:(A->bool)->num) (s:A->bool) =
               (CARD:(A->bool)->num) (t:A->bool) /\
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               ((s:A->bool) UNION (t':A->bool)) =
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (t:A->bool)) [2]
  proof
    let s t be A->bool;
    let m be (A)matroid;
    assume (s:A->bool) SUBSET
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (t:A->bool) [3];
    assume (matroid_independent:(A)matroid->(A->bool)->bool)
           (m:(A)matroid)
           (s:A->bool) [4];
    assume (t:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [5];
    assume (FINITE:(A->bool)->bool) (t:A->bool) [6];
    (t:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool) /\
    (s:A->bool) SUBSET
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (t:A->bool) [7]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [MATROID_INDEPENDENT_CARD_LE_SPAN_FINITE]),6,5,4,3;
    !(u:A->bool).
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        ((t:A->bool) DIFF (u:A->bool) UNION (s:A->bool)) =
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (t:A->bool)
        ==> (u:A->bool) HAS_SIZE (CARD:(A->bool)->num) (s:A->bool)
        ==> (u:A->bool) SUBSET (t:A->bool)
        ==> (?(t':A->bool).
                 (t':A->bool) SUBSET (t:A->bool) /\
                 (CARD:(A->bool)->num) (t':A->bool) +
                 (CARD:(A->bool)->num) (s:A->bool) =
                 (CARD:(A->bool)->num) (t:A->bool) /\
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 ((s:A->bool) UNION (t':A->bool)) =
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (t:A->bool)) [8]
    proof
      let u be A->bool;
      assume (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             ((t:A->bool) DIFF (u:A->bool) UNION (s:A->bool)) =
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (t:A->bool) [9];
      assume (u:A->bool) HAS_SIZE (CARD:(A->bool)->num) (s:A->bool) [10];
      assume (u:A->bool) SUBSET (t:A->bool) [11];
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      ((t:A->bool) DIFF (u:A->bool) UNION (s:A->bool)) =
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      (t:A->bool)
      ==> (FINITE:(A->bool)->bool) (u:A->bool) /\
          (CARD:(A->bool)->num) (u:A->bool) =
          (CARD:(A->bool)->num) (s:A->bool)
      ==> (t:A->bool) DIFF (u:A->bool) SUBSET (t:A->bool) /\
          (CARD:(A->bool)->num) ((t:A->bool) DIFF (u:A->bool)) +
          (CARD:(A->bool)->num) (s:A->bool) =
          (CARD:(A->bool)->num) (t:A->bool) /\
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          ((t:A->bool) DIFF (u:A->bool) UNION (s:A->bool)) =
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (t:A->bool) [12]
      proof
        assume (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               ((t:A->bool) DIFF (u:A->bool) UNION (s:A->bool)) =
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (t:A->bool) [13];
        assume (FINITE:(A->bool)->bool) (u:A->bool) /\
               (CARD:(A->bool)->num) (u:A->bool) =
               (CARD:(A->bool)->num) (s:A->bool) [14];
        (CARD:(A->bool)->num) (s:A->bool) <=
        (CARD:(A->bool)->num) (t:A->bool) [15]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [CARD_SUBSET]),6,5,4,3,11,14,13;
        (CARD:(A->bool)->num) (t:A->bool) -
        (CARD:(A->bool)->num) (s:A->bool) +
        (CARD:(A->bool)->num) (s:A->bool) =
        (CARD:(A->bool)->num) (t:A->bool) [16]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUB_ADD),6,5,4,3,11,14,13,15;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [SUBSET_DIFF; CARD_DIFF; FINITE_DIFF]),6,5,4,3,11,14,13,16;
      (t:A->bool) DIFF (u:A->bool) SUBSET (t:A->bool) /\
      (CARD:(A->bool)->num) ((t:A->bool) DIFF (u:A->bool)) +
      (CARD:(A->bool)->num) (s:A->bool) =
      (CARD:(A->bool)->num) (t:A->bool) /\
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      ((t:A->bool) DIFF (u:A->bool) UNION (s:A->bool)) =
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      (t:A->bool) [17]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [HAS_SIZE])),6,5,4,3,11,10,9,12;
      (t:A->bool) DIFF (u:A->bool) SUBSET (t:A->bool) /\
      (CARD:(A->bool)->num) ((t:A->bool) DIFF (u:A->bool)) +
      (CARD:(A->bool)->num) (s:A->bool) =
      (CARD:(A->bool)->num) (t:A->bool) /\
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      ((s:A->bool) UNION (t:A->bool) DIFF (u:A->bool)) =
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      (t:A->bool) [18]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [UNION_COMM]),6,5,4,3,11,10,9,17;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "t DIFF u:A->bool")),6,5,4,3,11,10,9,18;
    (?(t':A->bool).
         (t':A->bool) SUBSET (t:A->bool) /\
         (t':A->bool) HAS_SIZE (CARD:(A->bool)->num) (s:A->bool) /\
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         ((t:A->bool) DIFF (t':A->bool) UNION (s:A->bool)) =
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (t:A->bool))
    ==> (?(t':A->bool).
             (t':A->bool) SUBSET (t:A->bool) /\
             (CARD:(A->bool)->num) (t':A->bool) +
             (CARD:(A->bool)->num) (s:A->bool) =
             (CARD:(A->bool)->num) (t:A->bool) /\
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             ((s:A->bool) UNION (t':A->bool)) =
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (t:A->bool)) [19]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "u:A->bool") STRIP_ASSUME_TAC)),6,5,4,3,8;
    ((t:A->bool) SUBSET
     (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
     (FINITE:(A->bool)->bool) (s:A->bool) /\
     (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
     (s:A->bool) /\
     (s:A->bool) SUBSET
     (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
     (t:A->bool)
     ==> (?(t':A->bool).
              (t':A->bool) SUBSET (t:A->bool) /\
              (t':A->bool) HAS_SIZE (CARD:(A->bool)->num) (s:A->bool) /\
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              ((t:A->bool) DIFF (t':A->bool) UNION (s:A->bool)) =
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (t:A->bool)))
    ==> (?(t':A->bool).
             (t':A->bool) SUBSET (t:A->bool) /\
             (CARD:(A->bool)->num) (t':A->bool) +
             (CARD:(A->bool)->num) (s:A->bool) =
             (CARD:(A->bool)->num) (t:A->bool) /\
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             ((s:A->bool) UNION (t':A->bool)) =
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (t:A->bool)) [20]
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
  ("@binding:Library/matroids.ml:1073:4:MATROID_FINITE_DIM_IMP_SUBSET:0", {miz|!(m:(A)matroid) (s:A->bool).
    (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool)
    ==> (s:A->bool) SUBSET
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [1] by SIMP_TAC [matroid_finite_dim];
|miz}));;

let MATROID_FINITE_DIM_SET = Miz3_inline.prove
 (`!(m:A matroid).
    matroid_finite_dim m (matroid_set m) = matroid_finite_dimensional m`,
  ("@binding:Library/matroids.ml:1077:4:MATROID_FINITE_DIM_SET:0", {miz|!(m:(A)matroid).
    (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    ((matroid_set:(A)matroid->A->bool) (m:(A)matroid)) =
    (matroid_finite_dimensional:(A)matroid->bool) (m:(A)matroid) [1] by REWRITE_TAC [matroid_finite_dim; SUBMATROID_SET; SUBSET_REFL];
|miz}));;

let MATROID_DIM_SET = Miz3_inline.prove
 (`!(m:A matroid).
      matroid_dim m (matroid_set m) = matroid_dimension m`,
  ("@binding:Library/matroids.ml:1082:4:MATROID_DIM_SET:0", {miz|!(m:(A)matroid).
    (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
    ((matroid_set:(A)matroid->A->bool) (m:(A)matroid)) =
    (matroid_dimension:(A)matroid->num) (m:(A)matroid) [1] by REWRITE_TAC [matroid_dim; SUBMATROID_SET];
|miz}));;

let MATROID_FINITE_DIM_SPAN_EQ = Miz3_inline.prove
 (`!(m:A matroid) s.
        matroid_finite_dim m s <=>
        s SUBSET matroid_set m /\ matroid_finite_dim m (matroid_span m s)`,
  ("@binding:Library/matroids.ml:1087:4:MATROID_FINITE_DIM_SPAN_EQ:0", {miz|!(m:(A)matroid) (s:A->bool).
    (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool) =
    ((s:A->bool) SUBSET
     (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
     (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
     ((matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
     (s:A->bool))) [1]
proof
  !(m:(A)matroid) (s:A->bool).
      ((s:A->bool) SUBSET
       (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
       (matroid_finite_dimensional:(A)matroid->bool)
       ((submatroid:(A)matroid->(A->bool)->(A)matroid) (m:(A)matroid)
       (s:A->bool))) =
      ((s:A->bool) SUBSET
       (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
       (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
       (s:A->bool) SUBSET
       (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
       (matroid_finite_dimensional:(A)matroid->bool)
       ((submatroid:(A)matroid->(A->bool)->(A)matroid) (m:(A)matroid)
       ((matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
       (s:A->bool)))) [2]
    by MESON_TAC [SUBMATROID_SPAN; MATROID_SPAN_SUBSET];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [matroid_finite_dim]),2;
|miz}));;

let MATROID_FINITE_DIM_SPAN = Miz3_inline.prove
 (`!(m:A matroid) s.
        s SUBSET matroid_set m
        ==> (matroid_finite_dim m (matroid_span m s) <=>
             matroid_finite_dim m s)`,
  ("@binding:Library/matroids.ml:1094:4:MATROID_FINITE_DIM_SPAN:0", {miz|!(m:(A)matroid) (s:A->bool).
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
    ==> (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
        ((matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (s:A->bool)) =
        (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
        (s:A->bool) [1] by MESON_TAC [MATROID_FINITE_DIM_SPAN_EQ];
|miz}));;

let MATROID_DIM_SPAN = Miz3_inline.prove
 (`!(m:A matroid) s.
        s SUBSET matroid_set m
        ==> matroid_dim m (matroid_span m s) = matroid_dim m s`,
  ("@binding:Library/matroids.ml:1101:4:MATROID_DIM_SPAN:0", {miz|!(m:(A)matroid) (s:A->bool).
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
    ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
        ((matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (s:A->bool)) =
        (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
        (s:A->bool) [1] by SIMP_TAC [matroid_dim; SUBMATROID_SPAN];
|miz}));;

let MATROID_FINITE_DIMENSIONAL = Miz3_inline.prove
 (`!(m:A matroid).
        matroid_finite_dimensional m <=>
        ?b. FINITE b /\
            b SUBSET matroid_set m /\
            matroid_set m SUBSET matroid_span m b`,
  ("@binding:Library/matroids.ml:1107:4:MATROID_FINITE_DIMENSIONAL:0", {miz|!(m:(A)matroid).
    (matroid_finite_dimensional:(A)matroid->bool) (m:(A)matroid) =
    (?(b:A->bool).
         (FINITE:(A->bool)->bool) (b:A->bool) /\
         (b:A->bool) SUBSET
         (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
         (matroid_set:(A)matroid->A->bool) (m:(A)matroid) SUBSET
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (b:A->bool)) [1]
proof
  !(m:(A)matroid).
      (?(b:A->bool).
           (FINITE:(A->bool)->bool) (b:A->bool) /\
           (b:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (b:A->bool) =
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid)) =
      (?(b:A->bool).
           (FINITE:(A->bool)->bool) (b:A->bool) /\
           (b:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) SUBSET
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (b:A->bool)) [2] by MESON_TAC [MATROID_SPAN_EQ_SET];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [matroid_finite_dimensional; matroid_spanning]),2;
|miz}));;

let MATROID_FINITE_DIMENSIONAL_BASIS = Miz3_inline.prove
 (`!(m:A matroid).
        matroid_finite_dimensional m <=>
        ?b. FINITE b /\ matroid_basis m b`,
  ("@binding:Library/matroids.ml:1116:4:MATROID_FINITE_DIMENSIONAL_BASIS:0", {miz|!(m:(A)matroid).
    (matroid_finite_dimensional:(A)matroid->bool) (m:(A)matroid) =
    (?(b:A->bool).
         (FINITE:(A->bool)->bool) (b:A->bool) /\
         (matroid_basis:(A)matroid->(A->bool)->bool) (m:(A)matroid)
         (b:A->bool)) [1]
proof
  !(m:(A)matroid).
      (?(b:A->bool).
           (FINITE:(A->bool)->bool) (b:A->bool) /\
           (matroid_spanning:(A)matroid->(A->bool)->bool)
           (m:(A)matroid)
           (b:A->bool)) =
      (?(b:A->bool).
           (FINITE:(A->bool)->bool) (b:A->bool) /\
           (matroid_basis:(A)matroid->(A->bool)->bool) (m:(A)matroid)
           (b:A->bool)) [2]
    by MESON_TAC [MATROID_SPANNING_CONTAINS_BASIS; FINITE_SUBSET; matroid_basis];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [matroid_finite_dimensional]),2;
|miz}));;

let MATROID_FINITE_DIMENSIONAL_CONTAINS_BASIS = Miz3_inline.prove
 (`!(m:A matroid) s.
        matroid_finite_dimensional m /\ matroid_spanning m s
        ==> ?b. FINITE b /\ b SUBSET s /\ matroid_basis m b`,
  ("@binding:Library/matroids.ml:1124:4:MATROID_FINITE_DIMENSIONAL_CONTAINS_BASIS:0", {miz|!(m:(A)matroid) (s:A->bool).
    (matroid_finite_dimensional:(A)matroid->bool) (m:(A)matroid) /\
    (matroid_spanning:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool)
    ==> (?(b:A->bool).
             (FINITE:(A->bool)->bool) (b:A->bool) /\
             (b:A->bool) SUBSET (s:A->bool) /\
             (matroid_basis:(A)matroid->(A->bool)->bool) (m:(A)matroid)
             (b:A->bool)) [1]
proof
  !(s:A->bool) (m:(A)matroid).
      (matroid_spanning:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (s:A->bool)
      ==> (matroid_finite_dimensional:(A)matroid->bool) (m:(A)matroid)
      ==> (?(b:A->bool).
               (FINITE:(A->bool)->bool) (b:A->bool) /\
               (b:A->bool) SUBSET (s:A->bool) /\
               (matroid_basis:(A)matroid->(A->bool)->bool)
               (m:(A)matroid)
               (b:A->bool)) [2]
  proof
    let s be A->bool;
    let m be (A)matroid;
    assume (matroid_spanning:(A)matroid->(A->bool)->bool)
           (m:(A)matroid)
           (s:A->bool) [3];
    assume (matroid_finite_dimensional:(A)matroid->bool) (m:(A)matroid) [4];
    (matroid_spanning:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool)
    ==> (?(b:A->bool).
             (FINITE:(A->bool)->bool) (b:A->bool) /\
             (matroid_basis:(A)matroid->(A->bool)->bool) (m:(A)matroid)
             (b:A->bool))
    ==> (?(b:A->bool).
             (b:A->bool) SUBSET (s:A->bool) /\
             (matroid_basis:(A)matroid->(A->bool)->bool) (m:(A)matroid)
             (b:A->bool))
    ==> (?(b:A->bool).
             (FINITE:(A->bool)->bool) (b:A->bool) /\
             (b:A->bool) SUBSET (s:A->bool) /\
             (matroid_basis:(A)matroid->(A->bool)->bool) (m:(A)matroid)
             (b:A->bool)) [5]
    proof
      assume (matroid_spanning:(A)matroid->(A->bool)->bool)
             (m:(A)matroid)
             (s:A->bool) [6];
      assume ?(b:A->bool).
                 (FINITE:(A->bool)->bool) (b:A->bool) /\
                 (matroid_basis:(A)matroid->(A->bool)->bool)
                 (m:(A)matroid)
                 (b:A->bool) [7];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [MATROID_BASES_FINITE]),7,6;
    (?(b:A->bool).
         (b:A->bool) SUBSET (s:A->bool) /\
         (matroid_basis:(A)matroid->(A->bool)->bool) (m:(A)matroid)
         (b:A->bool))
    ==> (?(b:A->bool).
             (FINITE:(A->bool)->bool) (b:A->bool) /\
             (b:A->bool) SUBSET (s:A->bool) /\
             (matroid_basis:(A)matroid->(A->bool)->bool) (m:(A)matroid)
             (b:A->bool)) [8]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [MATROID_FINITE_DIMENSIONAL_BASIS])),4,3,5;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP MATROID_SPANNING_CONTAINS_BASIS))),4,3,8;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let MATROID_FINITE_DIMENSIONAL_ANY = Miz3_inline.prove
 (`!(m:A matroid) b.
        matroid_basis m b
        ==> (matroid_finite_dimensional (m:A matroid) <=> FINITE b)`,
  ("@binding:Library/matroids.ml:1133:4:MATROID_FINITE_DIMENSIONAL_ANY:0", {miz|!(m:(A)matroid) (b:A->bool).
    (matroid_basis:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (b:A->bool)
    ==> (matroid_finite_dimensional:(A)matroid->bool) (m:(A)matroid) =
        (FINITE:(A->bool)->bool) (b:A->bool) [1] by MESON_TAC
  [MATROID_FINITE_DIMENSIONAL_BASIS;
  MATROID_BASES_FINITE;
  MATROID_BASIS_EXISTS];
|miz}));;

let [MATROID_FINITE_DIM; MATROID_FINITE_DIM_SUBSET; MATROID_FINITE_DIM_BASIS] =
    [(Miz3_inline.theorem "@binding:Library/matroids.ml:1140:5:MATROID_FINITE_DIM:0" {miz|!(m:(A)matroid) (s:A->bool).
    (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool) =
    (?(b:A->bool).
         (FINITE:(A->bool)->bool) (b:A->bool) /\
         (b:A->bool) SUBSET
         (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
         (s:A->bool) SUBSET
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (b:A->bool)) [1]
proof
  !(m:(A)matroid) (s:A->bool).
      (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (s:A->bool) =
      (?(b:A->bool).
           (FINITE:(A->bool)->bool) (b:A->bool) /\
           (b:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
           (s:A->bool) SUBSET
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (b:A->bool)) /\
      (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (s:A->bool) =
      ((s:A->bool) SUBSET
       (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
       (?(b:A->bool).
            (FINITE:(A->bool)->bool) (b:A->bool) /\
            (b:A->bool) SUBSET (s:A->bool) /\
            (s:A->bool) SUBSET
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (b:A->bool))) /\
      (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (s:A->bool) =
      ((s:A->bool) SUBSET
       (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
       (?(b:A->bool).
            (FINITE:(A->bool)->bool) (b:A->bool) /\
            (b:A->bool) SUBSET (s:A->bool) /\
            (matroid_independent:(A)matroid->(A->bool)->bool)
            (m:(A)matroid)
            (b:A->bool) /\
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (b:A->bool) =
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (s:A->bool))) [2]
  proof
    let m be (A)matroid;
    let s be A->bool;
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (?(b:A->bool).
         (FINITE:(A->bool)->bool) (b:A->bool) /\
         (b:A->bool) SUBSET (s:A->bool) /\
         (matroid_independent:(A)matroid->(A->bool)->bool)
         (m:(A)matroid)
         (b:A->bool) /\
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (b:A->bool) =
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (s:A->bool))
    ==> (s:A->bool) SUBSET
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
        (?(b:A->bool).
             (FINITE:(A->bool)->bool) (b:A->bool) /\
             (b:A->bool) SUBSET (s:A->bool) /\
             (s:A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (b:A->bool)) [3] by ASM SET_TAC [MATROID_SPAN_SUPERSET];
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (?(b:A->bool).
         (FINITE:(A->bool)->bool) (b:A->bool) /\
         (b:A->bool) SUBSET (s:A->bool) /\
         (s:A->bool) SUBSET
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (b:A->bool))
    ==> (?(b:A->bool).
             (FINITE:(A->bool)->bool) (b:A->bool) /\
             (b:A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s:A->bool) /\
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (b:A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s:A->bool) /\
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s:A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (b:A->bool)) [4]
      by MESON_TAC [MATROID_SPAN_MINIMAL; MATROID_SPAN_SUPERSET; SUBSET_TRANS];
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (?(b:A->bool).
         (FINITE:(A->bool)->bool) (b:A->bool) /\
         (b:A->bool) SUBSET (s:A->bool) /\
         (s:A->bool) SUBSET
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (b:A->bool))
    ==> (?(b:A->bool).
             (FINITE:(A->bool)->bool) (b:A->bool) /\
             (b:A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s:A->bool) /\
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (b:A->bool) =
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s:A->bool)) [5]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM SUBSET_ANTISYM_EQ]),4;
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (?(b:A->bool).
         (FINITE:(A->bool)->bool) (b:A->bool) /\
         (b:A->bool) SUBSET
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (s:A->bool) /\
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (b:A->bool) =
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (s:A->bool))
    ==> (?(b:A->bool).
             (FINITE:(A->bool)->bool) (b:A->bool) /\
             (b:A->bool) SUBSET
             (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
             (s:A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (b:A->bool)) [6]
      by MESON_TAC [SUBSET_MATROID_SPAN; MATROID_SPAN_SUBSET; SUBSET];
    !(c:A->bool).
        (s:A->bool) SUBSET
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (c:A->bool)
        ==> (c:A->bool) SUBSET
            (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
        ==> (FINITE:(A->bool)->bool) (c:A->bool)
        ==> (s:A->bool) SUBSET
            (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
            (?(b:A->bool).
                 (FINITE:(A->bool)->bool) (b:A->bool) /\
                 (b:A->bool) SUBSET (s:A->bool) /\
                 (matroid_independent:(A)matroid->(A->bool)->bool)
                 (m:(A)matroid)
                 (b:A->bool) /\
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (b:A->bool) =
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s:A->bool)) [7]
    proof
      let c be A->bool;
      assume (s:A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (c:A->bool) [8];
      assume (c:A->bool) SUBSET
             (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [9];
      assume (FINITE:(A->bool)->bool) (c:A->bool) [10];
      (s:A->bool) SUBSET
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [11]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM SET_TAC [MATROID_SPAN_SUBSET]),10,9,8;
      (s:A->bool) SUBSET
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
      ==> (?(b:A->bool).
               (FINITE:(A->bool)->bool) (b:A->bool) /\
               (b:A->bool) SUBSET (s:A->bool) /\
               (matroid_independent:(A)matroid->(A->bool)->bool)
               (m:(A)matroid)
               (b:A->bool) /\
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (b:A->bool) =
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (s:A->bool)) [12]
      proof
        assume (s:A->bool) SUBSET
               (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [13];
        !(b:A->bool).
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (b:A->bool) =
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (s:A->bool)
            ==> (matroid_independent:(A)matroid->(A->bool)->bool)
                (m:(A)matroid)
                (b:A->bool)
            ==> (b:A->bool) SUBSET (s:A->bool)
            ==> (FINITE:(A->bool)->bool) (b:A->bool) [14]
        proof
          let b be A->bool;
          assume (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (b:A->bool) =
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s:A->bool) [15];
          assume (matroid_independent:(A)matroid->(A->bool)->bool)
                 (m:(A)matroid)
                 (b:A->bool) [16];
          assume (b:A->bool) SUBSET (s:A->bool) [17];
          ((FINITE:(A->bool)->bool) (c:A->bool) /\
           (c:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
           (matroid_independent:(A)matroid->(A->bool)->bool)
           (m:(A)matroid)
           (b:A->bool) /\
           (b:A->bool) SUBSET
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (c:A->bool)
           ==> (FINITE:(A->bool)->bool) (b:A->bool) /\
               (CARD:(A->bool)->num) (b:A->bool) <=
               (CARD:(A->bool)->num) (c:A->bool))
          ==> (FINITE:(A->bool)->bool) (b:A->bool) [18]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC [MATROID_SPAN_SUBSET; MATROID_SPAN_SUPERSET]),10,9,8,13,17,16,15;
          (FINITE:(A->bool)->bool) (b:A->bool) [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "m:A matroid";
     parse_term "b:A->bool";
     parse_term "c:A->bool"] MATROID_INDEPENDENT_CARD_LE_SPAN_FINITE)),10,9,8,13,17,16,15,18;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),10,9,8,13,17,16,15,19;
        !(b:A->bool).
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (b:A->bool) =
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (s:A->bool)
            ==> (matroid_independent:(A)matroid->(A->bool)->bool)
                (m:(A)matroid)
                (b:A->bool)
            ==> (b:A->bool) SUBSET (s:A->bool)
            ==> (b:A->bool) SUBSET (s:A->bool) [20]
        proof
          let b be A->bool;
          assume (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (b:A->bool) =
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s:A->bool) [21];
          assume (matroid_independent:(A)matroid->(A->bool)->bool)
                 (m:(A)matroid)
                 (b:A->bool) [22];
          assume (b:A->bool) SUBSET (s:A->bool) [23];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),10,9,8,13,23,22,21;
        !(b:A->bool).
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (b:A->bool) =
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (s:A->bool)
            ==> (matroid_independent:(A)matroid->(A->bool)->bool)
                (m:(A)matroid)
                (b:A->bool)
            ==> (b:A->bool) SUBSET (s:A->bool)
            ==> (matroid_independent:(A)matroid->(A->bool)->bool)
                (m:(A)matroid)
                (b:A->bool) [24]
        proof
          let b be A->bool;
          assume (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (b:A->bool) =
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s:A->bool) [25];
          assume (matroid_independent:(A)matroid->(A->bool)->bool)
                 (m:(A)matroid)
                 (b:A->bool) [26];
          assume (b:A->bool) SUBSET (s:A->bool) [27];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),10,9,8,13,27,26,25;
        !(b:A->bool).
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (b:A->bool) =
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (s:A->bool)
            ==> (matroid_independent:(A)matroid->(A->bool)->bool)
                (m:(A)matroid)
                (b:A->bool)
            ==> (b:A->bool) SUBSET (s:A->bool)
            ==> (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                (b:A->bool) =
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                (s:A->bool) [28]
        proof
          let b be A->bool;
          assume (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (b:A->bool) =
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s:A->bool) [29];
          assume (matroid_independent:(A)matroid->(A->bool)->bool)
                 (m:(A)matroid)
                 (b:A->bool) [30];
          assume (b:A->bool) SUBSET (s:A->bool) [31];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),10,9,8,13,31,30,29;
        !(b:A->bool).
            (b:A->bool) SUBSET (s:A->bool) /\
            (matroid_independent:(A)matroid->(A->bool)->bool)
            (m:(A)matroid)
            (b:A->bool) /\
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (b:A->bool) =
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (s:A->bool)
            ==> (FINITE:(A->bool)->bool) (b:A->bool) /\
                (b:A->bool) SUBSET (s:A->bool) /\
                (matroid_independent:(A)matroid->(A->bool)->bool)
                (m:(A)matroid)
                (b:A->bool) /\
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                (b:A->bool) =
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                (s:A->bool) [32]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 4 (REPEAT STRIP_TAC),10,9,8,13,14,20,24,28;
        (?(b:A->bool).
             (b:A->bool) SUBSET (s:A->bool) /\
             (matroid_independent:(A)matroid->(A->bool)->bool)
             (m:(A)matroid)
             (b:A->bool) /\
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (b:A->bool) =
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s:A->bool))
        ==> (?(b:A->bool).
                 (FINITE:(A->bool)->bool) (b:A->bool) /\
                 (b:A->bool) SUBSET (s:A->bool) /\
                 (matroid_independent:(A)matroid->(A->bool)->bool)
                 (m:(A)matroid)
                 (b:A->bool) /\
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (b:A->bool) =
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s:A->bool)) [33]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),10,9,8,13,32;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP MATROID_SUBSET_CONTAINS_BASIS))),10,9,8,13,33;
      (s:A->bool) SUBSET
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
      ((s:A->bool) SUBSET
       (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
       ==> (?(b:A->bool).
                (FINITE:(A->bool)->bool) (b:A->bool) /\
                (b:A->bool) SUBSET (s:A->bool) /\
                (matroid_independent:(A)matroid->(A->bool)->bool)
                (m:(A)matroid)
                (b:A->bool) /\
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                (b:A->bool) =
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                (s:A->bool))) [34]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),10,9,8,11,12;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "p /\\ (p ==> q) ==> p /\\ q"))),10,9,8,34;
    (?(b:A->bool).
         (FINITE:(A->bool)->bool) (b:A->bool) /\
         (b:A->bool) SUBSET
         (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
         (s:A->bool) SUBSET
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (b:A->bool))
    ==> (s:A->bool) SUBSET
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
        (?(b:A->bool).
             (FINITE:(A->bool)->bool) (b:A->bool) /\
             (b:A->bool) SUBSET (s:A->bool) /\
             (matroid_independent:(A)matroid->(A->bool)->bool)
             (m:(A)matroid)
             (b:A->bool) /\
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (b:A->bool) =
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s:A->bool)) [35]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "c:A->bool") STRIP_ASSUME_TAC)),7;
    ((s:A->bool) SUBSET
     (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
     (?(b:A->bool).
          (FINITE:(A->bool)->bool) (b:A->bool) /\
          (b:A->bool) SUBSET (s:A->bool) /\
          (s:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool))
     ==> (?(b:A->bool).
              (FINITE:(A->bool)->bool) (b:A->bool) /\
              (b:A->bool) SUBSET
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (s:A->bool) /\
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (b:A->bool) =
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (s:A->bool))) /\
    ((s:A->bool) SUBSET
     (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
     (?(b:A->bool).
          (FINITE:(A->bool)->bool) (b:A->bool) /\
          (b:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (s:A->bool) /\
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool) =
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (s:A->bool))
     ==> (?(b:A->bool).
              (FINITE:(A->bool)->bool) (b:A->bool) /\
              (b:A->bool) SUBSET
              (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
              (s:A->bool) SUBSET
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (b:A->bool))) /\
    ((?(b:A->bool).
          (FINITE:(A->bool)->bool) (b:A->bool) /\
          (b:A->bool) SUBSET
          (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
          (s:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool))
     ==> (s:A->bool) SUBSET
         (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
         (?(b:A->bool).
              (FINITE:(A->bool)->bool) (b:A->bool) /\
              (b:A->bool) SUBSET (s:A->bool) /\
              (matroid_independent:(A)matroid->(A->bool)->bool)
              (m:(A)matroid)
              (b:A->bool) /\
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (b:A->bool) =
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (s:A->bool))) [36]
      by MIZ3_HOL_BRANCHES [] 3 (REPEAT CONJ_TAC),5,6,35;
    ((s:A->bool) SUBSET
     (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
     (?(b:A->bool).
          (FINITE:(A->bool)->bool) (b:A->bool) /\
          (b:A->bool) SUBSET (s:A->bool) /\
          (s:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool))
     ==> (?(b:A->bool).
              (FINITE:(A->bool)->bool) (b:A->bool) /\
              (b:A->bool) SUBSET
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (s:A->bool) /\
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (b:A->bool) =
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (s:A->bool))) /\
    (~((s:A->bool) SUBSET
       (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
       ==> ~(?(b:A->bool).
                 (FINITE:(A->bool)->bool) (b:A->bool) /\
                 (b:A->bool) SUBSET
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s:A->bool) /\
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (b:A->bool) =
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s:A->bool)))
     ==> (?(b:A->bool).
              (FINITE:(A->bool)->bool) (b:A->bool) /\
              (b:A->bool) SUBSET
              (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
              (s:A->bool) SUBSET
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (b:A->bool))) /\
    ((?(b:A->bool).
          (FINITE:(A->bool)->bool) (b:A->bool) /\
          (b:A->bool) SUBSET
          (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
          (s:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool))
     ==> (s:A->bool) SUBSET
         (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
         (?(b:A->bool).
              (FINITE:(A->bool)->bool) (b:A->bool) /\
              (b:A->bool) SUBSET (s:A->bool) /\
              (matroid_independent:(A)matroid->(A->bool)->bool)
              (m:(A)matroid)
              (b:A->bool) /\
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (b:A->bool) =
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (s:A->bool))) [37]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_IMP]),36;
    ((s:A->bool) SUBSET
     (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
     (?(b:A->bool).
          (FINITE:(A->bool)->bool) (b:A->bool) /\
          (b:A->bool) SUBSET (s:A->bool) /\
          (s:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool))
     ==> ~((s:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
           ==> ~(matroid_finite_dimensional:(A)matroid->bool)
                ((submatroid:(A)matroid->(A->bool)->(A)matroid)
                 (m:(A)matroid)
                (s:A->bool)))) /\
    (~((s:A->bool) SUBSET
       (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
       ==> ~(matroid_finite_dimensional:(A)matroid->bool)
            ((submatroid:(A)matroid->(A->bool)->(A)matroid)
             (m:(A)matroid)
            (s:A->bool)))
     ==> (?(b:A->bool).
              (FINITE:(A->bool)->bool) (b:A->bool) /\
              (b:A->bool) SUBSET
              (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
              (s:A->bool) SUBSET
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (b:A->bool))) /\
    ((?(b:A->bool).
          (FINITE:(A->bool)->bool) (b:A->bool) /\
          (b:A->bool) SUBSET
          (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
          (s:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool))
     ==> (s:A->bool) SUBSET
         (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
         (?(b:A->bool).
              (FINITE:(A->bool)->bool) (b:A->bool) /\
              (b:A->bool) SUBSET (s:A->bool) /\
              (matroid_independent:(A)matroid->(A->bool)->bool)
              (m:(A)matroid)
              (b:A->bool) /\
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (b:A->bool) =
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (s:A->bool))) [38] by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [matroid_finite_dimensional;
  SUBMATROID_SUBSET;
  MATROID_SPANNING_SUBMATROID]),37;
    ((s:A->bool) SUBSET
     (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
     (?(b:A->bool).
          (FINITE:(A->bool)->bool) (b:A->bool) /\
          (b:A->bool) SUBSET (s:A->bool) /\
          (s:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool))
     ==> (matroid_finite_dim:(A)matroid->(A->bool)->bool)
         (m:(A)matroid)
         (s:A->bool)) /\
    ((matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
     (s:A->bool)
     ==> (?(b:A->bool).
              (FINITE:(A->bool)->bool) (b:A->bool) /\
              (b:A->bool) SUBSET
              (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
              (s:A->bool) SUBSET
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (b:A->bool))) /\
    ((?(b:A->bool).
          (FINITE:(A->bool)->bool) (b:A->bool) /\
          (b:A->bool) SUBSET
          (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
          (s:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool))
     ==> (s:A->bool) SUBSET
         (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
         (?(b:A->bool).
              (FINITE:(A->bool)->bool) (b:A->bool) /\
              (b:A->bool) SUBSET (s:A->bool) /\
              (matroid_independent:(A)matroid->(A->bool)->bool)
              (m:(A)matroid)
              (b:A->bool) /\
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (b:A->bool) =
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (s:A->bool))) [39] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [ONCE_REWRITE_RULE [TAUT (parse_term "p /\\ q <=> ~(p ==> ~q)")]
     matroid_finite_dim]),38;
    ((s:A->bool) SUBSET
     (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
     (?(b:A->bool).
          (FINITE:(A->bool)->bool) (b:A->bool) /\
          (b:A->bool) SUBSET (s:A->bool) /\
          (matroid_independent:(A)matroid->(A->bool)->bool)
          (m:(A)matroid)
          (b:A->bool) /\
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool) =
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (s:A->bool))
     ==> (s:A->bool) SUBSET
         (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
         (?(b:A->bool).
              (FINITE:(A->bool)->bool) (b:A->bool) /\
              (b:A->bool) SUBSET (s:A->bool) /\
              (s:A->bool) SUBSET
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (b:A->bool))) /\
    ((s:A->bool) SUBSET
     (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
     (?(b:A->bool).
          (FINITE:(A->bool)->bool) (b:A->bool) /\
          (b:A->bool) SUBSET (s:A->bool) /\
          (s:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool))
     ==> (matroid_finite_dim:(A)matroid->(A->bool)->bool)
         (m:(A)matroid)
         (s:A->bool)) /\
    ((matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
     (s:A->bool)
     ==> (?(b:A->bool).
              (FINITE:(A->bool)->bool) (b:A->bool) /\
              (b:A->bool) SUBSET
              (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
              (s:A->bool) SUBSET
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (b:A->bool))) /\
    ((?(b:A->bool).
          (FINITE:(A->bool)->bool) (b:A->bool) /\
          (b:A->bool) SUBSET
          (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
          (s:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool))
     ==> (s:A->bool) SUBSET
         (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
         (?(b:A->bool).
              (FINITE:(A->bool)->bool) (b:A->bool) /\
              (b:A->bool) SUBSET (s:A->bool) /\
              (matroid_independent:(A)matroid->(A->bool)->bool)
              (m:(A)matroid)
              (b:A->bool) /\
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (b:A->bool) =
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (s:A->bool))) [40]
      by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),3,39;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term
        "(s ==> r) /\\ (r ==> p) /\\ (p ==> q) /\\ (q ==> s)\n    ==> (p <=> q) /\\ (p <=> r) /\\ (p <=> s)"))),40;
  (!(m:(A)matroid) (s:A->bool).
       (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
       (s:A->bool) =
       (?(b:A->bool).
            (FINITE:(A->bool)->bool) (b:A->bool) /\
            (b:A->bool) SUBSET
            (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
            (s:A->bool) SUBSET
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (b:A->bool))) /\
  (!(m:(A)matroid) (s:A->bool).
       (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
       (s:A->bool) =
       ((s:A->bool) SUBSET
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
        (?(b:A->bool).
             (FINITE:(A->bool)->bool) (b:A->bool) /\
             (b:A->bool) SUBSET (s:A->bool) /\
             (s:A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (b:A->bool)))) /\
  (!(m:(A)matroid) (s:A->bool).
       (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
       (s:A->bool) =
       ((s:A->bool) SUBSET
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
        (?(b:A->bool).
             (FINITE:(A->bool)->bool) (b:A->bool) /\
             (b:A->bool) SUBSET (s:A->bool) /\
             (matroid_independent:(A)matroid->(A->bool)->bool)
             (m:(A)matroid)
             (b:A->bool) /\
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (b:A->bool) =
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s:A->bool)))) [41]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!(m:A matroid) s.\n        matroid_finite_dim m s <=>\n        ?b. FINITE b /\\ b SUBSET matroid_set m /\\ s SUBSET matroid_span m b) /\\\n   (!(m:A matroid) s.\n        matroid_finite_dim m s <=>\n        s SUBSET matroid_set m /\\\n        ?b. FINITE b /\\ b SUBSET s /\\ s SUBSET matroid_span m b) /\\\n   (!(m:A matroid) s.\n        matroid_finite_dim m s <=>\n        s SUBSET matroid_set m /\\\n        ?b. FINITE b /\\\n            b SUBSET s /\\\n            matroid_independent m b /\\\n            matroid_span m b = matroid_span m s)") (fun th -> ACCEPT_TAC (List.nth (CONJUNCTS th) 0))),41;
|miz});(Miz3_inline.theorem "@binding:Library/matroids.ml:1140:25:MATROID_FINITE_DIM_SUBSET:0" {miz|!(m:(A)matroid) (s:A->bool).
    (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool) =
    ((s:A->bool) SUBSET
     (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
     (?(b:A->bool).
          (FINITE:(A->bool)->bool) (b:A->bool) /\
          (b:A->bool) SUBSET (s:A->bool) /\
          (s:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool))) [1]
proof
  !(m:(A)matroid) (s:A->bool).
      (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (s:A->bool) =
      (?(b:A->bool).
           (FINITE:(A->bool)->bool) (b:A->bool) /\
           (b:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
           (s:A->bool) SUBSET
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (b:A->bool)) /\
      (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (s:A->bool) =
      ((s:A->bool) SUBSET
       (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
       (?(b:A->bool).
            (FINITE:(A->bool)->bool) (b:A->bool) /\
            (b:A->bool) SUBSET (s:A->bool) /\
            (s:A->bool) SUBSET
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (b:A->bool))) /\
      (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (s:A->bool) =
      ((s:A->bool) SUBSET
       (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
       (?(b:A->bool).
            (FINITE:(A->bool)->bool) (b:A->bool) /\
            (b:A->bool) SUBSET (s:A->bool) /\
            (matroid_independent:(A)matroid->(A->bool)->bool)
            (m:(A)matroid)
            (b:A->bool) /\
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (b:A->bool) =
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (s:A->bool))) [2]
  proof
    let m be (A)matroid;
    let s be A->bool;
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (?(b:A->bool).
         (FINITE:(A->bool)->bool) (b:A->bool) /\
         (b:A->bool) SUBSET (s:A->bool) /\
         (matroid_independent:(A)matroid->(A->bool)->bool)
         (m:(A)matroid)
         (b:A->bool) /\
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (b:A->bool) =
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (s:A->bool))
    ==> (s:A->bool) SUBSET
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
        (?(b:A->bool).
             (FINITE:(A->bool)->bool) (b:A->bool) /\
             (b:A->bool) SUBSET (s:A->bool) /\
             (s:A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (b:A->bool)) [3] by ASM SET_TAC [MATROID_SPAN_SUPERSET];
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (?(b:A->bool).
         (FINITE:(A->bool)->bool) (b:A->bool) /\
         (b:A->bool) SUBSET (s:A->bool) /\
         (s:A->bool) SUBSET
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (b:A->bool))
    ==> (?(b:A->bool).
             (FINITE:(A->bool)->bool) (b:A->bool) /\
             (b:A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s:A->bool) /\
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (b:A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s:A->bool) /\
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s:A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (b:A->bool)) [4]
      by MESON_TAC [MATROID_SPAN_MINIMAL; MATROID_SPAN_SUPERSET; SUBSET_TRANS];
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (?(b:A->bool).
         (FINITE:(A->bool)->bool) (b:A->bool) /\
         (b:A->bool) SUBSET (s:A->bool) /\
         (s:A->bool) SUBSET
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (b:A->bool))
    ==> (?(b:A->bool).
             (FINITE:(A->bool)->bool) (b:A->bool) /\
             (b:A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s:A->bool) /\
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (b:A->bool) =
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s:A->bool)) [5]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM SUBSET_ANTISYM_EQ]),4;
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (?(b:A->bool).
         (FINITE:(A->bool)->bool) (b:A->bool) /\
         (b:A->bool) SUBSET
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (s:A->bool) /\
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (b:A->bool) =
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (s:A->bool))
    ==> (?(b:A->bool).
             (FINITE:(A->bool)->bool) (b:A->bool) /\
             (b:A->bool) SUBSET
             (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
             (s:A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (b:A->bool)) [6]
      by MESON_TAC [SUBSET_MATROID_SPAN; MATROID_SPAN_SUBSET; SUBSET];
    !(c:A->bool).
        (s:A->bool) SUBSET
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (c:A->bool)
        ==> (c:A->bool) SUBSET
            (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
        ==> (FINITE:(A->bool)->bool) (c:A->bool)
        ==> (s:A->bool) SUBSET
            (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
            (?(b:A->bool).
                 (FINITE:(A->bool)->bool) (b:A->bool) /\
                 (b:A->bool) SUBSET (s:A->bool) /\
                 (matroid_independent:(A)matroid->(A->bool)->bool)
                 (m:(A)matroid)
                 (b:A->bool) /\
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (b:A->bool) =
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s:A->bool)) [7]
    proof
      let c be A->bool;
      assume (s:A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (c:A->bool) [8];
      assume (c:A->bool) SUBSET
             (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [9];
      assume (FINITE:(A->bool)->bool) (c:A->bool) [10];
      (s:A->bool) SUBSET
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [11]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM SET_TAC [MATROID_SPAN_SUBSET]),10,9,8;
      (s:A->bool) SUBSET
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
      ==> (?(b:A->bool).
               (FINITE:(A->bool)->bool) (b:A->bool) /\
               (b:A->bool) SUBSET (s:A->bool) /\
               (matroid_independent:(A)matroid->(A->bool)->bool)
               (m:(A)matroid)
               (b:A->bool) /\
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (b:A->bool) =
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (s:A->bool)) [12]
      proof
        assume (s:A->bool) SUBSET
               (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [13];
        !(b:A->bool).
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (b:A->bool) =
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (s:A->bool)
            ==> (matroid_independent:(A)matroid->(A->bool)->bool)
                (m:(A)matroid)
                (b:A->bool)
            ==> (b:A->bool) SUBSET (s:A->bool)
            ==> (FINITE:(A->bool)->bool) (b:A->bool) [14]
        proof
          let b be A->bool;
          assume (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (b:A->bool) =
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s:A->bool) [15];
          assume (matroid_independent:(A)matroid->(A->bool)->bool)
                 (m:(A)matroid)
                 (b:A->bool) [16];
          assume (b:A->bool) SUBSET (s:A->bool) [17];
          ((FINITE:(A->bool)->bool) (c:A->bool) /\
           (c:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
           (matroid_independent:(A)matroid->(A->bool)->bool)
           (m:(A)matroid)
           (b:A->bool) /\
           (b:A->bool) SUBSET
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (c:A->bool)
           ==> (FINITE:(A->bool)->bool) (b:A->bool) /\
               (CARD:(A->bool)->num) (b:A->bool) <=
               (CARD:(A->bool)->num) (c:A->bool))
          ==> (FINITE:(A->bool)->bool) (b:A->bool) [18]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC [MATROID_SPAN_SUBSET; MATROID_SPAN_SUPERSET]),10,9,8,13,17,16,15;
          (FINITE:(A->bool)->bool) (b:A->bool) [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "m:A matroid";
     parse_term "b:A->bool";
     parse_term "c:A->bool"] MATROID_INDEPENDENT_CARD_LE_SPAN_FINITE)),10,9,8,13,17,16,15,18;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),10,9,8,13,17,16,15,19;
        !(b:A->bool).
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (b:A->bool) =
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (s:A->bool)
            ==> (matroid_independent:(A)matroid->(A->bool)->bool)
                (m:(A)matroid)
                (b:A->bool)
            ==> (b:A->bool) SUBSET (s:A->bool)
            ==> (b:A->bool) SUBSET (s:A->bool) [20]
        proof
          let b be A->bool;
          assume (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (b:A->bool) =
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s:A->bool) [21];
          assume (matroid_independent:(A)matroid->(A->bool)->bool)
                 (m:(A)matroid)
                 (b:A->bool) [22];
          assume (b:A->bool) SUBSET (s:A->bool) [23];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),10,9,8,13,23,22,21;
        !(b:A->bool).
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (b:A->bool) =
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (s:A->bool)
            ==> (matroid_independent:(A)matroid->(A->bool)->bool)
                (m:(A)matroid)
                (b:A->bool)
            ==> (b:A->bool) SUBSET (s:A->bool)
            ==> (matroid_independent:(A)matroid->(A->bool)->bool)
                (m:(A)matroid)
                (b:A->bool) [24]
        proof
          let b be A->bool;
          assume (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (b:A->bool) =
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s:A->bool) [25];
          assume (matroid_independent:(A)matroid->(A->bool)->bool)
                 (m:(A)matroid)
                 (b:A->bool) [26];
          assume (b:A->bool) SUBSET (s:A->bool) [27];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),10,9,8,13,27,26,25;
        !(b:A->bool).
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (b:A->bool) =
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (s:A->bool)
            ==> (matroid_independent:(A)matroid->(A->bool)->bool)
                (m:(A)matroid)
                (b:A->bool)
            ==> (b:A->bool) SUBSET (s:A->bool)
            ==> (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                (b:A->bool) =
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                (s:A->bool) [28]
        proof
          let b be A->bool;
          assume (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (b:A->bool) =
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s:A->bool) [29];
          assume (matroid_independent:(A)matroid->(A->bool)->bool)
                 (m:(A)matroid)
                 (b:A->bool) [30];
          assume (b:A->bool) SUBSET (s:A->bool) [31];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),10,9,8,13,31,30,29;
        !(b:A->bool).
            (b:A->bool) SUBSET (s:A->bool) /\
            (matroid_independent:(A)matroid->(A->bool)->bool)
            (m:(A)matroid)
            (b:A->bool) /\
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (b:A->bool) =
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (s:A->bool)
            ==> (FINITE:(A->bool)->bool) (b:A->bool) /\
                (b:A->bool) SUBSET (s:A->bool) /\
                (matroid_independent:(A)matroid->(A->bool)->bool)
                (m:(A)matroid)
                (b:A->bool) /\
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                (b:A->bool) =
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                (s:A->bool) [32]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 4 (REPEAT STRIP_TAC),10,9,8,13,14,20,24,28;
        (?(b:A->bool).
             (b:A->bool) SUBSET (s:A->bool) /\
             (matroid_independent:(A)matroid->(A->bool)->bool)
             (m:(A)matroid)
             (b:A->bool) /\
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (b:A->bool) =
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s:A->bool))
        ==> (?(b:A->bool).
                 (FINITE:(A->bool)->bool) (b:A->bool) /\
                 (b:A->bool) SUBSET (s:A->bool) /\
                 (matroid_independent:(A)matroid->(A->bool)->bool)
                 (m:(A)matroid)
                 (b:A->bool) /\
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (b:A->bool) =
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s:A->bool)) [33]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),10,9,8,13,32;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP MATROID_SUBSET_CONTAINS_BASIS))),10,9,8,13,33;
      (s:A->bool) SUBSET
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
      ((s:A->bool) SUBSET
       (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
       ==> (?(b:A->bool).
                (FINITE:(A->bool)->bool) (b:A->bool) /\
                (b:A->bool) SUBSET (s:A->bool) /\
                (matroid_independent:(A)matroid->(A->bool)->bool)
                (m:(A)matroid)
                (b:A->bool) /\
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                (b:A->bool) =
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                (s:A->bool))) [34]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),10,9,8,11,12;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "p /\\ (p ==> q) ==> p /\\ q"))),10,9,8,34;
    (?(b:A->bool).
         (FINITE:(A->bool)->bool) (b:A->bool) /\
         (b:A->bool) SUBSET
         (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
         (s:A->bool) SUBSET
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (b:A->bool))
    ==> (s:A->bool) SUBSET
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
        (?(b:A->bool).
             (FINITE:(A->bool)->bool) (b:A->bool) /\
             (b:A->bool) SUBSET (s:A->bool) /\
             (matroid_independent:(A)matroid->(A->bool)->bool)
             (m:(A)matroid)
             (b:A->bool) /\
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (b:A->bool) =
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s:A->bool)) [35]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "c:A->bool") STRIP_ASSUME_TAC)),7;
    ((s:A->bool) SUBSET
     (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
     (?(b:A->bool).
          (FINITE:(A->bool)->bool) (b:A->bool) /\
          (b:A->bool) SUBSET (s:A->bool) /\
          (s:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool))
     ==> (?(b:A->bool).
              (FINITE:(A->bool)->bool) (b:A->bool) /\
              (b:A->bool) SUBSET
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (s:A->bool) /\
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (b:A->bool) =
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (s:A->bool))) /\
    ((s:A->bool) SUBSET
     (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
     (?(b:A->bool).
          (FINITE:(A->bool)->bool) (b:A->bool) /\
          (b:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (s:A->bool) /\
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool) =
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (s:A->bool))
     ==> (?(b:A->bool).
              (FINITE:(A->bool)->bool) (b:A->bool) /\
              (b:A->bool) SUBSET
              (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
              (s:A->bool) SUBSET
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (b:A->bool))) /\
    ((?(b:A->bool).
          (FINITE:(A->bool)->bool) (b:A->bool) /\
          (b:A->bool) SUBSET
          (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
          (s:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool))
     ==> (s:A->bool) SUBSET
         (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
         (?(b:A->bool).
              (FINITE:(A->bool)->bool) (b:A->bool) /\
              (b:A->bool) SUBSET (s:A->bool) /\
              (matroid_independent:(A)matroid->(A->bool)->bool)
              (m:(A)matroid)
              (b:A->bool) /\
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (b:A->bool) =
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (s:A->bool))) [36]
      by MIZ3_HOL_BRANCHES [] 3 (REPEAT CONJ_TAC),5,6,35;
    ((s:A->bool) SUBSET
     (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
     (?(b:A->bool).
          (FINITE:(A->bool)->bool) (b:A->bool) /\
          (b:A->bool) SUBSET (s:A->bool) /\
          (s:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool))
     ==> (?(b:A->bool).
              (FINITE:(A->bool)->bool) (b:A->bool) /\
              (b:A->bool) SUBSET
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (s:A->bool) /\
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (b:A->bool) =
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (s:A->bool))) /\
    (~((s:A->bool) SUBSET
       (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
       ==> ~(?(b:A->bool).
                 (FINITE:(A->bool)->bool) (b:A->bool) /\
                 (b:A->bool) SUBSET
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s:A->bool) /\
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (b:A->bool) =
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s:A->bool)))
     ==> (?(b:A->bool).
              (FINITE:(A->bool)->bool) (b:A->bool) /\
              (b:A->bool) SUBSET
              (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
              (s:A->bool) SUBSET
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (b:A->bool))) /\
    ((?(b:A->bool).
          (FINITE:(A->bool)->bool) (b:A->bool) /\
          (b:A->bool) SUBSET
          (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
          (s:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool))
     ==> (s:A->bool) SUBSET
         (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
         (?(b:A->bool).
              (FINITE:(A->bool)->bool) (b:A->bool) /\
              (b:A->bool) SUBSET (s:A->bool) /\
              (matroid_independent:(A)matroid->(A->bool)->bool)
              (m:(A)matroid)
              (b:A->bool) /\
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (b:A->bool) =
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (s:A->bool))) [37]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_IMP]),36;
    ((s:A->bool) SUBSET
     (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
     (?(b:A->bool).
          (FINITE:(A->bool)->bool) (b:A->bool) /\
          (b:A->bool) SUBSET (s:A->bool) /\
          (s:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool))
     ==> ~((s:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
           ==> ~(matroid_finite_dimensional:(A)matroid->bool)
                ((submatroid:(A)matroid->(A->bool)->(A)matroid)
                 (m:(A)matroid)
                (s:A->bool)))) /\
    (~((s:A->bool) SUBSET
       (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
       ==> ~(matroid_finite_dimensional:(A)matroid->bool)
            ((submatroid:(A)matroid->(A->bool)->(A)matroid)
             (m:(A)matroid)
            (s:A->bool)))
     ==> (?(b:A->bool).
              (FINITE:(A->bool)->bool) (b:A->bool) /\
              (b:A->bool) SUBSET
              (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
              (s:A->bool) SUBSET
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (b:A->bool))) /\
    ((?(b:A->bool).
          (FINITE:(A->bool)->bool) (b:A->bool) /\
          (b:A->bool) SUBSET
          (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
          (s:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool))
     ==> (s:A->bool) SUBSET
         (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
         (?(b:A->bool).
              (FINITE:(A->bool)->bool) (b:A->bool) /\
              (b:A->bool) SUBSET (s:A->bool) /\
              (matroid_independent:(A)matroid->(A->bool)->bool)
              (m:(A)matroid)
              (b:A->bool) /\
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (b:A->bool) =
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (s:A->bool))) [38] by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [matroid_finite_dimensional;
  SUBMATROID_SUBSET;
  MATROID_SPANNING_SUBMATROID]),37;
    ((s:A->bool) SUBSET
     (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
     (?(b:A->bool).
          (FINITE:(A->bool)->bool) (b:A->bool) /\
          (b:A->bool) SUBSET (s:A->bool) /\
          (s:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool))
     ==> (matroid_finite_dim:(A)matroid->(A->bool)->bool)
         (m:(A)matroid)
         (s:A->bool)) /\
    ((matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
     (s:A->bool)
     ==> (?(b:A->bool).
              (FINITE:(A->bool)->bool) (b:A->bool) /\
              (b:A->bool) SUBSET
              (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
              (s:A->bool) SUBSET
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (b:A->bool))) /\
    ((?(b:A->bool).
          (FINITE:(A->bool)->bool) (b:A->bool) /\
          (b:A->bool) SUBSET
          (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
          (s:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool))
     ==> (s:A->bool) SUBSET
         (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
         (?(b:A->bool).
              (FINITE:(A->bool)->bool) (b:A->bool) /\
              (b:A->bool) SUBSET (s:A->bool) /\
              (matroid_independent:(A)matroid->(A->bool)->bool)
              (m:(A)matroid)
              (b:A->bool) /\
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (b:A->bool) =
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (s:A->bool))) [39] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [ONCE_REWRITE_RULE [TAUT (parse_term "p /\\ q <=> ~(p ==> ~q)")]
     matroid_finite_dim]),38;
    ((s:A->bool) SUBSET
     (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
     (?(b:A->bool).
          (FINITE:(A->bool)->bool) (b:A->bool) /\
          (b:A->bool) SUBSET (s:A->bool) /\
          (matroid_independent:(A)matroid->(A->bool)->bool)
          (m:(A)matroid)
          (b:A->bool) /\
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool) =
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (s:A->bool))
     ==> (s:A->bool) SUBSET
         (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
         (?(b:A->bool).
              (FINITE:(A->bool)->bool) (b:A->bool) /\
              (b:A->bool) SUBSET (s:A->bool) /\
              (s:A->bool) SUBSET
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (b:A->bool))) /\
    ((s:A->bool) SUBSET
     (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
     (?(b:A->bool).
          (FINITE:(A->bool)->bool) (b:A->bool) /\
          (b:A->bool) SUBSET (s:A->bool) /\
          (s:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool))
     ==> (matroid_finite_dim:(A)matroid->(A->bool)->bool)
         (m:(A)matroid)
         (s:A->bool)) /\
    ((matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
     (s:A->bool)
     ==> (?(b:A->bool).
              (FINITE:(A->bool)->bool) (b:A->bool) /\
              (b:A->bool) SUBSET
              (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
              (s:A->bool) SUBSET
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (b:A->bool))) /\
    ((?(b:A->bool).
          (FINITE:(A->bool)->bool) (b:A->bool) /\
          (b:A->bool) SUBSET
          (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
          (s:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool))
     ==> (s:A->bool) SUBSET
         (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
         (?(b:A->bool).
              (FINITE:(A->bool)->bool) (b:A->bool) /\
              (b:A->bool) SUBSET (s:A->bool) /\
              (matroid_independent:(A)matroid->(A->bool)->bool)
              (m:(A)matroid)
              (b:A->bool) /\
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (b:A->bool) =
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (s:A->bool))) [40]
      by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),3,39;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term
        "(s ==> r) /\\ (r ==> p) /\\ (p ==> q) /\\ (q ==> s)\n    ==> (p <=> q) /\\ (p <=> r) /\\ (p <=> s)"))),40;
  (!(m:(A)matroid) (s:A->bool).
       (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
       (s:A->bool) =
       (?(b:A->bool).
            (FINITE:(A->bool)->bool) (b:A->bool) /\
            (b:A->bool) SUBSET
            (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
            (s:A->bool) SUBSET
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (b:A->bool))) /\
  (!(m:(A)matroid) (s:A->bool).
       (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
       (s:A->bool) =
       ((s:A->bool) SUBSET
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
        (?(b:A->bool).
             (FINITE:(A->bool)->bool) (b:A->bool) /\
             (b:A->bool) SUBSET (s:A->bool) /\
             (s:A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (b:A->bool)))) /\
  (!(m:(A)matroid) (s:A->bool).
       (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
       (s:A->bool) =
       ((s:A->bool) SUBSET
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
        (?(b:A->bool).
             (FINITE:(A->bool)->bool) (b:A->bool) /\
             (b:A->bool) SUBSET (s:A->bool) /\
             (matroid_independent:(A)matroid->(A->bool)->bool)
             (m:(A)matroid)
             (b:A->bool) /\
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (b:A->bool) =
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s:A->bool)))) [41]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!(m:A matroid) s.\n        matroid_finite_dim m s <=>\n        ?b. FINITE b /\\ b SUBSET matroid_set m /\\ s SUBSET matroid_span m b) /\\\n   (!(m:A matroid) s.\n        matroid_finite_dim m s <=>\n        s SUBSET matroid_set m /\\\n        ?b. FINITE b /\\ b SUBSET s /\\ s SUBSET matroid_span m b) /\\\n   (!(m:A matroid) s.\n        matroid_finite_dim m s <=>\n        s SUBSET matroid_set m /\\\n        ?b. FINITE b /\\\n            b SUBSET s /\\\n            matroid_independent m b /\\\n            matroid_span m b = matroid_span m s)") (fun th -> ACCEPT_TAC (List.nth (CONJUNCTS th) 1))),41;
|miz});(Miz3_inline.theorem "@binding:Library/matroids.ml:1140:52:MATROID_FINITE_DIM_BASIS:0" {miz|!(m:(A)matroid) (s:A->bool).
    (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool) =
    ((s:A->bool) SUBSET
     (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
     (?(b:A->bool).
          (FINITE:(A->bool)->bool) (b:A->bool) /\
          (b:A->bool) SUBSET (s:A->bool) /\
          (matroid_independent:(A)matroid->(A->bool)->bool)
          (m:(A)matroid)
          (b:A->bool) /\
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool) =
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (s:A->bool))) [1]
proof
  !(m:(A)matroid) (s:A->bool).
      (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (s:A->bool) =
      (?(b:A->bool).
           (FINITE:(A->bool)->bool) (b:A->bool) /\
           (b:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
           (s:A->bool) SUBSET
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (b:A->bool)) /\
      (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (s:A->bool) =
      ((s:A->bool) SUBSET
       (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
       (?(b:A->bool).
            (FINITE:(A->bool)->bool) (b:A->bool) /\
            (b:A->bool) SUBSET (s:A->bool) /\
            (s:A->bool) SUBSET
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (b:A->bool))) /\
      (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (s:A->bool) =
      ((s:A->bool) SUBSET
       (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
       (?(b:A->bool).
            (FINITE:(A->bool)->bool) (b:A->bool) /\
            (b:A->bool) SUBSET (s:A->bool) /\
            (matroid_independent:(A)matroid->(A->bool)->bool)
            (m:(A)matroid)
            (b:A->bool) /\
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (b:A->bool) =
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (s:A->bool))) [2]
  proof
    let m be (A)matroid;
    let s be A->bool;
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (?(b:A->bool).
         (FINITE:(A->bool)->bool) (b:A->bool) /\
         (b:A->bool) SUBSET (s:A->bool) /\
         (matroid_independent:(A)matroid->(A->bool)->bool)
         (m:(A)matroid)
         (b:A->bool) /\
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (b:A->bool) =
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (s:A->bool))
    ==> (s:A->bool) SUBSET
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
        (?(b:A->bool).
             (FINITE:(A->bool)->bool) (b:A->bool) /\
             (b:A->bool) SUBSET (s:A->bool) /\
             (s:A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (b:A->bool)) [3] by ASM SET_TAC [MATROID_SPAN_SUPERSET];
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (?(b:A->bool).
         (FINITE:(A->bool)->bool) (b:A->bool) /\
         (b:A->bool) SUBSET (s:A->bool) /\
         (s:A->bool) SUBSET
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (b:A->bool))
    ==> (?(b:A->bool).
             (FINITE:(A->bool)->bool) (b:A->bool) /\
             (b:A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s:A->bool) /\
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (b:A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s:A->bool) /\
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s:A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (b:A->bool)) [4]
      by MESON_TAC [MATROID_SPAN_MINIMAL; MATROID_SPAN_SUPERSET; SUBSET_TRANS];
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (?(b:A->bool).
         (FINITE:(A->bool)->bool) (b:A->bool) /\
         (b:A->bool) SUBSET (s:A->bool) /\
         (s:A->bool) SUBSET
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (b:A->bool))
    ==> (?(b:A->bool).
             (FINITE:(A->bool)->bool) (b:A->bool) /\
             (b:A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s:A->bool) /\
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (b:A->bool) =
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s:A->bool)) [5]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM SUBSET_ANTISYM_EQ]),4;
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (?(b:A->bool).
         (FINITE:(A->bool)->bool) (b:A->bool) /\
         (b:A->bool) SUBSET
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (s:A->bool) /\
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (b:A->bool) =
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (s:A->bool))
    ==> (?(b:A->bool).
             (FINITE:(A->bool)->bool) (b:A->bool) /\
             (b:A->bool) SUBSET
             (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
             (s:A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (b:A->bool)) [6]
      by MESON_TAC [SUBSET_MATROID_SPAN; MATROID_SPAN_SUBSET; SUBSET];
    !(c:A->bool).
        (s:A->bool) SUBSET
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (c:A->bool)
        ==> (c:A->bool) SUBSET
            (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
        ==> (FINITE:(A->bool)->bool) (c:A->bool)
        ==> (s:A->bool) SUBSET
            (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
            (?(b:A->bool).
                 (FINITE:(A->bool)->bool) (b:A->bool) /\
                 (b:A->bool) SUBSET (s:A->bool) /\
                 (matroid_independent:(A)matroid->(A->bool)->bool)
                 (m:(A)matroid)
                 (b:A->bool) /\
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (b:A->bool) =
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s:A->bool)) [7]
    proof
      let c be A->bool;
      assume (s:A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (c:A->bool) [8];
      assume (c:A->bool) SUBSET
             (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [9];
      assume (FINITE:(A->bool)->bool) (c:A->bool) [10];
      (s:A->bool) SUBSET
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [11]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM SET_TAC [MATROID_SPAN_SUBSET]),10,9,8;
      (s:A->bool) SUBSET
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
      ==> (?(b:A->bool).
               (FINITE:(A->bool)->bool) (b:A->bool) /\
               (b:A->bool) SUBSET (s:A->bool) /\
               (matroid_independent:(A)matroid->(A->bool)->bool)
               (m:(A)matroid)
               (b:A->bool) /\
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (b:A->bool) =
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (s:A->bool)) [12]
      proof
        assume (s:A->bool) SUBSET
               (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [13];
        !(b:A->bool).
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (b:A->bool) =
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (s:A->bool)
            ==> (matroid_independent:(A)matroid->(A->bool)->bool)
                (m:(A)matroid)
                (b:A->bool)
            ==> (b:A->bool) SUBSET (s:A->bool)
            ==> (FINITE:(A->bool)->bool) (b:A->bool) [14]
        proof
          let b be A->bool;
          assume (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (b:A->bool) =
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s:A->bool) [15];
          assume (matroid_independent:(A)matroid->(A->bool)->bool)
                 (m:(A)matroid)
                 (b:A->bool) [16];
          assume (b:A->bool) SUBSET (s:A->bool) [17];
          ((FINITE:(A->bool)->bool) (c:A->bool) /\
           (c:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
           (matroid_independent:(A)matroid->(A->bool)->bool)
           (m:(A)matroid)
           (b:A->bool) /\
           (b:A->bool) SUBSET
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (c:A->bool)
           ==> (FINITE:(A->bool)->bool) (b:A->bool) /\
               (CARD:(A->bool)->num) (b:A->bool) <=
               (CARD:(A->bool)->num) (c:A->bool))
          ==> (FINITE:(A->bool)->bool) (b:A->bool) [18]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC [MATROID_SPAN_SUBSET; MATROID_SPAN_SUPERSET]),10,9,8,13,17,16,15;
          (FINITE:(A->bool)->bool) (b:A->bool) [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "m:A matroid";
     parse_term "b:A->bool";
     parse_term "c:A->bool"] MATROID_INDEPENDENT_CARD_LE_SPAN_FINITE)),10,9,8,13,17,16,15,18;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),10,9,8,13,17,16,15,19;
        !(b:A->bool).
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (b:A->bool) =
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (s:A->bool)
            ==> (matroid_independent:(A)matroid->(A->bool)->bool)
                (m:(A)matroid)
                (b:A->bool)
            ==> (b:A->bool) SUBSET (s:A->bool)
            ==> (b:A->bool) SUBSET (s:A->bool) [20]
        proof
          let b be A->bool;
          assume (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (b:A->bool) =
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s:A->bool) [21];
          assume (matroid_independent:(A)matroid->(A->bool)->bool)
                 (m:(A)matroid)
                 (b:A->bool) [22];
          assume (b:A->bool) SUBSET (s:A->bool) [23];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),10,9,8,13,23,22,21;
        !(b:A->bool).
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (b:A->bool) =
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (s:A->bool)
            ==> (matroid_independent:(A)matroid->(A->bool)->bool)
                (m:(A)matroid)
                (b:A->bool)
            ==> (b:A->bool) SUBSET (s:A->bool)
            ==> (matroid_independent:(A)matroid->(A->bool)->bool)
                (m:(A)matroid)
                (b:A->bool) [24]
        proof
          let b be A->bool;
          assume (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (b:A->bool) =
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s:A->bool) [25];
          assume (matroid_independent:(A)matroid->(A->bool)->bool)
                 (m:(A)matroid)
                 (b:A->bool) [26];
          assume (b:A->bool) SUBSET (s:A->bool) [27];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),10,9,8,13,27,26,25;
        !(b:A->bool).
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (b:A->bool) =
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (s:A->bool)
            ==> (matroid_independent:(A)matroid->(A->bool)->bool)
                (m:(A)matroid)
                (b:A->bool)
            ==> (b:A->bool) SUBSET (s:A->bool)
            ==> (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                (b:A->bool) =
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                (s:A->bool) [28]
        proof
          let b be A->bool;
          assume (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (b:A->bool) =
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s:A->bool) [29];
          assume (matroid_independent:(A)matroid->(A->bool)->bool)
                 (m:(A)matroid)
                 (b:A->bool) [30];
          assume (b:A->bool) SUBSET (s:A->bool) [31];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),10,9,8,13,31,30,29;
        !(b:A->bool).
            (b:A->bool) SUBSET (s:A->bool) /\
            (matroid_independent:(A)matroid->(A->bool)->bool)
            (m:(A)matroid)
            (b:A->bool) /\
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (b:A->bool) =
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (s:A->bool)
            ==> (FINITE:(A->bool)->bool) (b:A->bool) /\
                (b:A->bool) SUBSET (s:A->bool) /\
                (matroid_independent:(A)matroid->(A->bool)->bool)
                (m:(A)matroid)
                (b:A->bool) /\
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                (b:A->bool) =
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                (s:A->bool) [32]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 4 (REPEAT STRIP_TAC),10,9,8,13,14,20,24,28;
        (?(b:A->bool).
             (b:A->bool) SUBSET (s:A->bool) /\
             (matroid_independent:(A)matroid->(A->bool)->bool)
             (m:(A)matroid)
             (b:A->bool) /\
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (b:A->bool) =
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s:A->bool))
        ==> (?(b:A->bool).
                 (FINITE:(A->bool)->bool) (b:A->bool) /\
                 (b:A->bool) SUBSET (s:A->bool) /\
                 (matroid_independent:(A)matroid->(A->bool)->bool)
                 (m:(A)matroid)
                 (b:A->bool) /\
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (b:A->bool) =
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s:A->bool)) [33]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),10,9,8,13,32;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP MATROID_SUBSET_CONTAINS_BASIS))),10,9,8,13,33;
      (s:A->bool) SUBSET
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
      ((s:A->bool) SUBSET
       (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
       ==> (?(b:A->bool).
                (FINITE:(A->bool)->bool) (b:A->bool) /\
                (b:A->bool) SUBSET (s:A->bool) /\
                (matroid_independent:(A)matroid->(A->bool)->bool)
                (m:(A)matroid)
                (b:A->bool) /\
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                (b:A->bool) =
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                (s:A->bool))) [34]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),10,9,8,11,12;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "p /\\ (p ==> q) ==> p /\\ q"))),10,9,8,34;
    (?(b:A->bool).
         (FINITE:(A->bool)->bool) (b:A->bool) /\
         (b:A->bool) SUBSET
         (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
         (s:A->bool) SUBSET
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (b:A->bool))
    ==> (s:A->bool) SUBSET
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
        (?(b:A->bool).
             (FINITE:(A->bool)->bool) (b:A->bool) /\
             (b:A->bool) SUBSET (s:A->bool) /\
             (matroid_independent:(A)matroid->(A->bool)->bool)
             (m:(A)matroid)
             (b:A->bool) /\
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (b:A->bool) =
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s:A->bool)) [35]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "c:A->bool") STRIP_ASSUME_TAC)),7;
    ((s:A->bool) SUBSET
     (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
     (?(b:A->bool).
          (FINITE:(A->bool)->bool) (b:A->bool) /\
          (b:A->bool) SUBSET (s:A->bool) /\
          (s:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool))
     ==> (?(b:A->bool).
              (FINITE:(A->bool)->bool) (b:A->bool) /\
              (b:A->bool) SUBSET
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (s:A->bool) /\
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (b:A->bool) =
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (s:A->bool))) /\
    ((s:A->bool) SUBSET
     (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
     (?(b:A->bool).
          (FINITE:(A->bool)->bool) (b:A->bool) /\
          (b:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (s:A->bool) /\
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool) =
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (s:A->bool))
     ==> (?(b:A->bool).
              (FINITE:(A->bool)->bool) (b:A->bool) /\
              (b:A->bool) SUBSET
              (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
              (s:A->bool) SUBSET
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (b:A->bool))) /\
    ((?(b:A->bool).
          (FINITE:(A->bool)->bool) (b:A->bool) /\
          (b:A->bool) SUBSET
          (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
          (s:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool))
     ==> (s:A->bool) SUBSET
         (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
         (?(b:A->bool).
              (FINITE:(A->bool)->bool) (b:A->bool) /\
              (b:A->bool) SUBSET (s:A->bool) /\
              (matroid_independent:(A)matroid->(A->bool)->bool)
              (m:(A)matroid)
              (b:A->bool) /\
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (b:A->bool) =
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (s:A->bool))) [36]
      by MIZ3_HOL_BRANCHES [] 3 (REPEAT CONJ_TAC),5,6,35;
    ((s:A->bool) SUBSET
     (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
     (?(b:A->bool).
          (FINITE:(A->bool)->bool) (b:A->bool) /\
          (b:A->bool) SUBSET (s:A->bool) /\
          (s:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool))
     ==> (?(b:A->bool).
              (FINITE:(A->bool)->bool) (b:A->bool) /\
              (b:A->bool) SUBSET
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (s:A->bool) /\
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (b:A->bool) =
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (s:A->bool))) /\
    (~((s:A->bool) SUBSET
       (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
       ==> ~(?(b:A->bool).
                 (FINITE:(A->bool)->bool) (b:A->bool) /\
                 (b:A->bool) SUBSET
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s:A->bool) /\
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (b:A->bool) =
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s:A->bool)))
     ==> (?(b:A->bool).
              (FINITE:(A->bool)->bool) (b:A->bool) /\
              (b:A->bool) SUBSET
              (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
              (s:A->bool) SUBSET
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (b:A->bool))) /\
    ((?(b:A->bool).
          (FINITE:(A->bool)->bool) (b:A->bool) /\
          (b:A->bool) SUBSET
          (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
          (s:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool))
     ==> (s:A->bool) SUBSET
         (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
         (?(b:A->bool).
              (FINITE:(A->bool)->bool) (b:A->bool) /\
              (b:A->bool) SUBSET (s:A->bool) /\
              (matroid_independent:(A)matroid->(A->bool)->bool)
              (m:(A)matroid)
              (b:A->bool) /\
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (b:A->bool) =
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (s:A->bool))) [37]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_IMP]),36;
    ((s:A->bool) SUBSET
     (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
     (?(b:A->bool).
          (FINITE:(A->bool)->bool) (b:A->bool) /\
          (b:A->bool) SUBSET (s:A->bool) /\
          (s:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool))
     ==> ~((s:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
           ==> ~(matroid_finite_dimensional:(A)matroid->bool)
                ((submatroid:(A)matroid->(A->bool)->(A)matroid)
                 (m:(A)matroid)
                (s:A->bool)))) /\
    (~((s:A->bool) SUBSET
       (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
       ==> ~(matroid_finite_dimensional:(A)matroid->bool)
            ((submatroid:(A)matroid->(A->bool)->(A)matroid)
             (m:(A)matroid)
            (s:A->bool)))
     ==> (?(b:A->bool).
              (FINITE:(A->bool)->bool) (b:A->bool) /\
              (b:A->bool) SUBSET
              (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
              (s:A->bool) SUBSET
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (b:A->bool))) /\
    ((?(b:A->bool).
          (FINITE:(A->bool)->bool) (b:A->bool) /\
          (b:A->bool) SUBSET
          (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
          (s:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool))
     ==> (s:A->bool) SUBSET
         (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
         (?(b:A->bool).
              (FINITE:(A->bool)->bool) (b:A->bool) /\
              (b:A->bool) SUBSET (s:A->bool) /\
              (matroid_independent:(A)matroid->(A->bool)->bool)
              (m:(A)matroid)
              (b:A->bool) /\
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (b:A->bool) =
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (s:A->bool))) [38] by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [matroid_finite_dimensional;
  SUBMATROID_SUBSET;
  MATROID_SPANNING_SUBMATROID]),37;
    ((s:A->bool) SUBSET
     (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
     (?(b:A->bool).
          (FINITE:(A->bool)->bool) (b:A->bool) /\
          (b:A->bool) SUBSET (s:A->bool) /\
          (s:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool))
     ==> (matroid_finite_dim:(A)matroid->(A->bool)->bool)
         (m:(A)matroid)
         (s:A->bool)) /\
    ((matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
     (s:A->bool)
     ==> (?(b:A->bool).
              (FINITE:(A->bool)->bool) (b:A->bool) /\
              (b:A->bool) SUBSET
              (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
              (s:A->bool) SUBSET
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (b:A->bool))) /\
    ((?(b:A->bool).
          (FINITE:(A->bool)->bool) (b:A->bool) /\
          (b:A->bool) SUBSET
          (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
          (s:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool))
     ==> (s:A->bool) SUBSET
         (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
         (?(b:A->bool).
              (FINITE:(A->bool)->bool) (b:A->bool) /\
              (b:A->bool) SUBSET (s:A->bool) /\
              (matroid_independent:(A)matroid->(A->bool)->bool)
              (m:(A)matroid)
              (b:A->bool) /\
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (b:A->bool) =
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (s:A->bool))) [39] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [ONCE_REWRITE_RULE [TAUT (parse_term "p /\\ q <=> ~(p ==> ~q)")]
     matroid_finite_dim]),38;
    ((s:A->bool) SUBSET
     (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
     (?(b:A->bool).
          (FINITE:(A->bool)->bool) (b:A->bool) /\
          (b:A->bool) SUBSET (s:A->bool) /\
          (matroid_independent:(A)matroid->(A->bool)->bool)
          (m:(A)matroid)
          (b:A->bool) /\
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool) =
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (s:A->bool))
     ==> (s:A->bool) SUBSET
         (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
         (?(b:A->bool).
              (FINITE:(A->bool)->bool) (b:A->bool) /\
              (b:A->bool) SUBSET (s:A->bool) /\
              (s:A->bool) SUBSET
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (b:A->bool))) /\
    ((s:A->bool) SUBSET
     (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
     (?(b:A->bool).
          (FINITE:(A->bool)->bool) (b:A->bool) /\
          (b:A->bool) SUBSET (s:A->bool) /\
          (s:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool))
     ==> (matroid_finite_dim:(A)matroid->(A->bool)->bool)
         (m:(A)matroid)
         (s:A->bool)) /\
    ((matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
     (s:A->bool)
     ==> (?(b:A->bool).
              (FINITE:(A->bool)->bool) (b:A->bool) /\
              (b:A->bool) SUBSET
              (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
              (s:A->bool) SUBSET
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (b:A->bool))) /\
    ((?(b:A->bool).
          (FINITE:(A->bool)->bool) (b:A->bool) /\
          (b:A->bool) SUBSET
          (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
          (s:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool))
     ==> (s:A->bool) SUBSET
         (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
         (?(b:A->bool).
              (FINITE:(A->bool)->bool) (b:A->bool) /\
              (b:A->bool) SUBSET (s:A->bool) /\
              (matroid_independent:(A)matroid->(A->bool)->bool)
              (m:(A)matroid)
              (b:A->bool) /\
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (b:A->bool) =
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (s:A->bool))) [40]
      by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),3,39;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term
        "(s ==> r) /\\ (r ==> p) /\\ (p ==> q) /\\ (q ==> s)\n    ==> (p <=> q) /\\ (p <=> r) /\\ (p <=> s)"))),40;
  (!(m:(A)matroid) (s:A->bool).
       (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
       (s:A->bool) =
       (?(b:A->bool).
            (FINITE:(A->bool)->bool) (b:A->bool) /\
            (b:A->bool) SUBSET
            (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
            (s:A->bool) SUBSET
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (b:A->bool))) /\
  (!(m:(A)matroid) (s:A->bool).
       (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
       (s:A->bool) =
       ((s:A->bool) SUBSET
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
        (?(b:A->bool).
             (FINITE:(A->bool)->bool) (b:A->bool) /\
             (b:A->bool) SUBSET (s:A->bool) /\
             (s:A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (b:A->bool)))) /\
  (!(m:(A)matroid) (s:A->bool).
       (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
       (s:A->bool) =
       ((s:A->bool) SUBSET
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
        (?(b:A->bool).
             (FINITE:(A->bool)->bool) (b:A->bool) /\
             (b:A->bool) SUBSET (s:A->bool) /\
             (matroid_independent:(A)matroid->(A->bool)->bool)
             (m:(A)matroid)
             (b:A->bool) /\
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (b:A->bool) =
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s:A->bool)))) [41]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!(m:A matroid) s.\n        matroid_finite_dim m s <=>\n        ?b. FINITE b /\\ b SUBSET matroid_set m /\\ s SUBSET matroid_span m b) /\\\n   (!(m:A matroid) s.\n        matroid_finite_dim m s <=>\n        s SUBSET matroid_set m /\\\n        ?b. FINITE b /\\ b SUBSET s /\\ s SUBSET matroid_span m b) /\\\n   (!(m:A matroid) s.\n        matroid_finite_dim m s <=>\n        s SUBSET matroid_set m /\\\n        ?b. FINITE b /\\\n            b SUBSET s /\\\n            matroid_independent m b /\\\n            matroid_span m b = matroid_span m s)") (fun th -> ACCEPT_TAC (List.nth (CONJUNCTS th) 2))),41;
|miz})];;

let MATROID_FINITE_DIMENSIONAL_DIM = Miz3_inline.prove
 (`!(m:A matroid) s.
        matroid_finite_dimensional m /\ s SUBSET matroid_set m
        ==> matroid_finite_dim m s`,
  ("@binding:Library/matroids.ml:1178:4:MATROID_FINITE_DIMENSIONAL_DIM:0", {miz|!(m:(A)matroid) (s:A->bool).
    (matroid_finite_dimensional:(A)matroid->bool) (m:(A)matroid) /\
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
    ==> (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
        (s:A->bool) [1]
proof
  !(m:(A)matroid) (s:A->bool).
      (?(b:A->bool).
           (FINITE:(A->bool)->bool) (b:A->bool) /\
           (b:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (b:A->bool) =
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid)) /\
      (s:A->bool) SUBSET
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
      ==> (?(b:A->bool).
               (FINITE:(A->bool)->bool) (b:A->bool) /\
               (b:A->bool) SUBSET
               (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
               (s:A->bool) SUBSET
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (b:A->bool)) [2] by SET_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [matroid_finite_dimensional; matroid_spanning; MATROID_FINITE_DIM]),2;
|miz}));;

let FINITE_IMP_MATROID_FINITE_DIM = Miz3_inline.prove
 (`!(m:A matroid) s.
        FINITE s /\ s SUBSET matroid_set m ==> matroid_finite_dim m s`,
  ("@binding:Library/matroids.ml:1186:4:FINITE_IMP_MATROID_FINITE_DIM:0", {miz|!(m:(A)matroid) (s:A->bool).
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
    ==> (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
        (s:A->bool) [1]
proof
  !(m:(A)matroid) (s:A->bool).
      (FINITE:(A->bool)->bool) (s:A->bool) /\
      (s:A->bool) SUBSET
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
      ==> (?(b:A->bool).
               (FINITE:(A->bool)->bool) (b:A->bool) /\
               (b:A->bool) SUBSET
               (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
               (s:A->bool) SUBSET
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (b:A->bool)) [2] by MESON_TAC [MATROID_SPAN_SUPERSET];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MATROID_FINITE_DIM]),2;
|miz}));;

let MATROID_FINITE_DIM_FINITE = Miz3_inline.prove
 (`!m s:A->bool.
        FINITE s ==> (matroid_finite_dim m s <=> s SUBSET matroid_set m)`,
  ("@binding:Library/matroids.ml:1191:4:MATROID_FINITE_DIM_FINITE:0", {miz|!(m:(A)matroid) (s:A->bool).
    (FINITE:(A->bool)->bool) (s:A->bool)
    ==> (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
        (s:A->bool) =
        ((s:A->bool) SUBSET
         (matroid_set:(A)matroid->A->bool) (m:(A)matroid)) [1] by MESON_TAC [matroid_finite_dim; FINITE_IMP_MATROID_FINITE_DIM];
|miz}));;

let MATROID_FINITE_DIM_EMPTY = Miz3_inline.prove
 (`!m:A matroid. matroid_finite_dim m {}`,
  ("@binding:Library/matroids.ml:1196:4:MATROID_FINITE_DIM_EMPTY:0", {miz|!(m:(A)matroid).
    (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid) {} [1] by SIMP_TAC [FINITE_IMP_MATROID_FINITE_DIM; EMPTY_SUBSET; FINITE_EMPTY];
|miz}));;

let MATROID_FINITE_DIM_MONO = Miz3_inline.prove
 (`!(m:A matroid) s t.
        matroid_finite_dim m t /\ s SUBSET t ==> matroid_finite_dim m s`,
  ("@binding:Library/matroids.ml:1200:4:MATROID_FINITE_DIM_MONO:0", {miz|!(m:(A)matroid) (s:A->bool) (t:A->bool).
    (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (t:A->bool) /\
    (s:A->bool) SUBSET (t:A->bool)
    ==> (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
        (s:A->bool) [1]
proof
  !(m:(A)matroid) (s:A->bool) (t:A->bool).
      (?(b:A->bool).
           (FINITE:(A->bool)->bool) (b:A->bool) /\
           (b:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
           (t:A->bool) SUBSET
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (b:A->bool)) /\
      (s:A->bool) SUBSET (t:A->bool)
      ==> (?(b:A->bool).
               (FINITE:(A->bool)->bool) (b:A->bool) /\
               (b:A->bool) SUBSET
               (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
               (s:A->bool) SUBSET
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (b:A->bool)) [2] by SET_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MATROID_FINITE_DIM]),2;
|miz}));;

let MATROID_FINITE_DIM_UNION = Miz3_inline.prove
 (`!m s t:A->bool.
        matroid_finite_dim m (s UNION t) <=>
        matroid_finite_dim m s /\ matroid_finite_dim m t`,
  ("@binding:Library/matroids.ml:1205:4:MATROID_FINITE_DIM_UNION:0", {miz|!(m:(A)matroid) (s:A->bool) (t:A->bool).
    (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    ((s:A->bool) UNION (t:A->bool)) =
    ((matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
     (s:A->bool) /\
     (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
     (t:A->bool)) [1]
proof
  !(s:A->bool) (t:A->bool) (m:(A)matroid).
      (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      ((s:A->bool) UNION (t:A->bool)) =
      ((matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
       (s:A->bool) /\
       (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
       (t:A->bool)) [2]
  proof
    let s t be A->bool;
    let m be (A)matroid;
    (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    ((s:A->bool) UNION (t:A->bool))
    ==> (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
        (s:A->bool) /\
        (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
        (t:A->bool) [3]
      by MESON_TAC [MATROID_FINITE_DIM_MONO; SUBSET_UNION];
    !(c:A->bool) (b:A->bool).
        (t:A->bool) SUBSET
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (c:A->bool)
        ==> (c:A->bool) SUBSET
            (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
        ==> (FINITE:(A->bool)->bool) (c:A->bool)
        ==> (s:A->bool) SUBSET
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (b:A->bool)
        ==> (b:A->bool) SUBSET
            (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
        ==> (FINITE:(A->bool)->bool) (b:A->bool)
        ==> (?(b:A->bool).
                 (FINITE:(A->bool)->bool) (b:A->bool) /\
                 (b:A->bool) SUBSET
                 (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
                 (s:A->bool) UNION (t:A->bool) SUBSET
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (b:A->bool)) [4]
    proof
      let c b be A->bool;
      assume (t:A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (c:A->bool) [5];
      assume (c:A->bool) SUBSET
             (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [6];
      assume (FINITE:(A->bool)->bool) (c:A->bool) [7];
      assume (s:A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (b:A->bool) [8];
      assume (b:A->bool) SUBSET
             (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [9];
      assume (FINITE:(A->bool)->bool) (b:A->bool) [10];
      (s:A->bool) SUBSET
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      ((b:A->bool) UNION (c:A->bool)) [11]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [MATROID_SPAN_MONO; UNION_SUBSET; SUBSET_TRANS; SUBSET_UNION]),10,9,8,7,6,5;
      (t:A->bool) SUBSET
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      ((b:A->bool) UNION (c:A->bool)) [12]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [MATROID_SPAN_MONO; UNION_SUBSET; SUBSET_TRANS; SUBSET_UNION]),10,9,8,7,6,5;
      (s:A->bool) SUBSET
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      ((b:A->bool) UNION (c:A->bool)) /\
      (t:A->bool) SUBSET
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      ((b:A->bool) UNION (c:A->bool)) [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),10,9,8,7,6,5,11,12;
      (FINITE:(A->bool)->bool) ((b:A->bool) UNION (c:A->bool)) /\
      (b:A->bool) UNION (c:A->bool) SUBSET
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
      (s:A->bool) UNION (t:A->bool) SUBSET
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      ((b:A->bool) UNION (c:A->bool)) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [UNION_SUBSET; FINITE_UNION]),10,9,8,7,6,5,13;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "b UNION c:A->bool")),10,9,8,7,6,5,14;
    (?(b:A->bool).
         (FINITE:(A->bool)->bool) (b:A->bool) /\
         (b:A->bool) SUBSET
         (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
         (s:A->bool) SUBSET
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (b:A->bool)) /\
    (?(b:A->bool).
         (FINITE:(A->bool)->bool) (b:A->bool) /\
         (b:A->bool) SUBSET
         (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
         (t:A->bool) SUBSET
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (b:A->bool))
    ==> (?(b:A->bool).
             (FINITE:(A->bool)->bool) (b:A->bool) /\
             (b:A->bool) SUBSET
             (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
             (s:A->bool) UNION (t:A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (b:A->bool)) [15] by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 (X_CHOOSE_THEN (parse_term "b:A->bool") STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN (parse_term "c:A->bool") STRIP_ASSUME_TAC))),4;
    (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool) /\
    (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (t:A->bool)
    ==> (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
        ((s:A->bool) UNION (t:A->bool)) [16]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MATROID_FINITE_DIM]),15;
  qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),3,16;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let MATROID_FINITE_DIM_INSERT = Miz3_inline.prove
 (`!m s x:A.
        matroid_finite_dim m (x INSERT s) <=>
        x IN matroid_set m /\ matroid_finite_dim m s`,
  ("@binding:Library/matroids.ml:1219:4:MATROID_FINITE_DIM_INSERT:0", {miz|!(m:(A)matroid) (s:A->bool) (x:A).
    (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    ((x:A) INSERT (s:A->bool)) =
    ((x:A) IN (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
     (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
     (s:A->bool)) [1]
proof
  !(x:A) (m:(A)matroid) (s:A->bool).
      (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      ((x:A) INSERT (s:A->bool)) =
      ((x:A) IN (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
       (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
       (s:A->bool)) [2]
  proof
    let x be A;
    let m be (A)matroid;
    let s be A->bool;
    (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    ({(x:A)} UNION (s:A->bool)) =
    ((x:A) IN (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool)) [3] by SIMP_TAC
  [MATROID_FINITE_DIM_UNION;
  MATROID_FINITE_DIM_FINITE;
  FINITE_SING;
  SING_SUBSET];
  qed
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [SET_RULE (parse_term "a INSERT s = {a} UNION s")]),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let MATROID_DIMENSION_ALT = Miz3_inline.prove
 (`!m:A matroid.
        matroid_dimension m = @n. ?b. matroid_basis m b /\ b HAS_SIZE n`,
  ("@binding:Library/matroids.ml:1228:4:MATROID_DIMENSION_ALT:0", {miz|!(m:(A)matroid).
    (matroid_dimension:(A)matroid->num) (m:(A)matroid) =
    (@(n:num).
         ?(b:A->bool).
             (matroid_basis:(A)matroid->(A->bool)->bool) (m:(A)matroid)
             (b:A->bool) /\
             (b:A->bool) HAS_SIZE (n:num)) [1]
proof
  let m be (A)matroid;
  !(x:num).
      (\(n:num).
           !(b:A->bool).
               (matroid_basis:(A)matroid->(A->bool)->bool)
               (m:(A)matroid)
               (b:A->bool)
               ==> (b:A->bool) HAS_SIZE (n:num))
      (x:num) =
      (\(n:num).
           ?(b:A->bool).
               (matroid_basis:(A)matroid->(A->bool)->bool)
               (m:(A)matroid)
               (b:A->bool) /\
               (b:A->bool) HAS_SIZE (n:num))
      (x:num) [2]
    by MIZ3_HOL_RAW (fun () -> (fun _ -> (MESON_TAC [MATROID_BASES_SIZE; MATROID_BASIS_EXISTS])));
  (\(n:num).
       !(b:A->bool).
           (matroid_basis:(A)matroid->(A->bool)->bool) (m:(A)matroid)
           (b:A->bool)
           ==> (b:A->bool) HAS_SIZE (n:num)) =
  (\(n:num).
       ?(b:A->bool).
           (matroid_basis:(A)matroid->(A->bool)->bool) (m:(A)matroid)
           (b:A->bool) /\
           (b:A->bool) HAS_SIZE (n:num)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC I [FUN_EQ_THM]),2;
  (@(n:num).
       !(b:A->bool).
           (matroid_basis:(A)matroid->(A->bool)->bool) (m:(A)matroid)
           (b:A->bool)
           ==> (b:A->bool) HAS_SIZE (n:num)) =
  (@(n:num).
       ?(b:A->bool).
           (matroid_basis:(A)matroid->(A->bool)->bool) (m:(A)matroid)
           (b:A->bool) /\
           (b:A->bool) HAS_SIZE (n:num)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (AP_TERM_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [matroid_dimension]),4;
|miz}));;

let MATROID_DIM_BASIS = Miz3_inline.prove
 (`!(m:A matroid) s.
        s SUBSET matroid_set m
        ==> (matroid_dim m s =
             @n. ?b. b SUBSET s /\
                     matroid_independent m b /\
                     matroid_span m b = matroid_span m s /\
                     b HAS_SIZE n)`,
  ("@binding:Library/matroids.ml:1235:4:MATROID_DIM_BASIS:0", {miz|!(m:(A)matroid) (s:A->bool).
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
    ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
        (s:A->bool) =
        (@(n:num).
             ?(b:A->bool).
                 (b:A->bool) SUBSET (s:A->bool) /\
                 (matroid_independent:(A)matroid->(A->bool)->bool)
                 (m:(A)matroid)
                 (b:A->bool) /\
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (b:A->bool) =
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s:A->bool) /\
                 (b:A->bool) HAS_SIZE (n:num)) [1]
proof
  !(m:(A)matroid) (s:A->bool).
      (s:A->bool) SUBSET
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
      ==> (@(n:num).
               ?(b:A->bool).
                   ((b:A->bool) SUBSET
                    (matroid_span:(A)matroid->(A->bool)->A->bool)
                    (m:(A)matroid)
                    (s:A->bool) /\
                    (matroid_independent:(A)matroid->(A->bool)->bool)
                    (m:(A)matroid)
                    (b:A->bool) /\
                    (matroid_span:(A)matroid->(A->bool)->A->bool)
                    (m:(A)matroid)
                    (b:A->bool) =
                    (matroid_span:(A)matroid->(A->bool)->A->bool)
                    (m:(A)matroid)
                    (s:A->bool)) /\
                   (b:A->bool) HAS_SIZE (n:num)) =
          (@(n:num).
               ?(b:A->bool).
                   (b:A->bool) SUBSET (s:A->bool) /\
                   (matroid_independent:(A)matroid->(A->bool)->bool)
                   (m:(A)matroid)
                   (b:A->bool) /\
                   (matroid_span:(A)matroid->(A->bool)->A->bool)
                   (m:(A)matroid)
                   (b:A->bool) =
                   (matroid_span:(A)matroid->(A->bool)->A->bool)
                   (m:(A)matroid)
                   (s:A->bool) /\
                   (b:A->bool) HAS_SIZE (n:num)) [2]
  proof
    let m be (A)matroid;
    let s be A->bool;
    assume (s:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [3];
    (?(b:A->bool).
         (b:A->bool) SUBSET (s:A->bool) /\
         (matroid_independent:(A)matroid->(A->bool)->bool)
         (m:(A)matroid)
         (b:A->bool) /\
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (b:A->bool) =
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (s:A->bool))
    ==> (!(x:num).
             (\(n:num).
                  ?(b:A->bool).
                      ((b:A->bool) SUBSET
                       (matroid_span:(A)matroid->(A->bool)->A->bool)
                       (m:(A)matroid)
                       (s:A->bool) /\
                       (matroid_independent:(A)matroid->(A->bool)->bool)
                       (m:(A)matroid)
                       (b:A->bool) /\
                       (matroid_span:(A)matroid->(A->bool)->A->bool)
                       (m:(A)matroid)
                       (b:A->bool) =
                       (matroid_span:(A)matroid->(A->bool)->A->bool)
                       (m:(A)matroid)
                       (s:A->bool)) /\
                      (b:A->bool) HAS_SIZE (n:num))
             (x:num) =
             (\(n:num).
                  ?(b:A->bool).
                      (b:A->bool) SUBSET (s:A->bool) /\
                      (matroid_independent:(A)matroid->(A->bool)->bool)
                      (m:(A)matroid)
                      (b:A->bool) /\
                      (matroid_span:(A)matroid->(A->bool)->A->bool)
                      (m:(A)matroid)
                      (b:A->bool) =
                      (matroid_span:(A)matroid->(A->bool)->A->bool)
                      (m:(A)matroid)
                      (s:A->bool) /\
                      (b:A->bool) HAS_SIZE (n:num))
             (x:num)) [4]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [MATROID_EQ_SPANS_SIZE; MATROID_SPAN_SUPERSET; SUBSET_TRANS])),3;
    !(x:num).
        (\(n:num).
             ?(b:A->bool).
                 ((b:A->bool) SUBSET
                  (matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                  (s:A->bool) /\
                  (matroid_independent:(A)matroid->(A->bool)->bool)
                  (m:(A)matroid)
                  (b:A->bool) /\
                  (matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                  (b:A->bool) =
                  (matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                  (s:A->bool)) /\
                 (b:A->bool) HAS_SIZE (n:num))
        (x:num) =
        (\(n:num).
             ?(b:A->bool).
                 (b:A->bool) SUBSET (s:A->bool) /\
                 (matroid_independent:(A)matroid->(A->bool)->bool)
                 (m:(A)matroid)
                 (b:A->bool) /\
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (b:A->bool) =
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s:A->bool) /\
                 (b:A->bool) HAS_SIZE (n:num))
        (x:num) [5]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP MATROID_SUBSET_CONTAINS_BASIS)))),3,4;
    (\(n:num).
         ?(b:A->bool).
             ((b:A->bool) SUBSET
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (s:A->bool) /\
              (matroid_independent:(A)matroid->(A->bool)->bool)
              (m:(A)matroid)
              (b:A->bool) /\
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (b:A->bool) =
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (s:A->bool)) /\
             (b:A->bool) HAS_SIZE (n:num)) =
    (\(n:num).
         ?(b:A->bool).
             (b:A->bool) SUBSET (s:A->bool) /\
             (matroid_independent:(A)matroid->(A->bool)->bool)
             (m:(A)matroid)
             (b:A->bool) /\
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (b:A->bool) =
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s:A->bool) /\
             (b:A->bool) HAS_SIZE (n:num)) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC I [FUN_EQ_THM]),3,5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),3,6;
  !(m:(A)matroid) (s:A->bool).
      (s:A->bool) SUBSET
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
      ==> (@(n:num).
               ?(b:A->bool).
                   (matroid_basis:(A)matroid->(A->bool)->bool)
                   ((submatroid:(A)matroid->(A->bool)->(A)matroid)
                    (m:(A)matroid)
                   (s:A->bool))
                   (b:A->bool) /\
                   (b:A->bool) HAS_SIZE (n:num)) =
          (@(n:num).
               ?(b:A->bool).
                   (b:A->bool) SUBSET (s:A->bool) /\
                   (matroid_independent:(A)matroid->(A->bool)->bool)
                   (m:(A)matroid)
                   (b:A->bool) /\
                   (matroid_span:(A)matroid->(A->bool)->A->bool)
                   (m:(A)matroid)
                   (b:A->bool) =
                   (matroid_span:(A)matroid->(A->bool)->A->bool)
                   (m:(A)matroid)
                   (s:A->bool) /\
                   (b:A->bool) HAS_SIZE (n:num)) [7]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [MATROID_BASIS_SUBMATROID]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [matroid_dim; MATROID_DIMENSION_ALT]),7;
|miz}));;

let MATROID_DIM_ALT = Miz3_inline.prove
 (`!(m:A matroid) s.
        s SUBSET matroid_set m
        ==> (matroid_dim m s =
             @n. ?b. b SUBSET s /\
                     matroid_independent m b /\
                     s SUBSET matroid_span m b /\
                     b HAS_SIZE n)`,
  ("@binding:Library/matroids.ml:1249:4:MATROID_DIM_ALT:0", {miz|!(m:(A)matroid) (s:A->bool).
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
    ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
        (s:A->bool) =
        (@(n:num).
             ?(b:A->bool).
                 (b:A->bool) SUBSET (s:A->bool) /\
                 (matroid_independent:(A)matroid->(A->bool)->bool)
                 (m:(A)matroid)
                 (b:A->bool) /\
                 (s:A->bool) SUBSET
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (b:A->bool) /\
                 (b:A->bool) HAS_SIZE (n:num)) [1]
proof
  !(s:A->bool) (m:(A)matroid).
      (s:A->bool) SUBSET
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
      ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
          (s:A->bool) =
          (@(n:num).
               ?(b:A->bool).
                   (b:A->bool) SUBSET (s:A->bool) /\
                   (matroid_independent:(A)matroid->(A->bool)->bool)
                   (m:(A)matroid)
                   (b:A->bool) /\
                   (s:A->bool) SUBSET
                   (matroid_span:(A)matroid->(A->bool)->A->bool)
                   (m:(A)matroid)
                   (b:A->bool) /\
                   (b:A->bool) HAS_SIZE (n:num)) [2]
  proof
    let s be A->bool;
    let m be (A)matroid;
    assume (s:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [3];
    !(b:A->bool) (n:num).
        ((b:A->bool) SUBSET (s:A->bool) /\
         (matroid_independent:(A)matroid->(A->bool)->bool)
         (m:(A)matroid)
         (b:A->bool) /\
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (b:A->bool) =
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (s:A->bool) /\
         (b:A->bool) HAS_SIZE (n:num)) =
        ((b:A->bool) SUBSET (s:A->bool) /\
         (matroid_independent:(A)matroid->(A->bool)->bool)
         (m:(A)matroid)
         (b:A->bool) /\
         (s:A->bool) SUBSET
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (b:A->bool) /\
         (b:A->bool) HAS_SIZE (n:num)) [4]
    proof
      let b be A->bool;
      let n be num;
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [MATROID_SPAN_EQ; MATROID_SPAN_MINIMAL; SUBSET_TRANS]),3;
    (@(n:num).
         ?(b:A->bool).
             (b:A->bool) SUBSET (s:A->bool) /\
             (matroid_independent:(A)matroid->(A->bool)->bool)
             (m:(A)matroid)
             (b:A->bool) /\
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (b:A->bool) =
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s:A->bool) /\
             (b:A->bool) HAS_SIZE (n:num)) =
    (@(n:num).
         ?(b:A->bool).
             (b:A->bool) SUBSET (s:A->bool) /\
             (matroid_independent:(A)matroid->(A->bool)->bool)
             (m:(A)matroid)
             (b:A->bool) /\
             (s:A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (b:A->bool) /\
             (b:A->bool) HAS_SIZE (n:num)) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (REPLICATE_TAC 2 (then_ AP_TERM_TAC ABS_TAC)),3,4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [MATROID_DIM_BASIS]),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let MATROID_DIMENSION_UNIQUE = Miz3_inline.prove
 (`!(m:A matroid) b n.
        matroid_basis m b /\ b HAS_SIZE n ==> matroid_dimension m = n`,
  ("@binding:Library/matroids.ml:1261:4:MATROID_DIMENSION_UNIQUE:0", {miz|!(m:(A)matroid) (b:A->bool) (n:num).
    (matroid_basis:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (b:A->bool) /\
    (b:A->bool) HAS_SIZE (n:num)
    ==> (matroid_dimension:(A)matroid->num) (m:(A)matroid) = (n:num) [1]
proof
  !(m:(A)matroid) (b:A->bool) (n:num).
      (matroid_basis:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (b:A->bool) /\
      (b:A->bool) HAS_SIZE (n:num)
      ==> (@(n:num).
               !(b:A->bool).
                   (matroid_basis:(A)matroid->(A->bool)->bool)
                   (m:(A)matroid)
                   (b:A->bool)
                   ==> (b:A->bool) HAS_SIZE (n:num)) =
          (n:num) [2] by MESON_TAC [MATROID_BASES_SIZE; HAS_SIZE];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [matroid_dimension]),2;
|miz}));;

let MATROID_DIMENSION_EQ_CARD = Miz3_inline.prove
 (`!(m:A matroid) b.
        matroid_basis m b /\ FINITE b ==> matroid_dimension m = CARD b`,
  ("@binding:Library/matroids.ml:1267:4:MATROID_DIMENSION_EQ_CARD:0", {miz|!(m:(A)matroid) (b:A->bool).
    (matroid_basis:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (b:A->bool) /\
    (FINITE:(A->bool)->bool) (b:A->bool)
    ==> (matroid_dimension:(A)matroid->num) (m:(A)matroid) =
        (CARD:(A->bool)->num) (b:A->bool) [1] by MESON_TAC [MATROID_DIMENSION_UNIQUE; HAS_SIZE];
|miz}));;

let MATROID_DIM_UNIQUE_ALT = Miz3_inline.prove
 (`!(m:A matroid) s b n.
        s SUBSET matroid_set m /\ b SUBSET matroid_set m /\ b HAS_SIZE n /\
        matroid_independent m b /\ matroid_span m b = matroid_span m s
        ==> matroid_dim m s = n`,
  ("@binding:Library/matroids.ml:1272:4:MATROID_DIM_UNIQUE_ALT:0", {miz|!(m:(A)matroid) (s:A->bool) (b:A->bool) (n:num).
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (b:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (b:A->bool) HAS_SIZE (n:num) /\
    (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (b:A->bool) /\
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (b:A->bool) =
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (s:A->bool)
    ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
        (s:A->bool) =
        (n:num) [1]
proof
  !(b:A->bool) (s:A->bool) (m:(A)matroid) (n:num).
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      (b:A->bool) =
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      (s:A->bool)
      ==> (matroid_independent:(A)matroid->(A->bool)->bool)
          (m:(A)matroid)
          (b:A->bool)
      ==> (b:A->bool) HAS_SIZE (n:num)
      ==> (b:A->bool) SUBSET
          (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
      ==> (s:A->bool) SUBSET
          (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
      ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
          (s:A->bool) =
          (n:num) [2]
  proof
    let b s be A->bool;
    let m be (A)matroid;
    let n be num;
    assume (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (b:A->bool) =
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (s:A->bool) [3];
    assume (matroid_independent:(A)matroid->(A->bool)->bool)
           (m:(A)matroid)
           (b:A->bool) [4];
    assume (b:A->bool) HAS_SIZE (n:num) [5];
    assume (b:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [6];
    assume (s:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [7];
    (b:A->bool) SUBSET
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (s:A->bool) [8]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [MATROID_SPAN_SUPERSET]),7,6,5,4,3,7;
    (matroid_basis:(A)matroid->(A->bool)->bool)
    ((submatroid:(A)matroid->(A->bool)->(A)matroid) (m:(A)matroid)
    (s:A->bool))
    (b:A->bool) /\
    (b:A->bool) HAS_SIZE (n:num) [9]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [MATROID_BASIS_SUBMATROID]),7,6,5,4,3,7,8;
    ?(b:A->bool).
        (matroid_basis:(A)matroid->(A->bool)->bool)
        ((submatroid:(A)matroid->(A->bool)->(A)matroid) (m:(A)matroid)
        (s:A->bool))
        (b:A->bool) /\
        (b:A->bool) HAS_SIZE (n:num) [10]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "b:A->bool")),7,6,5,4,3,9;
    (matroid_dimension:(A)matroid->num)
    ((submatroid:(A)matroid->(A->bool)->(A)matroid) (m:(A)matroid)
    (s:A->bool)) =
    (n:num) [11]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MATROID_DIMENSION_UNIQUE),7,6,5,4,3,10;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [matroid_dim]),7,6,5,4,3,11;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let MATROID_DIM_UNIQUE = Miz3_inline.prove
 (`!(m:A matroid) s b n.
        b SUBSET s /\ b HAS_SIZE n /\
        matroid_independent m b /\ s SUBSET matroid_span m b
        ==> matroid_dim m s = n`,
  ("@binding:Library/matroids.ml:1284:4:MATROID_DIM_UNIQUE:0", {miz|!(m:(A)matroid) (s:A->bool) (b:A->bool) (n:num).
    (b:A->bool) SUBSET (s:A->bool) /\
    (b:A->bool) HAS_SIZE (n:num) /\
    (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (b:A->bool) /\
    (s:A->bool) SUBSET
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (b:A->bool)
    ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
        (s:A->bool) =
        (n:num) [1]
proof
  !(b:A->bool) (s:A->bool) (m:(A)matroid) (n:num).
      (s:A->bool) SUBSET
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      (b:A->bool)
      ==> (matroid_independent:(A)matroid->(A->bool)->bool)
          (m:(A)matroid)
          (b:A->bool)
      ==> (b:A->bool) HAS_SIZE (n:num)
      ==> (b:A->bool) SUBSET (s:A->bool)
      ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
          (s:A->bool) =
          (n:num) [2]
  proof
    let b s be A->bool;
    let m be (A)matroid;
    let n be num;
    assume (s:A->bool) SUBSET
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (b:A->bool) [3];
    assume (matroid_independent:(A)matroid->(A->bool)->bool)
           (m:(A)matroid)
           (b:A->bool) [4];
    assume (b:A->bool) HAS_SIZE (n:num) [5];
    assume (b:A->bool) SUBSET (s:A->bool) [6];
    (b:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
    ==> (s:A->bool) SUBSET
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
        (b:A->bool) SUBSET
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (b:A->bool) =
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (s:A->bool) [7]
    proof
      assume (b:A->bool) SUBSET
             (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [8];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [MATROID_SPAN_EQ; MATROID_SPAN_SUBSET; SUBSET_TRANS]),6,5,4,3,8;
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (b:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (b:A->bool) =
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (s:A->bool) [9]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ASSUME_TAC (MATCH_MP MATROID_INDEPENDENT_IMP_SUBSET))),6,5,4,3,7;
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (b:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (b:A->bool) HAS_SIZE (n:num) /\
    (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (b:A->bool) /\
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (b:A->bool) =
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (s:A->bool) [10]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,9;
    ?(b:A->bool).
        (s:A->bool) SUBSET
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
        (b:A->bool) SUBSET
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
        (b:A->bool) HAS_SIZE (n:num) /\
        (matroid_independent:(A)matroid->(A->bool)->bool)
        (m:(A)matroid)
        (b:A->bool) /\
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (b:A->bool) =
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (s:A->bool) [11]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "b:A->bool")),6,5,4,3,10;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC MATROID_DIM_UNIQUE_ALT),6,5,4,3,11;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let MATROID_SPAN_DIM_EQ = Miz3_inline.prove
 (`!m s t:A->bool.
        s SUBSET matroid_set m /\
        t SUBSET matroid_set m /\
        matroid_span m s = matroid_span m t
        ==> matroid_dim m s = matroid_dim m t`,
  ("@binding:Library/matroids.ml:1294:4:MATROID_SPAN_DIM_EQ:0", {miz|!(m:(A)matroid) (s:A->bool) (t:A->bool).
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (t:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (s:A->bool) =
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (t:A->bool)
    ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
        (s:A->bool) =
        (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
        (t:A->bool) [1] by MESON_TAC [MATROID_DIM_SPAN];
|miz}));;

let MATROID_SPAN_INSERT_REFL = Miz3_inline.prove
 (`!m s x:A.
        s SUBSET matroid_set m /\ x IN matroid_span m s
        ==> matroid_span m (x INSERT s) = matroid_span m s`,
  ("@binding:Library/matroids.ml:1302:4:MATROID_SPAN_INSERT_REFL:0", {miz|!(m:(A)matroid) (s:A->bool) (x:A).
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (x:A) IN
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (s:A->bool)
    ==> (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        ((x:A) INSERT (s:A->bool)) =
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (s:A->bool) [1] by MESON_TAC [MATROID_SPAN_INSERT_EQ; MATROID_SPAN_SUBSET; SUBSET];
|miz}));;

let MATROID_BASIS_EXISTS_DIMENSION = Miz3_inline.prove
 (`!m:A matroid.
        matroid_finite_dimensional m <=>
        ?b. b HAS_SIZE matroid_dimension m /\ matroid_basis m b`,
  ("@binding:Library/matroids.ml:1308:4:MATROID_BASIS_EXISTS_DIMENSION:0", {miz|!(m:(A)matroid).
    (matroid_finite_dimensional:(A)matroid->bool) (m:(A)matroid) =
    (?(b:A->bool).
         (b:A->bool) HAS_SIZE
         (matroid_dimension:(A)matroid->num) (m:(A)matroid) /\
         (matroid_basis:(A)matroid->(A->bool)->bool) (m:(A)matroid)
         (b:A->bool)) [1]
proof
  !(m:(A)matroid).
      (?(b:A->bool).
           (FINITE:(A->bool)->bool) (b:A->bool) /\
           (matroid_basis:(A)matroid->(A->bool)->bool) (m:(A)matroid)
           (b:A->bool)) =
      (?(b:A->bool).
           ((FINITE:(A->bool)->bool) (b:A->bool) /\
            (CARD:(A->bool)->num) (b:A->bool) =
            (matroid_dimension:(A)matroid->num) (m:(A)matroid)) /\
           (matroid_basis:(A)matroid->(A->bool)->bool) (m:(A)matroid)
           (b:A->bool)) [2]
    by MESON_TAC [MATROID_DIMENSION_UNIQUE; HAS_SIZE];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MATROID_FINITE_DIMENSIONAL_BASIS; HAS_SIZE]),2;
|miz}));;

let MATROID_BASIS_EXISTS_DIM = Miz3_inline.prove
 (`!m s:A->bool.
        matroid_finite_dim m s <=>
        s SUBSET matroid_set m /\
        ?b. b HAS_SIZE matroid_dim m s /\
            b SUBSET matroid_span m s /\
            matroid_independent m b /\
            matroid_span m b = matroid_span m s`,
  ("@binding:Library/matroids.ml:1315:4:MATROID_BASIS_EXISTS_DIM:0", {miz|!(m:(A)matroid) (s:A->bool).
    (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool) =
    ((s:A->bool) SUBSET
     (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
     (?(b:A->bool).
          (b:A->bool) HAS_SIZE
          (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
          (s:A->bool) /\
          (b:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (s:A->bool) /\
          (matroid_independent:(A)matroid->(A->bool)->bool)
          (m:(A)matroid)
          (b:A->bool) /\
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool) =
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (s:A->bool))) [1]
proof
  let m be (A)matroid;
  let s be A->bool;
  (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
  ==> ((s:A->bool) SUBSET
       (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
       (matroid_finite_dimensional:(A)matroid->bool)
       ((submatroid:(A)matroid->(A->bool)->(A)matroid) (m:(A)matroid)
       (s:A->bool))) =
      ((s:A->bool) SUBSET
       (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
       (?(b:A->bool).
            (b:A->bool) HAS_SIZE
            (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
            (s:A->bool) /\
            (b:A->bool) SUBSET
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (s:A->bool) /\
            (matroid_independent:(A)matroid->(A->bool)->bool)
            (m:(A)matroid)
            (b:A->bool) /\
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (b:A->bool) =
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (s:A->bool))) [2]
  proof
    assume (s:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [3];
    (?(b:A->bool).
         (b:A->bool) HAS_SIZE
         (matroid_dimension:(A)matroid->num)
         ((submatroid:(A)matroid->(A->bool)->(A)matroid) (m:(A)matroid)
         (s:A->bool)) /\
         (b:A->bool) SUBSET
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (s:A->bool) /\
         (matroid_independent:(A)matroid->(A->bool)->bool)
         (m:(A)matroid)
         (b:A->bool) /\
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (b:A->bool) =
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (s:A->bool)) =
    (?(b:A->bool).
         (b:A->bool) HAS_SIZE
         (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
         (s:A->bool) /\
         (b:A->bool) SUBSET
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (s:A->bool) /\
         (matroid_independent:(A)matroid->(A->bool)->bool)
         (m:(A)matroid)
         (b:A->bool) /\
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (b:A->bool) =
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (s:A->bool)) [4]
      by MIZ3_HOL_CONTEXT [""] (MESON_TAC [matroid_dim]),3;
    (matroid_finite_dimensional:(A)matroid->bool)
    ((submatroid:(A)matroid->(A->bool)->(A)matroid) (m:(A)matroid)
    (s:A->bool)) =
    (?(b:A->bool).
         (b:A->bool) HAS_SIZE
         (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
         (s:A->bool) /\
         (b:A->bool) SUBSET
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (s:A->bool) /\
         (matroid_independent:(A)matroid->(A->bool)->bool)
         (m:(A)matroid)
         (b:A->bool) /\
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (b:A->bool) =
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (s:A->bool)) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [MATROID_BASIS_EXISTS_DIMENSION; MATROID_BASIS_SUBMATROID]),3,4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,5;
  ~((s:A->bool) SUBSET
    (matroid_set:(A)matroid->A->bool) (m:(A)matroid))
  ==> ((s:A->bool) SUBSET
       (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
       (matroid_finite_dimensional:(A)matroid->bool)
       ((submatroid:(A)matroid->(A->bool)->(A)matroid) (m:(A)matroid)
       (s:A->bool))) =
      ((s:A->bool) SUBSET
       (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
       (?(b:A->bool).
            (b:A->bool) HAS_SIZE
            (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
            (s:A->bool) /\
            (b:A->bool) SUBSET
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (s:A->bool) /\
            (matroid_independent:(A)matroid->(A->bool)->bool)
            (m:(A)matroid)
            (b:A->bool) /\
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (b:A->bool) =
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (s:A->bool))) [6]
  proof
    assume ~((s:A->bool) SUBSET
             (matroid_set:(A)matroid->A->bool) (m:(A)matroid)) [7];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),7;
  ((s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
   (matroid_finite_dimensional:(A)matroid->bool)
   ((submatroid:(A)matroid->(A->bool)->(A)matroid) (m:(A)matroid)
   (s:A->bool))) =
  ((s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
   (?(b:A->bool).
        (b:A->bool) HAS_SIZE
        (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
        (s:A->bool) /\
        (b:A->bool) SUBSET
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (s:A->bool) /\
        (matroid_independent:(A)matroid->(A->bool)->bool)
        (m:(A)matroid)
        (b:A->bool) /\
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (b:A->bool) =
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (s:A->bool))) [8]
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "(s:A->bool) SUBSET matroid_set m")),2,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [matroid_finite_dim]),8;
|miz}));;

let MATROID_CONTAINS_BASIS_DIM = Miz3_inline.prove
 (`!m s:A->bool.
        matroid_finite_dim m s <=>
        s SUBSET matroid_set m /\
        ?b. b HAS_SIZE matroid_dim m s /\
            b SUBSET s /\
            matroid_independent m b /\
            matroid_span m b = matroid_span m s`,
  ("@binding:Library/matroids.ml:1328:4:MATROID_CONTAINS_BASIS_DIM:0", {miz|!(m:(A)matroid) (s:A->bool).
    (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool) =
    ((s:A->bool) SUBSET
     (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
     (?(b:A->bool).
          (b:A->bool) HAS_SIZE
          (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
          (s:A->bool) /\
          (b:A->bool) SUBSET (s:A->bool) /\
          (matroid_independent:(A)matroid->(A->bool)->bool)
          (m:(A)matroid)
          (b:A->bool) /\
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool) =
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (s:A->bool))) [1]
proof
  let m be (A)matroid;
  let s be A->bool;
  (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
  ==> ((s:A->bool) SUBSET
       (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
       (?(b:A->bool).
            (FINITE:(A->bool)->bool) (b:A->bool) /\
            (b:A->bool) SUBSET (s:A->bool) /\
            (matroid_independent:(A)matroid->(A->bool)->bool)
            (m:(A)matroid)
            (b:A->bool) /\
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (b:A->bool) =
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (s:A->bool))) =
      ((s:A->bool) SUBSET
       (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
       (?(b:A->bool).
            ((FINITE:(A->bool)->bool) (b:A->bool) /\
             (CARD:(A->bool)->num) (b:A->bool) =
             (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
             (s:A->bool)) /\
            (b:A->bool) SUBSET (s:A->bool) /\
            (matroid_independent:(A)matroid->(A->bool)->bool)
            (m:(A)matroid)
            (b:A->bool) /\
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (b:A->bool) =
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (s:A->bool))) [2]
  proof
    assume (s:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [3];
    (?(b:A->bool).
         (FINITE:(A->bool)->bool) (b:A->bool) /\
         (b:A->bool) SUBSET (s:A->bool) /\
         (matroid_independent:(A)matroid->(A->bool)->bool)
         (m:(A)matroid)
         (b:A->bool) /\
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (b:A->bool) =
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (s:A->bool)) =
    (?(b:A->bool).
         ((FINITE:(A->bool)->bool) (b:A->bool) /\
          (CARD:(A->bool)->num) (b:A->bool) =
          (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
          (s:A->bool)) /\
         (b:A->bool) SUBSET (s:A->bool) /\
         (matroid_independent:(A)matroid->(A->bool)->bool)
         (m:(A)matroid)
         (b:A->bool) /\
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (b:A->bool) =
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (s:A->bool)) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [MATROID_DIM_UNIQUE_ALT; HAS_SIZE; SUBSET]),3;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,4;
  ~((s:A->bool) SUBSET
    (matroid_set:(A)matroid->A->bool) (m:(A)matroid))
  ==> ((s:A->bool) SUBSET
       (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
       (?(b:A->bool).
            (FINITE:(A->bool)->bool) (b:A->bool) /\
            (b:A->bool) SUBSET (s:A->bool) /\
            (matroid_independent:(A)matroid->(A->bool)->bool)
            (m:(A)matroid)
            (b:A->bool) /\
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (b:A->bool) =
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (s:A->bool))) =
      ((s:A->bool) SUBSET
       (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
       (?(b:A->bool).
            ((FINITE:(A->bool)->bool) (b:A->bool) /\
             (CARD:(A->bool)->num) (b:A->bool) =
             (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
             (s:A->bool)) /\
            (b:A->bool) SUBSET (s:A->bool) /\
            (matroid_independent:(A)matroid->(A->bool)->bool)
            (m:(A)matroid)
            (b:A->bool) /\
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (b:A->bool) =
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (s:A->bool))) [5]
  proof
    assume ~((s:A->bool) SUBSET
             (matroid_set:(A)matroid->A->bool) (m:(A)matroid)) [6];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),6;
  ((s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
   (?(b:A->bool).
        (FINITE:(A->bool)->bool) (b:A->bool) /\
        (b:A->bool) SUBSET (s:A->bool) /\
        (matroid_independent:(A)matroid->(A->bool)->bool)
        (m:(A)matroid)
        (b:A->bool) /\
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (b:A->bool) =
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (s:A->bool))) =
  ((s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
   (?(b:A->bool).
        ((FINITE:(A->bool)->bool) (b:A->bool) /\
         (CARD:(A->bool)->num) (b:A->bool) =
         (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
         (s:A->bool)) /\
        (b:A->bool) SUBSET (s:A->bool) /\
        (matroid_independent:(A)matroid->(A->bool)->bool)
        (m:(A)matroid)
        (b:A->bool) /\
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (b:A->bool) =
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (s:A->bool))) [7]
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "(s:A->bool) SUBSET matroid_set m")),2,5;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MATROID_FINITE_DIM_BASIS; HAS_SIZE]),7;
|miz}));;

let MATROID_DIM_EQ_CARD_GEN = Miz3_inline.prove
 (`!(m:A matroid) s b.
        b SUBSET s /\ FINITE b /\
        matroid_independent m b /\ s SUBSET matroid_span m b
        ==> matroid_dim m s = CARD b`,
  ("@binding:Library/matroids.ml:1340:4:MATROID_DIM_EQ_CARD_GEN:0", {miz|!(m:(A)matroid) (s:A->bool) (b:A->bool).
    (b:A->bool) SUBSET (s:A->bool) /\
    (FINITE:(A->bool)->bool) (b:A->bool) /\
    (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (b:A->bool) /\
    (s:A->bool) SUBSET
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (b:A->bool)
    ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
        (s:A->bool) =
        (CARD:(A->bool)->num) (b:A->bool) [1] by MESON_TAC [MATROID_DIM_UNIQUE; HAS_SIZE];
|miz}));;

let MATROID_DIM_EQ_CARD = Miz3_inline.prove
 (`!(m:A matroid) b.
        FINITE b /\ matroid_independent m b
        ==> matroid_dim m b = CARD b`,
  ("@binding:Library/matroids.ml:1347:4:MATROID_DIM_EQ_CARD:0", {miz|!(m:(A)matroid) (b:A->bool).
    (FINITE:(A->bool)->bool) (b:A->bool) /\
    (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (b:A->bool)
    ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
        (b:A->bool) =
        (CARD:(A->bool)->num) (b:A->bool) [1] by MESON_TAC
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
  ("@binding:Library/matroids.ml:1354:4:MATROID_DIMENSION_LE:0", {miz|!(m:(A)matroid) (b:A->bool) (n:num).
    (b:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (matroid_set:(A)matroid->A->bool) (m:(A)matroid) SUBSET
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (b:A->bool) /\
    (FINITE:(A->bool)->bool) (b:A->bool) /\
    (CARD:(A->bool)->num) (b:A->bool) <= (n:num)
    ==> (matroid_dimension:(A)matroid->num) (m:(A)matroid) <= (n:num) [1]
proof
  !(b:A->bool) (m:(A)matroid) (n:num).
      (CARD:(A->bool)->num) (b:A->bool) <= (n:num)
      ==> (FINITE:(A->bool)->bool) (b:A->bool)
      ==> (matroid_set:(A)matroid->A->bool) (m:(A)matroid) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool)
      ==> (b:A->bool) SUBSET
          (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
      ==> (matroid_dimension:(A)matroid->num) (m:(A)matroid) <= (n:num) [2]
  proof
    let b be A->bool;
    let m be (A)matroid;
    let n be num;
    assume (CARD:(A->bool)->num) (b:A->bool) <= (n:num) [3];
    assume (FINITE:(A->bool)->bool) (b:A->bool) [4];
    assume (matroid_set:(A)matroid->A->bool) (m:(A)matroid) SUBSET
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (b:A->bool) [5];
    assume (b:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [6];
    !(c:A->bool).
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (c:A->bool) =
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (b:A->bool)
        ==> (matroid_independent:(A)matroid->(A->bool)->bool)
            (m:(A)matroid)
            (c:A->bool)
        ==> (c:A->bool) SUBSET (b:A->bool)
        ==> (matroid_dimension:(A)matroid->num) (m:(A)matroid) <=
            (n:num) [7]
    proof
      let c be A->bool;
      assume (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (c:A->bool) =
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (b:A->bool) [8];
      assume (matroid_independent:(A)matroid->(A->bool)->bool)
             (m:(A)matroid)
             (c:A->bool) [9];
      assume (c:A->bool) SUBSET (b:A->bool) [10];
      (c:A->bool) SUBSET
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
      (FINITE:(A->bool)->bool) (c:A->bool) [11]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [FINITE_SUBSET; SUBSET_TRANS]),6,5,4,3,10,9,8;
      (matroid_spanning:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (c:A->bool) /\
      (FINITE:(A->bool)->bool) (c:A->bool) [12]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [MATROID_SPANNING_ALT]),6,5,4,3,10,9,8,11;
      (matroid_basis:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (c:A->bool) /\
      (c:A->bool) HAS_SIZE (CARD:(A->bool)->num) (c:A->bool) [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [matroid_basis; HAS_SIZE]),6,5,4,3,10,9,8,12;
      ?(b:A->bool).
          (matroid_basis:(A)matroid->(A->bool)->bool) (m:(A)matroid)
          (b:A->bool) /\
          (b:A->bool) HAS_SIZE (CARD:(A->bool)->num) (c:A->bool) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "c:A->bool")),6,5,4,3,10,9,8,13;
      (matroid_dimension:(A)matroid->num) (m:(A)matroid) =
      (CARD:(A->bool)->num) (c:A->bool) [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MATROID_DIMENSION_UNIQUE),6,5,4,3,10,9,8,14;
      (matroid_dimension:(A)matroid->num) (m:(A)matroid) <=
      (CARD:(A->bool)->num) (c:A->bool) [16]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_IMP_LE),6,5,4,3,10,9,8,15;
      (CARD:(A->bool)->num) (c:A->bool) <= (n:num) [17]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [CARD_SUBSET; LE_TRANS]),6,5,4,3,10,9,8;
      (matroid_dimension:(A)matroid->num) (m:(A)matroid) <=
      (CARD:(A->bool)->num) (c:A->bool) /\
      (CARD:(A->bool)->num) (c:A->bool) <= (n:num) [18]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,10,9,8,16,17;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC LE_TRANS (parse_term "CARD(c:A->bool)")),6,5,4,3,10,9,8,18;
    (?(b':A->bool).
         (b':A->bool) SUBSET (b:A->bool) /\
         (matroid_independent:(A)matroid->(A->bool)->bool)
         (m:(A)matroid)
         (b':A->bool) /\
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (b':A->bool) =
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (b:A->bool))
    ==> (matroid_dimension:(A)matroid->num) (m:(A)matroid) <= (n:num) [19]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "c:A->bool") STRIP_ASSUME_TAC)),6,5,4,3,7;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP MATROID_SUBSET_CONTAINS_BASIS))),6,5,4,3,19;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let MATROID_DIMENSION_FINITE_LE = Miz3_inline.prove
 (`!(m:A matroid) b n.
        b SUBSET matroid_set m /\ matroid_set m SUBSET matroid_span m b /\
        FINITE b /\ CARD b <= n
        ==> matroid_finite_dimensional m /\ matroid_dimension m <= n`,
  ("@binding:Library/matroids.ml:1369:4:MATROID_DIMENSION_FINITE_LE:0", {miz|!(m:(A)matroid) (b:A->bool) (n:num).
    (b:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (matroid_set:(A)matroid->A->bool) (m:(A)matroid) SUBSET
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (b:A->bool) /\
    (FINITE:(A->bool)->bool) (b:A->bool) /\
    (CARD:(A->bool)->num) (b:A->bool) <= (n:num)
    ==> (matroid_finite_dimensional:(A)matroid->bool) (m:(A)matroid) /\
        (matroid_dimension:(A)matroid->num) (m:(A)matroid) <= (n:num) [1] by MESON_TAC [MATROID_DIMENSION_LE; MATROID_FINITE_DIMENSIONAL];
|miz}));;

let MATROID_DIM_LE = Miz3_inline.prove
 (`!(m:A matroid) s b n.
        FINITE b /\ CARD b <= n /\
        b SUBSET matroid_set m /\ s SUBSET matroid_span m b
        ==> matroid_dim m s <= n`,
  ("@binding:Library/matroids.ml:1376:4:MATROID_DIM_LE:0", {miz|!(m:(A)matroid) (s:A->bool) (b:A->bool) (n:num).
    (FINITE:(A->bool)->bool) (b:A->bool) /\
    (CARD:(A->bool)->num) (b:A->bool) <= (n:num) /\
    (b:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (s:A->bool) SUBSET
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (b:A->bool)
    ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
        (s:A->bool) <=
        (n:num) [1]
proof
  !(b:A->bool) (s:A->bool) (m:(A)matroid) (n:num).
      (s:A->bool) SUBSET
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      (b:A->bool)
      ==> (b:A->bool) SUBSET
          (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
      ==> (CARD:(A->bool)->num) (b:A->bool) <= (n:num)
      ==> (FINITE:(A->bool)->bool) (b:A->bool)
      ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
          (s:A->bool) <=
          (n:num) [2]
  proof
    let b s be A->bool;
    let m be (A)matroid;
    let n be num;
    assume (s:A->bool) SUBSET
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (b:A->bool) [3];
    assume (b:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [4];
    assume (CARD:(A->bool)->num) (b:A->bool) <= (n:num) [5];
    assume (FINITE:(A->bool)->bool) (b:A->bool) [6];
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [7]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [MATROID_SPAN_SUBSET; SUBSET_TRANS]),6,5,4,3;
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
    ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
        (s:A->bool) <=
        (n:num) [8]
    proof
      assume (s:A->bool) SUBSET
             (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [9];
      !(c:A->bool).
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (c:A->bool) =
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (s:A->bool)
          ==> (matroid_independent:(A)matroid->(A->bool)->bool)
              (m:(A)matroid)
              (c:A->bool)
          ==> (c:A->bool) SUBSET (s:A->bool)
          ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
              (s:A->bool) <=
              (n:num) [10]
      proof
        let c be A->bool;
        assume (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (c:A->bool) =
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (s:A->bool) [11];
        assume (matroid_independent:(A)matroid->(A->bool)->bool)
               (m:(A)matroid)
               (c:A->bool) [12];
        assume (c:A->bool) SUBSET (s:A->bool) [13];
        (FINITE:(A->bool)->bool) (b:A->bool) /\
        (b:A->bool) SUBSET
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
        (matroid_independent:(A)matroid->(A->bool)->bool)
        (m:(A)matroid)
        (c:A->bool) /\
        (c:A->bool) SUBSET
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (b:A->bool) [14]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),6,5,4,3,9,13,12,11;
        (CARD:(A->bool)->num) (c:A->bool) <=
        (CARD:(A->bool)->num) (b:A->bool)
        ==> (FINITE:(A->bool)->bool) (c:A->bool)
        ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
            (s:A->bool) <=
            (n:num) [15]
        proof
          assume (CARD:(A->bool)->num) (c:A->bool) <=
                 (CARD:(A->bool)->num) (b:A->bool) [16];
          assume (FINITE:(A->bool)->bool) (c:A->bool) [17];
          (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
          (s:A->bool) =
          (CARD:(A->bool)->num) (c:A->bool)
          ==> (CARD:(A->bool)->num) (c:A->bool) <= (n:num) [18]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),6,5,4,3,9,13,12,11,17,16;
          ((c:A->bool) SUBSET (s:A->bool) /\
           (FINITE:(A->bool)->bool) (c:A->bool) /\
           (matroid_independent:(A)matroid->(A->bool)->bool)
           (m:(A)matroid)
           (c:A->bool) /\
           (s:A->bool) SUBSET
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (c:A->bool)
           ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
               (s:A->bool) =
               (CARD:(A->bool)->num) (c:A->bool))
          ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
              (s:A->bool) <=
              (n:num) [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [MATROID_SPAN_SUPERSET]),6,5,4,3,9,13,12,11,17,16,18;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "m:A matroid";
     parse_term "s:A->bool";
     parse_term "c:A->bool"] MATROID_DIM_EQ_CARD_GEN)),6,5,4,3,9,13,12,11,17,16,19;
        (FINITE:(A->bool)->bool) (c:A->bool) /\
        (CARD:(A->bool)->num) (c:A->bool) <=
        (CARD:(A->bool)->num) (b:A->bool)
        ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
            (s:A->bool) <=
            (n:num) [20]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,3,9,13,12,11,15;
        ((FINITE:(A->bool)->bool) (b:A->bool) /\
         (b:A->bool) SUBSET
         (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
         (matroid_independent:(A)matroid->(A->bool)->bool)
         (m:(A)matroid)
         (c:A->bool) /\
         (c:A->bool) SUBSET
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (b:A->bool)
         ==> (FINITE:(A->bool)->bool) (c:A->bool) /\
             (CARD:(A->bool)->num) (c:A->bool) <=
             (CARD:(A->bool)->num) (b:A->bool))
        ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
            (s:A->bool) <=
            (n:num) [21]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),6,5,4,3,9,13,12,11,14,20;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "m:A matroid";
     parse_term "c:A->bool";
     parse_term "b:A->bool"] MATROID_INDEPENDENT_CARD_LE_SPAN_FINITE)),6,5,4,3,9,13,12,11,21;
      (?(b:A->bool).
           (b:A->bool) SUBSET (s:A->bool) /\
           (matroid_independent:(A)matroid->(A->bool)->bool)
           (m:(A)matroid)
           (b:A->bool) /\
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (b:A->bool) =
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (s:A->bool))
      ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
          (s:A->bool) <=
          (n:num) [22]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "c:A->bool") STRIP_ASSUME_TAC)),6,5,4,3,9,10;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP MATROID_SUBSET_CONTAINS_BASIS))),6,5,4,3,9,22;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(s:A->bool) SUBSET matroid_set m") ASSUME_TAC),6,5,4,3,7,8;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let MATROID_DIM_FINITE_LE = Miz3_inline.prove
 (`!(m:A matroid) s b n.
        FINITE b /\ CARD b <= n /\
        b SUBSET matroid_set m /\ s SUBSET matroid_span m b
        ==> matroid_finite_dim m s /\ matroid_dim m s <= n`,
  ("@binding:Library/matroids.ml:1393:4:MATROID_DIM_FINITE_LE:0", {miz|!(m:(A)matroid) (s:A->bool) (b:A->bool) (n:num).
    (FINITE:(A->bool)->bool) (b:A->bool) /\
    (CARD:(A->bool)->num) (b:A->bool) <= (n:num) /\
    (b:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (s:A->bool) SUBSET
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (b:A->bool)
    ==> (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
        (s:A->bool) /\
        (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
        (s:A->bool) <=
        (n:num) [1] by MESON_TAC [MATROID_DIM_LE; MATROID_FINITE_DIM];
|miz}));;

let MATROID_DIM_LE_CARD_GEN = Miz3_inline.prove
 (`!(m:A matroid) s b.
        FINITE b /\
        b SUBSET matroid_set m /\ s SUBSET matroid_span m b
        ==> matroid_dim m s <= CARD b`,
  ("@binding:Library/matroids.ml:1400:4:MATROID_DIM_LE_CARD_GEN:0", {miz|!(m:(A)matroid) (s:A->bool) (b:A->bool).
    (FINITE:(A->bool)->bool) (b:A->bool) /\
    (b:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (s:A->bool) SUBSET
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (b:A->bool)
    ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
        (s:A->bool) <=
        (CARD:(A->bool)->num) (b:A->bool) [1] by MESON_TAC [MATROID_DIM_LE; LE_REFL; HAS_SIZE];
|miz}));;

let MATROID_DIM_LE_CARD = Miz3_inline.prove
 (`!(m:A matroid) s.
        FINITE s /\ s SUBSET matroid_set m ==> matroid_dim m s <= CARD s`,
  ("@binding:Library/matroids.ml:1407:4:MATROID_DIM_LE_CARD:0", {miz|!(m:(A)matroid) (s:A->bool).
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
    ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
        (s:A->bool) <=
        (CARD:(A->bool)->num) (s:A->bool) [1] by MESON_TAC [MATROID_DIM_LE_CARD_GEN; MATROID_SPAN_SUPERSET];
|miz}));;

let MATROID_DIMENSION_GE_FINITE_CARD = Miz3_inline.prove
 (`!(m:A matroid) b.
        matroid_finite_dimensional m /\
        matroid_independent m b
        ==> FINITE b /\ CARD b <= matroid_dimension m`,
  ("@binding:Library/matroids.ml:1412:4:MATROID_DIMENSION_GE_FINITE_CARD:0", {miz|!(m:(A)matroid) (b:A->bool).
    (matroid_finite_dimensional:(A)matroid->bool) (m:(A)matroid) /\
    (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (b:A->bool)
    ==> (FINITE:(A->bool)->bool) (b:A->bool) /\
        (CARD:(A->bool)->num) (b:A->bool) <=
        (matroid_dimension:(A)matroid->num) (m:(A)matroid) [1] by ASM_MESON_TAC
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
  ("@binding:Library/matroids.ml:1421:4:MATROID_DIMENSION_GE:0", {miz|!(m:(A)matroid) (b:A->bool) (n:num).
    (matroid_finite_dimensional:(A)matroid->bool) (m:(A)matroid) /\
    (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (b:A->bool) /\
    (n:num) <= (CARD:(A->bool)->num) (b:A->bool)
    ==> (n:num) <= (matroid_dimension:(A)matroid->num) (m:(A)matroid) [1] by MESON_TAC [MATROID_DIMENSION_GE_FINITE_CARD; LE_TRANS];
|miz}));;

let MATROID_DIMENSION_GE_CARD = Miz3_inline.prove
 (`!(m:A matroid) b.
        matroid_finite_dimensional m /\ matroid_independent m b
        ==> CARD b <= matroid_dimension m`,
  ("@binding:Library/matroids.ml:1429:4:MATROID_DIMENSION_GE_CARD:0", {miz|!(m:(A)matroid) (b:A->bool).
    (matroid_finite_dimensional:(A)matroid->bool) (m:(A)matroid) /\
    (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (b:A->bool)
    ==> (CARD:(A->bool)->num) (b:A->bool) <=
        (matroid_dimension:(A)matroid->num) (m:(A)matroid) [1] by MESON_TAC [MATROID_DIMENSION_GE_FINITE_CARD];
|miz}));;

let MATROID_DIM_GE_FINITE_CARD = Miz3_inline.prove
 (`!(m:A matroid) s b.
        matroid_finite_dim m s /\ matroid_independent m b /\ b SUBSET s
        ==> FINITE b /\ CARD b <= matroid_dim m s`,
  ("@binding:Library/matroids.ml:1435:4:MATROID_DIM_GE_FINITE_CARD:0", {miz|!(m:(A)matroid) (s:A->bool) (b:A->bool).
    (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool) /\
    (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (b:A->bool) /\
    (b:A->bool) SUBSET (s:A->bool)
    ==> (FINITE:(A->bool)->bool) (b:A->bool) /\
        (CARD:(A->bool)->num) (b:A->bool) <=
        (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
        (s:A->bool) [1]
proof
  !(b:A->bool) (s:A->bool) (m:(A)matroid).
      (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (s:A->bool) /\
      (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (b:A->bool) /\
      (b:A->bool) SUBSET (s:A->bool)
      ==> (FINITE:(A->bool)->bool) (b:A->bool) /\
          (CARD:(A->bool)->num) (b:A->bool) <=
          (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
          (s:A->bool) [2]
  proof
    let b s be A->bool;
    let m be (A)matroid;
    (b:A->bool) SUBSET (s:A->bool)
    ==> (matroid_independent:(A)matroid->(A->bool)->bool)
        (m:(A)matroid)
        (b:A->bool)
    ==> (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
        (s:A->bool)
    ==> (FINITE:(A->bool)->bool) (b:A->bool) /\
        (CARD:(A->bool)->num) (b:A->bool) <=
        (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
        (s:A->bool) [3]
    proof
      assume (b:A->bool) SUBSET (s:A->bool) [4];
      assume (matroid_independent:(A)matroid->(A->bool)->bool)
             (m:(A)matroid)
             (b:A->bool) [5];
      assume (matroid_finite_dim:(A)matroid->(A->bool)->bool)
             (m:(A)matroid)
             (s:A->bool) [6];
      (matroid_finite_dimensional:(A)matroid->bool)
      ((submatroid:(A)matroid->(A->bool)->(A)matroid) (m:(A)matroid)
      (s:A->bool)) /\
      (matroid_independent:(A)matroid->(A->bool)->bool)
      ((submatroid:(A)matroid->(A->bool)->(A)matroid) (m:(A)matroid)
      (s:A->bool))
      (b:A->bool) [7] by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC
  [matroid_finite_dim;
  MATROID_INDEPENDENT_SUBMATROID;
  MATROID_SPAN_SUPERSET;
  SUBSET_TRANS]),6,5,4;
      (FINITE:(A->bool)->bool) (b:A->bool) /\
      (CARD:(A->bool)->num) (b:A->bool) <=
      (matroid_dimension:(A)matroid->num)
      ((submatroid:(A)matroid->(A->bool)->(A)matroid) (m:(A)matroid)
      (s:A->bool)) [8]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC MATROID_DIMENSION_GE_FINITE_CARD),6,5,4,7;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [matroid_dim]),6,5,4,8;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let MATROID_DIM_GE = Miz3_inline.prove
 (`!(m:A matroid) s b n.
        matroid_finite_dim m s /\ matroid_independent m b /\
        b SUBSET s /\ n <= CARD b
        ==> n <= matroid_dim m s`,
  ("@binding:Library/matroids.ml:1444:4:MATROID_DIM_GE:0", {miz|!(m:(A)matroid) (s:A->bool) (b:A->bool) (n:num).
    (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool) /\
    (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (b:A->bool) /\
    (b:A->bool) SUBSET (s:A->bool) /\
    (n:num) <= (CARD:(A->bool)->num) (b:A->bool)
    ==> (n:num) <=
        (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
        (s:A->bool) [1] by MESON_TAC [MATROID_DIM_GE_FINITE_CARD; LE_TRANS];
|miz}));;

let MATROID_DIM_GE_CARD_GEN = Miz3_inline.prove
 (`!(m:A matroid) s b.
        matroid_finite_dim m s /\ matroid_independent m b /\ b SUBSET s
        ==> CARD b <= matroid_dim m s`,
  ("@binding:Library/matroids.ml:1451:4:MATROID_DIM_GE_CARD_GEN:0", {miz|!(m:(A)matroid) (s:A->bool) (b:A->bool).
    (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool) /\
    (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (b:A->bool) /\
    (b:A->bool) SUBSET (s:A->bool)
    ==> (CARD:(A->bool)->num) (b:A->bool) <=
        (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
        (s:A->bool) [1] by MESON_TAC [MATROID_DIM_GE_FINITE_CARD; LE_TRANS];
|miz}));;

let MATROID_DIM_GE_CARD = Miz3_inline.prove
 (`!(m:A matroid) s.
        matroid_finite_dim m s /\ matroid_independent m s
        ==> CARD s <= matroid_dim m s`,
  ("@binding:Library/matroids.ml:1457:4:MATROID_DIM_GE_CARD:0", {miz|!(m:(A)matroid) (s:A->bool).
    (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool) /\
    (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool)
    ==> (CARD:(A->bool)->num) (s:A->bool) <=
        (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
        (s:A->bool) [1] by MESON_TAC [MATROID_DIM_GE_CARD_GEN; SUBSET_REFL];
|miz}));;

let FINITE_IMP_MATROID_FINITE_DIM_SPAN = Miz3_inline.prove
 (`!(m:A matroid) s.
        FINITE s /\ s SUBSET matroid_set m
        ==> matroid_finite_dim m (matroid_span m s)`,
  ("@binding:Library/matroids.ml:1463:4:FINITE_IMP_MATROID_FINITE_DIM_SPAN:0", {miz|!(m:(A)matroid) (s:A->bool).
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
    ==> (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
        ((matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (s:A->bool)) [1] by MESON_TAC [MATROID_FINITE_DIM_SPAN; FINITE_IMP_MATROID_FINITE_DIM];
|miz}));;

let MATROID_INDEPENDENT_IMP_FINITE = Miz3_inline.prove
 (`!(m:A matroid) s.
        matroid_finite_dim m s /\ matroid_independent m s
        ==> FINITE s`,
  ("@binding:Library/matroids.ml:1469:4:MATROID_INDEPENDENT_IMP_FINITE:0", {miz|!(m:(A)matroid) (s:A->bool).
    (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool) /\
    (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool)
    ==> (FINITE:(A->bool)->bool) (s:A->bool) [1] by MESON_TAC [MATROID_DIM_GE_FINITE_CARD; SUBSET_REFL];
|miz}));;

let MATROID_DIM_EQ_FINITE_CARD_EQ,MATROID_DIM_GE_FINITE_CARD_EQ =
 ((Miz3_inline.theorem "@binding:Library/matroids.ml:1475:4:MATROID_DIM_EQ_FINITE_CARD_EQ:0" {miz|!(m:(A)matroid) (s:A->bool).
    ((s:A->bool) SUBSET
     (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
     (FINITE:(A->bool)->bool) (s:A->bool) /\
     (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
     (s:A->bool) =
     (CARD:(A->bool)->num) (s:A->bool)) =
    ((matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
     (s:A->bool) /\
     (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
     (s:A->bool)) [1]
proof
  !(m:(A)matroid) (s:A->bool).
      ((s:A->bool) SUBSET
       (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
       (FINITE:(A->bool)->bool) (s:A->bool) /\
       (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
       (s:A->bool) =
       (CARD:(A->bool)->num) (s:A->bool)) =
      ((matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
       (s:A->bool) /\
       (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
       (s:A->bool)) /\
      ((s:A->bool) SUBSET
       (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
       (FINITE:(A->bool)->bool) (s:A->bool) /\
       (CARD:(A->bool)->num) (s:A->bool) <=
       (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
       (s:A->bool)) =
      ((matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
       (s:A->bool) /\
       (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
       (s:A->bool)) [2]
  proof
    let m be (A)matroid;
    let s be A->bool;
    (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool) /\
    (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool)
    ==> (s:A->bool) SUBSET
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
        (FINITE:(A->bool)->bool) (s:A->bool) /\
        (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
        (s:A->bool) =
        (CARD:(A->bool)->num) (s:A->bool) [3] by MESON_TAC
  [MATROID_FINITE_DIM_IMP_SUBSET;
  MATROID_INDEPENDENT_IMP_FINITE;
  SUBSET_REFL;
  MATROID_DIM_EQ_CARD];
    (CARD:(A->bool)->num) (s:A->bool) <=
    (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid) (s:A->bool)
    ==> (FINITE:(A->bool)->bool) (s:A->bool)
    ==> (s:A->bool) SUBSET
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
    ==> (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
        (s:A->bool) /\
        (matroid_independent:(A)matroid->(A->bool)->bool)
        (m:(A)matroid)
        (s:A->bool) [4]
    proof
      assume (CARD:(A->bool)->num) (s:A->bool) <=
             (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
             (s:A->bool) [5];
      assume (FINITE:(A->bool)->bool) (s:A->bool) [6];
      assume (s:A->bool) SUBSET
             (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [7];
      !(t:A->bool).
          (t:A->bool) PSUBSET (s:A->bool)
          ==> ~((t:A->bool) SUBSET
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                (s:A->bool) /\
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                (t:A->bool) =
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                (s:A->bool)) [8]
      proof
        let t be A->bool;
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (t:A->bool) =
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (s:A->bool)
        ==> (t:A->bool) SUBSET
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (s:A->bool)
        ==> (t:A->bool) PSUBSET (s:A->bool)
        ==> (F:bool) [9]
        proof
          assume (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (t:A->bool) =
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s:A->bool) [10];
          assume (t:A->bool) SUBSET
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s:A->bool) [11];
          assume (t:A->bool) PSUBSET (s:A->bool) [12];
          ((FINITE:(A->bool)->bool) (t:A->bool) /\
           (t:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
           (s:A->bool) SUBSET
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (t:A->bool)
           ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
               (s:A->bool) <=
               (CARD:(A->bool)->num) (t:A->bool))
          ==> (F:bool) [13] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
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
      !(s'':A->bool).
          (s'':A->bool) PSUBSET (s:A->bool)
          ==> ~((s'':A->bool) SUBSET
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                (s:A->bool) /\
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                (s'':A->bool) =
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                (s:A->bool)) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "t:A->bool")),7,6,5,8;
      (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (s:A->bool) =
      (!(s'':A->bool).
           (s'':A->bool) PSUBSET (s:A->bool)
           ==> ~((s'':A->bool) SUBSET
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s:A->bool) /\
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s'':A->bool) =
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s:A->bool)))
      ==> (!(s'':A->bool).
               (s'':A->bool) PSUBSET (s:A->bool)
               ==> ~((s'':A->bool) SUBSET
                     (matroid_span:(A)matroid->(A->bool)->A->bool)
                     (m:(A)matroid)
                     (s:A->bool) /\
                     (matroid_span:(A)matroid->(A->bool)->A->bool)
                     (m:(A)matroid)
                     (s'':A->bool) =
                     (matroid_span:(A)matroid->(A->bool)->A->bool)
                     (m:(A)matroid)
                     (s:A->bool))) [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),7,6,5,14;
      (matroid_basis:(A)matroid->(A->bool)->bool)
      ((submatroid:(A)matroid->(A->bool)->(A)matroid) (m:(A)matroid)
      (s:A->bool))
      (s:A->bool) =
      ((matroid_spanning:(A)matroid->(A->bool)->bool)
       ((submatroid:(A)matroid->(A->bool)->(A)matroid) (m:(A)matroid)
       (s:A->bool))
       (s:A->bool) /\
       (!(s'':A->bool).
            (s'':A->bool) PSUBSET (s:A->bool)
            ==> ~(matroid_spanning:(A)matroid->(A->bool)->bool)
                 ((submatroid:(A)matroid->(A->bool)->(A)matroid)
                  (m:(A)matroid)
                 (s:A->bool))
                 (s'':A->bool)))
      ==> (matroid_independent:(A)matroid->(A->bool)->bool)
          (m:(A)matroid)
          (s:A->bool) [16] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC
  [MATROID_BASIS_SUBMATROID;
  MATROID_SPANNING_SUBMATROID;
  MATROID_SPAN_SUPERSET]),7,6,5,15;
      (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (s:A->bool) [17] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC
  (ISPECL [parse_term "submatroid m (s:A->bool)"; parse_term "s:A->bool"]
     MATROID_BASIS_EQ_MINIMAL_SPANNING)),7,6,5,16;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [FINITE_IMP_MATROID_FINITE_DIM]),7,6,5,17;
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (CARD:(A->bool)->num) (s:A->bool) <=
    (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid) (s:A->bool)
    ==> (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
        (s:A->bool) /\
        (matroid_independent:(A)matroid->(A->bool)->bool)
        (m:(A)matroid)
        (s:A->bool) [18] by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),4;
    ((matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
     (s:A->bool) /\
     (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
     (s:A->bool)
     ==> (s:A->bool) SUBSET
         (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
         (FINITE:(A->bool)->bool) (s:A->bool) /\
         (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
         (s:A->bool) =
         (CARD:(A->bool)->num) (s:A->bool)) /\
    ((s:A->bool) SUBSET
     (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
     (FINITE:(A->bool)->bool) (s:A->bool) /\
     (CARD:(A->bool)->num) (s:A->bool) <=
     (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
     (s:A->bool)
     ==> (matroid_finite_dim:(A)matroid->(A->bool)->bool)
         (m:(A)matroid)
         (s:A->bool) /\
         (matroid_independent:(A)matroid->(A->bool)->bool)
         (m:(A)matroid)
         (s:A->bool)) [19] by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),3,18;
    ((s:A->bool) SUBSET
     (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
     (FINITE:(A->bool)->bool) (s:A->bool) /\
     (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
     (s:A->bool) =
     (CARD:(A->bool)->num) (s:A->bool)
     ==> (s:A->bool) SUBSET
         (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
         (FINITE:(A->bool)->bool) (s:A->bool) /\
         (CARD:(A->bool)->num) (s:A->bool) <=
         (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
         (s:A->bool)) /\
    ((matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
     (s:A->bool) /\
     (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
     (s:A->bool)
     ==> (s:A->bool) SUBSET
         (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
         (FINITE:(A->bool)->bool) (s:A->bool) /\
         (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
         (s:A->bool) =
         (CARD:(A->bool)->num) (s:A->bool)) /\
    ((s:A->bool) SUBSET
     (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
     (FINITE:(A->bool)->bool) (s:A->bool) /\
     (CARD:(A->bool)->num) (s:A->bool) <=
     (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
     (s:A->bool)
     ==> (matroid_finite_dim:(A)matroid->(A->bool)->bool)
         (m:(A)matroid)
         (s:A->bool) /\
         (matroid_independent:(A)matroid->(A->bool)->bool)
         (m:(A)matroid)
         (s:A->bool)) [20]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [LE_REFL]),19;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term
        "(p ==> q) /\\ (r ==> p) /\\ (q ==> r) ==> (p <=> r) /\\ (q <=> r)"))),20;
  (!(m:(A)matroid) (s:A->bool).
       ((s:A->bool) SUBSET
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
        (FINITE:(A->bool)->bool) (s:A->bool) /\
        (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
        (s:A->bool) =
        (CARD:(A->bool)->num) (s:A->bool)) =
       ((matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
        (s:A->bool) /\
        (matroid_independent:(A)matroid->(A->bool)->bool)
        (m:(A)matroid)
        (s:A->bool))) /\
  (!(m:(A)matroid) (s:A->bool).
       ((s:A->bool) SUBSET
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
        (FINITE:(A->bool)->bool) (s:A->bool) /\
        (CARD:(A->bool)->num) (s:A->bool) <=
        (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
        (s:A->bool)) =
       ((matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
        (s:A->bool) /\
        (matroid_independent:(A)matroid->(A->bool)->bool)
        (m:(A)matroid)
        (s:A->bool))) [21]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!m s:A->bool.\n        s SUBSET matroid_set m /\\ FINITE s /\\ matroid_dim m s = CARD s <=>\n        matroid_finite_dim m s /\\ matroid_independent m s) /\\\n   (!m s:A->bool.\n        s SUBSET matroid_set m /\\ FINITE s /\\ CARD s <= matroid_dim m s <=>\n        matroid_finite_dim m s /\\ matroid_independent m s)") (ACCEPT_TAC o CONJUNCT1)),21;
|miz}),(Miz3_inline.theorem "@binding:Library/matroids.ml:1475:34:MATROID_DIM_GE_FINITE_CARD_EQ:0" {miz|!(m:(A)matroid) (s:A->bool).
    ((s:A->bool) SUBSET
     (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
     (FINITE:(A->bool)->bool) (s:A->bool) /\
     (CARD:(A->bool)->num) (s:A->bool) <=
     (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
     (s:A->bool)) =
    ((matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
     (s:A->bool) /\
     (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
     (s:A->bool)) [1]
proof
  !(m:(A)matroid) (s:A->bool).
      ((s:A->bool) SUBSET
       (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
       (FINITE:(A->bool)->bool) (s:A->bool) /\
       (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
       (s:A->bool) =
       (CARD:(A->bool)->num) (s:A->bool)) =
      ((matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
       (s:A->bool) /\
       (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
       (s:A->bool)) /\
      ((s:A->bool) SUBSET
       (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
       (FINITE:(A->bool)->bool) (s:A->bool) /\
       (CARD:(A->bool)->num) (s:A->bool) <=
       (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
       (s:A->bool)) =
      ((matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
       (s:A->bool) /\
       (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
       (s:A->bool)) [2]
  proof
    let m be (A)matroid;
    let s be A->bool;
    (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool) /\
    (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool)
    ==> (s:A->bool) SUBSET
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
        (FINITE:(A->bool)->bool) (s:A->bool) /\
        (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
        (s:A->bool) =
        (CARD:(A->bool)->num) (s:A->bool) [3] by MESON_TAC
  [MATROID_FINITE_DIM_IMP_SUBSET;
  MATROID_INDEPENDENT_IMP_FINITE;
  SUBSET_REFL;
  MATROID_DIM_EQ_CARD];
    (CARD:(A->bool)->num) (s:A->bool) <=
    (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid) (s:A->bool)
    ==> (FINITE:(A->bool)->bool) (s:A->bool)
    ==> (s:A->bool) SUBSET
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
    ==> (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
        (s:A->bool) /\
        (matroid_independent:(A)matroid->(A->bool)->bool)
        (m:(A)matroid)
        (s:A->bool) [4]
    proof
      assume (CARD:(A->bool)->num) (s:A->bool) <=
             (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
             (s:A->bool) [5];
      assume (FINITE:(A->bool)->bool) (s:A->bool) [6];
      assume (s:A->bool) SUBSET
             (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [7];
      !(t:A->bool).
          (t:A->bool) PSUBSET (s:A->bool)
          ==> ~((t:A->bool) SUBSET
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                (s:A->bool) /\
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                (t:A->bool) =
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                (s:A->bool)) [8]
      proof
        let t be A->bool;
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (t:A->bool) =
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (s:A->bool)
        ==> (t:A->bool) SUBSET
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (s:A->bool)
        ==> (t:A->bool) PSUBSET (s:A->bool)
        ==> (F:bool) [9]
        proof
          assume (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (t:A->bool) =
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s:A->bool) [10];
          assume (t:A->bool) SUBSET
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s:A->bool) [11];
          assume (t:A->bool) PSUBSET (s:A->bool) [12];
          ((FINITE:(A->bool)->bool) (t:A->bool) /\
           (t:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
           (s:A->bool) SUBSET
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (t:A->bool)
           ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
               (s:A->bool) <=
               (CARD:(A->bool)->num) (t:A->bool))
          ==> (F:bool) [13] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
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
      !(s'':A->bool).
          (s'':A->bool) PSUBSET (s:A->bool)
          ==> ~((s'':A->bool) SUBSET
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                (s:A->bool) /\
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                (s'':A->bool) =
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                (s:A->bool)) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "t:A->bool")),7,6,5,8;
      (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (s:A->bool) =
      (!(s'':A->bool).
           (s'':A->bool) PSUBSET (s:A->bool)
           ==> ~((s'':A->bool) SUBSET
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s:A->bool) /\
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s'':A->bool) =
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s:A->bool)))
      ==> (!(s'':A->bool).
               (s'':A->bool) PSUBSET (s:A->bool)
               ==> ~((s'':A->bool) SUBSET
                     (matroid_span:(A)matroid->(A->bool)->A->bool)
                     (m:(A)matroid)
                     (s:A->bool) /\
                     (matroid_span:(A)matroid->(A->bool)->A->bool)
                     (m:(A)matroid)
                     (s'':A->bool) =
                     (matroid_span:(A)matroid->(A->bool)->A->bool)
                     (m:(A)matroid)
                     (s:A->bool))) [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),7,6,5,14;
      (matroid_basis:(A)matroid->(A->bool)->bool)
      ((submatroid:(A)matroid->(A->bool)->(A)matroid) (m:(A)matroid)
      (s:A->bool))
      (s:A->bool) =
      ((matroid_spanning:(A)matroid->(A->bool)->bool)
       ((submatroid:(A)matroid->(A->bool)->(A)matroid) (m:(A)matroid)
       (s:A->bool))
       (s:A->bool) /\
       (!(s'':A->bool).
            (s'':A->bool) PSUBSET (s:A->bool)
            ==> ~(matroid_spanning:(A)matroid->(A->bool)->bool)
                 ((submatroid:(A)matroid->(A->bool)->(A)matroid)
                  (m:(A)matroid)
                 (s:A->bool))
                 (s'':A->bool)))
      ==> (matroid_independent:(A)matroid->(A->bool)->bool)
          (m:(A)matroid)
          (s:A->bool) [16] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC
  [MATROID_BASIS_SUBMATROID;
  MATROID_SPANNING_SUBMATROID;
  MATROID_SPAN_SUPERSET]),7,6,5,15;
      (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (s:A->bool) [17] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC
  (ISPECL [parse_term "submatroid m (s:A->bool)"; parse_term "s:A->bool"]
     MATROID_BASIS_EQ_MINIMAL_SPANNING)),7,6,5,16;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [FINITE_IMP_MATROID_FINITE_DIM]),7,6,5,17;
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (CARD:(A->bool)->num) (s:A->bool) <=
    (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid) (s:A->bool)
    ==> (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
        (s:A->bool) /\
        (matroid_independent:(A)matroid->(A->bool)->bool)
        (m:(A)matroid)
        (s:A->bool) [18] by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),4;
    ((matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
     (s:A->bool) /\
     (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
     (s:A->bool)
     ==> (s:A->bool) SUBSET
         (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
         (FINITE:(A->bool)->bool) (s:A->bool) /\
         (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
         (s:A->bool) =
         (CARD:(A->bool)->num) (s:A->bool)) /\
    ((s:A->bool) SUBSET
     (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
     (FINITE:(A->bool)->bool) (s:A->bool) /\
     (CARD:(A->bool)->num) (s:A->bool) <=
     (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
     (s:A->bool)
     ==> (matroid_finite_dim:(A)matroid->(A->bool)->bool)
         (m:(A)matroid)
         (s:A->bool) /\
         (matroid_independent:(A)matroid->(A->bool)->bool)
         (m:(A)matroid)
         (s:A->bool)) [19] by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),3,18;
    ((s:A->bool) SUBSET
     (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
     (FINITE:(A->bool)->bool) (s:A->bool) /\
     (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
     (s:A->bool) =
     (CARD:(A->bool)->num) (s:A->bool)
     ==> (s:A->bool) SUBSET
         (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
         (FINITE:(A->bool)->bool) (s:A->bool) /\
         (CARD:(A->bool)->num) (s:A->bool) <=
         (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
         (s:A->bool)) /\
    ((matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
     (s:A->bool) /\
     (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
     (s:A->bool)
     ==> (s:A->bool) SUBSET
         (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
         (FINITE:(A->bool)->bool) (s:A->bool) /\
         (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
         (s:A->bool) =
         (CARD:(A->bool)->num) (s:A->bool)) /\
    ((s:A->bool) SUBSET
     (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
     (FINITE:(A->bool)->bool) (s:A->bool) /\
     (CARD:(A->bool)->num) (s:A->bool) <=
     (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
     (s:A->bool)
     ==> (matroid_finite_dim:(A)matroid->(A->bool)->bool)
         (m:(A)matroid)
         (s:A->bool) /\
         (matroid_independent:(A)matroid->(A->bool)->bool)
         (m:(A)matroid)
         (s:A->bool)) [20]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [LE_REFL]),19;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term
        "(p ==> q) /\\ (r ==> p) /\\ (q ==> r) ==> (p <=> r) /\\ (q <=> r)"))),20;
  (!(m:(A)matroid) (s:A->bool).
       ((s:A->bool) SUBSET
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
        (FINITE:(A->bool)->bool) (s:A->bool) /\
        (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
        (s:A->bool) =
        (CARD:(A->bool)->num) (s:A->bool)) =
       ((matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
        (s:A->bool) /\
        (matroid_independent:(A)matroid->(A->bool)->bool)
        (m:(A)matroid)
        (s:A->bool))) /\
  (!(m:(A)matroid) (s:A->bool).
       ((s:A->bool) SUBSET
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
        (FINITE:(A->bool)->bool) (s:A->bool) /\
        (CARD:(A->bool)->num) (s:A->bool) <=
        (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
        (s:A->bool)) =
       ((matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
        (s:A->bool) /\
        (matroid_independent:(A)matroid->(A->bool)->bool)
        (m:(A)matroid)
        (s:A->bool))) [21]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!m s:A->bool.\n        s SUBSET matroid_set m /\\ FINITE s /\\ matroid_dim m s = CARD s <=>\n        matroid_finite_dim m s /\\ matroid_independent m s) /\\\n   (!m s:A->bool.\n        s SUBSET matroid_set m /\\ FINITE s /\\ CARD s <= matroid_dim m s <=>\n        matroid_finite_dim m s /\\ matroid_independent m s)") (ACCEPT_TAC o CONJUNCT2)),21;
|miz}));;

let MATROID_DIM_EMPTY = Miz3_inline.prove
 (`!m:A matroid. matroid_dim m {} = 0`,
  ("@binding:Library/matroids.ml:1500:4:MATROID_DIM_EMPTY:0", {miz|!(m:(A)matroid).
    (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid) {} = 0 [1]
proof
  let m be (A)matroid;
  ((((/\) :bool->bool->bool)
    ((((SUBSET) :(A->bool)->(A->bool)->bool) (EMPTY :A->bool))
     (EMPTY :A->bool)))
   ((((/\) :bool->bool->bool)
     ((((HAS_SIZE) :(A->bool)->num->bool) (EMPTY :A->bool))
      ((NUMERAL :num->num) (_0 :num))))
    ((((/\) :bool->bool->bool)
      (((matroid_independent :(A)matroid->(A->bool)->bool)
        (m :(A)matroid)) (EMPTY :A->bool)))
     ((((SUBSET) :(A->bool)->(A->bool)->bool) (EMPTY :A->bool))
      (((matroid_span :(A)matroid->(A->bool)->A->bool) (m :(A)matroid))
       (EMPTY :A->bool)))))) [2] by REWRITE_TAC
  [MATROID_INDEPENDENT_EMPTY;
  HAS_SIZE;
  FINITE_RULES;
  CARD_CLAUSES;
  EMPTY_SUBSET];
  ?(b:A->bool).
      (b:A->bool) SUBSET {} /\
      (b:A->bool) HAS_SIZE 0 /\
      (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (b:A->bool) /\
      {} SUBSET
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      (b:A->bool) [3]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "{}:A->bool")),2;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC MATROID_DIM_UNIQUE),3;
|miz}));;

let MATROID_DIM_INSERT = Miz3_inline.prove
 (`!m s x:A.
        matroid_finite_dim m s /\ x IN matroid_set m
        ==> matroid_dim m (x INSERT s) =
            if x IN matroid_span m s then matroid_dim m s
            else matroid_dim m s + 1`,
  ("@binding:Library/matroids.ml:1507:4:MATROID_DIM_INSERT:0", {miz|!(m:(A)matroid) (s:A->bool) (x:A).
    (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool) /\
    (x:A) IN (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
    ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
        ((x:A) INSERT (s:A->bool)) =
        (if (x:A) IN
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (s:A->bool)
         then (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
              (s:A->bool)
         else (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
              (s:A->bool) +
              1) [1]
proof
  !(x:A) (m:(A)matroid) (s:A->bool).
      (x:A) IN (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
      ==> (matroid_finite_dim:(A)matroid->(A->bool)->bool)
          (m:(A)matroid)
          (s:A->bool)
      ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
          ((x:A) INSERT (s:A->bool)) =
          (if (x:A) IN
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (s:A->bool)
           then (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
                (s:A->bool)
           else (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
                (s:A->bool) +
                1) [2]
  proof
    let x be A;
    let m be (A)matroid;
    let s be A->bool;
    assume (x:A) IN (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [3];
    assume (matroid_finite_dim:(A)matroid->(A->bool)->bool)
           (m:(A)matroid)
           (s:A->bool) [4];
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
    ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
        ((x:A) INSERT (s:A->bool)) =
        (if (x:A) IN
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (s:A->bool)
         then (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
              (s:A->bool)
         else (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
              (s:A->bool) +
              1) [5]
    proof
      assume (s:A->bool) SUBSET
             (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [6];
      (x:A) IN
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      (s:A->bool)
      ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
          ((x:A) INSERT (s:A->bool)) =
          (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
          (s:A->bool) [7]
      proof
        assume (x:A) IN
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (s:A->bool) [8];
      qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC
  [MATROID_SPAN_INSERT_REFL;
  MATROID_SPAN_DIM_EQ;
  INSERT_SUBSET;
  MATROID_SPAN_SUBSET;
  SUBSET]),4,3,6,8;
      ~((x:A) IN
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (s:A->bool))
      ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
          ((x:A) INSERT (s:A->bool)) =
          (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
          (s:A->bool) +
          1 [9]
      proof
        assume ~((x:A) IN
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s:A->bool)) [10];
        !(b:A->bool).
            ((FINITE:(A->bool)->bool) (b:A->bool) /\
             (CARD:(A->bool)->num) (b:A->bool) =
             (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
             (s:A->bool)) /\
            (b:A->bool) SUBSET (s:A->bool) /\
            (matroid_independent:(A)matroid->(A->bool)->bool)
            (m:(A)matroid)
            (b:A->bool) /\
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (b:A->bool) =
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (s:A->bool)
            ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
                ((x:A) INSERT (s:A->bool)) =
                (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
                (s:A->bool) +
                1 [11]
        proof
          let b be A->bool;
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool) =
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (s:A->bool)
          ==> (matroid_independent:(A)matroid->(A->bool)->bool)
              (m:(A)matroid)
              (b:A->bool)
          ==> (b:A->bool) SUBSET (s:A->bool)
          ==> (CARD:(A->bool)->num) (b:A->bool) =
              (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
              (s:A->bool)
          ==> (FINITE:(A->bool)->bool) (b:A->bool)
          ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
              ((x:A) INSERT (s:A->bool)) =
              (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
              (s:A->bool) +
              1 [12]
          proof
            assume (matroid_span:(A)matroid->(A->bool)->A->bool)
                   (m:(A)matroid)
                   (b:A->bool) =
                   (matroid_span:(A)matroid->(A->bool)->A->bool)
                   (m:(A)matroid)
                   (s:A->bool) [13];
            assume (matroid_independent:(A)matroid->(A->bool)->bool)
                   (m:(A)matroid)
                   (b:A->bool) [14];
            assume (b:A->bool) SUBSET (s:A->bool) [15];
            assume (CARD:(A->bool)->num) (b:A->bool) =
                   (matroid_dim:(A)matroid->(A->bool)->num)
                   (m:(A)matroid)
                   (s:A->bool) [16];
            assume (FINITE:(A->bool)->bool) (b:A->bool) [17];
            (x:A) INSERT (b:A->bool) SUBSET (x:A) INSERT (s:A->bool) [18]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),4,3,6,10,17,16,15,14,13;
            (x:A) IN (b:A->bool)
            ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
                (s:A->bool) =
                (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
                (s:A->bool) +
                1 /\
                (if (T:bool) then (T:bool) else (T:bool)) /\
                (x:A) IN
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                ((x:A) INSERT (b:A->bool)) /\
                (s:A->bool) SUBSET
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                ((x:A) INSERT (b:A->bool)) [19]
            proof
              assume (x:A) IN (b:A->bool) [20];
              (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
              (s:A->bool) =
              (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
              (s:A->bool) +
              1 /\
              (x:A) IN
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              ((x:A) INSERT (b:A->bool)) /\
              (s:A->bool) SUBSET
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              ((x:A) INSERT (b:A->bool)) [21]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [MATROID_SPAN_SUPERSET; SUBSET]),4,3,6,10,17,16,15,14,13,20;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,6,10,17,16,15,14,13,20,21;
            ~((x:A) IN (b:A->bool))
            ==> (SUC:num->num)
                ((matroid_dim:(A)matroid->(A->bool)->num)
                 (m:(A)matroid)
                (s:A->bool)) =
                (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
                (s:A->bool) +
                1 /\
                (if (F:bool) then (T:bool) else (T:bool)) /\
                (x:A) IN
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                ((x:A) INSERT (b:A->bool)) /\
                (s:A->bool) SUBSET
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                ((x:A) INSERT (b:A->bool)) [22]
            proof
              assume ~((x:A) IN (b:A->bool)) [23];
              (x:A) INSERT (b:A->bool) SUBSET
              (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
              (x:A) IN (x:A) INSERT (b:A->bool) [24]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),4,3,6,10,17,16,15,14,13,23;
              (x:A) IN
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              ((x:A) INSERT (b:A->bool)) [25]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MATROID_SPAN_INC),4,3,6,10,17,16,15,14,13,23,24;
              (s:A->bool) SUBSET
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (b:A->bool) [26]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [MATROID_SPAN_SUPERSET]),4,3,6,10,17,16,15,14,13,23;
              (b:A->bool) SUBSET (x:A) INSERT (b:A->bool) /\
              (x:A) INSERT (b:A->bool) SUBSET
              (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [27]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),4,3,6,10,17,16,15,14,13,23;
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (b:A->bool) SUBSET
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              ((x:A) INSERT (b:A->bool)) [28]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MATROID_SPAN_MONO),4,3,6,10,17,16,15,14,13,23,27;
              (s:A->bool) SUBSET
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (b:A->bool) /\
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (b:A->bool) SUBSET
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              ((x:A) INSERT (b:A->bool)) [29]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,6,10,17,16,15,14,13,23,26,28;
              (s:A->bool) SUBSET
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              ((x:A) INSERT (b:A->bool)) [30]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC SUBSET_TRANS (parse_term "matroid_span m b:A->bool")),4,3,6,10,17,16,15,14,13,23,29;
              (x:A) IN
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              ((x:A) INSERT (b:A->bool)) /\
              (s:A->bool) SUBSET
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              ((x:A) INSERT (b:A->bool)) [31]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,6,10,17,16,15,14,13,23,25,30;
              (SUC:num->num)
              ((matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
              (s:A->bool)) =
              (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
              (s:A->bool) +
              1 /\
              (x:A) IN
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              ((x:A) INSERT (b:A->bool)) /\
              (s:A->bool) SUBSET
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              ((x:A) INSERT (b:A->bool)) [32]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ADD1]),4,3,6,10,17,16,15,14,13,23,31;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,6,10,17,16,15,14,13,23,32;
            (if (x:A) IN (b:A->bool)
             then (matroid_dim:(A)matroid->(A->bool)->num)
                  (m:(A)matroid)
                  (s:A->bool)
             else (SUC:num->num)
                  ((matroid_dim:(A)matroid->(A->bool)->num)
                   (m:(A)matroid)
                  (s:A->bool))) =
            (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
            (s:A->bool) +
            1 /\
            (if (x:A) IN (b:A->bool) then (T:bool) else (T:bool)) /\
            (x:A) IN
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            ((x:A) INSERT (b:A->bool)) /\
            (s:A->bool) SUBSET
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            ((x:A) INSERT (b:A->bool)) [33]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),4,3,6,10,17,16,15,14,13,19,22;
            (CARD:(A->bool)->num) ((x:A) INSERT (b:A->bool)) =
            (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
            (s:A->bool) +
            1 /\
            (if (x:A) IN (b:A->bool) then (T:bool) else (T:bool)) /\
            (x:A) INSERT (s:A->bool) SUBSET
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            ((x:A) INSERT (b:A->bool)) [34]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [CARD_CLAUSES; INSERT_SUBSET]),4,3,6,10,17,16,15,14,13,33;
            (x:A) INSERT (b:A->bool) SUBSET (x:A) INSERT (s:A->bool) /\
            (CARD:(A->bool)->num) ((x:A) INSERT (b:A->bool)) =
            (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
            (s:A->bool) +
            1 /\
            (if (x:A) IN (b:A->bool) then (T:bool) else (T:bool)) /\
            (x:A) INSERT (s:A->bool) SUBSET
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            ((x:A) INSERT (b:A->bool)) [35]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,6,10,17,16,15,14,13,18,34;
            (x:A) INSERT (b:A->bool) SUBSET (x:A) INSERT (s:A->bool) /\
            (x:A) INSERT (b:A->bool) HAS_SIZE
            (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
            (s:A->bool) +
            1 /\
            (matroid_independent:(A)matroid->(A->bool)->bool)
            (m:(A)matroid)
            ((x:A) INSERT (b:A->bool)) /\
            (x:A) INSERT (s:A->bool) SUBSET
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            ((x:A) INSERT (b:A->bool)) [36]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [HAS_SIZE; FINITE_INSERT; MATROID_INDEPENDENT_INSERT]),4,3,6,10,17,16,15,14,13,35;
            ?(b:A->bool).
                (b:A->bool) SUBSET (x:A) INSERT (s:A->bool) /\
                (b:A->bool) HAS_SIZE
                (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
                (s:A->bool) +
                1 /\
                (matroid_independent:(A)matroid->(A->bool)->bool)
                (m:(A)matroid)
                (b:A->bool) /\
                (x:A) INSERT (s:A->bool) SUBSET
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                (b:A->bool) [37]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(x:A) INSERT b")),4,3,6,10,17,16,15,14,13,36;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MATROID_DIM_UNIQUE),4,3,6,10,17,16,15,14,13,37;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),4,3,6,10,12;
        (s:A->bool) SUBSET
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
        (?(b:A->bool).
             (b:A->bool) HAS_SIZE
             (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
             (s:A->bool) /\
             (b:A->bool) SUBSET (s:A->bool) /\
             (matroid_independent:(A)matroid->(A->bool)->bool)
             (m:(A)matroid)
             (b:A->bool) /\
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (b:A->bool) =
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s:A->bool))
        ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
            ((x:A) INSERT (s:A->bool)) =
            (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
            (s:A->bool) +
            1 [38]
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
  ("@binding:Library/matroids.ml:1534:4:MATROID_DIM_SUBSET:0", {miz|!(m:(A)matroid) (s:A->bool) (t:A->bool).
    (s:A->bool) SUBSET (t:A->bool) /\
    (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (t:A->bool)
    ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
        (s:A->bool) <=
        (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
        (t:A->bool) [1]
proof
  !(s:A->bool) (t:A->bool) (m:(A)matroid).
      (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (t:A->bool)
      ==> (s:A->bool) SUBSET (t:A->bool)
      ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
          (s:A->bool) <=
          (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
          (t:A->bool) [2]
  proof
    let s t be A->bool;
    let m be (A)matroid;
    assume (matroid_finite_dim:(A)matroid->(A->bool)->bool)
           (m:(A)matroid)
           (t:A->bool) [3];
    assume (s:A->bool) SUBSET (t:A->bool) [4];
    !(b:A->bool).
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (t:A->bool) =
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (b:A->bool)
        ==> (matroid_independent:(A)matroid->(A->bool)->bool)
            (m:(A)matroid)
            (b:A->bool)
        ==> (b:A->bool) SUBSET (t:A->bool)
        ==> (FINITE:(A->bool)->bool) (b:A->bool)
        ==> (t:A->bool) SUBSET
            (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
        ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
            (s:A->bool) <=
            (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
            (t:A->bool) [5]
    proof
      let b be A->bool;
      assume (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (t:A->bool) =
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (b:A->bool) [6];
      assume (matroid_independent:(A)matroid->(A->bool)->bool)
             (m:(A)matroid)
             (b:A->bool) [7];
      assume (b:A->bool) SUBSET (t:A->bool) [8];
      assume (FINITE:(A->bool)->bool) (b:A->bool) [9];
      assume (t:A->bool) SUBSET
             (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [10];
      (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
      ((matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      (b:A->bool)) =
      (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
      (t:A->bool)
      ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
          (b:A->bool) =
          (CARD:(A->bool)->num) (b:A->bool)
      ==> ((b:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
           (s:A->bool) SUBSET
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (b:A->bool)
           ==> (matroid_finite_dim:(A)matroid->(A->bool)->bool)
               (m:(A)matroid)
               (s:A->bool) /\
               (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
               (s:A->bool) <=
               (CARD:(A->bool)->num) (b:A->bool))
      ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
          (s:A->bool) <=
          (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
          (t:A->bool) [11]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM SET_TAC [MATROID_DIM_SPAN; MATROID_SPAN_SUPERSET]),4,10,9,8,7,6;
      ((t:A->bool) SUBSET
       (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
       ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
           ((matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
           (t:A->bool)) =
           (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
           (t:A->bool))
      ==> ((FINITE:(A->bool)->bool) (b:A->bool) /\
           (matroid_independent:(A)matroid->(A->bool)->bool)
           (m:(A)matroid)
           (b:A->bool)
           ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
               (b:A->bool) =
               (CARD:(A->bool)->num) (b:A->bool))
      ==> ((FINITE:(A->bool)->bool) (b:A->bool) /\
           (CARD:(A->bool)->num) (b:A->bool) <=
           (CARD:(A->bool)->num) (b:A->bool) /\
           (b:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
           (s:A->bool) SUBSET
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (b:A->bool)
           ==> (matroid_finite_dim:(A)matroid->(A->bool)->bool)
               (m:(A)matroid)
               (s:A->bool) /\
               (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
               (s:A->bool) <=
               (CARD:(A->bool)->num) (b:A->bool))
      ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
          (s:A->bool) <=
          (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
          (t:A->bool) [12]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LE_REFL]),4,10,9,8,7,6,11;
      ((FINITE:(A->bool)->bool) (b:A->bool) /\
       (matroid_independent:(A)matroid->(A->bool)->bool) (m:(A)matroid)
       (b:A->bool)
       ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
           (b:A->bool) =
           (CARD:(A->bool)->num) (b:A->bool))
      ==> ((FINITE:(A->bool)->bool) (b:A->bool) /\
           (CARD:(A->bool)->num) (b:A->bool) <=
           (CARD:(A->bool)->num) (b:A->bool) /\
           (b:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
           (s:A->bool) SUBSET
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (b:A->bool)
           ==> (matroid_finite_dim:(A)matroid->(A->bool)->bool)
               (m:(A)matroid)
               (s:A->bool) /\
               (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
               (s:A->bool) <=
               (CARD:(A->bool)->num) (b:A->bool))
      ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
          (s:A->bool) <=
          (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
          (t:A->bool) [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL [parse_term "m:A matroid"; parse_term "t:A->bool"] MATROID_DIM_SPAN)),4,10,9,8,7,6,12;
      ((FINITE:(A->bool)->bool) (b:A->bool) /\
       (CARD:(A->bool)->num) (b:A->bool) <=
       (CARD:(A->bool)->num) (b:A->bool) /\
       (b:A->bool) SUBSET
       (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
       (s:A->bool) SUBSET
       (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
       (b:A->bool)
       ==> (matroid_finite_dim:(A)matroid->(A->bool)->bool)
           (m:(A)matroid)
           (s:A->bool) /\
           (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
           (s:A->bool) <=
           (CARD:(A->bool)->num) (b:A->bool))
      ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
          (s:A->bool) <=
          (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
          (t:A->bool) [14] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL [parse_term "m:A matroid"; parse_term "b:A->bool"]
     MATROID_DIM_EQ_CARD)),4,10,9,8,7,6,13;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "m:A matroid";
     parse_term "s:A->bool";
     parse_term "b:A->bool";
     parse_term "CARD(b:A->bool)"] MATROID_DIM_FINITE_LE)),4,10,9,8,7,6,14;
    (t:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (?(b:A->bool).
         (FINITE:(A->bool)->bool) (b:A->bool) /\
         (b:A->bool) SUBSET (t:A->bool) /\
         (matroid_independent:(A)matroid->(A->bool)->bool)
         (m:(A)matroid)
         (b:A->bool) /\
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (b:A->bool) =
         (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
         (t:A->bool))
    ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
        (s:A->bool) <=
        (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
        (t:A->bool) [15]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN (parse_term "b:A->bool") ((o) STRIP_ASSUME_TAC GSYM)))),4,5;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [MATROID_FINITE_DIM_BASIS]))),4,3,15;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let MATROID_DIM_SUBSET_ALT = Miz3_inline.prove
 (`!m s t:A->bool.
        s SUBSET matroid_span m t /\ matroid_finite_dim m t
        ==> matroid_dim m s <= matroid_dim m t`,
  ("@binding:Library/matroids.ml:1549:4:MATROID_DIM_SUBSET_ALT:0", {miz|!(m:(A)matroid) (s:A->bool) (t:A->bool).
    (s:A->bool) SUBSET
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (t:A->bool) /\
    (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (t:A->bool)
    ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
        (s:A->bool) <=
        (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
        (t:A->bool) [1] by MESON_TAC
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
  ("@binding:Library/matroids.ml:1556:4:MATROID_DIM_SPAN_SUBSET:0", {miz|!(m:(A)matroid) (s:A->bool) (t:A->bool).
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (s:A->bool) SUBSET
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (t:A->bool) /\
    (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (t:A->bool)
    ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
        (s:A->bool) <=
        (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
        (t:A->bool) [1] by MESON_TAC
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
  ("@binding:Library/matroids.ml:1565:4:MATROID_DIM_SPAN_PSUBSET:0", {miz|!(m:(A)matroid) (s:A->bool) (t:A->bool).
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (s:A->bool) PSUBSET
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (t:A->bool) /\
    (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (t:A->bool)
    ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
        (s:A->bool) <
        (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
        (t:A->bool) [1]
proof
  !(s:A->bool) (t:A->bool) (m:(A)matroid).
      (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (t:A->bool)
      ==> (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (s:A->bool) PSUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (t:A->bool)
      ==> (s:A->bool) SUBSET
          (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
      ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
          (s:A->bool) <
          (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
          (t:A->bool) [2]
  proof
    let s t be A->bool;
    let m be (A)matroid;
    assume (matroid_finite_dim:(A)matroid->(A->bool)->bool)
           (m:(A)matroid)
           (t:A->bool) [3];
    assume (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (s:A->bool) PSUBSET
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (t:A->bool) [4];
    assume (s:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [5];
    (t:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
    ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
        (s:A->bool) <
        (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
        (t:A->bool) [6]
    proof
      assume (t:A->bool) SUBSET
             (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [7];
      !(a:A).
          ~((a:A) IN
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (s:A->bool))
          ==> (a:A) IN
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (t:A->bool)
          ==> (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (s:A->bool) SUBSET
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (t:A->bool)
          ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
              (s:A->bool) <
              (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
              (t:A->bool) [8]
      proof
        let a be A;
        assume ~((a:A) IN
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s:A->bool)) [9];
        assume (a:A) IN
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (t:A->bool) [10];
        assume (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (s:A->bool) SUBSET
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (t:A->bool) [11];
        (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
        (s:A->bool) [12]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [MATROID_FINITE_DIM_SPAN; MATROID_FINITE_DIM_MONO]),5,3,7,11,10,9;
        (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
        (s:A->bool)
        ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
            (s:A->bool) <
            (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
            (t:A->bool) [13]
        proof
          assume (matroid_finite_dim:(A)matroid->(A->bool)->bool)
                 (m:(A)matroid)
                 (s:A->bool) [14];
          (a:A) IN (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
          ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
              (s:A->bool) <
              (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
              (t:A->bool) [15]
          proof
            assume (a:A) IN
                   (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [16];
            (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
            (s:A->bool) <
            (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
            ((a:A) INSERT (s:A->bool)) [17]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [MATROID_DIM_INSERT; ARITH_RULE (parse_term "n < n + 1")]),5,3,7,11,10,9,14,16;
            (s:A->bool) SUBSET
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (t:A->bool) [18]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [MATROID_SPAN_SUPERSET; SUBSET_TRANS]),5,3,7,11,10,9,14,16;
            (a:A) INSERT (s:A->bool) SUBSET
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (t:A->bool) /\
            (matroid_finite_dim:(A)matroid->(A->bool)->bool)
            (m:(A)matroid)
            ((matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
            (t:A->bool)) [19]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [MATROID_FINITE_DIM_SPAN; INSERT_SUBSET]),5,3,7,11,10,9,14,16,18;
            (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
            ((a:A) INSERT (s:A->bool)) <=
            (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
            ((matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
            (t:A->bool)) [20]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MATROID_DIM_SUBSET),5,3,7,11,10,9,14,16,19;
            (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
            ((matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
            (t:A->bool)) <=
            (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
            (t:A->bool) [21]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [MATROID_DIM_SPAN; LE_REFL]),5,3,7,11,10,9,14,16;
            (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
            ((a:A) INSERT (s:A->bool)) <=
            (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
            ((matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
            (t:A->bool)) /\
            (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
            ((matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
            (t:A->bool)) <=
            (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
            (t:A->bool) [22]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,3,7,11,10,9,14,16,20,21;
            (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
            ((a:A) INSERT (s:A->bool)) <=
            (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
            (t:A->bool) [23]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC LE_TRANS (parse_term "matroid_dim m (matroid_span m t:A->bool)")),5,3,7,11,10,9,14,16,22;
            (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
            (s:A->bool) <
            (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
            ((a:A) INSERT (s:A->bool)) /\
            (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
            ((a:A) INSERT (s:A->bool)) <=
            (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
            (t:A->bool) [24]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,3,7,11,10,9,14,16,17,23;
            (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
            (s:A->bool) <
            (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
            (t:A->bool) [25]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC LTE_TRANS (parse_term "matroid_dim m ((a:A) INSERT s)")),5,3,7,11,10,9,14,16,24;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),5,3,7,11,10,9,14,16,25;
          ~((a:A) IN (matroid_set:(A)matroid->A->bool) (m:(A)matroid))
          ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
              (s:A->bool) <
              (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
              (t:A->bool) [26]
          proof
            assume ~((a:A) IN
                   (matroid_set:(A)matroid->A->bool) (m:(A)matroid)) [27];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [MATROID_SPAN_SUBSET; SUBSET]),5,3,7,11,10,9,14,27;
          (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
          (s:A->bool) <
          (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
          (t:A->bool) [28]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(a:A) IN matroid_set m")),5,3,7,11,10,9,14,15,26;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),5,3,7,11,10,9,14,28;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "matroid_finite_dim m (s:A->bool)") ASSUME_TAC),5,3,7,11,10,9,12,13;
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      (s:A->bool) SUBSET
      (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
      (t:A->bool) /\
      (?(a:A).
           (a:A) IN
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (t:A->bool) /\
           ~((a:A) IN
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s:A->bool)))
      ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
          (s:A->bool) <
          (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
          (t:A->bool) [29] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN (parse_term "a:A") STRIP_ASSUME_TAC))),5,3,7,8;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [PSUBSET_ALT]))),5,4,3,7,29;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM ((o) ASSUME_TAC (MATCH_MP MATROID_FINITE_DIM_IMP_SUBSET))),5,4,3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let MATROID_DIM_SPAN_EQ_GEN = Miz3_inline.prove
 (`!m s t:A->bool.
        s SUBSET matroid_set m /\ matroid_finite_dim m t /\
        matroid_span m s SUBSET matroid_span m t /\
        matroid_dim m t <= matroid_dim m s
        ==> matroid_span m s = matroid_span m t`,
  ("@binding:Library/matroids.ml:1589:4:MATROID_DIM_SPAN_EQ_GEN:0", {miz|!(m:(A)matroid) (s:A->bool) (t:A->bool).
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (t:A->bool) /\
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (s:A->bool) SUBSET
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (t:A->bool) /\
    (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid) (t:A->bool) <=
    (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid) (s:A->bool)
    ==> (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (s:A->bool) =
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (t:A->bool) [1] by MESON_TAC [MATROID_DIM_SPAN_PSUBSET; PSUBSET; NOT_LT];
|miz}));;

let MATROID_DIM_SPAN_EQ = Miz3_inline.prove
 (`!m s t:A->bool.
        s SUBSET matroid_set m /\ matroid_finite_dim m t /\
        matroid_span m s SUBSET matroid_span m t /\
        matroid_dim m s = matroid_dim m t
        ==> matroid_span m s = matroid_span m t`,
  ("@binding:Library/matroids.ml:1597:4:MATROID_DIM_SPAN_EQ:0", {miz|!(m:(A)matroid) (s:A->bool) (t:A->bool).
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (t:A->bool) /\
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (s:A->bool) SUBSET
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (t:A->bool) /\
    (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid) (s:A->bool) =
    (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid) (t:A->bool)
    ==> (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (s:A->bool) =
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (t:A->bool) [1] by MESON_TAC [MATROID_DIM_SPAN_PSUBSET; PSUBSET; LT_REFL];
|miz}));;

let MATROID_DIM_EQ_SPAN = Miz3_inline.prove
 (`!m s t:A->bool.
     matroid_finite_dim m t /\ s SUBSET t /\ matroid_dim m t <= matroid_dim m s
     ==> matroid_span m s = matroid_span m t`,
  ("@binding:Library/matroids.ml:1605:4:MATROID_DIM_EQ_SPAN:0", {miz|!(m:(A)matroid) (s:A->bool) (t:A->bool).
    (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (t:A->bool) /\
    (s:A->bool) SUBSET (t:A->bool) /\
    (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid) (t:A->bool) <=
    (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid) (s:A->bool)
    ==> (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (s:A->bool) =
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (t:A->bool) [1]
proof
  !(s:A->bool) (t:A->bool) (m:(A)matroid).
      (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
      (t:A->bool) <=
      (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
      (s:A->bool)
      ==> (s:A->bool) SUBSET (t:A->bool)
      ==> (matroid_finite_dim:(A)matroid->(A->bool)->bool)
          (m:(A)matroid)
          (t:A->bool)
      ==> (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (s:A->bool) =
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (t:A->bool) [2]
  proof
    let s t be A->bool;
    let m be (A)matroid;
    assume (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
           (t:A->bool) <=
           (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
           (s:A->bool) [3];
    assume (s:A->bool) SUBSET (t:A->bool) [4];
    assume (matroid_finite_dim:(A)matroid->(A->bool)->bool)
           (m:(A)matroid)
           (t:A->bool) [5];
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (t:A->bool) /\
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (s:A->bool) SUBSET
    (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
    (t:A->bool) /\
    (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid) (t:A->bool) <=
    (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid) (s:A->bool) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [MATROID_SPAN_MONO; MATROID_FINITE_DIM_IMP_SUBSET; SUBSET]),5,4,3;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC MATROID_DIM_SPAN_EQ_GEN),5,4,3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let MATROID_CHOOSE_SUBSET = Miz3_inline.prove
 (`!(m:A matroid) s n.
        s SUBSET matroid_set m /\
        (matroid_finite_dim m s ==> n <= matroid_dim m s)
        ==> ?t. t SUBSET s /\ matroid_independent m t /\ t HAS_SIZE n`,
  ("@binding:Library/matroids.ml:1612:4:MATROID_CHOOSE_SUBSET:0", {miz|!(m:(A)matroid) (s:A->bool) (n:num).
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    ((matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
     (s:A->bool)
     ==> (n:num) <=
         (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
         (s:A->bool))
    ==> (?(t:A->bool).
             (t:A->bool) SUBSET (s:A->bool) /\
             (matroid_independent:(A)matroid->(A->bool)->bool)
             (m:(A)matroid)
             (t:A->bool) /\
             (t:A->bool) HAS_SIZE (n:num)) [1]
proof
  !(s:A->bool) (m:(A)matroid) (n:num).
      ((matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
       (s:A->bool)
       ==> (n:num) <=
           (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
           (s:A->bool))
      ==> (s:A->bool) SUBSET
          (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
      ==> (?(t:A->bool).
               (t:A->bool) SUBSET (s:A->bool) /\
               (matroid_independent:(A)matroid->(A->bool)->bool)
               (m:(A)matroid)
               (t:A->bool) /\
               (t:A->bool) HAS_SIZE (n:num)) [2]
  proof
    let s be A->bool;
    let m be (A)matroid;
    let n be num;
    assume (matroid_finite_dim:(A)matroid->(A->bool)->bool)
           (m:(A)matroid)
           (s:A->bool)
           ==> (n:num) <=
               (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
               (s:A->bool) [3];
    assume (s:A->bool) SUBSET
           (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [4];
    !(b:A->bool).
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (b:A->bool) =
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (s:A->bool)
        ==> (matroid_independent:(A)matroid->(A->bool)->bool)
            (m:(A)matroid)
            (b:A->bool)
        ==> (b:A->bool) SUBSET (s:A->bool)
        ==> (?(t:A->bool).
                 (t:A->bool) SUBSET (s:A->bool) /\
                 (matroid_independent:(A)matroid->(A->bool)->bool)
                 (m:(A)matroid)
                 (t:A->bool) /\
                 (t:A->bool) HAS_SIZE (n:num)) [5]
    proof
      let b be A->bool;
      assume (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (b:A->bool) =
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s:A->bool) [6];
      assume (matroid_independent:(A)matroid->(A->bool)->bool)
             (m:(A)matroid)
             (b:A->bool) [7];
      assume (b:A->bool) SUBSET (s:A->bool) [8];
      (FINITE:(A->bool)->bool) (b:A->bool)
      ==> (n:num) <= (CARD:(A->bool)->num) (b:A->bool) [9]
      proof
        assume (FINITE:(A->bool)->bool) (b:A->bool) [10];
        (n:num) <=
        (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
        (b:A->bool) [11]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [MATROID_FINITE_DIM_BASIS; MATROID_SPAN_DIM_EQ; SUBSET]),4,3,8,7,6,10;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [GSYM MATROID_DIM_EQ_CARD]),4,3,8,7,6,10,11;
      (?(t:A->bool).
           (t:A->bool) SUBSET (b:A->bool) /\
           (t:A->bool) HAS_SIZE (n:num))
      ==> (?(t:A->bool).
               (t:A->bool) SUBSET (s:A->bool) /\
               (matroid_independent:(A)matroid->(A->bool)->bool)
               (m:(A)matroid)
               (t:A->bool) /\
               (t:A->bool) HAS_SIZE (n:num)) [12]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [MATROID_INDEPENDENT_MONO; SUBSET]),4,3,8,7,6;
      (((FINITE:(A->bool)->bool) (b:A->bool)
        ==> (n:num) <= (CARD:(A->bool)->num) (b:A->bool))
       ==> (?(t:A->bool).
                (t:A->bool) SUBSET (b:A->bool) /\
                (t:A->bool) HAS_SIZE (n:num)))
      ==> (?(t:A->bool).
               (t:A->bool) SUBSET (s:A->bool) /\
               (matroid_independent:(A)matroid->(A->bool)->bool)
               (m:(A)matroid)
               (t:A->bool) /\
               (t:A->bool) HAS_SIZE (n:num)) [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ANTS_TAC),4,3,8,7,6,9,12;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL [parse_term "n:num"; parse_term "b:A->bool"] CHOOSE_SUBSET_STRONG)),4,3,8,7,6,13;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM
  ((o) (X_CHOOSE_THEN (parse_term "b:A->bool") STRIP_ASSUME_TAC)
     (MATCH_MP MATROID_SUBSET_CONTAINS_BASIS))),4,3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let MATROID_CHOOSE_SUBSPACE = Miz3_inline.prove
 (`!(m:A matroid) s n.
        s SUBSET matroid_set m /\
        (matroid_finite_dim m s ==> n <= matroid_dim m s)
        ==> ?t. matroid_subspace m t /\ t SUBSET matroid_span m s /\
                matroid_finite_dim m t /\ matroid_dim m t = n`,
  ("@binding:Library/matroids.ml:1625:4:MATROID_CHOOSE_SUBSPACE:0", {miz|!(m:(A)matroid) (s:A->bool) (n:num).
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    ((matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
     (s:A->bool)
     ==> (n:num) <=
         (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
         (s:A->bool))
    ==> (?(t:A->bool).
             (matroid_subspace:(A)matroid->(A->bool)->bool)
             (m:(A)matroid)
             (t:A->bool) /\
             (t:A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s:A->bool) /\
             (matroid_finite_dim:(A)matroid->(A->bool)->bool)
             (m:(A)matroid)
             (t:A->bool) /\
             (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
             (t:A->bool) =
             (n:num)) [1]
proof
  !(s:A->bool) (m:(A)matroid) (n:num).
      (s:A->bool) SUBSET
      (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
      ((matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
       (s:A->bool)
       ==> (n:num) <=
           (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
           (s:A->bool))
      ==> (?(t:A->bool).
               (matroid_subspace:(A)matroid->(A->bool)->bool)
               (m:(A)matroid)
               (t:A->bool) /\
               (t:A->bool) SUBSET
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (s:A->bool) /\
               (matroid_finite_dim:(A)matroid->(A->bool)->bool)
               (m:(A)matroid)
               (t:A->bool) /\
               (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
               (t:A->bool) =
               (n:num)) [2]
  proof
    let s be A->bool;
    let m be (A)matroid;
    let n be num;
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
    ((matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
     (s:A->bool)
     ==> (n:num) <=
         (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
         (s:A->bool))
    ==> (?(t:A->bool).
             (matroid_subspace:(A)matroid->(A->bool)->bool)
             (m:(A)matroid)
             (t:A->bool) /\
             (t:A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s:A->bool) /\
             (matroid_finite_dim:(A)matroid->(A->bool)->bool)
             (m:(A)matroid)
             (t:A->bool) /\
             (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
             (t:A->bool) =
             (n:num)) [3]
    proof
      assume (s:A->bool) SUBSET
             (matroid_set:(A)matroid->A->bool) (m:(A)matroid) /\
             ((matroid_finite_dim:(A)matroid->(A->bool)->bool)
              (m:(A)matroid)
              (s:A->bool)
              ==> (n:num) <=
                  (matroid_dim:(A)matroid->(A->bool)->num)
                  (m:(A)matroid)
                  (s:A->bool)) [4];
      !(b:A->bool).
          (CARD:(A->bool)->num) (b:A->bool) = (n:num)
          ==> (FINITE:(A->bool)->bool) (b:A->bool)
          ==> (matroid_independent:(A)matroid->(A->bool)->bool)
              (m:(A)matroid)
              (b:A->bool)
          ==> (b:A->bool) SUBSET (s:A->bool)
          ==> (?(t:A->bool).
                   (matroid_subspace:(A)matroid->(A->bool)->bool)
                   (m:(A)matroid)
                   (t:A->bool) /\
                   (t:A->bool) SUBSET
                   (matroid_span:(A)matroid->(A->bool)->A->bool)
                   (m:(A)matroid)
                   (s:A->bool) /\
                   (matroid_finite_dim:(A)matroid->(A->bool)->bool)
                   (m:(A)matroid)
                   (t:A->bool) /\
                   (matroid_dim:(A)matroid->(A->bool)->num)
                   (m:(A)matroid)
                   (t:A->bool) =
                   (n:num)) [5]
      proof
        let b be A->bool;
        assume (CARD:(A->bool)->num) (b:A->bool) = (n:num) [6];
        assume (FINITE:(A->bool)->bool) (b:A->bool) [7];
        assume (matroid_independent:(A)matroid->(A->bool)->bool)
               (m:(A)matroid)
               (b:A->bool) [8];
        assume (b:A->bool) SUBSET (s:A->bool) [9];
        (b:A->bool) SUBSET
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [10]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM SET_TAC []),4,9,8,7,6;
        (b:A->bool) SUBSET
        (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
        ==> (matroid_subspace:(A)matroid->(A->bool)->bool)
            (m:(A)matroid)
            ((matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
            (b:A->bool)) /\
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (b:A->bool) SUBSET
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (s:A->bool) /\
            (matroid_finite_dim:(A)matroid->(A->bool)->bool)
            (m:(A)matroid)
            ((matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
            (b:A->bool)) /\
            (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
            ((matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
            (b:A->bool)) =
            (n:num) [11]
        proof
          assume (b:A->bool) SUBSET
                 (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [12];
          (matroid_subspace:(A)matroid->(A->bool)->bool) (m:(A)matroid)
          ((matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool)) /\
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (s:A->bool) /\
          (matroid_finite_dim:(A)matroid->(A->bool)->bool)
          (m:(A)matroid)
          ((matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool)) /\
          (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
          ((matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool)) =
          (n:num) [13] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC
  [MATROID_SUBSPACE_SPAN;
  MATROID_SPAN_MONO;
  MATROID_DIM_EQ_CARD;
  MATROID_FINITE_DIM_SPAN;
  MATROID_DIM_SPAN;
  FINITE_IMP_MATROID_FINITE_DIM]),4,9,8,7,6,12;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ALL_TAC),4,9,8,7,6,12,13;
        (matroid_subspace:(A)matroid->(A->bool)->bool) (m:(A)matroid)
        ((matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (b:A->bool)) /\
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (b:A->bool) SUBSET
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (s:A->bool) /\
        (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
        ((matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (b:A->bool)) /\
        (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
        ((matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (b:A->bool)) =
        (n:num) [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(b:A->bool) SUBSET matroid_set m") ASSUME_TAC),4,9,8,7,6,10,11;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "matroid_span m b:A->bool")),4,9,8,7,6,14;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM
  ((o)
     ((o) (X_CHOOSE_THEN (parse_term "b:A->bool") STRIP_ASSUME_TAC)
        (REWRITE_RULE [HAS_SIZE])) (MATCH_MP MATROID_CHOOSE_SUBSET))),4,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let MATROID_LOWDIM_EXPAND_BASIS = Miz3_inline.prove
 (`!m (s:A->bool) n.
        matroid_finite_dim m s /\ matroid_dim m s <= n /\
        (matroid_finite_dimensional m ==> n <= matroid_dimension m)
        ==> ?b. b HAS_SIZE n /\ matroid_independent m b /\
                matroid_span m s SUBSET matroid_span m b`,
  ("@binding:Library/matroids.ml:1640:4:MATROID_LOWDIM_EXPAND_BASIS:0", {miz|!(m:(A)matroid) (s:A->bool) (n:num).
    (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool) /\
    (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid) (s:A->bool) <=
    (n:num) /\
    ((matroid_finite_dimensional:(A)matroid->bool) (m:(A)matroid)
     ==> (n:num) <= (matroid_dimension:(A)matroid->num) (m:(A)matroid))
    ==> (?(b:A->bool).
             (b:A->bool) HAS_SIZE (n:num) /\
             (matroid_independent:(A)matroid->(A->bool)->bool)
             (m:(A)matroid)
             (b:A->bool) /\
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s:A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (b:A->bool)) [1]
proof
  !(n:num) (s:A->bool) (m:(A)matroid).
      ((matroid_finite_dimensional:(A)matroid->bool) (m:(A)matroid)
       ==> (n:num) <=
           (matroid_dimension:(A)matroid->num) (m:(A)matroid))
      ==> (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
          (s:A->bool) <=
          (n:num)
      ==> (matroid_finite_dim:(A)matroid->(A->bool)->bool)
          (m:(A)matroid)
          (s:A->bool)
      ==> (?(b:A->bool).
               (b:A->bool) HAS_SIZE (n:num) /\
               (matroid_independent:(A)matroid->(A->bool)->bool)
               (m:(A)matroid)
               (b:A->bool) /\
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (s:A->bool) SUBSET
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (b:A->bool)) [2]
  proof
    let n be num;
    let s be A->bool;
    let m be (A)matroid;
    assume (matroid_finite_dimensional:(A)matroid->bool) (m:(A)matroid)
           ==> (n:num) <=
               (matroid_dimension:(A)matroid->num) (m:(A)matroid) [3];
    assume (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
           (s:A->bool) <=
           (n:num) [4];
    assume (matroid_finite_dim:(A)matroid->(A->bool)->bool)
           (m:(A)matroid)
           (s:A->bool) [5];
    (s:A->bool) SUBSET (matroid_set:(A)matroid->A->bool) (m:(A)matroid)
    ==> (?(b:A->bool).
             (FINITE:(A->bool)->bool) (b:A->bool) /\
             (b:A->bool) SUBSET (s:A->bool) /\
             (matroid_independent:(A)matroid->(A->bool)->bool)
             (m:(A)matroid)
             (b:A->bool) /\
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (b:A->bool) =
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s:A->bool))
    ==> (?(b:A->bool).
             (b:A->bool) HAS_SIZE (n:num) /\
             (matroid_independent:(A)matroid->(A->bool)->bool)
             (m:(A)matroid)
             (b:A->bool) /\
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s:A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (b:A->bool)) [6]
    proof
      assume (s:A->bool) SUBSET
             (matroid_set:(A)matroid->A->bool) (m:(A)matroid) [7];
      !(b:A->bool).
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool) =
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (s:A->bool)
          ==> (matroid_independent:(A)matroid->(A->bool)->bool)
              (m:(A)matroid)
              (b:A->bool)
          ==> (b:A->bool) SUBSET (s:A->bool)
          ==> (FINITE:(A->bool)->bool) (b:A->bool)
          ==> (?(b:A->bool).
                   (b:A->bool) HAS_SIZE (n:num) /\
                   (matroid_independent:(A)matroid->(A->bool)->bool)
                   (m:(A)matroid)
                   (b:A->bool) /\
                   (matroid_span:(A)matroid->(A->bool)->A->bool)
                   (m:(A)matroid)
                   (s:A->bool) SUBSET
                   (matroid_span:(A)matroid->(A->bool)->A->bool)
                   (m:(A)matroid)
                   (b:A->bool)) [8]
      proof
        let b be A->bool;
        assume (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (b:A->bool) =
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (s:A->bool) [9];
        assume (matroid_independent:(A)matroid->(A->bool)->bool)
               (m:(A)matroid)
               (b:A->bool) [10];
        assume (b:A->bool) SUBSET (s:A->bool) [11];
        assume (FINITE:(A->bool)->bool) (b:A->bool) [12];
        !(d:A->bool).
            (matroid_basis:(A)matroid->(A->bool)->bool) (m:(A)matroid)
            (d:A->bool)
            ==> (b:A->bool) SUBSET (d:A->bool)
            ==> (?(b:A->bool).
                     (b:A->bool) HAS_SIZE (n:num) /\
                     (matroid_independent:(A)matroid->(A->bool)->bool)
                     (m:(A)matroid)
                     (b:A->bool) /\
                     (matroid_span:(A)matroid->(A->bool)->A->bool)
                     (m:(A)matroid)
                     (s:A->bool) SUBSET
                     (matroid_span:(A)matroid->(A->bool)->A->bool)
                     (m:(A)matroid)
                     (b:A->bool)) [13]
        proof
          let d be A->bool;
          assume (matroid_basis:(A)matroid->(A->bool)->bool)
                 (m:(A)matroid)
                 (d:A->bool) [14];
          assume (b:A->bool) SUBSET (d:A->bool) [15];
          (CARD:(A->bool)->num) (b:A->bool) <= (n:num) [16]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [MATROID_DIM_EQ_CARD; MATROID_SPAN_DIM_EQ; SUBSET]),5,4,3,7,12,11,10,9,15,14;
          (FINITE:(A->bool)->bool) (d:A->bool)
          ==> (n:num) <= (CARD:(A->bool)->num) (d:A->bool) [17]
          proof
            assume (FINITE:(A->bool)->bool) (d:A->bool) [18];
            (matroid_finite_dimensional:(A)matroid->bool)
            (m:(A)matroid) [19]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [matroid_finite_dimensional; matroid_basis]),5,4,7,12,11,10,9,15,14,18;
            (n:num) <=
            (matroid_dimension:(A)matroid->num) (m:(A)matroid)
            ==> (n:num) <= (CARD:(A->bool)->num) (d:A->bool) [20]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [MATROID_DIMENSION_UNIQUE; HAS_SIZE]),5,4,7,12,11,10,9,15,14,18;
            ((matroid_finite_dimensional:(A)matroid->bool)
             (m:(A)matroid)
             ==> (n:num) <=
                 (matroid_dimension:(A)matroid->num) (m:(A)matroid))
            ==> (n:num) <= (CARD:(A->bool)->num) (d:A->bool) [21]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),5,4,7,12,11,10,9,15,14,18,19,20;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (check ((o) is_imp concl)))),5,4,3,7,12,11,10,9,15,14,18,21;
          (CARD:(A->bool)->num) (b:A->bool) <= (n:num) /\
          ((FINITE:(A->bool)->bool) (d:A->bool)
           ==> (n:num) <= (CARD:(A->bool)->num) (d:A->bool)) [22]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,7,12,11,10,9,15,14,16,17;
          !(c:A->bool).
              (b:A->bool) SUBSET (c:A->bool) /\
              (c:A->bool) SUBSET (d:A->bool) /\
              (c:A->bool) HAS_SIZE (n:num)
              ==> (c:A->bool) HAS_SIZE (n:num) /\
                  (matroid_independent:(A)matroid->(A->bool)->bool)
                  (m:(A)matroid)
                  (c:A->bool) /\
                  (matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                  (s:A->bool) SUBSET
                  (matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                  (c:A->bool) [23]
          proof
            let c be A->bool;
            (c:A->bool) HAS_SIZE (n:num)
            ==> (c:A->bool) SUBSET (d:A->bool)
            ==> (b:A->bool) SUBSET (c:A->bool)
            ==> (c:A->bool) HAS_SIZE (n:num) /\
                (matroid_independent:(A)matroid->(A->bool)->bool)
                (m:(A)matroid)
                (c:A->bool) /\
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                (s:A->bool) SUBSET
                (matroid_span:(A)matroid->(A->bool)->A->bool)
                (m:(A)matroid)
                (c:A->bool) [24]
            proof
              assume (c:A->bool) HAS_SIZE (n:num) [25];
              assume (c:A->bool) SUBSET (d:A->bool) [26];
              assume (b:A->bool) SUBSET (c:A->bool) [27];
              (matroid_independent:(A)matroid->(A->bool)->bool)
              (m:(A)matroid)
              (c:A->bool) [28]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [matroid_basis; MATROID_INDEPENDENT_MONO]),5,4,3,7,12,11,10,9,15,14,27,26,25;
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (s:A->bool) SUBSET
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (c:A->bool) [29]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [MATROID_SPAN_MONO; SUBSET; MATROID_BASIS_IMP_SUBSET]),5,4,3,7,12,11,10,9,15,14,27,26,25;
              (matroid_independent:(A)matroid->(A->bool)->bool)
              (m:(A)matroid)
              (c:A->bool) /\
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (s:A->bool) SUBSET
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (c:A->bool) [30]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,7,12,11,10,9,15,14,27,26,25,28,29;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,7,12,11,10,9,15,14,27,26,25,30;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),5,4,3,7,12,11,10,9,15,14,24;
          !(t:A->bool).
              (b:A->bool) SUBSET (t:A->bool) /\
              (t:A->bool) SUBSET (d:A->bool) /\
              (t:A->bool) HAS_SIZE (n:num)
              ==> (t:A->bool) HAS_SIZE (n:num) /\
                  (matroid_independent:(A)matroid->(A->bool)->bool)
                  (m:(A)matroid)
                  (t:A->bool) /\
                  (matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                  (s:A->bool) SUBSET
                  (matroid_span:(A)matroid->(A->bool)->A->bool)
                  (m:(A)matroid)
                  (t:A->bool) [31]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "c:A->bool")),5,4,3,7,12,11,10,9,15,14,23;
          (?(t:A->bool).
               (b:A->bool) SUBSET (t:A->bool) /\
               (t:A->bool) SUBSET (d:A->bool) /\
               (t:A->bool) HAS_SIZE (n:num))
          ==> (?(b:A->bool).
                   (b:A->bool) HAS_SIZE (n:num) /\
                   (matroid_independent:(A)matroid->(A->bool)->bool)
                   (m:(A)matroid)
                   (b:A->bool) /\
                   (matroid_span:(A)matroid->(A->bool)->A->bool)
                   (m:(A)matroid)
                   (s:A->bool) SUBSET
                   (matroid_span:(A)matroid->(A->bool)->A->bool)
                   (m:(A)matroid)
                   (b:A->bool)) [32]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),5,4,3,7,12,11,10,9,15,14,31;
          ((CARD:(A->bool)->num) (b:A->bool) <= (n:num) /\
           ((FINITE:(A->bool)->bool) (d:A->bool)
            ==> (n:num) <= (CARD:(A->bool)->num) (d:A->bool))
           ==> (?(t:A->bool).
                    (b:A->bool) SUBSET (t:A->bool) /\
                    (t:A->bool) SUBSET (d:A->bool) /\
                    (t:A->bool) HAS_SIZE (n:num)))
          ==> (?(b:A->bool).
                   (b:A->bool) HAS_SIZE (n:num) /\
                   (matroid_independent:(A)matroid->(A->bool)->bool)
                   (m:(A)matroid)
                   (b:A->bool) /\
                   (matroid_span:(A)matroid->(A->bool)->A->bool)
                   (m:(A)matroid)
                   (s:A->bool) SUBSET
                   (matroid_span:(A)matroid->(A->bool)->A->bool)
                   (m:(A)matroid)
                   (b:A->bool)) [33]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),5,4,3,7,12,11,10,9,15,14,22,32;
          ((b:A->bool) SUBSET (d:A->bool) /\
           (FINITE:(A->bool)->bool) (b:A->bool) /\
           (CARD:(A->bool)->num) (b:A->bool) <= (n:num) /\
           ((FINITE:(A->bool)->bool) (d:A->bool)
            ==> (n:num) <= (CARD:(A->bool)->num) (d:A->bool))
           ==> (?(t:A->bool).
                    (b:A->bool) SUBSET (t:A->bool) /\
                    (t:A->bool) SUBSET (d:A->bool) /\
                    (t:A->bool) HAS_SIZE (n:num)))
          ==> (?(b:A->bool).
                   (b:A->bool) HAS_SIZE (n:num) /\
                   (matroid_independent:(A)matroid->(A->bool)->bool)
                   (m:(A)matroid)
                   (b:A->bool) /\
                   (matroid_span:(A)matroid->(A->bool)->A->bool)
                   (m:(A)matroid)
                   (s:A->bool) SUBSET
                   (matroid_span:(A)matroid->(A->bool)->A->bool)
                   (m:(A)matroid)
                   (b:A->bool)) [34]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,7,12,11,10,9,15,14,33;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "n:num"; parse_term "b:A->bool"; parse_term "d:A->bool"]
     CHOOSE_SUBSET_BETWEEN)),5,4,3,7,12,11,10,9,15,14,34;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) (X_CHOOSE_THEN (parse_term "d:A->bool") STRIP_ASSUME_TAC)
     (MATCH_MP MATROID_INDEPENDENT_EXTENDS_TO_BASIS))),5,4,3,7,12,11,10,9,13;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "b:A->bool") STRIP_ASSUME_TAC)),5,4,3,7,8;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM
  ((o) (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)
     (GEN_REWRITE_RULE I [MATROID_FINITE_DIM_BASIS]))),5,4,3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let MATROID_LOWDIM_EXPAND_DIMENSION = Miz3_inline.prove
 (`!m (s:A->bool) n.
        matroid_finite_dim m s /\ matroid_dim m s <= n /\
        (matroid_finite_dimensional m ==> n <= matroid_dimension m)
        ==> ?t. matroid_finite_dim m t /\ matroid_dim m t = n /\
                matroid_span m s SUBSET matroid_span m t`,
  ("@binding:Library/matroids.ml:1666:4:MATROID_LOWDIM_EXPAND_DIMENSION:0", {miz|!(m:(A)matroid) (s:A->bool) (n:num).
    (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool) /\
    (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid) (s:A->bool) <=
    (n:num) /\
    ((matroid_finite_dimensional:(A)matroid->bool) (m:(A)matroid)
     ==> (n:num) <= (matroid_dimension:(A)matroid->num) (m:(A)matroid))
    ==> (?(t:A->bool).
             (matroid_finite_dim:(A)matroid->(A->bool)->bool)
             (m:(A)matroid)
             (t:A->bool) /\
             (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
             (t:A->bool) =
             (n:num) /\
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s:A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (t:A->bool)) [1]
proof
  !(n:num) (s:A->bool) (m:(A)matroid).
      (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
      (s:A->bool) /\
      (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
      (s:A->bool) <=
      (n:num) /\
      ((matroid_finite_dimensional:(A)matroid->bool) (m:(A)matroid)
       ==> (n:num) <=
           (matroid_dimension:(A)matroid->num) (m:(A)matroid))
      ==> (?(t:A->bool).
               (matroid_finite_dim:(A)matroid->(A->bool)->bool)
               (m:(A)matroid)
               (t:A->bool) /\
               (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
               (t:A->bool) =
               (n:num) /\
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (s:A->bool) SUBSET
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (t:A->bool)) [2]
  proof
    let n be num;
    let s be A->bool;
    let m be (A)matroid;
    (matroid_finite_dim:(A)matroid->(A->bool)->bool) (m:(A)matroid)
    (s:A->bool) /\
    (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid) (s:A->bool) <=
    (n:num) /\
    ((matroid_finite_dimensional:(A)matroid->bool) (m:(A)matroid)
     ==> (n:num) <= (matroid_dimension:(A)matroid->num) (m:(A)matroid))
    ==> (?(t:A->bool).
             (matroid_finite_dim:(A)matroid->(A->bool)->bool)
             (m:(A)matroid)
             (t:A->bool) /\
             (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
             (t:A->bool) =
             (n:num) /\
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (s:A->bool) SUBSET
             (matroid_span:(A)matroid->(A->bool)->A->bool)
             (m:(A)matroid)
             (t:A->bool)) [3]
    proof
      assume (matroid_finite_dim:(A)matroid->(A->bool)->bool)
             (m:(A)matroid)
             (s:A->bool) /\
             (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
             (s:A->bool) <=
             (n:num) /\
             ((matroid_finite_dimensional:(A)matroid->bool)
              (m:(A)matroid)
              ==> (n:num) <=
                  (matroid_dimension:(A)matroid->num) (m:(A)matroid)) [4];
      !(t:A->bool).
          (t:A->bool) HAS_SIZE (n:num) /\
          (matroid_independent:(A)matroid->(A->bool)->bool)
          (m:(A)matroid)
          (t:A->bool) /\
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (s:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (t:A->bool)
          ==> (matroid_finite_dim:(A)matroid->(A->bool)->bool)
              (m:(A)matroid)
              (t:A->bool) /\
              (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
              (t:A->bool) =
              (n:num) /\
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (s:A->bool) SUBSET
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (t:A->bool) [5]
      proof
        let t be A->bool;
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (s:A->bool) SUBSET
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (t:A->bool)
        ==> (matroid_independent:(A)matroid->(A->bool)->bool)
            (m:(A)matroid)
            (t:A->bool)
        ==> (CARD:(A->bool)->num) (t:A->bool) = (n:num)
        ==> (FINITE:(A->bool)->bool) (t:A->bool)
        ==> (matroid_finite_dim:(A)matroid->(A->bool)->bool)
            (m:(A)matroid)
            (t:A->bool) /\
            (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
            (t:A->bool) =
            (n:num) /\
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (s:A->bool) SUBSET
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (t:A->bool) [6]
        proof
          assume (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (s:A->bool) SUBSET
                 (matroid_span:(A)matroid->(A->bool)->A->bool)
                 (m:(A)matroid)
                 (t:A->bool) [7];
          assume (matroid_independent:(A)matroid->(A->bool)->bool)
                 (m:(A)matroid)
                 (t:A->bool) [8];
          assume (CARD:(A->bool)->num) (t:A->bool) = (n:num) [9];
          assume (FINITE:(A->bool)->bool) (t:A->bool) [10];
        qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC
  [MATROID_DIM_EQ_CARD;
  FINITE_IMP_MATROID_FINITE_DIM;
  MATROID_INDEPENDENT_IMP_SUBSET]),4,10,9,8,7;
        ((FINITE:(A->bool)->bool) (t:A->bool) /\
         (CARD:(A->bool)->num) (t:A->bool) = (n:num)) /\
        (matroid_independent:(A)matroid->(A->bool)->bool)
        (m:(A)matroid)
        (t:A->bool) /\
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (s:A->bool) SUBSET
        (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
        (t:A->bool)
        ==> (matroid_finite_dim:(A)matroid->(A->bool)->bool)
            (m:(A)matroid)
            (t:A->bool) /\
            (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
            (t:A->bool) =
            (n:num) /\
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (s:A->bool) SUBSET
            (matroid_span:(A)matroid->(A->bool)->A->bool)
            (m:(A)matroid)
            (t:A->bool) [11] by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),4,6;
      qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [HAS_SIZE]),4,11;
      !(b:A->bool).
          (b:A->bool) HAS_SIZE (n:num) /\
          (matroid_independent:(A)matroid->(A->bool)->bool)
          (m:(A)matroid)
          (b:A->bool) /\
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (s:A->bool) SUBSET
          (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
          (b:A->bool)
          ==> (matroid_finite_dim:(A)matroid->(A->bool)->bool)
              (m:(A)matroid)
              (b:A->bool) /\
              (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
              (b:A->bool) =
              (n:num) /\
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (s:A->bool) SUBSET
              (matroid_span:(A)matroid->(A->bool)->A->bool)
              (m:(A)matroid)
              (b:A->bool) [12]
        by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "t:A->bool")),4,5;
      (?(b:A->bool).
           (b:A->bool) HAS_SIZE (n:num) /\
           (matroid_independent:(A)matroid->(A->bool)->bool)
           (m:(A)matroid)
           (b:A->bool) /\
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (s:A->bool) SUBSET
           (matroid_span:(A)matroid->(A->bool)->A->bool) (m:(A)matroid)
           (b:A->bool))
      ==> (?(t:A->bool).
               (matroid_finite_dim:(A)matroid->(A->bool)->bool)
               (m:(A)matroid)
               (t:A->bool) /\
               (matroid_dim:(A)matroid->(A->bool)->num) (m:(A)matroid)
               (t:A->bool) =
               (n:num) /\
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (s:A->bool) SUBSET
               (matroid_span:(A)matroid->(A->bool)->A->bool)
               (m:(A)matroid)
               (t:A->bool)) [13]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MONO_EXISTS),4,12;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP MATROID_LOWDIM_EXPAND_BASIS))),4,13;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

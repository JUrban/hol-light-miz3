(* ========================================================================= *)
(* #87: Desargues's theorem.                                                 *)
(* ========================================================================= *)

needs "Multivariate/cross.ml";;

(* ------------------------------------------------------------------------- *)
(* A lemma we want to justify some of the axioms.                            *)
(* ------------------------------------------------------------------------- *)

let NORMAL_EXISTS = Miz3_inline.prove
 (`!u v:real^3. ?w. ~(w = vec 0) /\ orthogonal u w /\ orthogonal v w`,
  ("@binding:100/desargues.ml:11:4:NORMAL_EXISTS:0", {miz|!(u:real^3) v. (exists w. ~(w = vec 0) /\ orthogonal u w /\ orthogonal v w)
proof
  let u v be real^3;
  exists n. dim {u, v} <= n /\ n < 3 [sufficient5]
  proof
    take CARD {u, v};
    thus dim {u, v} <= CARD {u, v} by SIMP_TAC [DIM_LE_CARD; FINITE_INSERT; FINITE_EMPTY];
    thus CARD {u, v} < 3 by (SIMP_TAC [CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN ARITH_TAC);
  end;
  dim {u, v} < 3 [sufficient4] by MATCH_MP_TAC LET_TRANS, sufficient5;
  (dim {u, v} < 3
   ==> (exists x. ~(x = vec 0) /\ orthogonal x u /\ orthogonal x v))
  ==> (exists w. ~(w = vec 0) /\ orthogonal w u /\ orthogonal w v) [sufficient3] by DISCH_THEN MATCH_MP_TAC, sufficient4;
  (dim {u, v} < dimindex (:3)
   ==> (exists x.
            ~(x = vec 0) /\ (forall y. y IN {u, v} ==> orthogonal x y)))
  ==> (exists w. ~(w = vec 0) /\ orthogonal w u /\ orthogonal w v) [sufficient2] by REWRITE_TAC [FORALL_IN_INSERT; NOT_IN_EMPTY; DIMINDEX_3], sufficient3;
  exists w. ~(w = vec 0) /\ orthogonal w u /\ orthogonal w v [sufficient] by MP_TAC (ISPEC `{u:real^3,v}` ORTHOGONAL_TO_SUBSPACE_EXISTS), sufficient2;
qed by ONCE_REWRITE_TAC [ORTHOGONAL_SYM], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Type of directions.                                                       *)
(* ------------------------------------------------------------------------- *)

let direction_tybij = new_type_definition "direction" ("mk_dir","dest_dir")
 (MESON[BASIS_NONZERO; LE_REFL; DIMINDEX_GE_1] `?x:real^3. ~(x = vec 0)`);;

parse_as_infix("||",(11,"right"));;
parse_as_infix("_|_",(11,"right"));;

let perpdir = new_definition
 `x _|_ y <=> orthogonal (dest_dir x) (dest_dir y)`;;

let pardir = new_definition
 `x || y <=> (dest_dir x) cross (dest_dir y) = vec 0`;;

let DIRECTION_CLAUSES = Miz3_inline.prove
 (`((!x. P(dest_dir x)) <=> (!x. ~(x = vec 0) ==> P x)) /\
   ((?x. P(dest_dir x)) <=> (?x. ~(x = vec 0) /\ P x))`,
  ("@binding:100/desargues.ml:37:4:DIRECTION_CLAUSES:0", {miz|parameter P be real^3->bool;
((forall x. P (dest_dir x)) <=> (forall x. ~(x = vec 0) ==> P x)) /\
((exists x. P (dest_dir x)) <=> (exists x. ~(x = vec 0) /\ P x)) by MESON_TAC [direction_tybij];
|miz}));;

let [PARDIR_REFL; PARDIR_SYM; PARDIR_TRANS] = [(Miz3_inline.theorem "@binding:100/desargues.ml:42:5:PARDIR_REFL:0" {miz|!(x:direction). (x:direction) || (x:direction) [1]
proof
  (!(x:real^3).
       ~((x:real^3) = (vec:num->real^3) 0)
       ==> (x:real^3) cross (x:real^3) = (vec:num->real^3) 0) /\
  (!(x:real^3).
       ~((x:real^3) = (vec:num->real^3) 0)
       ==> (!(y:real^3).
                ~((y:real^3) = (vec:num->real^3) 0)
                ==> ((x:real^3) cross (y:real^3) = (vec:num->real^3) 0) =
                    (y:real^3) cross (x:real^3) =
                    (vec:num->real^3) 0)) /\
  (!(x:real^3).
       ~((x:real^3) = (vec:num->real^3) 0)
       ==> (!(y:real^3).
                ~((y:real^3) = (vec:num->real^3) 0)
                ==> (!(z:real^3).
                         ~((z:real^3) = (vec:num->real^3) 0)
                         ==> (x:real^3) cross (y:real^3) =
                             (vec:num->real^3) 0 /\
                             (y:real^3) cross (z:real^3) =
                             (vec:num->real^3) 0
                         ==> (x:real^3) cross (z:real^3) =
                             (vec:num->real^3) 0))) [2] by VEC3_TAC;
  (!(x:direction). (x:direction) || (x:direction)) /\
  (!(x:direction) (y:direction).
       ((x:direction) || (y:direction)) =
       ((y:direction) || (x:direction))) /\
  (!(x:direction) (y:direction) (z:direction).
       (x:direction) || (y:direction) /\ (y:direction) || (z:direction)
       ==> (x:direction) || (z:direction)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [pardir; DIRECTION_CLAUSES]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!x. x || x) /\\\n   (!x y. x || y <=> y || x) /\\\n   (!x y z. x || y /\\ y || z ==> x || z)") (fun th -> ACCEPT_TAC (List.nth (CONJUNCTS th) 0))),3;
|miz});(Miz3_inline.theorem "@binding:100/desargues.ml:42:18:PARDIR_SYM:0" {miz|!(x:direction) (y:direction).
    ((x:direction) || (y:direction)) = ((y:direction) || (x:direction)) [1]
proof
  (!(x:real^3).
       ~((x:real^3) = (vec:num->real^3) 0)
       ==> (x:real^3) cross (x:real^3) = (vec:num->real^3) 0) /\
  (!(x:real^3).
       ~((x:real^3) = (vec:num->real^3) 0)
       ==> (!(y:real^3).
                ~((y:real^3) = (vec:num->real^3) 0)
                ==> ((x:real^3) cross (y:real^3) = (vec:num->real^3) 0) =
                    (y:real^3) cross (x:real^3) =
                    (vec:num->real^3) 0)) /\
  (!(x:real^3).
       ~((x:real^3) = (vec:num->real^3) 0)
       ==> (!(y:real^3).
                ~((y:real^3) = (vec:num->real^3) 0)
                ==> (!(z:real^3).
                         ~((z:real^3) = (vec:num->real^3) 0)
                         ==> (x:real^3) cross (y:real^3) =
                             (vec:num->real^3) 0 /\
                             (y:real^3) cross (z:real^3) =
                             (vec:num->real^3) 0
                         ==> (x:real^3) cross (z:real^3) =
                             (vec:num->real^3) 0))) [2] by VEC3_TAC;
  (!(x:direction). (x:direction) || (x:direction)) /\
  (!(x:direction) (y:direction).
       ((x:direction) || (y:direction)) =
       ((y:direction) || (x:direction))) /\
  (!(x:direction) (y:direction) (z:direction).
       (x:direction) || (y:direction) /\ (y:direction) || (z:direction)
       ==> (x:direction) || (z:direction)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [pardir; DIRECTION_CLAUSES]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!x. x || x) /\\\n   (!x y. x || y <=> y || x) /\\\n   (!x y z. x || y /\\ y || z ==> x || z)") (fun th -> ACCEPT_TAC (List.nth (CONJUNCTS th) 1))),3;
|miz});(Miz3_inline.theorem "@binding:100/desargues.ml:42:30:PARDIR_TRANS:0" {miz|!(x:direction) (y:direction) (z:direction).
    (x:direction) || (y:direction) /\ (y:direction) || (z:direction)
    ==> (x:direction) || (z:direction) [1]
proof
  (!(x:real^3).
       ~((x:real^3) = (vec:num->real^3) 0)
       ==> (x:real^3) cross (x:real^3) = (vec:num->real^3) 0) /\
  (!(x:real^3).
       ~((x:real^3) = (vec:num->real^3) 0)
       ==> (!(y:real^3).
                ~((y:real^3) = (vec:num->real^3) 0)
                ==> ((x:real^3) cross (y:real^3) = (vec:num->real^3) 0) =
                    (y:real^3) cross (x:real^3) =
                    (vec:num->real^3) 0)) /\
  (!(x:real^3).
       ~((x:real^3) = (vec:num->real^3) 0)
       ==> (!(y:real^3).
                ~((y:real^3) = (vec:num->real^3) 0)
                ==> (!(z:real^3).
                         ~((z:real^3) = (vec:num->real^3) 0)
                         ==> (x:real^3) cross (y:real^3) =
                             (vec:num->real^3) 0 /\
                             (y:real^3) cross (z:real^3) =
                             (vec:num->real^3) 0
                         ==> (x:real^3) cross (z:real^3) =
                             (vec:num->real^3) 0))) [2] by VEC3_TAC;
  (!(x:direction). (x:direction) || (x:direction)) /\
  (!(x:direction) (y:direction).
       ((x:direction) || (y:direction)) =
       ((y:direction) || (x:direction))) /\
  (!(x:direction) (y:direction) (z:direction).
       (x:direction) || (y:direction) /\ (y:direction) || (z:direction)
       ==> (x:direction) || (z:direction)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [pardir; DIRECTION_CLAUSES]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!x. x || x) /\\\n   (!x y. x || y <=> y || x) /\\\n   (!x y z. x || y /\\ y || z ==> x || z)") (fun th -> ACCEPT_TAC (List.nth (CONJUNCTS th) 2))),3;
|miz})];;

let PARDIR_EQUIV = Miz3_inline.prove
 (`!x y. ((||) x = (||) y) <=> x || y`,
  ("@binding:100/desargues.ml:48:4:PARDIR_EQUIV:0", {miz|forall x y. (||) x = (||) y <=> x || y by (REWRITE_TAC [FUN_EQ_THM] THEN MESON_TAC [PARDIR_REFL; PARDIR_SYM; PARDIR_TRANS]);
|miz}));;

let DIRECTION_AXIOM_1 = Miz3_inline.prove
 (`!p p'. ~(p || p') ==> ?l. p _|_ l /\ p' _|_ l /\
                             !l'. p _|_ l' /\ p' _|_ l' ==> l' || l`,
  ("@binding:100/desargues.ml:53:4:DIRECTION_AXIOM_1:0", {miz|!(p:direction) (p':direction).
    ~((p:direction) || (p':direction))
    ==> (?(l:direction).
             (p:direction) _|_ (l:direction) /\
             (p':direction) _|_ (l:direction) /\
             (!(l':direction).
                  (p:direction) _|_ (l':direction) /\
                  (p':direction) _|_ (l':direction)
                  ==> (l':direction) || (l:direction))) [1]
proof
  !(p:real^3) (p':real^3).
      ~((p:real^3) cross (p':real^3) = (vec:num->real^3) 0)
      ==> ~((p':real^3) = (vec:num->real^3) 0)
      ==> ~((p:real^3) = (vec:num->real^3) 0)
      ==> (?(l:real^3).
               ~((l:real^3) = (vec:num->real^3) 0) /\
               (orthogonal:real^3->real^3->bool) (p:real^3) (l:real^3) /\
               (orthogonal:real^3->real^3->bool) (p':real^3) (l:real^3) /\
               (!(l':real^3).
                    ~((l':real^3) = (vec:num->real^3) 0)
                    ==> (orthogonal:real^3->real^3->bool) (p:real^3)
                        (l':real^3) /\
                        (orthogonal:real^3->real^3->bool) (p':real^3)
                        (l':real^3)
                    ==> (l':real^3) cross (l:real^3) =
                        (vec:num->real^3) 0)) [2]
  proof
    let p p' be real^3;
    assume ~((p:real^3) cross (p':real^3) = (vec:num->real^3) 0) [3];
    assume ~((p':real^3) = (vec:num->real^3) 0) [4];
    assume ~((p:real^3) = (vec:num->real^3) 0) [5];
    ~((p:real^3) cross (p':real^3) = (vec:num->real^3) 0) /\
    ~((p':real^3) = (vec:num->real^3) 0) /\
    ~((p:real^3) = (vec:num->real^3) 0)
    ==> (!(w:real^3).
    ~((w:real^3) = (vec:num->real^3) 0) /\
    (orthogonal:real^3->real^3->bool) (p:real^3) (w:real^3) /\
    (orthogonal:real^3->real^3->bool) (p':real^3) (w:real^3)
    ==> ~((w:real^3) = (vec:num->real^3) 0) /\
       (orthogonal:real^3->real^3->bool) (p:real^3) (w:real^3) /\
       (orthogonal:real^3->real^3->bool) (p':real^3) (w:real^3) /\
       (!(l':real^3).
            ~((l':real^3) = (vec:num->real^3) 0)
            ==> (orthogonal:real^3->real^3->bool) (p:real^3)
                (l':real^3) /\
                (orthogonal:real^3->real^3->bool) (p':real^3)
                (l':real^3)
            ==> (l':real^3) cross (w:real^3) = (vec:num->real^3) 0)) [6]
      from VEC3_TAC;
    !(w:real^3).
    ~((w:real^3) = (vec:num->real^3) 0) /\
    (orthogonal:real^3->real^3->bool) (p:real^3) (w:real^3) /\
    (orthogonal:real^3->real^3->bool) (p':real^3) (w:real^3)
    ==> ~((w:real^3) = (vec:num->real^3) 0) /\
    (orthogonal:real^3->real^3->bool) (p:real^3) (w:real^3) /\
    (orthogonal:real^3->real^3->bool) (p':real^3) (w:real^3) /\
    (!(l':real^3).
       ~((l':real^3) = (vec:num->real^3) 0)
       ==> (orthogonal:real^3->real^3->bool) (p:real^3) (l':real^3) /\
           (orthogonal:real^3->real^3->bool) (p':real^3) (l':real^3)
       ==> (l':real^3) cross (w:real^3) = (vec:num->real^3) 0) [7]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),5,4,3,6;
    (?(w:real^3).
    ~((w:real^3) = (vec:num->real^3) 0) /\
    (orthogonal:real^3->real^3->bool) (p:real^3) (w:real^3) /\
    (orthogonal:real^3->real^3->bool) (p':real^3) (w:real^3))
    ==> (?(l:real^3).
    ~((l:real^3) = (vec:num->real^3) 0) /\
    (orthogonal:real^3->real^3->bool) (p:real^3) (l:real^3) /\
    (orthogonal:real^3->real^3->bool) (p':real^3) (l:real^3) /\
    (!(l':real^3).
        ~((l':real^3) = (vec:num->real^3) 0)
        ==> (orthogonal:real^3->real^3->bool) (p:real^3) (l':real^3) /\
            (orthogonal:real^3->real^3->bool) (p':real^3) (l':real^3)
        ==> (l':real^3) cross (l:real^3) = (vec:num->real^3) 0)) [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),5,4,3,7;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (SPECL [parse_term "p:real^3"; parse_term "p':real^3"] NORMAL_EXISTS)),5,4,3,8;
  !(p:real^3).
      ~((p:real^3) = (vec:num->real^3) 0)
      ==> (!(p':real^3).
               ~((p':real^3) = (vec:num->real^3) 0)
               ==> ~((p:real^3) cross (p':real^3) =
                     (vec:num->real^3) 0)
               ==> (?(l:real^3).
                        ~((l:real^3) = (vec:num->real^3) 0) /\
                        (orthogonal:real^3->real^3->bool) (p:real^3)
                        (l:real^3) /\
                        (orthogonal:real^3->real^3->bool) (p':real^3)
                        (l:real^3) /\
                        (!(l':real^3).
                             ~((l':real^3) = (vec:num->real^3) 0)
                             ==> (orthogonal:real^3->real^3->bool)
                                 (p:real^3)
                                 (l':real^3) /\
                                 (orthogonal:real^3->real^3->bool)
                                 (p':real^3)
                                 (l':real^3)
                             ==> (l':real^3) cross (l:real^3) =
                                 (vec:num->real^3) 0))) [9]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [perpdir; pardir; DIRECTION_CLAUSES]),9;
|miz}));;

let DIRECTION_AXIOM_2 = Miz3_inline.prove
 (`!l l'. ?p. p _|_ l /\ p _|_ l'`,
  ("@binding:100/desargues.ml:61:4:DIRECTION_AXIOM_2:0", {miz|forall l l'. exists p. p _|_ l /\ p _|_ l' by (REWRITE_TAC [perpdir; DIRECTION_CLAUSES] THEN MESON_TAC [NORMAL_EXISTS; ORTHOGONAL_SYM]);
|miz}));;

let DIRECTION_AXIOM_3 = Miz3_inline.prove
 (`?p p' p''.
        ~(p || p') /\ ~(p' || p'') /\ ~(p || p'') /\
        ~(?l. p _|_ l /\ p' _|_ l /\ p'' _|_ l)`,
  ("@binding:100/desargues.ml:66:4:DIRECTION_AXIOM_3:0", {miz|exists p p' p''.
    ~(p || p') /\
    ~(p' || p'') /\
    ~(p || p'') /\
    ~(exists l. p _|_ l /\ p' _|_ l /\ p'' _|_ l)
proof
  ~((basis :num->real^3) 1 cross (basis :num->real^3) 2 = vec 0) /\
  ~((basis :num->real^3) 2 cross (basis :num->real^3) 3 = vec 0) /\
  ~((basis :num->real^3) 1 cross (basis :num->real^3) 3 = vec 0) /\
  ~(exists l.
        ~(l = vec 0) /\
        orthogonal ((basis :num->real^3) 1) l /\
        orthogonal ((basis :num->real^3) 2) l /\
        orthogonal ((basis :num->real^3) 3) l) [sufficient2] by VEC3_TAC;
  exists p.
      ~(p = vec 0) /\
      (exists p'.
           ~(p' = vec 0) /\
           (exists p''.
                ~(p'' = vec 0) /\
                ~(p cross p' = vec 0) /\
                ~(p' cross p'' = vec 0) /\
                ~(p cross p'' = vec 0) /\
                ~(exists l.
                      ~(l = vec 0) /\
                      orthogonal p l /\
                      orthogonal p' l /\
                      orthogonal p'' l))) [sufficient] by MAP_EVERY
    (fun t ->
       then_ (EXISTS_TAC t) (SIMP_TAC [BASIS_NONZERO; DIMINDEX_3; ARITH]))
    [`basis 1 :real^3`;
    `basis 2 : real^3`;
    `basis 3 :real^3`], sufficient2;
qed by REWRITE_TAC [perpdir; pardir; DIRECTION_CLAUSES], sufficient;
|miz}));;

let DIRECTION_AXIOM_4_WEAK = Miz3_inline.prove
 (`!l. ?p p'. ~(p || p') /\ p _|_ l /\ p' _|_ l`,
  ("@binding:100/desargues.ml:75:4:DIRECTION_AXIOM_4_WEAK:0", {miz|forall l. exists p p'. ~(p || p') /\ p _|_ l /\ p' _|_ l
proof
  forall l.
      ~(l = vec 0)
      ==> (exists p.
               ~(p = vec 0) /\
               (exists p'.
                    ~(p' = vec 0) /\
                    ~(p cross p' = vec 0) /\
                    orthogonal p l /\
                    orthogonal p' l)) [sufficient]
  proof
    let l be real^3;
    assume ~(l = vec 0) [hyp];
    orthogonal (l cross basis 1) l /\
    orthogonal (l cross basis 2) l /\
    ~((l cross basis 1) cross l cross basis 2 = vec 0) \/
    orthogonal (l cross basis 1) l /\
    orthogonal (l cross basis 3) l /\
    ~((l cross basis 1) cross l cross basis 3 = vec 0) \/
    orthogonal (l cross basis 2) l /\
    orthogonal (l cross basis 3) l /\
    ~((l cross basis 2) cross l cross basis 3 = vec 0) [first]
    proof
      ~(l = vec 0)
      ==> orthogonal (l cross basis 1) l /\
          orthogonal (l cross basis 2) l /\
          ~((l cross basis 1) cross l cross basis 2 = vec 0) \/
          orthogonal (l cross basis 1) l /\
          orthogonal (l cross basis 3) l /\
          ~((l cross basis 1) cross l cross basis 3 = vec 0) \/
          orthogonal (l cross basis 2) l /\
          orthogonal (l cross basis 3) l /\
          ~((l cross basis 2) cross l cross basis 3 = vec 0) [sufficient2] by VEC3_TAC;
    qed by MATCH_MP_TAC, sufficient2, hyp;
    orthogonal (l cross basis 1) l /\
    orthogonal (l cross basis 2) l /\
    ~((l cross basis 1) cross l cross basis 2 = vec 0) \/
    orthogonal (l cross basis 1) l /\
    orthogonal (l cross basis 3) l /\
    ~((l cross basis 1) cross l cross basis 3 = vec 0) \/
    orthogonal (l cross basis 2) l /\
    orthogonal (l cross basis 3) l /\
    ~((l cross basis 2) cross l cross basis 3 = vec 0)
    ==> (exists p.
             ~(p = vec 0) /\
             (exists p'.
                  ~(p' = vec 0) /\
                  ~(p cross p' = vec 0) /\
                  orthogonal p l /\
                  orthogonal p' l)) [second] by MESON_TAC [CROSS_0], hyp;
  qed by SUBGOAL_THEN
    `orthogonal (l cross basis 1) l /\ orthogonal (l cross basis 2) l /\
      ~((l cross basis 1) cross (l cross basis 2) = vec 0) \/
      orthogonal (l cross basis 1) l /\ orthogonal (l cross basis 3) l /\
      ~((l cross basis 1) cross (l cross basis 3) = vec 0) \/
      orthogonal (l cross basis 2) l /\ orthogonal (l cross basis 3) l /\
      ~((l cross basis 2) cross (l cross basis 3) = vec 0)`
    MP_TAC, hyp, first, second;
qed by REWRITE_TAC [DIRECTION_CLAUSES; pardir; perpdir], sufficient;
|miz}));;

let ORTHOGONAL_COMBINE = Miz3_inline.prove
 (`!x a b. a _|_ x /\ b _|_ x /\ ~(a || b)
           ==> ?c. c _|_ x /\ ~(a || c) /\ ~(b || c)`,
  ("@binding:100/desargues.ml:87:4:ORTHOGONAL_COMBINE:0", {miz|!(x:direction) (a:direction) (b:direction).
    (a:direction) _|_ (x:direction) /\
    (b:direction) _|_ (x:direction) /\
    ~((a:direction) || (b:direction))
    ==> (?(c:direction).
             (c:direction) _|_ (x:direction) /\
             ~((a:direction) || (c:direction)) /\
             ~((b:direction) || (c:direction))) [1]
proof
  !(x:real^3) (a:real^3) (b:real^3).
      ~((a:real^3) cross (b:real^3) = (vec:num->real^3) 0)
      ==> (orthogonal:real^3->real^3->bool) (b:real^3) (x:real^3)
      ==> (orthogonal:real^3->real^3->bool) (a:real^3) (x:real^3)
      ==> ~((b:real^3) = (vec:num->real^3) 0)
      ==> ~((a:real^3) = (vec:num->real^3) 0)
      ==> ~((x:real^3) = (vec:num->real^3) 0)
      ==> (?(c:real^3).
               ~((c:real^3) = (vec:num->real^3) 0) /\
               (orthogonal:real^3->real^3->bool) (c:real^3) (x:real^3) /\
               ~((a:real^3) cross (c:real^3) = (vec:num->real^3) 0) /\
               ~((b:real^3) cross (c:real^3) = (vec:num->real^3) 0)) [2]
  proof
    let x a b be real^3;
    assume ~((a:real^3) cross (b:real^3) = (vec:num->real^3) 0) [3];
    assume (orthogonal:real^3->real^3->bool) (b:real^3) (x:real^3) [4];
    assume (orthogonal:real^3->real^3->bool) (a:real^3) (x:real^3) [5];
    assume ~((b:real^3) = (vec:num->real^3) 0) [6];
    assume ~((a:real^3) = (vec:num->real^3) 0) [7];
    assume ~((x:real^3) = (vec:num->real^3) 0) [8];
    ~((a:real^3) cross (b:real^3) = (vec:num->real^3) 0) /\
    (orthogonal:real^3->real^3->bool) (b:real^3) (x:real^3) /\
    (orthogonal:real^3->real^3->bool) (a:real^3) (x:real^3) /\
    ~((b:real^3) = (vec:num->real^3) 0) /\
    ~((a:real^3) = (vec:num->real^3) 0) /\
    ~((x:real^3) = (vec:num->real^3) 0)
    ==> ~((vector_add:real^3->real^3->real^3) (a:real^3) (b:real^3) =
    (vec:num->real^3) 0) /\
    (orthogonal:real^3->real^3->bool)
    ((vector_add:real^3->real^3->real^3) (a:real^3) (b:real^3))
    (x:real^3) /\
    ~((a:real^3) cross
    (vector_add:real^3->real^3->real^3) (a:real^3) (b:real^3) =
    (vec:num->real^3) 0) /\
    ~((b:real^3) cross
    (vector_add:real^3->real^3->real^3) (a:real^3) (b:real^3) =
    (vec:num->real^3) 0) [9] from VEC3_TAC;
    ~((vector_add:real^3->real^3->real^3) (a:real^3) (b:real^3) =
    (vec:num->real^3) 0) /\
    (orthogonal:real^3->real^3->bool)
    ((vector_add:real^3->real^3->real^3) (a:real^3) (b:real^3))
    (x:real^3) /\
    ~((a:real^3) cross (vector_add:real^3->real^3->real^3) (a:real^3) (b:real^3) =
    (vec:num->real^3) 0) /\
    ~((b:real^3) cross (vector_add:real^3->real^3->real^3) (a:real^3) (b:real^3) =
    (vec:num->real^3) 0) [10]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),8,7,6,5,4,3,9;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "a + b:real^3")),8,7,6,5,4,3,10;
  !(x:real^3).
      ~((x:real^3) = (vec:num->real^3) 0)
      ==> (!(a:real^3).
               ~((a:real^3) = (vec:num->real^3) 0)
               ==> (!(b:real^3).
                        ~((b:real^3) = (vec:num->real^3) 0)
                        ==> (orthogonal:real^3->real^3->bool)
                            (a:real^3)
                            (x:real^3) /\
                            (orthogonal:real^3->real^3->bool)
                            (b:real^3)
                            (x:real^3) /\
                            ~((a:real^3) cross (b:real^3) =
                              (vec:num->real^3) 0)
                        ==> (?(c:real^3).
                                 ~((c:real^3) = (vec:num->real^3) 0) /\
                                 (orthogonal:real^3->real^3->bool)
                                 (c:real^3)
                                 (x:real^3) /\
                                 ~((a:real^3) cross (c:real^3) =
                                   (vec:num->real^3) 0) /\
                                 ~((b:real^3) cross (c:real^3) =
                                   (vec:num->real^3) 0)))) [11]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [DIRECTION_CLAUSES; pardir; perpdir]),11;
|miz}));;

let DIRECTION_AXIOM_4 = Miz3_inline.prove
 (`!l. ?p p' p''. ~(p || p') /\ ~(p' || p'') /\ ~(p || p'') /\
                  p _|_ l /\ p' _|_ l /\ p'' _|_ l`,
  ("@binding:100/desargues.ml:94:4:DIRECTION_AXIOM_4:0", {miz|!l. (exists p p' p''.
    ~(p || p') /\
    ~(p' || p'') /\
    ~(p || p'') /\
    p _|_ l /\
    p' _|_ l /\
    p'' _|_ l) by MESON_TAC [DIRECTION_AXIOM_4_WEAK; ORTHOGONAL_COMBINE];
|miz}));;

let line_tybij = define_quotient_type "line" ("mk_line","dest_line") `(||)`;;

let PERPDIR_WELLDEF = Miz3_inline.prove
 (`!x y x' y'. x || x' /\ y || y' ==> (x _|_ y <=> x' _|_ y')`,
  ("@binding:100/desargues.ml:101:4:PERPDIR_WELLDEF:0", {miz|!(x:direction) (y:direction) (x':direction) (y':direction).
    (x:direction) || (x':direction) /\ (y:direction) || (y':direction)
    ==> ((x:direction) _|_ (y:direction)) =
        ((x':direction) _|_ (y':direction)) [1]
proof
  !(x:real^3).
      ~((x:real^3) = (vec:num->real^3) 0)
      ==> (!(y:real^3).
               ~((y:real^3) = (vec:num->real^3) 0)
               ==> (!(x':real^3).
                        ~((x':real^3) = (vec:num->real^3) 0)
                        ==> (!(y':real^3).
                                 ~((y':real^3) = (vec:num->real^3) 0)
                                 ==> (x:real^3) cross (x':real^3) =
                                     (vec:num->real^3) 0 /\
                                     (y:real^3) cross (y':real^3) =
                                     (vec:num->real^3) 0
                                 ==> (orthogonal:real^3->real^3->bool)
                                     (x:real^3)
                                     (y:real^3) =
                                     (orthogonal:real^3->real^3->bool)
                                     (x':real^3)
                                     (y':real^3)))) [2] by VEC3_TAC;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [perpdir; pardir; DIRECTION_CLAUSES]),2;
|miz}));;

let perpl,perpl_th =
  lift_function (snd line_tybij) (PARDIR_REFL,PARDIR_TRANS)
                "perpl" PERPDIR_WELLDEF;;

let line_lift_thm = lift_theorem line_tybij
 (PARDIR_REFL,PARDIR_SYM,PARDIR_TRANS) [perpl_th];;

let LINE_AXIOM_1 = (Miz3_inline.theorem "@binding:100/desargues.ml:112:4:LINE_AXIOM_1:0" {miz|!p p'. (~(p = p')
==> (exists l.
         perpl p l /\
         perpl p' l /\
         (forall l'. perpl p l' /\ perpl p' l' ==> l' = l))) by line_lift_thm DIRECTION_AXIOM_1;
|miz});;
let LINE_AXIOM_2 = (Miz3_inline.theorem "@binding:100/desargues.ml:113:4:LINE_AXIOM_2:0" {miz|forall l l'. exists p. perpl p l /\ perpl p l' by line_lift_thm DIRECTION_AXIOM_2;
|miz});;
let LINE_AXIOM_3 = (Miz3_inline.theorem "@binding:100/desargues.ml:114:4:LINE_AXIOM_3:0" {miz|exists p p' p''.
    ~(p = p') /\
    ~(p' = p'') /\
    ~(p = p'') /\
    ~(exists l. perpl p l /\ perpl p' l /\ perpl p'' l) by line_lift_thm DIRECTION_AXIOM_3;
|miz});;
let LINE_AXIOM_4 = (Miz3_inline.theorem "@binding:100/desargues.ml:115:4:LINE_AXIOM_4:0" {miz|!l. (exists p p' p''.
    ~(p = p') /\
    ~(p' = p'') /\
    ~(p = p'') /\
    perpl p l /\
    perpl p' l /\
    perpl p'' l) by line_lift_thm DIRECTION_AXIOM_4;
|miz});;

let point_tybij = new_type_definition "point" ("mk_point","dest_point")
 (Miz3_inline.prove(`?x:line. T`,("@binding:100/desargues.ml:118:1:__miz3_local_5036:0", {miz|(((?) :(line->bool)->bool) (\(x :line). (T :bool))) by REWRITE_TAC [];
|miz})));;

parse_as_infix("on",(11,"right"));;

let on = new_definition `p on l <=> perpl (dest_point p) l`;;

let POINT_CLAUSES = Miz3_inline.prove
 (`((p = p') <=> (dest_point p = dest_point p')) /\
   ((!p. P (dest_point p)) <=> (!l. P l)) /\
   ((?p. P (dest_point p)) <=> (?l. P l))`,
  ("@binding:100/desargues.ml:124:4:POINT_CLAUSES:0", {miz|parameter p p' be point;
parameter P be line->bool;
(p = p' <=> dest_point p = dest_point p') /\
((forall p. P (dest_point p)) <=> (forall l. P l)) /\
((exists p. P (dest_point p)) <=> (exists l. P l)) by MESON_TAC [point_tybij];
|miz}));;

let POINT_TAC th = REWRITE_TAC[on; POINT_CLAUSES] THEN ACCEPT_TAC th;;

let AXIOM_1 = Miz3_inline.prove
 (`!p p'. ~(p = p') ==> ?l. p on l /\ p' on l /\
          !l'. p on l' /\ p' on l' ==> (l' = l)`,
  ("@binding:100/desargues.ml:132:4:AXIOM_1:0", {miz|!p p'. (~(p = p')
==> (exists l.
         p on l /\
         p' on l /\
         (forall l'. p on l' /\ p' on l' ==> l' = l))) by POINT_TAC LINE_AXIOM_1;
|miz}));;

let AXIOM_2 = Miz3_inline.prove
 (`!l l'. ?p. p on l /\ p on l'`,
  ("@binding:100/desargues.ml:137:4:AXIOM_2:0", {miz|forall l l'. exists p. p on l /\ p on l' by POINT_TAC LINE_AXIOM_2;
|miz}));;

let AXIOM_3 = Miz3_inline.prove
 (`?p p' p''. ~(p = p') /\ ~(p' = p'') /\ ~(p = p'') /\
    ~(?l. p on l /\ p' on l /\ p'' on l)`,
  ("@binding:100/desargues.ml:141:4:AXIOM_3:0", {miz|exists p p' p''.
    ~(p = p') /\
    ~(p' = p'') /\
    ~(p = p'') /\
    ~(exists l. p on l /\ p' on l /\ p'' on l) by POINT_TAC LINE_AXIOM_3;
|miz}));;

let AXIOM_4 = Miz3_inline.prove
 (`!l. ?p p' p''. ~(p = p') /\ ~(p' = p'') /\ ~(p = p'') /\
    p on l /\ p' on l /\ p'' on l`,
  ("@binding:100/desargues.ml:146:4:AXIOM_4:0", {miz|!l. (exists p p' p''.
    ~(p = p') /\
    ~(p' = p'') /\
    ~(p = p'') /\
    p on l /\
    p' on l /\
    p'' on l) by POINT_TAC LINE_AXIOM_4;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Mappings from vectors in R^3 to projective lines and points.              *)
(* ------------------------------------------------------------------------- *)

let projl = new_definition
 `projl x = mk_line((||) (mk_dir x))`;;

let projp = new_definition
 `projp x = mk_point(projl x)`;;

(* ------------------------------------------------------------------------- *)
(* Mappings in the other direction, to (some) homogeneous coordinates.       *)
(* ------------------------------------------------------------------------- *)

let PROJL_TOTAL = Miz3_inline.prove
 (`!l. ?x. ~(x = vec 0) /\ l = projl x`,
  ("@binding:100/desargues.ml:165:4:PROJL_TOTAL:0", {miz|forall l. exists x. ~(x = vec 0) /\ l = projl x
proof
  let l be line;
  exists d. l = mk_line ((||) d) [first] by MESON_TAC [fst line_tybij; snd line_tybij];
  now [second]
    let d be direction;
    thus exists x. ~(x = vec 0) /\ mk_line ((||) d) = projl x
    proof
      exists x. ~(x = vec 0) /\ mk_line ((||) d) = mk_line ((||) (mk_dir x)) [sufficient]
      proof
        take dest_dir d;
      qed by MESON_TAC [direction_tybij];
    qed by REWRITE_TAC [projl], sufficient;
  end;
qed by SUBGOAL_THEN `?d. l = mk_line((||) d)` (CHOOSE_THEN SUBST1_TAC), first, second;
|miz}));;

let homol = new_specification ["homol"]
  (REWRITE_RULE[SKOLEM_THM] PROJL_TOTAL);;

let PROJP_TOTAL = Miz3_inline.prove
 (`!p. ?x. ~(x = vec 0) /\ p = projp x`,
  ("@binding:100/desargues.ml:176:4:PROJP_TOTAL:0", {miz|forall p. exists x. ~(x = vec 0) /\ p = projp x by (REWRITE_TAC [projp] THEN MESON_TAC [PROJL_TOTAL; point_tybij]);
|miz}));;

let homop_def = new_definition
 `homop p = homol(dest_point p)`;;

let homop = Miz3_inline.prove
 (`!p. ~(homop p = vec 0) /\ p = projp(homop p)`,
  ("@binding:100/desargues.ml:183:4:homop:0", {miz|forall p. ~(homop p = vec 0) /\ p = projp (homop p)
proof
  let p be point;
  ~(homol (dest_point p) = vec 0) /\
  dest_point p = projl (homol (dest_point p)) [sufficient] by MATCH_ACCEPT_TAC homol;
qed by REWRITE_TAC
  [homop_def;
  projp;
  MESON [point_tybij] `p = mk_point l <=> dest_point p = l`], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Key equivalences of concepts in projective space and homogeneous coords.  *)
(* ------------------------------------------------------------------------- *)

let parallel = new_definition
 `parallel x y <=> x cross y = vec 0`;;

let ON_HOMOL = Miz3_inline.prove
 (`!p l. p on l <=> orthogonal (homop p) (homol l)`,
  ("@binding:100/desargues.ml:196:4:ON_HOMOL:0", {miz|forall p l. p on l <=> orthogonal (homop p) (homol l)
proof
  let p be point;
  let l be line;
  dest_dir (mk_dir (homop p)) = homop p [first] by MESON_TAC [homol; homop; direction_tybij];
  dest_dir (mk_dir (homol l)) = homol l [second] by MESON_TAC [homol; homop; direction_tybij];
  orthogonal (dest_dir (mk_dir (homop p))) (dest_dir (mk_dir (homol l))) <=>
  orthogonal (homop p) (homol l) [sufficient3] by BINOP_TAC, first, second;
  perpl (mk_line ((||) (mk_dir (homop p))))
  (mk_line ((||) (mk_dir (homol l)))) <=>
  orthogonal (homop p) (homol l) [sufficient2] by REWRITE_TAC [GSYM perpl_th; perpdir], sufficient3;
  projp (homop p) on projl (homol l) <=> orthogonal (homop p) (homol l) [sufficient] by REWRITE_TAC [on; projp; projl; REWRITE_RULE [] point_tybij], sufficient2;
qed by GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [homop; homol], sufficient;
|miz}));;

let EQ_HOMOL = Miz3_inline.prove
 (`!l l'. l = l' <=> parallel (homol l) (homol l')`,
  ("@binding:100/desargues.ml:204:4:EQ_HOMOL:0", {miz|forall l l'. l = l' <=> parallel (homol l) (homol l')
proof
  let l l' be line;
  mk_dir (homol l) || mk_dir (homol l') <=> parallel (homol l) (homol l') [sufficient3] by (REWRITE_TAC [pardir; parallel] THEN MESON_TAC [homol; direction_tybij]);
  (||) (mk_dir (homol l)) = (||) (mk_dir (homol l')) <=>
  parallel (homol l) (homol l') [sufficient2] by REWRITE_TAC [PARDIR_EQUIV], sufficient3;
  projl (homol l) = projl (homol l') <=> parallel (homol l) (homol l') [sufficient] by REWRITE_TAC
    [projl;
    MESON [fst line_tybij; snd line_tybij]
      `mk_line((||) l) = mk_line((||) l') <=> (||) l = (||) l'`], sufficient2;
qed by GEN_REWRITE_TAC ((o) LAND_CONV BINOP_CONV) [homol], sufficient;
|miz}));;

let EQ_HOMOP = Miz3_inline.prove
 (`!p p'. p = p' <=> parallel (homop p) (homop p')`,
  ("@binding:100/desargues.ml:213:4:EQ_HOMOP:0", {miz|forall p p'. p = p' <=> parallel (homop p) (homop p') by (REWRITE_TAC [homop_def; GSYM EQ_HOMOL] THEN MESON_TAC [point_tybij]);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A "welldefinedness" result for homogeneous coordinate map.                *)
(* ------------------------------------------------------------------------- *)

let PARALLEL_PROJL_HOMOL = Miz3_inline.prove
 (`!x. parallel x (homol(projl x))`,
  ("@binding:100/desargues.ml:222:4:PARALLEL_PROJL_HOMOL:0", {miz|forall x. parallel x (homol (projl x))
proof
  let x be real^3;
  x cross homol (projl x) = vec 0 [sufficient]
  proof
    cases;
    suppose x = vec 0 [case_hyp];
    qed by ASM_REWRITE_TAC [CROSS_0], case_hyp;
    suppose ~(x = vec 0) [case_hyp2];
      now [sufficient3]
        assume ~(homol (projl x) = vec 0) [hyp];
        thus projl x = projl (homol (projl x)) ==> x cross homol (projl x) = vec 0
        proof
          mk_dir x || mk_dir (homol (projl x))
          ==> x cross homol (projl x) = vec 0 [sufficient7] by (REWRITE_TAC [pardir] THEN ASM_MESON_TAC [direction_tybij]), case_hyp2, hyp;
          (||) (mk_dir x) = (||) (mk_dir (homol (projl x)))
          ==> x cross homol (projl x) = vec 0 [sufficient6] by REWRITE_TAC [PARDIR_EQUIV], sufficient7;
          dest_line (mk_line ((||) (mk_dir x))) =
          dest_line (mk_line ((||) (mk_dir (homol (projl x)))))
          ==> x cross homol (projl x) = vec 0 [sufficient5] by REWRITE_TAC
            [MESON [fst line_tybij; snd line_tybij]
               `dest_line(mk_line((||) l)) = (||) l`], sufficient6;
          mk_line ((||) (mk_dir x)) = mk_line ((||) (mk_dir (homol (projl x))))
          ==> x cross homol (projl x) = vec 0 [sufficient4] by DISCH_THEN ((o) MP_TAC (AP_TERM `dest_line`)), case_hyp2, hyp, sufficient5;
        qed by GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [projl], case_hyp2, hyp, sufficient4;
      end;
      ~(homol (projl x) = vec 0) /\ projl x = projl (homol (projl x))
      ==> x cross homol (projl x) = vec 0 [sufficient2] by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), case_hyp2, sufficient3;
    qed by MP_TAC (ISPEC `projl x` homol), case_hyp2, sufficient2;
  end;
qed by REWRITE_TAC [parallel], sufficient;
|miz}));;

let PARALLEL_PROJP_HOMOP = Miz3_inline.prove
 (`!x. parallel x (homop(projp x))`,
  ("@binding:100/desargues.ml:234:4:PARALLEL_PROJP_HOMOP:0", {miz|forall x. parallel x (homop (projp x)) by REWRITE_TAC [homop_def; projp; REWRITE_RULE [] point_tybij; PARALLEL_PROJL_HOMOL];
|miz}));;

let PARALLEL_PROJP_HOMOP_EXPLICIT = Miz3_inline.prove
 (`!x. ~(x = vec 0) ==> ?a. ~(a = &0) /\ homop(projp x) = a % x`,
  ("@binding:100/desargues.ml:239:4:PARALLEL_PROJP_HOMOP_EXPLICIT:0", {miz|forall x.
    ~(x = vec 0) ==> (exists a. ~(a = &0) /\ homop (projp x) = a % x)
proof
  forall x.
      x = vec 0 \/
      homop (projp x) = vec 0 \/
      (exists c. homop (projp x) = c % x)
      ==> ~(x = vec 0)
      ==> (exists a. ~(a = &0) /\ homop (projp x) = a % x) [sufficient3]
  proof
    let x be real^3;
    cases;
    suppose x = vec 0 [case_hyp];
    qed by ASM_REWRITE_TAC [homop], case_hyp;
    suppose ~(x = vec 0) [case_hyp2];
      forall c.
          homop (projp x) = c % x ==> ~(c = &0) /\ homop (projp x) = c % x [sufficient5]
      proof
        let c be real;
        cases;
        suppose c = &0 [case_hyp3];
        qed by ASM_REWRITE_TAC [homop; VECTOR_MUL_LZERO], case_hyp3;
        suppose ~(c = &0) [case_hyp4];
        qed by ASM_REWRITE_TAC [homop; VECTOR_MUL_LZERO], case_hyp4;
      end;
      (exists c. homop (projp x) = c % x)
      ==> (exists a. ~(a = &0) /\ homop (projp x) = a % x) [sufficient4] by MATCH_MP_TAC MONO_EXISTS, sufficient5;
    qed by ASM_REWRITE_TAC [homop], case_hyp2, sufficient4;
  end;
  forall x.
      parallel x (homop (projp x))
      ==> ~(x = vec 0)
      ==> (exists a. ~(a = &0) /\ homop (projp x) = a % x) [sufficient2] by REWRITE_TAC [parallel; CROSS_EQ_0; COLLINEAR_LEMMA], sufficient3;
  (forall x. parallel x (homop (projp x)))
  ==> (forall x.
           ~(x = vec 0)
           ==> (exists a. ~(a = &0) /\ homop (projp x) = a % x)) [sufficient] by MATCH_MP_TAC MONO_FORALL, sufficient2;
qed by MP_TAC PARALLEL_PROJP_HOMOP, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Brackets, collinearity and their connection.                              *)
(* ------------------------------------------------------------------------- *)

let bracket = define
 `bracket[a;b;c] = det(vector[homop a;homop b;homop c])`;;

let COLLINEAR = new_definition
 `COLLINEAR s <=> ?l. !p. p IN s ==> p on l`;;

let COLLINEAR_SINGLETON = Miz3_inline.prove
 (`!a. COLLINEAR {a}`,
  ("@binding:100/desargues.ml:258:4:COLLINEAR_SINGLETON:0", {miz|forall a. COLLINEAR {a} by (REWRITE_TAC [COLLINEAR; FORALL_IN_INSERT; NOT_IN_EMPTY] THEN MESON_TAC [AXIOM_1; AXIOM_3]);
|miz}));;

let COLLINEAR_PAIR = Miz3_inline.prove
 (`!a b. COLLINEAR{a,b}`,
  ("@binding:100/desargues.ml:263:4:COLLINEAR_PAIR:0", {miz|forall a b. COLLINEAR {a, b}
proof
  let a b be point;
  cases;
  suppose a = b [case_hyp];
  qed by ASM_REWRITE_TAC [INSERT_AC; COLLINEAR_SINGLETON], case_hyp;
  suppose ~(a = b) [case_hyp2];
  qed by (REWRITE_TAC [COLLINEAR; FORALL_IN_INSERT; NOT_IN_EMPTY] THEN ASM_MESON_TAC [AXIOM_1]), case_hyp2;
end;
|miz}));;

let COLLINEAR_TRIPLE = Miz3_inline.prove
 (`!a b c. COLLINEAR{a,b,c} <=> ?l. a on l /\ b on l /\ c on l`,
  ("@binding:100/desargues.ml:270:4:COLLINEAR_TRIPLE:0", {miz|forall a b c.
    COLLINEAR {a, b, c} <=> (exists l. a on l /\ b on l /\ c on l) by REWRITE_TAC [COLLINEAR; FORALL_IN_INSERT; NOT_IN_EMPTY];
|miz}));;

let COLLINEAR_BRACKET = Miz3_inline.prove
 (`!p1 p2 p3. COLLINEAR {p1,p2,p3} <=> bracket[p1;p2;p3] = &0`,
  ("@binding:100/desargues.ml:274:4:COLLINEAR_BRACKET:0", {miz|forall p1 p2 p3. COLLINEAR {p1, p2, p3} <=> bracket [p1; p2; p3] = &0
proof
  let p1 p2 p3 be point;
  COLLINEAR {p1, p2, p3} ==> bracket [p1; p2; p3] = &0 [forward]
  proof
    forall l.
        ~(homol l = vec 0) /\ l = projl (homol l)
        ==> orthogonal (homop p1) (homol l) /\
            orthogonal (homop p2) (homol l) /\
            orthogonal (homop p3) (homol l)
        ==> det (vector [homop p1; homop p2; homop p3]) = &0 [sufficient3]
    proof
      let l be line;
      ~(homol l = vec 0)
      ==> orthogonal (homop p1) (homol l) /\
          orthogonal (homop p2) (homol l) /\
          orthogonal (homop p3) (homol l)
      ==> det (vector [homop p1; homop p2; homop p3]) = &0 [sufficient4] by (REWRITE_TAC
        [DET_3;
        orthogonal;
        DOT_3;
        VECTOR_3;
        CART_EQ;
        DIMINDEX_3;
        FORALL_3;
        VEC_COMPONENT] THEN CONV_TAC REAL_RING);
    qed by DISCH_THEN ((o) MP_TAC CONJUNCT1), sufficient4;
    (forall l. ~(homol l = vec 0) /\ l = projl (homol l))
    ==> (forall l.
             orthogonal (homop p1) (homol l) /\
             orthogonal (homop p2) (homol l) /\
             orthogonal (homop p3) (homol l)
             ==> det (vector [homop p1; homop p2; homop p3]) = &0) [sufficient2] by MATCH_MP_TAC MONO_FORALL, sufficient3;
    forall l.
        orthogonal (homop p1) (homol l) /\
        orthogonal (homop p2) (homol l) /\
        orthogonal (homop p3) (homol l)
        ==> det (vector [homop p1; homop p2; homop p3]) = &0 [sufficient] by MP_TAC homol, sufficient2;
  qed by REWRITE_TAC [COLLINEAR_TRIPLE; bracket; ON_HOMOL; LEFT_IMP_EXISTS_THM], sufficient;
  bracket [p1; p2; p3] = &0 ==> COLLINEAR {p1, p2, p3} [backward]
  proof
    cases;
    suppose p1 = p2 [case_hyp];
    qed by ASM_REWRITE_TAC [INSERT_AC; COLLINEAR_PAIR], case_hyp;
    suppose ~(p1 = p2) [case_hyp2];
      ~(homop p1 cross homop p2 = vec 0)
      ==> det (vector [homop p1; homop p2; homop p3]) = &0
      ==> (exists l.
               orthogonal (homop p1) (homol l) /\
               orthogonal (homop p2) (homol l) /\
               orthogonal (homop p3) (homol l)) [sufficient6]
      proof
        assume ~(homop p1 cross homop p2 = vec 0) [hyp];
        assume det (vector [homop p1; homop p2; homop p3]) = &0 [hyp2];
        take mk_line ((||) (mk_dir (homop p1 cross homop p2)));
        exists x.
            x cross homol (mk_line ((||) (mk_dir (homop p1 cross homop p2)))) =
            vec 0 /\
            ~(x = vec 0) /\
            orthogonal (homop p1) x /\
            orthogonal (homop p2) x /\
            orthogonal (homop p3) x [sufficient7]
        proof
          take homop p1 cross homop p2;
          (homop p1 cross homop p2) cross
          homol (mk_line ((||) (mk_dir (homop p1 cross homop p2)))) =
          vec 0 /\
          homop p1 dot (homop p2 cross homop p3) = &0 [sufficient12] by (ASM_REWRITE_TAC [DOT_CROSS_DET] THEN REWRITE_TAC [GSYM projl; GSYM parallel; PARALLEL_PROJL_HOMOL]), hyp, hyp2;
          (homop p1 cross homop p2) cross
          homol (mk_line ((||) (mk_dir (homop p1 cross homop p2)))) =
          vec 0 /\
          (homop p2 cross homop p3) dot homop p1 = &0 [sufficient11] by ONCE_REWRITE_TAC [DOT_SYM], sufficient12;
          (homop p1 cross homop p2) cross
          homol (mk_line ((||) (mk_dir (homop p1 cross homop p2)))) =
          vec 0 /\
          (homop p1 cross homop p2) dot homop p3 = &0 [sufficient10] by ONCE_REWRITE_TAC [CROSS_TRIPLE], sufficient11;
          (homop p1 cross homop p2) cross
          homol (mk_line ((||) (mk_dir (homop p1 cross homop p2)))) =
          vec 0 /\
          homop p3 dot (homop p1 cross homop p2) = &0 [sufficient9] by ONCE_REWRITE_TAC [DOT_SYM], sufficient10;
          (homop p1 cross homop p2) cross
          homol (mk_line ((||) (mk_dir (homop p1 cross homop p2)))) =
          vec 0 /\
          orthogonal (homop p3) (homop p1 cross homop p2) [sufficient8] by REWRITE_TAC [orthogonal], sufficient9;
        qed by ASM_REWRITE_TAC [ORTHOGONAL_CROSS], hyp, hyp2, sufficient8;
      qed by exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"!a b c x y.\\n          x cross y = vec 0 /\\\\ ~(x = vec 0) /\\\\\\n          orthogonal a x /\\\\ orthogonal b x /\\\\ orthogonal c x\\n          ==> orthogonal a y /\\\\ orthogonal b y /\\\\ orthogonal c y\"),\n      (then_ (REWRITE_TAC [orthogonal]) VEC3_TAC)) in\nMATCH_MP_TAC lemma", hyp, hyp2, sufficient7;
      ~(p1 = p2) ==> bracket [p1; p2; p3] = &0 ==> COLLINEAR {p1, p2, p3} [sufficient5] by REWRITE_TAC [parallel; COLLINEAR_TRIPLE; bracket; EQ_HOMOP; ON_HOMOL], sufficient6;
    qed by MATCH_MP_TAC, sufficient5, case_hyp2;
  end;
qed by EQ_TAC, forward, backward;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Rather crude shuffling of bracket triple into canonical order.            *)
(* ------------------------------------------------------------------------- *)

let BRACKET_SWAP,BRACKET_SHUFFLE = ((Miz3_inline.theorem "@binding:100/desargues.ml:306:4:BRACKET_SWAP:0" {miz|parameter x z y be point;
(bracket:(point)list->real) [(x:point); (y:point); (z:point)] =
(real_neg:real->real)
((bracket:(point)list->real) [(x:point); (z:point); (y:point)]) [1]
proof
  (real_add:real->real->real)
  ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$1)
  ((real_mul:real->real->real) ((homop:point->real^3) (y:point)$2)
  ((homop:point->real^3) (z:point)$3)))
  ((real_add:real->real->real)
   ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$2)
   ((real_mul:real->real->real) ((homop:point->real^3) (y:point)$3)
   ((homop:point->real^3) (z:point)$1)))
  ((real_sub:real->real->real)
   ((real_sub:real->real->real)
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$3)
     ((real_mul:real->real->real) ((homop:point->real^3) (y:point)$1)
     ((homop:point->real^3) (z:point)$2)))
    ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$1)
    ((real_mul:real->real->real) ((homop:point->real^3) (y:point)$3)
    ((homop:point->real^3) (z:point)$2))))
   ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$2)
   ((real_mul:real->real->real) ((homop:point->real^3) (y:point)$1)
   ((homop:point->real^3) (z:point)$3))))
  ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$3)
  ((real_mul:real->real->real) ((homop:point->real^3) (y:point)$2)
  ((homop:point->real^3) (z:point)$1))))) =
  (real_neg:real->real)
  ((real_add:real->real->real)
   ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$1)
   ((real_mul:real->real->real) ((homop:point->real^3) (z:point)$2)
   ((homop:point->real^3) (y:point)$3)))
  ((real_add:real->real->real)
   ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$2)
   ((real_mul:real->real->real) ((homop:point->real^3) (z:point)$3)
   ((homop:point->real^3) (y:point)$1)))
  ((real_sub:real->real->real)
   ((real_sub:real->real->real)
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$3)
     ((real_mul:real->real->real) ((homop:point->real^3) (z:point)$1)
     ((homop:point->real^3) (y:point)$2)))
    ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$1)
    ((real_mul:real->real->real) ((homop:point->real^3) (z:point)$3)
    ((homop:point->real^3) (y:point)$2))))
   ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$2)
   ((real_mul:real->real->real) ((homop:point->real^3) (z:point)$1)
   ((homop:point->real^3) (y:point)$3))))
  ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$3)
  ((real_mul:real->real->real) ((homop:point->real^3) (z:point)$2)
  ((homop:point->real^3) (y:point)$1)))))) /\
  (real_add:real->real->real)
  ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$1)
  ((real_mul:real->real->real) ((homop:point->real^3) (y:point)$2)
  ((homop:point->real^3) (z:point)$3)))
  ((real_add:real->real->real)
   ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$2)
   ((real_mul:real->real->real) ((homop:point->real^3) (y:point)$3)
   ((homop:point->real^3) (z:point)$1)))
  ((real_sub:real->real->real)
   ((real_sub:real->real->real)
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$3)
     ((real_mul:real->real->real) ((homop:point->real^3) (y:point)$1)
     ((homop:point->real^3) (z:point)$2)))
    ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$1)
    ((real_mul:real->real->real) ((homop:point->real^3) (y:point)$3)
    ((homop:point->real^3) (z:point)$2))))
   ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$2)
   ((real_mul:real->real->real) ((homop:point->real^3) (y:point)$1)
   ((homop:point->real^3) (z:point)$3))))
  ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$3)
  ((real_mul:real->real->real) ((homop:point->real^3) (y:point)$2)
  ((homop:point->real^3) (z:point)$1))))) =
  (real_add:real->real->real)
  ((real_mul:real->real->real) ((homop:point->real^3) (y:point)$1)
  ((real_mul:real->real->real) ((homop:point->real^3) (z:point)$2)
  ((homop:point->real^3) (x:point)$3)))
  ((real_add:real->real->real)
   ((real_mul:real->real->real) ((homop:point->real^3) (y:point)$2)
   ((real_mul:real->real->real) ((homop:point->real^3) (z:point)$3)
   ((homop:point->real^3) (x:point)$1)))
  ((real_sub:real->real->real)
   ((real_sub:real->real->real)
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((homop:point->real^3) (y:point)$3)
     ((real_mul:real->real->real) ((homop:point->real^3) (z:point)$1)
     ((homop:point->real^3) (x:point)$2)))
    ((real_mul:real->real->real) ((homop:point->real^3) (y:point)$1)
    ((real_mul:real->real->real) ((homop:point->real^3) (z:point)$3)
    ((homop:point->real^3) (x:point)$2))))
   ((real_mul:real->real->real) ((homop:point->real^3) (y:point)$2)
   ((real_mul:real->real->real) ((homop:point->real^3) (z:point)$1)
   ((homop:point->real^3) (x:point)$3))))
  ((real_mul:real->real->real) ((homop:point->real^3) (y:point)$3)
  ((real_mul:real->real->real) ((homop:point->real^3) (z:point)$2)
  ((homop:point->real^3) (x:point)$1))))) /\
  (real_add:real->real->real)
  ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$1)
  ((real_mul:real->real->real) ((homop:point->real^3) (y:point)$2)
  ((homop:point->real^3) (z:point)$3)))
  ((real_add:real->real->real)
   ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$2)
   ((real_mul:real->real->real) ((homop:point->real^3) (y:point)$3)
   ((homop:point->real^3) (z:point)$1)))
  ((real_sub:real->real->real)
   ((real_sub:real->real->real)
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$3)
     ((real_mul:real->real->real) ((homop:point->real^3) (y:point)$1)
     ((homop:point->real^3) (z:point)$2)))
    ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$1)
    ((real_mul:real->real->real) ((homop:point->real^3) (y:point)$3)
    ((homop:point->real^3) (z:point)$2))))
   ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$2)
   ((real_mul:real->real->real) ((homop:point->real^3) (y:point)$1)
   ((homop:point->real^3) (z:point)$3))))
  ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$3)
  ((real_mul:real->real->real) ((homop:point->real^3) (y:point)$2)
  ((homop:point->real^3) (z:point)$1))))) =
  (real_add:real->real->real)
  ((real_mul:real->real->real) ((homop:point->real^3) (z:point)$1)
  ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$2)
  ((homop:point->real^3) (y:point)$3)))
  ((real_add:real->real->real)
   ((real_mul:real->real->real) ((homop:point->real^3) (z:point)$2)
   ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$3)
   ((homop:point->real^3) (y:point)$1)))
  ((real_sub:real->real->real)
   ((real_sub:real->real->real)
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((homop:point->real^3) (z:point)$3)
     ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$1)
     ((homop:point->real^3) (y:point)$2)))
    ((real_mul:real->real->real) ((homop:point->real^3) (z:point)$1)
    ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$3)
    ((homop:point->real^3) (y:point)$2))))
   ((real_mul:real->real->real) ((homop:point->real^3) (z:point)$2)
   ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$1)
   ((homop:point->real^3) (y:point)$3))))
  ((real_mul:real->real->real) ((homop:point->real^3) (z:point)$3)
  ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$2)
  ((homop:point->real^3) (y:point)$1))))) [2] by CONV_TAC REAL_RING;
  (bracket:(point)list->real) [(x:point); (y:point); (z:point)] =
  (real_neg:real->real)
  ((bracket:(point)list->real) [(x:point); (z:point); (y:point)]) /\
  (bracket:(point)list->real) [(x:point); (y:point); (z:point)] =
  (bracket:(point)list->real) [(y:point); (z:point); (x:point)] /\
  (bracket:(point)list->real) [(x:point); (y:point); (z:point)] =
  (bracket:(point)list->real) [(z:point); (x:point); (y:point)] [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [bracket; DET_3; VECTOR_3]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "bracket[x;y;z] = --bracket[x;z;y] /\\\n   bracket[x;y;z] = bracket[y;z;x] /\\\n   bracket[x;y;z] = bracket[z;x;y]") (ACCEPT_TAC o CONJUNCT1)),3;
|miz}),(Miz3_inline.theorem "@binding:100/desargues.ml:306:17:BRACKET_SHUFFLE:0" {miz|parameter z x y be point;
(bracket:(point)list->real) [(x:point); (y:point); (z:point)] =
(bracket:(point)list->real) [(y:point); (z:point); (x:point)] /\
(bracket:(point)list->real) [(x:point); (y:point); (z:point)] =
(bracket:(point)list->real) [(z:point); (x:point); (y:point)] [1]
proof
  (real_add:real->real->real)
  ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$1)
  ((real_mul:real->real->real) ((homop:point->real^3) (y:point)$2)
  ((homop:point->real^3) (z:point)$3)))
  ((real_add:real->real->real)
   ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$2)
   ((real_mul:real->real->real) ((homop:point->real^3) (y:point)$3)
   ((homop:point->real^3) (z:point)$1)))
  ((real_sub:real->real->real)
   ((real_sub:real->real->real)
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$3)
     ((real_mul:real->real->real) ((homop:point->real^3) (y:point)$1)
     ((homop:point->real^3) (z:point)$2)))
    ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$1)
    ((real_mul:real->real->real) ((homop:point->real^3) (y:point)$3)
    ((homop:point->real^3) (z:point)$2))))
   ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$2)
   ((real_mul:real->real->real) ((homop:point->real^3) (y:point)$1)
   ((homop:point->real^3) (z:point)$3))))
  ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$3)
  ((real_mul:real->real->real) ((homop:point->real^3) (y:point)$2)
  ((homop:point->real^3) (z:point)$1))))) =
  (real_neg:real->real)
  ((real_add:real->real->real)
   ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$1)
   ((real_mul:real->real->real) ((homop:point->real^3) (z:point)$2)
   ((homop:point->real^3) (y:point)$3)))
  ((real_add:real->real->real)
   ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$2)
   ((real_mul:real->real->real) ((homop:point->real^3) (z:point)$3)
   ((homop:point->real^3) (y:point)$1)))
  ((real_sub:real->real->real)
   ((real_sub:real->real->real)
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$3)
     ((real_mul:real->real->real) ((homop:point->real^3) (z:point)$1)
     ((homop:point->real^3) (y:point)$2)))
    ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$1)
    ((real_mul:real->real->real) ((homop:point->real^3) (z:point)$3)
    ((homop:point->real^3) (y:point)$2))))
   ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$2)
   ((real_mul:real->real->real) ((homop:point->real^3) (z:point)$1)
   ((homop:point->real^3) (y:point)$3))))
  ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$3)
  ((real_mul:real->real->real) ((homop:point->real^3) (z:point)$2)
  ((homop:point->real^3) (y:point)$1)))))) /\
  (real_add:real->real->real)
  ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$1)
  ((real_mul:real->real->real) ((homop:point->real^3) (y:point)$2)
  ((homop:point->real^3) (z:point)$3)))
  ((real_add:real->real->real)
   ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$2)
   ((real_mul:real->real->real) ((homop:point->real^3) (y:point)$3)
   ((homop:point->real^3) (z:point)$1)))
  ((real_sub:real->real->real)
   ((real_sub:real->real->real)
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$3)
     ((real_mul:real->real->real) ((homop:point->real^3) (y:point)$1)
     ((homop:point->real^3) (z:point)$2)))
    ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$1)
    ((real_mul:real->real->real) ((homop:point->real^3) (y:point)$3)
    ((homop:point->real^3) (z:point)$2))))
   ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$2)
   ((real_mul:real->real->real) ((homop:point->real^3) (y:point)$1)
   ((homop:point->real^3) (z:point)$3))))
  ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$3)
  ((real_mul:real->real->real) ((homop:point->real^3) (y:point)$2)
  ((homop:point->real^3) (z:point)$1))))) =
  (real_add:real->real->real)
  ((real_mul:real->real->real) ((homop:point->real^3) (y:point)$1)
  ((real_mul:real->real->real) ((homop:point->real^3) (z:point)$2)
  ((homop:point->real^3) (x:point)$3)))
  ((real_add:real->real->real)
   ((real_mul:real->real->real) ((homop:point->real^3) (y:point)$2)
   ((real_mul:real->real->real) ((homop:point->real^3) (z:point)$3)
   ((homop:point->real^3) (x:point)$1)))
  ((real_sub:real->real->real)
   ((real_sub:real->real->real)
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((homop:point->real^3) (y:point)$3)
     ((real_mul:real->real->real) ((homop:point->real^3) (z:point)$1)
     ((homop:point->real^3) (x:point)$2)))
    ((real_mul:real->real->real) ((homop:point->real^3) (y:point)$1)
    ((real_mul:real->real->real) ((homop:point->real^3) (z:point)$3)
    ((homop:point->real^3) (x:point)$2))))
   ((real_mul:real->real->real) ((homop:point->real^3) (y:point)$2)
   ((real_mul:real->real->real) ((homop:point->real^3) (z:point)$1)
   ((homop:point->real^3) (x:point)$3))))
  ((real_mul:real->real->real) ((homop:point->real^3) (y:point)$3)
  ((real_mul:real->real->real) ((homop:point->real^3) (z:point)$2)
  ((homop:point->real^3) (x:point)$1))))) /\
  (real_add:real->real->real)
  ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$1)
  ((real_mul:real->real->real) ((homop:point->real^3) (y:point)$2)
  ((homop:point->real^3) (z:point)$3)))
  ((real_add:real->real->real)
   ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$2)
   ((real_mul:real->real->real) ((homop:point->real^3) (y:point)$3)
   ((homop:point->real^3) (z:point)$1)))
  ((real_sub:real->real->real)
   ((real_sub:real->real->real)
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$3)
     ((real_mul:real->real->real) ((homop:point->real^3) (y:point)$1)
     ((homop:point->real^3) (z:point)$2)))
    ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$1)
    ((real_mul:real->real->real) ((homop:point->real^3) (y:point)$3)
    ((homop:point->real^3) (z:point)$2))))
   ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$2)
   ((real_mul:real->real->real) ((homop:point->real^3) (y:point)$1)
   ((homop:point->real^3) (z:point)$3))))
  ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$3)
  ((real_mul:real->real->real) ((homop:point->real^3) (y:point)$2)
  ((homop:point->real^3) (z:point)$1))))) =
  (real_add:real->real->real)
  ((real_mul:real->real->real) ((homop:point->real^3) (z:point)$1)
  ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$2)
  ((homop:point->real^3) (y:point)$3)))
  ((real_add:real->real->real)
   ((real_mul:real->real->real) ((homop:point->real^3) (z:point)$2)
   ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$3)
   ((homop:point->real^3) (y:point)$1)))
  ((real_sub:real->real->real)
   ((real_sub:real->real->real)
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((homop:point->real^3) (z:point)$3)
     ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$1)
     ((homop:point->real^3) (y:point)$2)))
    ((real_mul:real->real->real) ((homop:point->real^3) (z:point)$1)
    ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$3)
    ((homop:point->real^3) (y:point)$2))))
   ((real_mul:real->real->real) ((homop:point->real^3) (z:point)$2)
   ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$1)
   ((homop:point->real^3) (y:point)$3))))
  ((real_mul:real->real->real) ((homop:point->real^3) (z:point)$3)
  ((real_mul:real->real->real) ((homop:point->real^3) (x:point)$2)
  ((homop:point->real^3) (y:point)$1))))) [2] by CONV_TAC REAL_RING;
  (bracket:(point)list->real) [(x:point); (y:point); (z:point)] =
  (real_neg:real->real)
  ((bracket:(point)list->real) [(x:point); (z:point); (y:point)]) /\
  (bracket:(point)list->real) [(x:point); (y:point); (z:point)] =
  (bracket:(point)list->real) [(y:point); (z:point); (x:point)] /\
  (bracket:(point)list->real) [(x:point); (y:point); (z:point)] =
  (bracket:(point)list->real) [(z:point); (x:point); (y:point)] [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [bracket; DET_3; VECTOR_3]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "bracket[x;y;z] = --bracket[x;z;y] /\\\n   bracket[x;y;z] = bracket[y;z;x] /\\\n   bracket[x;y;z] = bracket[z;x;y]") (ACCEPT_TAC o CONJUNCT2)),3;
|miz}));;

let BRACKET_SWAP_CONV =
  let conv = GEN_REWRITE_CONV I [BRACKET_SWAP] in
  fun tm -> let th = conv tm in
            let tm' = rand(rand(concl th)) in
            if term_order tm tm' then th else failwith "BRACKET_SWAP_CONV";;

(* ------------------------------------------------------------------------- *)
(* Direct proof following Richter-Gebert's "Meditations on Ceva's Theorem",  *)
(* except for a change of variable names. The degenerate conditions here are *)
(* just those that naturally get used in the proof.                          *)
(* ------------------------------------------------------------------------- *)

let DESARGUES_DIRECT = Miz3_inline.prove
 (`~COLLINEAR {A',B,S} /\
   ~COLLINEAR {A,P,C} /\
   ~COLLINEAR {A,P,R} /\
   ~COLLINEAR {A,C,B} /\
   ~COLLINEAR {A,B,R} /\
   ~COLLINEAR {C',P,A'} /\
   ~COLLINEAR {C',P,B} /\
   ~COLLINEAR {C',P,B'} /\
   ~COLLINEAR {C',A',S} /\
   ~COLLINEAR {C',A',B'} /\
   ~COLLINEAR {P,C,A'} /\
   ~COLLINEAR {P,C,B} /\
   ~COLLINEAR {P,A',R} /\
   ~COLLINEAR {P,B,Q} /\
   ~COLLINEAR {P,Q,B'} /\
   ~COLLINEAR {C,B,S} /\
   ~COLLINEAR {A',Q,B'}
   ==> COLLINEAR {P,A',A} /\
       COLLINEAR {P,B,B'} /\
       COLLINEAR {P,C',C} /\
       COLLINEAR {B,C,Q} /\
       COLLINEAR {B',C',Q} /\
       COLLINEAR {A,R,C} /\
       COLLINEAR {A',C',R} /\
       COLLINEAR {B,S,A} /\
       COLLINEAR {A',S,B'}
       ==> COLLINEAR {Q,S,R}`,
  ("@binding:100/desargues.ml:324:4:DESARGUES_DIRECT:0", {miz|parameter P C C' B A A' B' Q S R be point;
~COLLINEAR {A', B, S} /\
~COLLINEAR {A, P, C} /\
~COLLINEAR {A, P, R} /\
~COLLINEAR {A, C, B} /\
~COLLINEAR {A, B, R} /\
~COLLINEAR {C', P, A'} /\
~COLLINEAR {C', P, B} /\
~COLLINEAR {C', P, B'} /\
~COLLINEAR {C', A', S} /\
~COLLINEAR {C', A', B'} /\
~COLLINEAR {P, C, A'} /\
~COLLINEAR {P, C, B} /\
~COLLINEAR {P, A', R} /\
~COLLINEAR {P, B, Q} /\
~COLLINEAR {P, Q, B'} /\
~COLLINEAR {C, B, S} /\
~COLLINEAR {A', Q, B'}
==> COLLINEAR {P, A', A} /\
    COLLINEAR {P, B, B'} /\
    COLLINEAR {P, C', C} /\
    COLLINEAR {B, C, Q} /\
    COLLINEAR {B', C', Q} /\
    COLLINEAR {A, R, C} /\
    COLLINEAR {A', C', R} /\
    COLLINEAR {B, S, A} /\
    COLLINEAR {A', S, B'}
==> COLLINEAR {Q, S, R}
proof
  ~(bracket [A'; B; S] = &0) /\
  ~(bracket [A; P; C] = &0) /\
  ~(bracket [A; P; R] = &0) /\
  ~(bracket [A; C; B] = &0) /\
  ~(bracket [A; B; R] = &0) /\
  ~(bracket [C'; P; A'] = &0) /\
  ~(bracket [C'; P; B] = &0) /\
  ~(bracket [C'; P; B'] = &0) /\
  ~(bracket [C'; A'; S] = &0) /\
  ~(bracket [C'; A'; B'] = &0) /\
  ~(bracket [P; C; A'] = &0) /\
  ~(bracket [P; C; B] = &0) /\
  ~(bracket [P; A'; R] = &0) /\
  ~(bracket [P; B; Q] = &0) /\
  ~(bracket [P; Q; B'] = &0) /\
  ~(bracket [C; B; S] = &0) /\
  ~(bracket [A'; Q; B'] = &0)
  ==> bracket [P; A'; A] = &0 /\
      bracket [P; B; B'] = &0 /\
      bracket [P; C'; C] = &0 /\
      bracket [B; C; Q] = &0 /\
      bracket [B'; C'; Q] = &0 /\
      bracket [A; R; C] = &0 /\
      bracket [A'; C'; R] = &0 /\
      bracket [B; S; A] = &0 /\
      bracket [A'; S; B'] = &0
  ==> bracket [Q; S; R] = &0 [sufficient]
  proof
    assume ~(bracket [A'; B; S] = &0) /\
    ~(bracket [A; P; C] = &0) /\
    ~(bracket [A; P; R] = &0) /\
    ~(bracket [A; C; B] = &0) /\
    ~(bracket [A; B; R] = &0) /\
    ~(bracket [C'; P; A'] = &0) /\
    ~(bracket [C'; P; B] = &0) /\
    ~(bracket [C'; P; B'] = &0) /\
    ~(bracket [C'; A'; S] = &0) /\
    ~(bracket [C'; A'; B'] = &0) /\
    ~(bracket [P; C; A'] = &0) /\
    ~(bracket [P; C; B] = &0) /\
    ~(bracket [P; A'; R] = &0) /\
    ~(bracket [P; B; Q] = &0) /\
    ~(bracket [P; Q; B'] = &0) /\
    ~(bracket [C; B; S] = &0) /\
    ~(bracket [A'; Q; B'] = &0) [hyp];
    (bracket [P; A'; A] = &0
     ==> bracket [P; A'; R] * bracket [P; A; C] =
         bracket [P; A'; C] * bracket [P; A; R]) /\
    (bracket [P; B; B'] = &0
     ==> bracket [P; B; Q] * bracket [P; B'; C'] =
         bracket [P; B; C'] * bracket [P; B'; Q]) /\
    (bracket [P; C'; C] = &0
     ==> bracket [P; C'; B] * bracket [P; C; A'] =
         bracket [P; C'; A'] * bracket [P; C; B]) /\
    (bracket [B; C; Q] = &0
     ==> bracket [B; C; P] * bracket [B; Q; S] =
         bracket [B; C; S] * bracket [B; Q; P]) /\
    (bracket [B'; C'; Q] = &0
     ==> bracket [B'; C'; A'] * bracket [B'; Q; P] =
         bracket [B'; C'; P] * bracket [B'; Q; A']) /\
    (bracket [A; R; C] = &0
     ==> bracket [A; R; P] * bracket [A; C; B] =
         bracket [A; R; B] * bracket [A; C; P]) /\
    (bracket [A'; C'; R] = &0
     ==> bracket [A'; C'; P] * bracket [A'; R; S] =
         bracket [A'; C'; S] * bracket [A'; R; P]) /\
    (bracket [B; S; A] = &0
     ==> bracket [B; S; C] * bracket [B; A; R] =
         bracket [B; S; R] * bracket [B; A; C]) /\
    (bracket [A'; S; B'] = &0
     ==> bracket [A'; S; C'] * bracket [A'; B'; Q] =
         bracket [A'; S; Q] * bracket [A'; B'; C']) [first] by (REWRITE_TAC [bracket; DET_3; VECTOR_3] THEN CONV_TAC REAL_RING), hyp;
    (bracket [P; A'; A] = &0
     ==> bracket [P; A'; R] * bracket [P; A; C] =
         bracket [P; A'; C] * bracket [P; A; R]) /\
    (bracket [P; B; B'] = &0
     ==> bracket [P; B; Q] * bracket [P; B'; C'] =
         bracket [P; B; C'] * bracket [P; B'; Q]) /\
    (bracket [P; C'; C] = &0
     ==> bracket [P; C'; B] * bracket [P; C; A'] =
         bracket [P; C'; A'] * bracket [P; C; B]) /\
    (bracket [B; C; Q] = &0
     ==> bracket [B; C; P] * bracket [B; Q; S] =
         bracket [B; C; S] * bracket [B; Q; P]) /\
    (bracket [B'; C'; Q] = &0
     ==> bracket [B'; C'; A'] * bracket [B'; Q; P] =
         bracket [B'; C'; P] * bracket [B'; Q; A']) /\
    (bracket [A; R; C] = &0
     ==> bracket [A; R; P] * bracket [A; C; B] =
         bracket [A; R; B] * bracket [A; C; P]) /\
    (bracket [A'; C'; R] = &0
     ==> bracket [A'; C'; P] * bracket [A'; R; S] =
         bracket [A'; C'; S] * bracket [A'; R; P]) /\
    (bracket [B; S; A] = &0
     ==> bracket [B; S; C] * bracket [B; A; R] =
         bracket [B; S; R] * bracket [B; A; C]) /\
    (bracket [A'; S; B'] = &0
     ==> bracket [A'; S; C'] * bracket [A'; B'; Q] =
         bracket [A'; S; Q] * bracket [A'; B'; C'])
    ==> bracket [P; A'; A] = &0 /\
        bracket [P; B; B'] = &0 /\
        bracket [P; C'; C] = &0 /\
        bracket [B; C; Q] = &0 /\
        bracket [B'; C'; Q] = &0 /\
        bracket [A; R; C] = &0 /\
        bracket [A'; C'; R] = &0 /\
        bracket [B; S; A] = &0 /\
        bracket [A'; S; B'] = &0
    ==> bracket [Q; S; R] = &0 [second]
    proof
      ~(bracket [A'; B; S] = &0) /\
      ~(bracket [A; C; P] = &0) /\
      ~(bracket [A; P; R] = &0) /\
      ~(bracket [A; B; C] = &0) /\
      ~(bracket [A; B; R] = &0) /\
      ~(bracket [A'; C'; P] = &0) /\
      ~(bracket [B; C'; P] = &0) /\
      ~(bracket [B'; C'; P] = &0) /\
      ~(bracket [A'; C'; S] = &0) /\
      ~(bracket [A'; B'; C'] = &0) /\
      ~(bracket [A'; C; P] = &0) /\
      ~(bracket [B; C; P] = &0) /\
      ~(bracket [A'; P; R] = &0) /\
      ~(bracket [B; P; Q] = &0) /\
      ~(bracket [B'; P; Q] = &0) /\
      ~(bracket [B; C; S] = &0) /\
      ~(bracket [A'; B'; Q] = &0)
      ==> bracket [A'; C'; S] *
          bracket [A'; B'; Q] *
          bracket [B; C; S] *
          bracket [A; B; R] *
          bracket [A'; C'; P] *
          bracket [A'; R; S] *
          bracket [A; P; R] *
          bracket [A; B; C] *
          bracket [A'; B'; C'] *
          bracket [B'; P; Q] *
          bracket [B; C; P] *
          bracket [B; Q; S] *
          bracket [B; C'; P] *
          bracket [A'; C; P] *
          bracket [B; P; Q] *
          bracket [B'; C'; P] *
          bracket [A'; P; R] *
          bracket [A; C; P] =
          bracket [A'; Q; S] *
          bracket [A'; B'; C'] *
          bracket [B; R; S] *
          bracket [A; B; C] *
          bracket [A'; C'; S] *
          bracket [A'; P; R] *
          bracket [A; B; R] *
          bracket [A; C; P] *
          bracket [B'; C'; P] *
          bracket [A'; B'; Q] *
          bracket [B; C; S] *
          bracket [B; P; Q] *
          bracket [A'; C'; P] *
          bracket [B; C; P] *
          bracket [B; C'; P] *
          bracket [B'; P; Q] *
          bracket [A'; C; P] *
          bracket [A; P; R]
      ==> bracket [Q; R; S] = &0 [sufficient9]
      proof
        assume ~(bracket [A'; B; S] = &0) /\
        ~(bracket [A; C; P] = &0) /\
        ~(bracket [A; P; R] = &0) /\
        ~(bracket [A; B; C] = &0) /\
        ~(bracket [A; B; R] = &0) /\
        ~(bracket [A'; C'; P] = &0) /\
        ~(bracket [B; C'; P] = &0) /\
        ~(bracket [B'; C'; P] = &0) /\
        ~(bracket [A'; C'; S] = &0) /\
        ~(bracket [A'; B'; C'] = &0) /\
        ~(bracket [A'; C; P] = &0) /\
        ~(bracket [B; C; P] = &0) /\
        ~(bracket [A'; P; R] = &0) /\
        ~(bracket [B; P; Q] = &0) /\
        ~(bracket [B'; P; Q] = &0) /\
        ~(bracket [B; C; S] = &0) /\
        ~(bracket [A'; B'; Q] = &0) [hyp2];
        exists b.
            (bracket [A'; C'; S] *
             bracket [A'; B'; Q] *
             bracket [B; C; S] *
             bracket [A; B; R] *
             bracket [A'; C'; P] *
             bracket [A'; R; S] *
             bracket [A; P; R] *
             bracket [A; B; C] *
             bracket [A'; B'; C'] *
             bracket [B'; P; Q] *
             bracket [B; C; P] *
             bracket [B; Q; S] *
             bracket [B; C'; P] *
             bracket [A'; C; P] *
             bracket [B; P; Q] *
             bracket [B'; C'; P] *
             bracket [A'; P; R] *
             bracket [A; C; P] =
             bracket [A'; Q; S] *
             bracket [A'; B'; C'] *
             bracket [B; R; S] *
             bracket [A; B; C] *
             bracket [A'; C'; S] *
             bracket [A'; P; R] *
             bracket [A; B; R] *
             bracket [A; C; P] *
             bracket [B'; C'; P] *
             bracket [A'; B'; Q] *
             bracket [B; C; S] *
             bracket [B; P; Q] *
             bracket [A'; C'; P] *
             bracket [B; C; P] *
             bracket [B; C'; P] *
             bracket [B'; P; Q] *
             bracket [A'; C; P] *
             bracket [A; P; R]
             ==> b) /\
            (b ==> bracket [Q; R; S] = &0) [sufficient10]
        proof
          take (bracket [B; Q; S] * bracket [A'; R; S] =
          bracket [B; R; S] * bracket [A'; Q; S]);
          thus (bracket [A'; C'; S] *
          bracket [A'; B'; Q] *
          bracket [B; C; S] *
          bracket [A; B; R] *
          bracket [A'; C'; P] *
          bracket [A'; R; S] *
          bracket [A; P; R] *
          bracket [A; B; C] *
          bracket [A'; B'; C'] *
          bracket [B'; P; Q] *
          bracket [B; C; P] *
          bracket [B; Q; S] *
          bracket [B; C'; P] *
          bracket [A'; C; P] *
          bracket [B; P; Q] *
          bracket [B'; C'; P] *
          bracket [A'; P; R] *
          bracket [A; C; P] =
          bracket [A'; Q; S] *
          bracket [A'; B'; C'] *
          bracket [B; R; S] *
          bracket [A; B; C] *
          bracket [A'; C'; S] *
          bracket [A'; P; R] *
          bracket [A; B; R] *
          bracket [A; C; P] *
          bracket [B'; C'; P] *
          bracket [A'; B'; Q] *
          bracket [B; C; S] *
          bracket [B; P; Q] *
          bracket [A'; C'; P] *
          bracket [B; C; P] *
          bracket [B; C'; P] *
          bracket [B'; P; Q] *
          bracket [A'; C; P] *
          bracket [A; P; R]
          ==> bracket [B; Q; S] * bracket [A'; R; S] =
              bracket [B; R; S] * bracket [A'; Q; S])
          proof
            (~(bracket [A'; B; S] = &0) /\
            ~(bracket [A; C; P] = &0) /\
            ~(bracket [A; P; R] = &0) /\
            ~(bracket [A; B; C] = &0) /\
            ~(bracket [A; B; R] = &0) /\
            ~(bracket [A'; C'; P] = &0) /\
            ~(bracket [B; C'; P] = &0) /\
            ~(bracket [B'; C'; P] = &0) /\
            ~(bracket [A'; C'; S] = &0) /\
            ~(bracket [A'; B'; C'] = &0) /\
            ~(bracket [A'; C; P] = &0) /\
            ~(bracket [B; C; P] = &0) /\
            ~(bracket [A'; P; R] = &0) /\
            ~(bracket [B; P; Q] = &0) /\
            ~(bracket [B'; P; Q] = &0) /\
            ~(bracket [B; C; S] = &0) /\
            ~(bracket [A'; B'; Q] = &0)
            ==> bracket [A'; C'; S] *
                bracket [A'; B'; Q] *
                bracket [B; C; S] *
                bracket [A; B; R] *
                bracket [A'; C'; P] *
                bracket [A'; R; S] *
                bracket [A; P; R] *
                bracket [A; B; C] *
                bracket [A'; B'; C'] *
                bracket [B'; P; Q] *
                bracket [B; C; P] *
                bracket [B; Q; S] *
                bracket [B; C'; P] *
                bracket [A'; C; P] *
                bracket [B; P; Q] *
                bracket [B'; C'; P] *
                bracket [A'; P; R] *
                bracket [A; C; P] =
                bracket [A'; Q; S] *
                bracket [A'; B'; C'] *
                bracket [B; R; S] *
                bracket [A; B; C] *
                bracket [A'; C'; S] *
                bracket [A'; P; R] *
                bracket [A; B; R] *
                bracket [A; C; P] *
                bracket [B'; C'; P] *
                bracket [A'; B'; Q] *
                bracket [B; C; S] *
                bracket [B; P; Q] *
                bracket [A'; C'; P] *
                bracket [B; C; P] *
                bracket [B; C'; P] *
                bracket [B'; P; Q] *
                bracket [A'; C; P] *
                bracket [A; P; R]
            ==> bracket [B; Q; S] * bracket [A'; R; S] =
                bracket [B; R; S] * bracket [A'; Q; S]) [sufficient12] by CONV_TAC REAL_RING;
          qed by MATCH_MP_TAC, sufficient12, hyp2;
          thus bracket [B; Q; S] * bracket [A'; R; S] =
          bracket [B; R; S] * bracket [A'; Q; S]
          ==> bracket [Q; R; S] = &0
          proof
            ~(bracket [A'; B; S] = &0)
            ==> bracket [B; Q; S] * bracket [A'; R; S] =
                bracket [B; R; S] * bracket [A'; Q; S]
            ==> bracket [Q; R; S] = &0 [sufficient11] by (REWRITE_TAC [bracket; DET_3; VECTOR_3] THEN CONV_TAC REAL_RING);
          qed by FIRST_X_ASSUM ((o) MP_TAC CONJUNCT1), hyp2, sufficient11;
        end;
      qed by MATCH_MP_TAC (TAUT `!b. (a ==> b) /\ (b ==> c) ==> a ==> c`), sufficient10;
      ~(bracket [A'; B; S] = &0) /\
      ~(--bracket [A; C; P] = &0) /\
      ~(bracket [A; P; R] = &0) /\
      ~(--bracket [A; B; C] = &0) /\
      ~(bracket [A; B; R] = &0) /\
      ~(bracket [A'; C'; P] = &0) /\
      ~(bracket [B; C'; P] = &0) /\
      ~(bracket [B'; C'; P] = &0) /\
      ~(--bracket [A'; C'; S] = &0) /\
      ~(bracket [A'; B'; C'] = &0) /\
      ~(--bracket [A'; C; P] = &0) /\
      ~(--bracket [B; C; P] = &0) /\
      ~(--bracket [A'; P; R] = &0) /\
      ~(--bracket [B; P; Q] = &0) /\
      ~(bracket [B'; P; Q] = &0) /\
      ~(--bracket [B; C; S] = &0) /\
      ~(--bracket [A'; B'; Q] = &0)
      ==> -- -- -- -- -- -- -- -- -- --(bracket [A'; C'; S] *
                                        bracket [A'; B'; Q] *
                                        bracket [B; C; S] *
                                        bracket [A; B; R] *
                                        bracket [A'; C'; P] *
                                        bracket [A'; R; S] *
                                        bracket [A; P; R] *
                                        bracket [A; B; C] *
                                        bracket [A'; B'; C'] *
                                        bracket [B'; P; Q] *
                                        bracket [B; C; P] *
                                        bracket [B; Q; S] *
                                        bracket [B; C'; P] *
                                        bracket [A'; C; P] *
                                        bracket [B; P; Q] *
                                        bracket [B'; C'; P] *
                                        bracket [A'; P; R] *
                                        bracket [A; C; P]) =
          -- -- -- -- -- -- -- -- -- --(bracket [A'; Q; S] *
                                        bracket [A'; B'; C'] *
                                        bracket [B; R; S] *
                                        bracket [A; B; C] *
                                        bracket [A'; C'; S] *
                                        bracket [A'; P; R] *
                                        bracket [A; B; R] *
                                        bracket [A; C; P] *
                                        bracket [B'; C'; P] *
                                        bracket [A'; B'; Q] *
                                        bracket [B; C; S] *
                                        bracket [B; P; Q] *
                                        bracket [A'; C'; P] *
                                        bracket [B; C; P] *
                                        bracket [B; C'; P] *
                                        bracket [B'; P; Q] *
                                        bracket [A'; C; P] *
                                        bracket [A; P; R])
      ==> --bracket [Q; R; S] = &0 [sufficient8] by REWRITE_TAC [REAL_NEG_NEG; REAL_NEG_EQ_0], sufficient9;
      ~(bracket [A'; B; S] = &0) /\
      ~(--bracket [A; C; P] = &0) /\
      ~(bracket [A; P; R] = &0) /\
      ~(--bracket [A; B; C] = &0) /\
      ~(bracket [A; B; R] = &0) /\
      ~(bracket [A'; C'; P] = &0) /\
      ~(bracket [B; C'; P] = &0) /\
      ~(bracket [B'; C'; P] = &0) /\
      ~(--bracket [A'; C'; S] = &0) /\
      ~(bracket [A'; B'; C'] = &0) /\
      ~(--bracket [A'; C; P] = &0) /\
      ~(--bracket [B; C; P] = &0) /\
      ~(--bracket [A'; P; R] = &0) /\
      ~(--bracket [B; P; Q] = &0) /\
      ~(bracket [B'; P; Q] = &0) /\
      ~(--bracket [B; C; S] = &0) /\
      ~(--bracket [A'; B'; Q] = &0)
      ==> ((((((((--bracket [A'; C'; S] * bracket [A'; B'; Q]) *
                 --bracket [B; C; S] *
                 --bracket [A; B; R]) *
                bracket [A'; C'; P] *
                bracket [A'; R; S]) *
               --bracket [A; P; R] *
               --bracket [A; B; C]) *
              bracket [A'; B'; C'] *
              --bracket [B'; P; Q]) *
             bracket [B; C; P] *
             bracket [B; Q; S]) *
            --bracket [B; C'; P] *
            --bracket [A'; C; P]) *
           --bracket [B; P; Q] *
           bracket [B'; C'; P]) *
          --bracket [A'; P; R] *
          bracket [A; C; P] =
          ((((((((--bracket [A'; Q; S] * bracket [A'; B'; C']) *
                 --bracket [B; R; S] *
                 --bracket [A; B; C]) *
                bracket [A'; C'; S] *
                --bracket [A'; P; R]) *
               --bracket [A; B; R] *
               bracket [A; C; P]) *
              bracket [B'; C'; P] *
              bracket [A'; B'; Q]) *
             bracket [B; C; S] *
             --bracket [B; P; Q]) *
            --bracket [A'; C'; P] *
            --bracket [B; C; P]) *
           bracket [B; C'; P] *
           --bracket [B'; P; Q]) *
          bracket [A'; C; P] *
          --bracket [A; P; R]
      ==> --bracket [Q; R; S] = &0 [sufficient7] by REWRITE_TAC [GSYM REAL_MUL_ASSOC; REAL_MUL_LNEG; REAL_MUL_RNEG], sufficient8;
      ~(bracket [A'; B; S] = &0) /\
      ~(bracket [A; P; C] = &0) /\
      ~(bracket [A; P; R] = &0) /\
      ~(bracket [A; C; B] = &0) /\
      ~(bracket [A; B; R] = &0) /\
      ~(bracket [A'; C'; P] = &0) /\
      ~(bracket [B; C'; P] = &0) /\
      ~(bracket [B'; C'; P] = &0) /\
      ~(bracket [A'; S; C'] = &0) /\
      ~(bracket [A'; B'; C'] = &0) /\
      ~(bracket [A'; P; C] = &0) /\
      ~(bracket [B; P; C] = &0) /\
      ~(bracket [A'; R; P] = &0) /\
      ~(bracket [B; Q; P] = &0) /\
      ~(bracket [B'; P; Q] = &0) /\
      ~(bracket [B; S; C] = &0) /\
      ~(bracket [A'; Q; B'] = &0)
      ==> ((((((((bracket [A'; S; C'] * bracket [A'; B'; Q]) *
                 bracket [B; S; C] *
                 bracket [A; R; B]) *
                bracket [A'; C'; P] *
                bracket [A'; R; S]) *
               bracket [A; R; P] *
               bracket [A; C; B]) *
              bracket [A'; B'; C'] *
              bracket [B'; Q; P]) *
             bracket [B; C; P] *
             bracket [B; Q; S]) *
            bracket [B; P; C'] *
            bracket [A'; P; C]) *
           bracket [B; Q; P] *
           bracket [B'; C'; P]) *
          bracket [A'; R; P] *
          bracket [A; C; P] =
          ((((((((bracket [A'; S; Q] * bracket [A'; B'; C']) *
                 bracket [B; S; R] *
                 bracket [A; C; B]) *
                bracket [A'; C'; S] *
                bracket [A'; R; P]) *
               bracket [A; R; B] *
               bracket [A; C; P]) *
              bracket [B'; C'; P] *
              bracket [A'; B'; Q]) *
             bracket [B; C; S] *
             bracket [B; Q; P]) *
            bracket [A'; P; C'] *
            bracket [B; P; C]) *
           bracket [B; C'; P] *
           bracket [B'; Q; P]) *
          bracket [A'; C; P] *
          bracket [A; R; P]
      ==> bracket [Q; S; R] = &0 [sufficient6] by CONV_TAC (ONCE_DEPTH_CONV BRACKET_SWAP_CONV), sufficient7;
      ~(bracket [A'; B; S] = &0) /\
      ~(bracket [A; P; C] = &0) /\
      ~(bracket [A; P; R] = &0) /\
      ~(bracket [A; C; B] = &0) /\
      ~(bracket [A; B; R] = &0) /\
      ~(bracket [C'; P; A'] = &0) /\
      ~(bracket [C'; P; B] = &0) /\
      ~(bracket [C'; P; B'] = &0) /\
      ~(bracket [C'; A'; S] = &0) /\
      ~(bracket [C'; A'; B'] = &0) /\
      ~(bracket [P; C; A'] = &0) /\
      ~(bracket [P; C; B] = &0) /\
      ~(bracket [P; A'; R] = &0) /\
      ~(bracket [P; B; Q] = &0) /\
      ~(bracket [P; Q; B'] = &0) /\
      ~(bracket [C; B; S] = &0) /\
      ~(bracket [A'; Q; B'] = &0)
      ==> ((((((((bracket [A'; S; C'] * bracket [A'; B'; Q]) *
                 bracket [B; S; C] *
                 bracket [B; A; R]) *
                bracket [A'; C'; P] *
                bracket [A'; R; S]) *
               bracket [A; R; P] *
               bracket [A; C; B]) *
              bracket [B'; C'; A'] *
              bracket [B'; Q; P]) *
             bracket [B; C; P] *
             bracket [B; Q; S]) *
            bracket [P; C'; B] *
            bracket [P; C; A']) *
           bracket [P; B; Q] *
           bracket [P; B'; C']) *
          bracket [P; A'; R] *
          bracket [P; A; C] =
          ((((((((bracket [A'; S; Q] * bracket [A'; B'; C']) *
                 bracket [B; S; R] *
                 bracket [B; A; C]) *
                bracket [A'; C'; S] *
                bracket [A'; R; P]) *
               bracket [A; R; B] *
               bracket [A; C; P]) *
              bracket [B'; C'; P] *
              bracket [B'; Q; A']) *
             bracket [B; C; S] *
             bracket [B; Q; P]) *
            bracket [P; C'; A'] *
            bracket [P; C; B]) *
           bracket [P; B; C'] *
           bracket [P; B'; Q]) *
          bracket [P; A'; C] *
          bracket [P; A; R]
      ==> bracket [Q; S; R] = &0 [sufficient5] by REWRITE_TAC [BRACKET_SHUFFLE], sufficient6;
      ((((((((bracket [A'; S; C'] * bracket [A'; B'; Q]) *
             bracket [B; S; C] *
             bracket [B; A; R]) *
            bracket [A'; C'; P] *
            bracket [A'; R; S]) *
           bracket [A; R; P] *
           bracket [A; C; B]) *
          bracket [B'; C'; A'] *
          bracket [B'; Q; P]) *
         bracket [B; C; P] *
         bracket [B; Q; S]) *
        bracket [P; C'; B] *
        bracket [P; C; A']) *
       bracket [P; B; Q] *
       bracket [P; B'; C']) *
      bracket [P; A'; R] *
      bracket [P; A; C] =
      ((((((((bracket [A'; S; Q] * bracket [A'; B'; C']) *
             bracket [B; S; R] *
             bracket [B; A; C]) *
            bracket [A'; C'; S] *
            bracket [A'; R; P]) *
           bracket [A; R; B] *
           bracket [A; C; P]) *
          bracket [B'; C'; P] *
          bracket [B'; Q; A']) *
         bracket [B; C; S] *
         bracket [B; Q; P]) *
        bracket [P; C'; A'] *
        bracket [P; C; B]) *
       bracket [P; B; C'] *
       bracket [P; B'; Q]) *
      bracket [P; A'; C] *
      bracket [P; A; R]
      ==> bracket [Q; S; R] = &0 [sufficient4] by MATCH_MP_TAC, sufficient5, hyp;
      bracket [A'; S; C'] * bracket [A'; B'; Q] =
      bracket [A'; S; Q] * bracket [A'; B'; C']
      ==> bracket [B; S; C] * bracket [B; A; R] =
          bracket [B; S; R] * bracket [B; A; C]
      ==> bracket [A'; C'; P] * bracket [A'; R; S] =
          bracket [A'; C'; S] * bracket [A'; R; P]
      ==> bracket [A; R; P] * bracket [A; C; B] =
          bracket [A; R; B] * bracket [A; C; P]
      ==> bracket [B'; C'; A'] * bracket [B'; Q; P] =
          bracket [B'; C'; P] * bracket [B'; Q; A']
      ==> bracket [B; C; P] * bracket [B; Q; S] =
          bracket [B; C; S] * bracket [B; Q; P]
      ==> bracket [P; C'; B] * bracket [P; C; A'] =
          bracket [P; C'; A'] * bracket [P; C; B]
      ==> bracket [P; B; Q] * bracket [P; B'; C'] =
          bracket [P; B; C'] * bracket [P; B'; Q]
      ==> bracket [P; A'; R] * bracket [P; A; C] =
          bracket [P; A'; C] * bracket [P; A; R]
      ==> bracket [Q; S; R] = &0 [sufficient3] by REPEAT
        (then_ (ONCE_REWRITE_TAC [IMP_IMP])
           (DISCH_THEN
              ((o) MP_TAC
                 (MATCH_MP
                    (REAL_RING
                       `a = b /\ x:real = y ==> a * x = b * y`))))), hyp, sufficient4;
      (bracket [A'; S; B'] = &0
       ==> bracket [A'; S; C'] * bracket [A'; B'; Q] =
           bracket [A'; S; Q] * bracket [A'; B'; C'])
      ==> bracket [A'; S; B'] = &0
      ==> bracket [B; S; C] * bracket [B; A; R] =
          bracket [B; S; R] * bracket [B; A; C]
      ==> bracket [A'; C'; P] * bracket [A'; R; S] =
          bracket [A'; C'; S] * bracket [A'; R; P]
      ==> bracket [A; R; P] * bracket [A; C; B] =
          bracket [A; R; B] * bracket [A; C; P]
      ==> bracket [B'; C'; A'] * bracket [B'; Q; P] =
          bracket [B'; C'; P] * bracket [B'; Q; A']
      ==> bracket [B; C; P] * bracket [B; Q; S] =
          bracket [B; C; S] * bracket [B; Q; P]
      ==> bracket [P; C'; B] * bracket [P; C; A'] =
          bracket [P; C'; A'] * bracket [P; C; B]
      ==> bracket [P; B; Q] * bracket [P; B'; C'] =
          bracket [P; B; C'] * bracket [P; B'; Q]
      ==> bracket [P; A'; R] * bracket [P; A; C] =
          bracket [P; A'; C] * bracket [P; A; R]
      ==> bracket [Q; S; R] = &0 [sufficient2] by DISCH_THEN (fun th -> DISCH_THEN ((o) MP_TAC (MATCH_MP th))), hyp, sufficient3;
    qed by REPEAT
      (MATCH_MP_TAC
         (TAUT
            `(c ==> d ==> b ==> e) ==> ((a ==> b) /\ c ==> a /\ d ==> e)`)), hyp, sufficient2;
  qed by SUBGOAL_THEN
    `(bracket[P;A';A] = &0
       ==> bracket[P;A';R] * bracket[P;A;C] =
           bracket[P;A';C] * bracket[P;A;R]) /\
      (bracket[P;B;B'] = &0
       ==> bracket[P;B;Q] * bracket[P;B';C'] =
           bracket[P;B;C'] * bracket[P;B';Q]) /\
      (bracket[P;C';C] = &0
       ==> bracket[P;C';B] * bracket[P;C;A'] =
           bracket[P;C';A'] * bracket[P;C;B]) /\
      (bracket[B;C;Q] = &0
       ==> bracket[B;C;P] * bracket[B;Q;S] =
           bracket[B;C;S] * bracket[B;Q;P]) /\
      (bracket[B';C';Q] = &0
       ==> bracket[B';C';A'] * bracket[B';Q;P] =
           bracket[B';C';P] * bracket[B';Q;A']) /\
      (bracket[A;R;C] = &0
       ==> bracket[A;R;P] * bracket[A;C;B] =
           bracket[A;R;B] * bracket[A;C;P]) /\
      (bracket[A';C';R] = &0
       ==> bracket[A';C';P] * bracket[A';R;S] =
           bracket[A';C';S] * bracket[A';R;P]) /\
      (bracket[B;S;A] = &0
       ==> bracket[B;S;C] * bracket[B;A;R] =
           bracket[B;S;R] * bracket[B;A;C]) /\
      (bracket[A';S;B'] = &0
       ==> bracket[A';S;C'] * bracket[A';B';Q] =
           bracket[A';S;Q] * bracket[A';B';C'])`
    MP_TAC, hyp, first, second;
qed by REWRITE_TAC [COLLINEAR_BRACKET], sufficient;
|miz}));;

(* ========================================================================= *)
(* Pascal's hexagon theorem for projective and affine planes.                *)
(* ========================================================================= *)

needs "Multivariate/cross.ml";;

(* ------------------------------------------------------------------------- *)
(* A lemma we want to justify some of the axioms.                            *)
(* ------------------------------------------------------------------------- *)

let NORMAL_EXISTS = Miz3_inline.prove
 (`!u v:real^3. ?w. ~(w = vec 0) /\ orthogonal u w /\ orthogonal v w`,
  ("@binding:100/pascal.ml:11:4:NORMAL_EXISTS:0", {miz|!(u:real^3) v. (exists w. ~(w = vec 0) /\ orthogonal u w /\ orthogonal v w)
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
  ("@binding:100/pascal.ml:37:4:DIRECTION_CLAUSES:0", {miz|parameter P be real^3->bool;
((forall x. P (dest_dir x)) <=> (forall x. ~(x = vec 0) ==> P x)) /\
((exists x. P (dest_dir x)) <=> (exists x. ~(x = vec 0) /\ P x)) by MESON_TAC [direction_tybij];
|miz}));;

let [PARDIR_REFL; PARDIR_SYM; PARDIR_TRANS] = [(Miz3_inline.theorem "@binding:100/pascal.ml:42:5:PARDIR_REFL:0" {miz|!(x:direction). (x:direction) || (x:direction) [1]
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
|miz});(Miz3_inline.theorem "@binding:100/pascal.ml:42:18:PARDIR_SYM:0" {miz|!(x:direction) (y:direction).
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
|miz});(Miz3_inline.theorem "@binding:100/pascal.ml:42:30:PARDIR_TRANS:0" {miz|!(x:direction) (y:direction) (z:direction).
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
  ("@binding:100/pascal.ml:48:4:PARDIR_EQUIV:0", {miz|forall x y. (||) x = (||) y <=> x || y by (REWRITE_TAC [FUN_EQ_THM] THEN MESON_TAC [PARDIR_REFL; PARDIR_SYM; PARDIR_TRANS]);
|miz}));;

let DIRECTION_AXIOM_1 = Miz3_inline.prove
 (`!p p'. ~(p || p') ==> ?l. p _|_ l /\ p' _|_ l /\
                             !l'. p _|_ l' /\ p' _|_ l' ==> l' || l`,
  ("@binding:100/pascal.ml:53:4:DIRECTION_AXIOM_1:0", {miz|!(p:direction) (p':direction).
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
  ("@binding:100/pascal.ml:61:4:DIRECTION_AXIOM_2:0", {miz|forall l l'. exists p. p _|_ l /\ p _|_ l' by (REWRITE_TAC [perpdir; DIRECTION_CLAUSES] THEN MESON_TAC [NORMAL_EXISTS; ORTHOGONAL_SYM]);
|miz}));;

let DIRECTION_AXIOM_3 = Miz3_inline.prove
 (`?p p' p''.
        ~(p || p') /\ ~(p' || p'') /\ ~(p || p'') /\
        ~(?l. p _|_ l /\ p' _|_ l /\ p'' _|_ l)`,
  ("@binding:100/pascal.ml:66:4:DIRECTION_AXIOM_3:0", {miz|exists p p' p''.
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
  ("@binding:100/pascal.ml:75:4:DIRECTION_AXIOM_4_WEAK:0", {miz|forall l. exists p p'. ~(p || p') /\ p _|_ l /\ p' _|_ l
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
  ("@binding:100/pascal.ml:87:4:ORTHOGONAL_COMBINE:0", {miz|!(x:direction) (a:direction) (b:direction).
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
  ("@binding:100/pascal.ml:94:4:DIRECTION_AXIOM_4:0", {miz|!l. (exists p p' p''.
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
  ("@binding:100/pascal.ml:101:4:PERPDIR_WELLDEF:0", {miz|!(x:direction) (y:direction) (x':direction) (y':direction).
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

let LINE_AXIOM_1 = (Miz3_inline.theorem "@binding:100/pascal.ml:112:4:LINE_AXIOM_1:0" {miz|!p p'. (~(p = p')
==> (exists l.
         perpl p l /\
         perpl p' l /\
         (forall l'. perpl p l' /\ perpl p' l' ==> l' = l))) by line_lift_thm DIRECTION_AXIOM_1;
|miz});;
let LINE_AXIOM_2 = (Miz3_inline.theorem "@binding:100/pascal.ml:113:4:LINE_AXIOM_2:0" {miz|forall l l'. exists p. perpl p l /\ perpl p l' by line_lift_thm DIRECTION_AXIOM_2;
|miz});;
let LINE_AXIOM_3 = (Miz3_inline.theorem "@binding:100/pascal.ml:114:4:LINE_AXIOM_3:0" {miz|exists p p' p''.
    ~(p = p') /\
    ~(p' = p'') /\
    ~(p = p'') /\
    ~(exists l. perpl p l /\ perpl p' l /\ perpl p'' l) by line_lift_thm DIRECTION_AXIOM_3;
|miz});;
let LINE_AXIOM_4 = (Miz3_inline.theorem "@binding:100/pascal.ml:115:4:LINE_AXIOM_4:0" {miz|!l. (exists p p' p''.
    ~(p = p') /\
    ~(p' = p'') /\
    ~(p = p'') /\
    perpl p l /\
    perpl p' l /\
    perpl p'' l) by line_lift_thm DIRECTION_AXIOM_4;
|miz});;

let point_tybij = new_type_definition "point" ("mk_point","dest_point")
 (Miz3_inline.prove(`?x:line. T`,("@binding:100/pascal.ml:118:1:__miz3_local_5036:0", {miz|(((?) :(line->bool)->bool) (\(x :line). (T :bool))) by REWRITE_TAC [];
|miz})));;

parse_as_infix("on",(11,"right"));;

let on = new_definition `p on l <=> perpl (dest_point p) l`;;

let POINT_CLAUSES = Miz3_inline.prove
 (`((p = p') <=> (dest_point p = dest_point p')) /\
   ((!p. P (dest_point p)) <=> (!l. P l)) /\
   ((?p. P (dest_point p)) <=> (?l. P l))`,
  ("@binding:100/pascal.ml:124:4:POINT_CLAUSES:0", {miz|parameter p p' be point;
parameter P be line->bool;
(p = p' <=> dest_point p = dest_point p') /\
((forall p. P (dest_point p)) <=> (forall l. P l)) /\
((exists p. P (dest_point p)) <=> (exists l. P l)) by MESON_TAC [point_tybij];
|miz}));;

let POINT_TAC th = REWRITE_TAC[on; POINT_CLAUSES] THEN ACCEPT_TAC th;;

let AXIOM_1 = Miz3_inline.prove
 (`!p p'. ~(p = p') ==> ?l. p on l /\ p' on l /\
          !l'. p on l' /\ p' on l' ==> (l' = l)`,
  ("@binding:100/pascal.ml:132:4:AXIOM_1:0", {miz|!p p'. (~(p = p')
==> (exists l.
         p on l /\
         p' on l /\
         (forall l'. p on l' /\ p' on l' ==> l' = l))) by POINT_TAC LINE_AXIOM_1;
|miz}));;

let AXIOM_2 = Miz3_inline.prove
 (`!l l'. ?p. p on l /\ p on l'`,
  ("@binding:100/pascal.ml:137:4:AXIOM_2:0", {miz|forall l l'. exists p. p on l /\ p on l' by POINT_TAC LINE_AXIOM_2;
|miz}));;

let AXIOM_3 = Miz3_inline.prove
 (`?p p' p''. ~(p = p') /\ ~(p' = p'') /\ ~(p = p'') /\
    ~(?l. p on l /\ p' on l /\ p'' on l)`,
  ("@binding:100/pascal.ml:141:4:AXIOM_3:0", {miz|exists p p' p''.
    ~(p = p') /\
    ~(p' = p'') /\
    ~(p = p'') /\
    ~(exists l. p on l /\ p' on l /\ p'' on l) by POINT_TAC LINE_AXIOM_3;
|miz}));;

let AXIOM_4 = Miz3_inline.prove
 (`!l. ?p p' p''. ~(p = p') /\ ~(p' = p'') /\ ~(p = p'') /\
    p on l /\ p' on l /\ p'' on l`,
  ("@binding:100/pascal.ml:146:4:AXIOM_4:0", {miz|!l. (exists p p' p''.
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
  ("@binding:100/pascal.ml:165:4:PROJL_TOTAL:0", {miz|forall l. exists x. ~(x = vec 0) /\ l = projl x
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
  ("@binding:100/pascal.ml:176:4:PROJP_TOTAL:0", {miz|forall p. exists x. ~(x = vec 0) /\ p = projp x by (REWRITE_TAC [projp] THEN MESON_TAC [PROJL_TOTAL; point_tybij]);
|miz}));;

let homop_def = new_definition
 `homop p = homol(dest_point p)`;;

let homop = Miz3_inline.prove
 (`!p. ~(homop p = vec 0) /\ p = projp(homop p)`,
  ("@binding:100/pascal.ml:183:4:homop:0", {miz|forall p. ~(homop p = vec 0) /\ p = projp (homop p)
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
  ("@binding:100/pascal.ml:196:4:ON_HOMOL:0", {miz|forall p l. p on l <=> orthogonal (homop p) (homol l)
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
  ("@binding:100/pascal.ml:204:4:EQ_HOMOL:0", {miz|forall l l'. l = l' <=> parallel (homol l) (homol l')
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
  ("@binding:100/pascal.ml:213:4:EQ_HOMOP:0", {miz|forall p p'. p = p' <=> parallel (homop p) (homop p') by (REWRITE_TAC [homop_def; GSYM EQ_HOMOL] THEN MESON_TAC [point_tybij]);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A "welldefinedness" result for homogeneous coordinate map.                *)
(* ------------------------------------------------------------------------- *)

let PARALLEL_PROJL_HOMOL = Miz3_inline.prove
 (`!x. parallel x (homol(projl x))`,
  ("@binding:100/pascal.ml:222:4:PARALLEL_PROJL_HOMOL:0", {miz|forall x. parallel x (homol (projl x))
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
  ("@binding:100/pascal.ml:234:4:PARALLEL_PROJP_HOMOP:0", {miz|forall x. parallel x (homop (projp x)) by REWRITE_TAC [homop_def; projp; REWRITE_RULE [] point_tybij; PARALLEL_PROJL_HOMOL];
|miz}));;

let PARALLEL_PROJP_HOMOP_EXPLICIT = Miz3_inline.prove
 (`!x. ~(x = vec 0) ==> ?a. ~(a = &0) /\ homop(projp x) = a % x`,
  ("@binding:100/pascal.ml:239:4:PARALLEL_PROJP_HOMOP_EXPLICIT:0", {miz|forall x.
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
  ("@binding:100/pascal.ml:258:4:COLLINEAR_SINGLETON:0", {miz|forall a. COLLINEAR {a} by (REWRITE_TAC [COLLINEAR; FORALL_IN_INSERT; NOT_IN_EMPTY] THEN MESON_TAC [AXIOM_1; AXIOM_3]);
|miz}));;

let COLLINEAR_PAIR = Miz3_inline.prove
 (`!a b. COLLINEAR{a,b}`,
  ("@binding:100/pascal.ml:263:4:COLLINEAR_PAIR:0", {miz|forall a b. COLLINEAR {a, b}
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
  ("@binding:100/pascal.ml:270:4:COLLINEAR_TRIPLE:0", {miz|forall a b c.
    COLLINEAR {a, b, c} <=> (exists l. a on l /\ b on l /\ c on l) by REWRITE_TAC [COLLINEAR; FORALL_IN_INSERT; NOT_IN_EMPTY];
|miz}));;

let COLLINEAR_BRACKET = Miz3_inline.prove
 (`!p1 p2 p3. COLLINEAR {p1,p2,p3} <=> bracket[p1;p2;p3] = &0`,
  ("@binding:100/pascal.ml:274:4:COLLINEAR_BRACKET:0", {miz|forall p1 p2 p3. COLLINEAR {p1, p2, p3} <=> bracket [p1; p2; p3] = &0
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
(* Conics and bracket condition for 6 points to be on a conic.               *)
(* ------------------------------------------------------------------------- *)

let homogeneous_conic = new_definition
 `homogeneous_conic con <=>
    ?a b c d e f.
       ~(a = &0 /\ b = &0 /\ c = &0 /\ d = &0 /\ e = &0 /\ f = &0) /\
       con = {x:real^3 | a * x$1 pow 2 + b * x$2 pow 2 + c * x$3 pow 2 +
                         d * x$1 * x$2 + e * x$1 * x$3 + f * x$2 * x$3 = &0}`;;

let projective_conic = new_definition
 `projective_conic con <=>
        ?c. homogeneous_conic c /\ con = {p | (homop p) IN c}`;;

let HOMOGENEOUS_CONIC_BRACKET = Miz3_inline.prove
 (`!con x1 x2 x3 x4 x5 x6.
        homogeneous_conic con /\
        x1 IN con /\ x2 IN con /\ x3 IN con /\
        x4 IN con /\ x5 IN con /\ x6 IN con
        ==> det(vector[x6;x1;x4]) * det(vector[x6;x2;x3]) *
            det(vector[x5;x1;x3]) * det(vector[x5;x2;x4]) =
            det(vector[x6;x1;x3]) * det(vector[x6;x2;x4]) *
            det(vector[x5;x1;x4]) * det(vector[x5;x2;x3])`,
  ("@binding:100/pascal.ml:317:4:HOMOGENEOUS_CONIC_BRACKET:0", {miz|!con x1 x2 x3 x4 x5 x6.
        homogeneous_conic con /\
        x1 IN con /\ x2 IN con /\ x3 IN con /\
        x4 IN con /\ x5 IN con /\ x6 IN con
        ==> det(vector[x6;x1;x4]) * det(vector[x6;x2;x3]) *
            det(vector[x5;x1;x3]) * det(vector[x5;x2;x4]) =
            det(vector[x6;x1;x3]) * det(vector[x6;x2;x4]) *
            det(vector[x5;x1;x4]) * det(vector[x5;x2;x3]) by exec_tactic "REPEAT GEN_TAC THEN REWRITE_TAC[homogeneous_conic; EXTENSION] THEN\n  ONCE_REWRITE_TAC[IMP_CONJ] THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN\n  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN\n  ASM_REWRITE_TAC[IN_ELIM_THM; DET_3; VECTOR_3] THEN\n  CONV_TAC REAL_RING";
|miz}));;

let PROJECTIVE_CONIC_BRACKET = Miz3_inline.prove
 (`!con p1 p2 p3 p4 p5 p6.
        projective_conic con /\
        p1 IN con /\ p2 IN con /\ p3 IN con /\
        p4 IN con /\ p5 IN con /\ p6 IN con
        ==> bracket[p6;p1;p4] * bracket[p6;p2;p3] *
            bracket[p5;p1;p3] * bracket[p5;p2;p4] =
            bracket[p6;p1;p3] * bracket[p6;p2;p4] *
            bracket[p5;p1;p4] * bracket[p5;p2;p3]`,
  ("@binding:100/pascal.ml:332:4:PROJECTIVE_CONIC_BRACKET:0", {miz|!con p1 p2 p3 p4 p5 p6. (projective_conic con /\
p1 IN con /\
p2 IN con /\
p3 IN con /\
p4 IN con /\
p5 IN con /\
p6 IN con
==> bracket [p6; p1; p4] *
    bracket [p6; p2; p3] *
    bracket [p5; p1; p3] *
    bracket [p5; p2; p4] =
    bracket [p6; p1; p3] *
    bracket [p6; p2; p4] *
    bracket [p5; p1; p4] *
    bracket [p5; p2; p3])
proof
  let con be point->bool;
  let p1 p2 p3 p4 p5 p6 be point;
  now [sufficient2]
    let c be real^3->bool;
    assume homogeneous_conic c [hyp];
    assume con = {p | homop p IN c} [hyp2];
    thus p1 IN con /\
    p2 IN con /\
    p3 IN con /\
    p4 IN con /\
    p5 IN con /\
    p6 IN con
    ==> det (vector [homop p6; homop p1; homop p4]) *
        det (vector [homop p6; homop p2; homop p3]) *
        det (vector [homop p5; homop p1; homop p3]) *
        det (vector [homop p5; homop p2; homop p4]) =
        det (vector [homop p6; homop p1; homop p3]) *
        det (vector [homop p6; homop p2; homop p4]) *
        det (vector [homop p5; homop p1; homop p4]) *
        det (vector [homop p5; homop p2; homop p3])
    proof
      homop p1 IN c /\
      homop p2 IN c /\
      homop p3 IN c /\
      homop p4 IN c /\
      homop p5 IN c /\
      homop p6 IN c
      ==> det (vector [homop p6; homop p1; homop p4]) *
          det (vector [homop p6; homop p2; homop p3]) *
          det (vector [homop p5; homop p1; homop p3]) *
          det (vector [homop p5; homop p2; homop p4]) =
          det (vector [homop p6; homop p1; homop p3]) *
          det (vector [homop p6; homop p2; homop p4]) *
          det (vector [homop p5; homop p1; homop p4]) *
          det (vector [homop p5; homop p2; homop p3]) [sufficient3]
      proof
        assume homop p1 IN c /\
        homop p2 IN c /\
        homop p3 IN c /\
        homop p4 IN c /\
        homop p5 IN c /\
        homop p6 IN c [hyp3];
        exists con.
            homogeneous_conic con /\
            homop p1 IN con /\
            homop p2 IN con /\
            homop p3 IN con /\
            homop p4 IN con /\
            homop p5 IN con /\
            homop p6 IN con [sufficient4] by ASM_MESON_TAC [], hyp, hyp2, hyp3;
      qed by MATCH_MP_TAC HOMOGENEOUS_CONIC_BRACKET, sufficient4;
    qed by ASM_REWRITE_TAC [IN_ELIM_THM], hyp, hyp2, sufficient3;
  end;
  (exists c. homogeneous_conic c /\ con = {p | homop p IN c}) /\
  p1 IN con /\
  p2 IN con /\
  p3 IN con /\
  p4 IN con /\
  p5 IN con /\
  p6 IN con
  ==> det (vector [homop p6; homop p1; homop p4]) *
      det (vector [homop p6; homop p2; homop p3]) *
      det (vector [homop p5; homop p1; homop p3]) *
      det (vector [homop p5; homop p2; homop p4]) =
      det (vector [homop p6; homop p1; homop p3]) *
      det (vector [homop p6; homop p2; homop p4]) *
      det (vector [homop p5; homop p1; homop p4]) *
      det (vector [homop p5; homop p2; homop p3]) [sufficient] by DISCH_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC), sufficient2;
qed by REWRITE_TAC [bracket; projective_conic], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Pascal's theorem with all the nondegeneracy principles we use directly.   *)
(* ------------------------------------------------------------------------- *)

let PASCAL_DIRECT = Miz3_inline.prove
 (`!con x1 x2 x3 x4 x5 x6 x6 x8 x9.
        ~COLLINEAR {x2,x5,x7} /\
        ~COLLINEAR {x1,x2,x5} /\
        ~COLLINEAR {x1,x3,x6} /\
        ~COLLINEAR {x2,x4,x6} /\
        ~COLLINEAR {x3,x4,x5} /\
        ~COLLINEAR {x1,x5,x7} /\
        ~COLLINEAR {x2,x5,x9} /\
        ~COLLINEAR {x1,x2,x6} /\
        ~COLLINEAR {x3,x6,x8} /\
        ~COLLINEAR {x2,x4,x5} /\
        ~COLLINEAR {x2,x4,x7} /\
        ~COLLINEAR {x2,x6,x8} /\
        ~COLLINEAR {x3,x4,x6} /\
        ~COLLINEAR {x3,x5,x8} /\
        ~COLLINEAR {x1,x3,x5}
        ==> projective_conic con /\
            x1 IN con /\ x2 IN con /\ x3 IN con /\
            x4 IN con /\ x5 IN con /\ x6 IN con /\
            COLLINEAR {x1,x9,x5} /\
            COLLINEAR {x1,x8,x6} /\
            COLLINEAR {x2,x9,x4} /\
            COLLINEAR {x2,x7,x6} /\
            COLLINEAR {x3,x8,x4} /\
            COLLINEAR {x3,x7,x5}
            ==> COLLINEAR {x7,x8,x9}`,
  ("@binding:100/pascal.ml:350:4:PASCAL_DIRECT:0", {miz|parameter x7 be point;
!con x1 x2 x3 x4 x5 (x6 :?800923) x6 x8 x9.
    ~COLLINEAR {x2, x5, x7} /\
    ~COLLINEAR {x1, x2, x5} /\
    ~COLLINEAR {x1, x3, x6} /\
    ~COLLINEAR {x2, x4, x6} /\
    ~COLLINEAR {x3, x4, x5} /\
    ~COLLINEAR {x1, x5, x7} /\
    ~COLLINEAR {x2, x5, x9} /\
    ~COLLINEAR {x1, x2, x6} /\
    ~COLLINEAR {x3, x6, x8} /\
    ~COLLINEAR {x2, x4, x5} /\
    ~COLLINEAR {x2, x4, x7} /\
    ~COLLINEAR {x2, x6, x8} /\
    ~COLLINEAR {x3, x4, x6} /\
    ~COLLINEAR {x3, x5, x8} /\
    ~COLLINEAR {x1, x3, x5}
    ==> projective_conic con /\
        x1 IN con /\
        x2 IN con /\
        x3 IN con /\
        x4 IN con /\
        x5 IN con /\
        x6 IN con /\
        COLLINEAR {x1, x9, x5} /\
        COLLINEAR {x1, x8, x6} /\
        COLLINEAR {x2, x9, x4} /\
        COLLINEAR {x2, x7, x6} /\
        COLLINEAR {x3, x8, x4} /\
        COLLINEAR {x3, x7, x5}
    ==> COLLINEAR {x7, x8, x9} [1]
proof
  !con x1 x2 x6 x4 x3 x5 x8 x9.
      ~COLLINEAR {x2, x5, x7} /\
      ~COLLINEAR {x1, x2, x5} /\
      ~COLLINEAR {x1, x3, x6} /\
      ~COLLINEAR {x2, x4, x6} /\
      ~COLLINEAR {x3, x4, x5} /\
      ~COLLINEAR {x1, x5, x7} /\
      ~COLLINEAR {x2, x5, x9} /\
      ~COLLINEAR {x1, x2, x6} /\
      ~COLLINEAR {x3, x6, x8} /\
      ~COLLINEAR {x2, x4, x5} /\
      ~COLLINEAR {x2, x4, x7} /\
      ~COLLINEAR {x2, x6, x8} /\
      ~COLLINEAR {x3, x4, x6} /\
      ~COLLINEAR {x3, x5, x8} /\
      ~COLLINEAR {x1, x3, x5}
      ==> projective_conic con /\
          x1 IN con /\
          x2 IN con /\
          x3 IN con /\
          x4 IN con /\
          x5 IN con /\
          x6 IN con /\
          COLLINEAR {x1, x9, x5} /\
          COLLINEAR {x1, x8, x6} /\
          COLLINEAR {x2, x9, x4} /\
          COLLINEAR {x2, x7, x6} /\
          COLLINEAR {x3, x8, x4} /\
          COLLINEAR {x3, x7, x5}
      ==> COLLINEAR {x7, x8, x9} [2]
  proof
    let con be point->bool;
    let x1 x2 x6 x4 x3 x5 x8 x9 be point;
    ~COLLINEAR {x2, x5, x7} /\
    ~COLLINEAR {x1, x2, x5} /\
    ~COLLINEAR {x1, x3, x6} /\
    ~COLLINEAR {x2, x4, x6} /\
    ~COLLINEAR {x3, x4, x5} /\
    ~COLLINEAR {x1, x5, x7} /\
    ~COLLINEAR {x2, x5, x9} /\
    ~COLLINEAR {x1, x2, x6} /\
    ~COLLINEAR {x3, x6, x8} /\
    ~COLLINEAR {x2, x4, x5} /\
    ~COLLINEAR {x2, x4, x7} /\
    ~COLLINEAR {x2, x6, x8} /\
    ~COLLINEAR {x3, x4, x6} /\
    ~COLLINEAR {x3, x5, x8} /\
    ~COLLINEAR {x1, x3, x5}
    ==> projective_conic con /\
    x1 IN con /\
    x2 IN con /\
    x3 IN con /\
    x4 IN con /\
    x5 IN con /\
    x6 IN con /\
    COLLINEAR {x1, x9, x5} /\
    COLLINEAR {x1, x8, x6} /\
    COLLINEAR {x2, x9, x4} /\
    COLLINEAR {x2, x7, x6} /\
    COLLINEAR {x3, x8, x4} /\
    COLLINEAR {x3, x7, x5}
    ==> COLLINEAR {x7, x8, x9} [3]
    proof
      assume ~COLLINEAR {x2, x5, x7} /\
             ~COLLINEAR {x1, x2, x5} /\
             ~COLLINEAR {x1, x3, x6} /\
             ~COLLINEAR {x2, x4, x6} /\
             ~COLLINEAR {x3, x4, x5} /\
             ~COLLINEAR {x1, x5, x7} /\
             ~COLLINEAR {x2, x5, x9} /\
             ~COLLINEAR {x1, x2, x6} /\
             ~COLLINEAR {x3, x6, x8} /\
             ~COLLINEAR {x2, x4, x5} /\
             ~COLLINEAR {x2, x4, x7} /\
             ~COLLINEAR {x2, x6, x8} /\
             ~COLLINEAR {x3, x4, x6} /\
             ~COLLINEAR {x3, x5, x8} /\
             ~COLLINEAR {x1, x3, x5} [4];
      real_mul
      (real_add
       (real_mul (homop x6$1) (real_mul (homop x1$2) (homop x4$3)))
      (real_add
       (real_mul (homop x6$2) (real_mul (homop x1$3) (homop x4$1)))
      (real_sub
       (real_sub
        (real_sub
         (real_mul (homop x6$3) (real_mul (homop x1$1) (homop x4$2)))
        (real_mul (homop x6$1) (real_mul (homop x1$3) (homop x4$2))))
       (real_mul (homop x6$2) (real_mul (homop x1$1) (homop x4$3))))
      (real_mul (homop x6$3) (real_mul (homop x1$2) (homop x4$1))))))
      (real_mul
       (real_add
        (real_mul (homop x6$1) (real_mul (homop x2$2) (homop x3$3)))
       (real_add
        (real_mul (homop x6$2) (real_mul (homop x2$3) (homop x3$1)))
       (real_sub
        (real_sub
         (real_sub
          (real_mul (homop x6$3) (real_mul (homop x2$1) (homop x3$2)))
         (real_mul (homop x6$1) (real_mul (homop x2$3) (homop x3$2))))
        (real_mul (homop x6$2) (real_mul (homop x2$1) (homop x3$3))))
       (real_mul (homop x6$3) (real_mul (homop x2$2) (homop x3$1))))))
      (real_mul
       (real_add
        (real_mul (homop x5$1) (real_mul (homop x1$2) (homop x3$3)))
       (real_add
        (real_mul (homop x5$2) (real_mul (homop x1$3) (homop x3$1)))
       (real_sub
        (real_sub
         (real_sub
          (real_mul (homop x5$3) (real_mul (homop x1$1) (homop x3$2)))
         (real_mul (homop x5$1) (real_mul (homop x1$3) (homop x3$2))))
        (real_mul (homop x5$2) (real_mul (homop x1$1) (homop x3$3))))
       (real_mul (homop x5$3) (real_mul (homop x1$2) (homop x3$1))))))
      (real_add
       (real_mul (homop x5$1) (real_mul (homop x2$2) (homop x4$3)))
      (real_add
       (real_mul (homop x5$2) (real_mul (homop x2$3) (homop x4$1)))
      (real_sub
       (real_sub
        (real_sub
         (real_mul (homop x5$3) (real_mul (homop x2$1) (homop x4$2)))
        (real_mul (homop x5$1) (real_mul (homop x2$3) (homop x4$2))))
       (real_mul (homop x5$2) (real_mul (homop x2$1) (homop x4$3))))
      (real_mul (homop x5$3) (real_mul (homop x2$2) (homop x4$1)))))))) =
      real_mul
      (real_add
       (real_mul (homop x6$1) (real_mul (homop x1$2) (homop x3$3)))
      (real_add
       (real_mul (homop x6$2) (real_mul (homop x1$3) (homop x3$1)))
      (real_sub
       (real_sub
        (real_sub
         (real_mul (homop x6$3) (real_mul (homop x1$1) (homop x3$2)))
        (real_mul (homop x6$1) (real_mul (homop x1$3) (homop x3$2))))
       (real_mul (homop x6$2) (real_mul (homop x1$1) (homop x3$3))))
      (real_mul (homop x6$3) (real_mul (homop x1$2) (homop x3$1))))))
      (real_mul
       (real_add
        (real_mul (homop x6$1) (real_mul (homop x2$2) (homop x4$3)))
       (real_add
        (real_mul (homop x6$2) (real_mul (homop x2$3) (homop x4$1)))
       (real_sub
        (real_sub
         (real_sub
          (real_mul (homop x6$3) (real_mul (homop x2$1) (homop x4$2)))
         (real_mul (homop x6$1) (real_mul (homop x2$3) (homop x4$2))))
        (real_mul (homop x6$2) (real_mul (homop x2$1) (homop x4$3))))
       (real_mul (homop x6$3) (real_mul (homop x2$2) (homop x4$1))))))
      (real_mul
       (real_add
        (real_mul (homop x5$1) (real_mul (homop x1$2) (homop x4$3)))
       (real_add
        (real_mul (homop x5$2) (real_mul (homop x1$3) (homop x4$1)))
       (real_sub
        (real_sub
         (real_sub
          (real_mul (homop x5$3) (real_mul (homop x1$1) (homop x4$2)))
         (real_mul (homop x5$1) (real_mul (homop x1$3) (homop x4$2))))
        (real_mul (homop x5$2) (real_mul (homop x1$1) (homop x4$3))))
       (real_mul (homop x5$3) (real_mul (homop x1$2) (homop x4$1))))))
      (real_add
       (real_mul (homop x5$1) (real_mul (homop x2$2) (homop x3$3)))
      (real_add
       (real_mul (homop x5$2) (real_mul (homop x2$3) (homop x3$1)))
      (real_sub
       (real_sub
        (real_sub
         (real_mul (homop x5$3) (real_mul (homop x2$1) (homop x3$2)))
        (real_mul (homop x5$1) (real_mul (homop x2$3) (homop x3$2))))
       (real_mul (homop x5$2) (real_mul (homop x2$1) (homop x3$3))))
      (real_mul (homop x5$3) (real_mul (homop x2$2) (homop x3$1))))))))
      ==> real_mul
          (real_add
           (real_mul (homop x1$1) (real_mul (homop x2$2) (homop x5$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x2$3) (homop x5$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x2$1) (homop x5$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x2$3) (homop x5$2))))
           (real_mul (homop x1$2) (real_mul (homop x2$1) (homop x5$3))))
          (real_mul (homop x1$3) (real_mul (homop x2$2) (homop x5$1))))))
          (real_mul
           (real_add
            (real_mul (homop x1$1)
            (real_mul (homop x3$2) (homop x6$3)))
           (real_add
            (real_mul (homop x1$2)
            (real_mul (homop x3$3) (homop x6$1)))
           (real_sub
            (real_sub
             (real_sub
              (real_mul (homop x1$3)
              (real_mul (homop x3$1) (homop x6$2)))
             (real_mul (homop x1$1)
             (real_mul (homop x3$3) (homop x6$2))))
            (real_mul (homop x1$2)
            (real_mul (homop x3$1) (homop x6$3))))
           (real_mul (homop x1$3) (real_mul (homop x3$2) (homop x6$1))))))
          (real_mul
           (real_add
            (real_mul (homop x2$1)
            (real_mul (homop x4$2) (homop x6$3)))
           (real_add
            (real_mul (homop x2$2)
            (real_mul (homop x4$3) (homop x6$1)))
           (real_sub
            (real_sub
             (real_sub
              (real_mul (homop x2$3)
              (real_mul (homop x4$1) (homop x6$2)))
             (real_mul (homop x2$1)
             (real_mul (homop x4$3) (homop x6$2))))
            (real_mul (homop x2$2)
            (real_mul (homop x4$1) (homop x6$3))))
           (real_mul (homop x2$3) (real_mul (homop x4$2) (homop x6$1))))))
          (real_add
           (real_mul (homop x3$1) (real_mul (homop x4$2) (homop x5$3)))
          (real_add
           (real_mul (homop x3$2) (real_mul (homop x4$3) (homop x5$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x3$3)
             (real_mul (homop x4$1) (homop x5$2)))
            (real_mul (homop x3$1)
            (real_mul (homop x4$3) (homop x5$2))))
           (real_mul (homop x3$2) (real_mul (homop x4$1) (homop x5$3))))
          (real_mul (homop x3$3) (real_mul (homop x4$2) (homop x5$1)))))))) =
          real_mul
          (real_add
           (real_mul (homop x1$1) (real_mul (homop x2$2) (homop x6$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x2$3) (homop x6$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x2$1) (homop x6$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x2$3) (homop x6$2))))
           (real_mul (homop x1$2) (real_mul (homop x2$1) (homop x6$3))))
          (real_mul (homop x1$3) (real_mul (homop x2$2) (homop x6$1))))))
          (real_mul
           (real_add
            (real_mul (homop x1$1)
            (real_mul (homop x3$2) (homop x5$3)))
           (real_add
            (real_mul (homop x1$2)
            (real_mul (homop x3$3) (homop x5$1)))
           (real_sub
            (real_sub
             (real_sub
              (real_mul (homop x1$3)
              (real_mul (homop x3$1) (homop x5$2)))
             (real_mul (homop x1$1)
             (real_mul (homop x3$3) (homop x5$2))))
            (real_mul (homop x1$2)
            (real_mul (homop x3$1) (homop x5$3))))
           (real_mul (homop x1$3) (real_mul (homop x3$2) (homop x5$1))))))
          (real_mul
           (real_add
            (real_mul (homop x2$1)
            (real_mul (homop x4$2) (homop x5$3)))
           (real_add
            (real_mul (homop x2$2)
            (real_mul (homop x4$3) (homop x5$1)))
           (real_sub
            (real_sub
             (real_sub
              (real_mul (homop x2$3)
              (real_mul (homop x4$1) (homop x5$2)))
             (real_mul (homop x2$1)
             (real_mul (homop x4$3) (homop x5$2))))
            (real_mul (homop x2$2)
            (real_mul (homop x4$1) (homop x5$3))))
           (real_mul (homop x2$3) (real_mul (homop x4$2) (homop x5$1))))))
          (real_add
           (real_mul (homop x3$1) (real_mul (homop x4$2) (homop x6$3)))
          (real_add
           (real_mul (homop x3$2) (real_mul (homop x4$3) (homop x6$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x3$3)
             (real_mul (homop x4$1) (homop x6$2)))
            (real_mul (homop x3$1)
            (real_mul (homop x4$3) (homop x6$2))))
           (real_mul (homop x3$2) (real_mul (homop x4$1) (homop x6$3))))
          (real_mul (homop x3$3) (real_mul (homop x4$2) (homop x6$1)))))))) [5]
        by MIZ3_HOL_CONTEXT [""] (CONV_TAC REAL_RING),4;
      real_mul (bracket [x6; x1; x4])
      (real_mul (bracket [x6; x2; x3])
      (real_mul (bracket [x5; x1; x3]) (bracket [x5; x2; x4]))) =
      real_mul (bracket [x6; x1; x3])
      (real_mul (bracket [x6; x2; x4])
      (real_mul (bracket [x5; x1; x4]) (bracket [x5; x2; x3])))
      ==> real_mul (bracket [x1; x2; x5])
          (real_mul (bracket [x1; x3; x6])
          (real_mul (bracket [x2; x4; x6]) (bracket [x3; x4; x5]))) =
          real_mul (bracket [x1; x2; x6])
          (real_mul (bracket [x1; x3; x5])
          (real_mul (bracket [x2; x4; x5]) (bracket [x3; x4; x6]))) [6]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [bracket; DET_3; VECTOR_3]),4,5;
      real_add
      (real_mul (homop x1$1) (real_mul (homop x9$2) (homop x5$3)))
      (real_add
       (real_mul (homop x1$2) (real_mul (homop x9$3) (homop x5$1)))
      (real_sub
       (real_sub
        (real_sub
         (real_mul (homop x1$3) (real_mul (homop x9$1) (homop x5$2)))
        (real_mul (homop x1$1) (real_mul (homop x9$3) (homop x5$2))))
       (real_mul (homop x1$2) (real_mul (homop x9$1) (homop x5$3))))
      (real_mul (homop x1$3) (real_mul (homop x9$2) (homop x5$1))))) =
      (real_of_num 0)
      ==> real_mul
          (real_add
           (real_mul (homop x1$1) (real_mul (homop x5$2) (homop x7$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x5$3) (homop x7$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x5$1) (homop x7$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x5$3) (homop x7$2))))
           (real_mul (homop x1$2) (real_mul (homop x5$1) (homop x7$3))))
          (real_mul (homop x1$3) (real_mul (homop x5$2) (homop x7$1))))))
          (real_add
           (real_mul (homop x2$1) (real_mul (homop x5$2) (homop x9$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x5$3) (homop x9$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x5$1) (homop x9$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x5$3) (homop x9$2))))
           (real_mul (homop x2$2) (real_mul (homop x5$1) (homop x9$3))))
          (real_mul (homop x2$3) (real_mul (homop x5$2) (homop x9$1)))))) =
          real_mul
          (real_neg
          (real_add
           (real_mul (homop x1$1) (real_mul (homop x2$2) (homop x5$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x2$3) (homop x5$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x2$1) (homop x5$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x2$3) (homop x5$2))))
           (real_mul (homop x1$2) (real_mul (homop x2$1) (homop x5$3))))
          (real_mul (homop x1$3) (real_mul (homop x2$2) (homop x5$1)))))))
          (real_add
           (real_mul (homop x5$1) (real_mul (homop x9$2) (homop x7$3)))
          (real_add
           (real_mul (homop x5$2) (real_mul (homop x9$3) (homop x7$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x5$3)
             (real_mul (homop x9$1) (homop x7$2)))
            (real_mul (homop x5$1)
            (real_mul (homop x9$3) (homop x7$2))))
           (real_mul (homop x5$2) (real_mul (homop x9$1) (homop x7$3))))
          (real_mul (homop x5$3) (real_mul (homop x9$2) (homop x7$1)))))) [7]
        by MIZ3_HOL_CONTEXT [""] (CONV_TAC REAL_RING),4;
      bracket [x1; x9; x5] = (real_of_num 0)
      ==> real_mul (bracket [x1; x5; x7]) (bracket [x2; x5; x9]) =
          real_mul (real_neg (bracket [x1; x2; x5]))
          (bracket [x5; x9; x7]) [8]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [bracket; DET_3; VECTOR_3]),4,7;
      real_add
      (real_mul (homop x1$1) (real_mul (homop x8$2) (homop x6$3)))
      (real_add
       (real_mul (homop x1$2) (real_mul (homop x8$3) (homop x6$1)))
      (real_sub
       (real_sub
        (real_sub
         (real_mul (homop x1$3) (real_mul (homop x8$1) (homop x6$2)))
        (real_mul (homop x1$1) (real_mul (homop x8$3) (homop x6$2))))
       (real_mul (homop x1$2) (real_mul (homop x8$1) (homop x6$3))))
      (real_mul (homop x1$3) (real_mul (homop x8$2) (homop x6$1))))) =
      (real_of_num 0)
      ==> real_mul
          (real_add
           (real_mul (homop x1$1) (real_mul (homop x2$2) (homop x6$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x2$3) (homop x6$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x2$1) (homop x6$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x2$3) (homop x6$2))))
           (real_mul (homop x1$2) (real_mul (homop x2$1) (homop x6$3))))
          (real_mul (homop x1$3) (real_mul (homop x2$2) (homop x6$1))))))
          (real_add
           (real_mul (homop x3$1) (real_mul (homop x6$2) (homop x8$3)))
          (real_add
           (real_mul (homop x3$2) (real_mul (homop x6$3) (homop x8$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x3$3)
             (real_mul (homop x6$1) (homop x8$2)))
            (real_mul (homop x3$1)
            (real_mul (homop x6$3) (homop x8$2))))
           (real_mul (homop x3$2) (real_mul (homop x6$1) (homop x8$3))))
          (real_mul (homop x3$3) (real_mul (homop x6$2) (homop x8$1)))))) =
          real_mul
          (real_add
           (real_mul (homop x1$1) (real_mul (homop x3$2) (homop x6$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x3$3) (homop x6$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x3$1) (homop x6$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x3$3) (homop x6$2))))
           (real_mul (homop x1$2) (real_mul (homop x3$1) (homop x6$3))))
          (real_mul (homop x1$3) (real_mul (homop x3$2) (homop x6$1))))))
          (real_add
           (real_mul (homop x2$1) (real_mul (homop x6$2) (homop x8$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x6$3) (homop x8$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x6$1) (homop x8$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x6$3) (homop x8$2))))
           (real_mul (homop x2$2) (real_mul (homop x6$1) (homop x8$3))))
          (real_mul (homop x2$3) (real_mul (homop x6$2) (homop x8$1)))))) [9]
        by MIZ3_HOL_CONTEXT [""] (CONV_TAC REAL_RING),4;
      bracket [x1; x8; x6] = (real_of_num 0)
      ==> real_mul (bracket [x1; x2; x6]) (bracket [x3; x6; x8]) =
          real_mul (bracket [x1; x3; x6]) (bracket [x2; x6; x8]) [10]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [bracket; DET_3; VECTOR_3]),4,9;
      real_add
      (real_mul (homop x2$1) (real_mul (homop x9$2) (homop x4$3)))
      (real_add
       (real_mul (homop x2$2) (real_mul (homop x9$3) (homop x4$1)))
      (real_sub
       (real_sub
        (real_sub
         (real_mul (homop x2$3) (real_mul (homop x9$1) (homop x4$2)))
        (real_mul (homop x2$1) (real_mul (homop x9$3) (homop x4$2))))
       (real_mul (homop x2$2) (real_mul (homop x9$1) (homop x4$3))))
      (real_mul (homop x2$3) (real_mul (homop x9$2) (homop x4$1))))) =
      (real_of_num 0)
      ==> real_mul
          (real_add
           (real_mul (homop x2$1) (real_mul (homop x4$2) (homop x5$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x4$3) (homop x5$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x4$1) (homop x5$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x4$3) (homop x5$2))))
           (real_mul (homop x2$2) (real_mul (homop x4$1) (homop x5$3))))
          (real_mul (homop x2$3) (real_mul (homop x4$2) (homop x5$1))))))
          (real_add
           (real_mul (homop x2$1) (real_mul (homop x9$2) (homop x7$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x9$3) (homop x7$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x9$1) (homop x7$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x9$3) (homop x7$2))))
           (real_mul (homop x2$2) (real_mul (homop x9$1) (homop x7$3))))
          (real_mul (homop x2$3) (real_mul (homop x9$2) (homop x7$1)))))) =
          real_mul
          (real_neg
          (real_add
           (real_mul (homop x2$1) (real_mul (homop x4$2) (homop x7$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x4$3) (homop x7$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x4$1) (homop x7$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x4$3) (homop x7$2))))
           (real_mul (homop x2$2) (real_mul (homop x4$1) (homop x7$3))))
          (real_mul (homop x2$3) (real_mul (homop x4$2) (homop x7$1)))))))
          (real_add
           (real_mul (homop x2$1) (real_mul (homop x5$2) (homop x9$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x5$3) (homop x9$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x5$1) (homop x9$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x5$3) (homop x9$2))))
           (real_mul (homop x2$2) (real_mul (homop x5$1) (homop x9$3))))
          (real_mul (homop x2$3) (real_mul (homop x5$2) (homop x9$1)))))) [11]
        by MIZ3_HOL_CONTEXT [""] (CONV_TAC REAL_RING),4;
      bracket [x2; x9; x4] = (real_of_num 0)
      ==> real_mul (bracket [x2; x4; x5]) (bracket [x2; x9; x7]) =
          real_mul (real_neg (bracket [x2; x4; x7]))
          (bracket [x2; x5; x9]) [12]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [bracket; DET_3; VECTOR_3]),4,11;
      real_add
      (real_mul (homop x2$1) (real_mul (homop x7$2) (homop x6$3)))
      (real_add
       (real_mul (homop x2$2) (real_mul (homop x7$3) (homop x6$1)))
      (real_sub
       (real_sub
        (real_sub
         (real_mul (homop x2$3) (real_mul (homop x7$1) (homop x6$2)))
        (real_mul (homop x2$1) (real_mul (homop x7$3) (homop x6$2))))
       (real_mul (homop x2$2) (real_mul (homop x7$1) (homop x6$3))))
      (real_mul (homop x2$3) (real_mul (homop x7$2) (homop x6$1))))) =
      (real_of_num 0)
      ==> real_mul
          (real_add
           (real_mul (homop x2$1) (real_mul (homop x4$2) (homop x7$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x4$3) (homop x7$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x4$1) (homop x7$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x4$3) (homop x7$2))))
           (real_mul (homop x2$2) (real_mul (homop x4$1) (homop x7$3))))
          (real_mul (homop x2$3) (real_mul (homop x4$2) (homop x7$1))))))
          (real_add
           (real_mul (homop x2$1) (real_mul (homop x6$2) (homop x8$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x6$3) (homop x8$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x6$1) (homop x8$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x6$3) (homop x8$2))))
           (real_mul (homop x2$2) (real_mul (homop x6$1) (homop x8$3))))
          (real_mul (homop x2$3) (real_mul (homop x6$2) (homop x8$1)))))) =
          real_mul
          (real_neg
          (real_add
           (real_mul (homop x2$1) (real_mul (homop x4$2) (homop x6$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x4$3) (homop x6$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x4$1) (homop x6$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x4$3) (homop x6$2))))
           (real_mul (homop x2$2) (real_mul (homop x4$1) (homop x6$3))))
          (real_mul (homop x2$3) (real_mul (homop x4$2) (homop x6$1)))))))
          (real_add
           (real_mul (homop x2$1) (real_mul (homop x8$2) (homop x7$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x8$3) (homop x7$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x8$1) (homop x7$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x8$3) (homop x7$2))))
           (real_mul (homop x2$2) (real_mul (homop x8$1) (homop x7$3))))
          (real_mul (homop x2$3) (real_mul (homop x8$2) (homop x7$1)))))) [13]
        by MIZ3_HOL_CONTEXT [""] (CONV_TAC REAL_RING),4;
      bracket [x2; x7; x6] = (real_of_num 0)
      ==> real_mul (bracket [x2; x4; x7]) (bracket [x2; x6; x8]) =
          real_mul (real_neg (bracket [x2; x4; x6]))
          (bracket [x2; x8; x7]) [14]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [bracket; DET_3; VECTOR_3]),4,13;
      real_add
      (real_mul (homop x3$1) (real_mul (homop x8$2) (homop x4$3)))
      (real_add
       (real_mul (homop x3$2) (real_mul (homop x8$3) (homop x4$1)))
      (real_sub
       (real_sub
        (real_sub
         (real_mul (homop x3$3) (real_mul (homop x8$1) (homop x4$2)))
        (real_mul (homop x3$1) (real_mul (homop x8$3) (homop x4$2))))
       (real_mul (homop x3$2) (real_mul (homop x8$1) (homop x4$3))))
      (real_mul (homop x3$3) (real_mul (homop x8$2) (homop x4$1))))) =
      (real_of_num 0)
      ==> real_mul
          (real_add
           (real_mul (homop x3$1) (real_mul (homop x4$2) (homop x6$3)))
          (real_add
           (real_mul (homop x3$2) (real_mul (homop x4$3) (homop x6$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x3$3)
             (real_mul (homop x4$1) (homop x6$2)))
            (real_mul (homop x3$1)
            (real_mul (homop x4$3) (homop x6$2))))
           (real_mul (homop x3$2) (real_mul (homop x4$1) (homop x6$3))))
          (real_mul (homop x3$3) (real_mul (homop x4$2) (homop x6$1))))))
          (real_add
           (real_mul (homop x3$1) (real_mul (homop x5$2) (homop x8$3)))
          (real_add
           (real_mul (homop x3$2) (real_mul (homop x5$3) (homop x8$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x3$3)
             (real_mul (homop x5$1) (homop x8$2)))
            (real_mul (homop x3$1)
            (real_mul (homop x5$3) (homop x8$2))))
           (real_mul (homop x3$2) (real_mul (homop x5$1) (homop x8$3))))
          (real_mul (homop x3$3) (real_mul (homop x5$2) (homop x8$1)))))) =
          real_mul
          (real_add
           (real_mul (homop x3$1) (real_mul (homop x4$2) (homop x5$3)))
          (real_add
           (real_mul (homop x3$2) (real_mul (homop x4$3) (homop x5$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x3$3)
             (real_mul (homop x4$1) (homop x5$2)))
            (real_mul (homop x3$1)
            (real_mul (homop x4$3) (homop x5$2))))
           (real_mul (homop x3$2) (real_mul (homop x4$1) (homop x5$3))))
          (real_mul (homop x3$3) (real_mul (homop x4$2) (homop x5$1))))))
          (real_add
           (real_mul (homop x3$1) (real_mul (homop x6$2) (homop x8$3)))
          (real_add
           (real_mul (homop x3$2) (real_mul (homop x6$3) (homop x8$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x3$3)
             (real_mul (homop x6$1) (homop x8$2)))
            (real_mul (homop x3$1)
            (real_mul (homop x6$3) (homop x8$2))))
           (real_mul (homop x3$2) (real_mul (homop x6$1) (homop x8$3))))
          (real_mul (homop x3$3) (real_mul (homop x6$2) (homop x8$1)))))) [15]
        by MIZ3_HOL_CONTEXT [""] (CONV_TAC REAL_RING),4;
      bracket [x3; x8; x4] = (real_of_num 0)
      ==> real_mul (bracket [x3; x4; x6]) (bracket [x3; x5; x8]) =
          real_mul (bracket [x3; x4; x5]) (bracket [x3; x6; x8]) [16]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [bracket; DET_3; VECTOR_3]),4,15;
      real_add
      (real_mul (homop x3$1) (real_mul (homop x7$2) (homop x5$3)))
      (real_add
       (real_mul (homop x3$2) (real_mul (homop x7$3) (homop x5$1)))
      (real_sub
       (real_sub
        (real_sub
         (real_mul (homop x3$3) (real_mul (homop x7$1) (homop x5$2)))
        (real_mul (homop x3$1) (real_mul (homop x7$3) (homop x5$2))))
       (real_mul (homop x3$2) (real_mul (homop x7$1) (homop x5$3))))
      (real_mul (homop x3$3) (real_mul (homop x7$2) (homop x5$1))))) =
      (real_of_num 0)
      ==> real_mul
          (real_add
           (real_mul (homop x1$1) (real_mul (homop x3$2) (homop x5$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x3$3) (homop x5$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x3$1) (homop x5$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x3$3) (homop x5$2))))
           (real_mul (homop x1$2) (real_mul (homop x3$1) (homop x5$3))))
          (real_mul (homop x1$3) (real_mul (homop x3$2) (homop x5$1))))))
          (real_add
           (real_mul (homop x5$1) (real_mul (homop x8$2) (homop x7$3)))
          (real_add
           (real_mul (homop x5$2) (real_mul (homop x8$3) (homop x7$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x5$3)
             (real_mul (homop x8$1) (homop x7$2)))
            (real_mul (homop x5$1)
            (real_mul (homop x8$3) (homop x7$2))))
           (real_mul (homop x5$2) (real_mul (homop x8$1) (homop x7$3))))
          (real_mul (homop x5$3) (real_mul (homop x8$2) (homop x7$1)))))) =
          real_mul
          (real_neg
          (real_add
           (real_mul (homop x1$1) (real_mul (homop x5$2) (homop x7$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x5$3) (homop x7$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x5$1) (homop x7$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x5$3) (homop x7$2))))
           (real_mul (homop x1$2) (real_mul (homop x5$1) (homop x7$3))))
          (real_mul (homop x1$3) (real_mul (homop x5$2) (homop x7$1)))))))
          (real_add
           (real_mul (homop x3$1) (real_mul (homop x5$2) (homop x8$3)))
          (real_add
           (real_mul (homop x3$2) (real_mul (homop x5$3) (homop x8$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x3$3)
             (real_mul (homop x5$1) (homop x8$2)))
            (real_mul (homop x3$1)
            (real_mul (homop x5$3) (homop x8$2))))
           (real_mul (homop x3$2) (real_mul (homop x5$1) (homop x8$3))))
          (real_mul (homop x3$3) (real_mul (homop x5$2) (homop x8$1)))))) [17]
        by MIZ3_HOL_CONTEXT [""] (CONV_TAC REAL_RING),4;
      bracket [x3; x7; x5] = (real_of_num 0)
      ==> real_mul (bracket [x1; x3; x5]) (bracket [x5; x8; x7]) =
          real_mul (real_neg (bracket [x1; x5; x7]))
          (bracket [x3; x5; x8]) [18]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [bracket; DET_3; VECTOR_3]),4,17;
      real_mul (bracket [x6; x1; x4])
      (real_mul (bracket [x6; x2; x3])
      (real_mul (bracket [x5; x1; x3]) (bracket [x5; x2; x4]))) =
      real_mul (bracket [x6; x1; x3])
      (real_mul (bracket [x6; x2; x4])
      (real_mul (bracket [x5; x1; x4]) (bracket [x5; x2; x3]))) /\
      bracket [x1; x9; x5] = (real_of_num 0) /\
      bracket [x1; x8; x6] = (real_of_num 0) /\
      bracket [x2; x9; x4] = (real_of_num 0) /\
      bracket [x2; x7; x6] = (real_of_num 0) /\
      bracket [x3; x8; x4] = (real_of_num 0) /\
      bracket [x3; x7; x5] = (real_of_num 0)
      ==> real_mul (bracket [x1; x2; x5])
          (real_mul (bracket [x1; x3; x6])
          (real_mul (bracket [x2; x4; x6]) (bracket [x3; x4; x5]))) =
          real_mul (bracket [x1; x2; x6])
          (real_mul (bracket [x1; x3; x5])
          (real_mul (bracket [x2; x4; x5]) (bracket [x3; x4; x6]))) /\
          real_mul (bracket [x1; x5; x7]) (bracket [x2; x5; x9]) =
          real_mul (real_neg (bracket [x1; x2; x5]))
          (bracket [x5; x9; x7]) /\
          real_mul (bracket [x1; x2; x6]) (bracket [x3; x6; x8]) =
          real_mul (bracket [x1; x3; x6]) (bracket [x2; x6; x8]) /\
          real_mul (bracket [x2; x4; x5]) (bracket [x2; x9; x7]) =
          real_mul (real_neg (bracket [x2; x4; x7]))
          (bracket [x2; x5; x9]) /\
          real_mul (bracket [x2; x4; x7]) (bracket [x2; x6; x8]) =
          real_mul (real_neg (bracket [x2; x4; x6]))
          (bracket [x2; x8; x7]) /\
          real_mul (bracket [x3; x4; x6]) (bracket [x3; x5; x8]) =
          real_mul (bracket [x3; x4; x5]) (bracket [x3; x6; x8]) /\
          real_mul (bracket [x1; x3; x5]) (bracket [x5; x8; x7]) =
          real_mul (real_neg (bracket [x1; x5; x7]))
          (bracket [x3; x5; x8]) [19]
        by MIZ3_HOL_BRANCHES [""] 7 (REPEAT (then_ (MATCH_MP_TAC MONO_AND) CONJ_TAC)),4,6,8,10,12,14,16,18;
      ~(bracket [x2; x5; x7] = (real_of_num 0)) /\
      ~(bracket [x1; x2; x5] = (real_of_num 0)) /\
      ~(bracket [x1; x3; x6] = (real_of_num 0)) /\
      ~(bracket [x2; x4; x6] = (real_of_num 0)) /\
      ~(bracket [x3; x4; x5] = (real_of_num 0)) /\
      ~(bracket [x1; x5; x7] = (real_of_num 0)) /\
      ~(bracket [x2; x5; x9] = (real_of_num 0)) /\
      ~(bracket [x1; x2; x6] = (real_of_num 0)) /\
      ~(bracket [x3; x6; x8] = (real_of_num 0)) /\
      ~(bracket [x2; x4; x5] = (real_of_num 0)) /\
      ~(bracket [x2; x4; x7] = (real_of_num 0)) /\
      ~(bracket [x2; x6; x8] = (real_of_num 0)) /\
      ~(bracket [x3; x4; x6] = (real_of_num 0)) /\
      ~(bracket [x3; x5; x8] = (real_of_num 0)) /\
      ~(bracket [x1; x3; x5] = (real_of_num 0))
      ==> real_mul (bracket [x1; x2; x5])
          (real_mul (bracket [x1; x3; x6])
          (real_mul (bracket [x2; x4; x6])
          (real_mul (bracket [x3; x4; x5])
          (real_mul (bracket [x1; x5; x7])
          (real_mul (bracket [x2; x5; x9])
          (real_mul (bracket [x1; x2; x6])
          (real_mul (bracket [x3; x6; x8])
          (real_mul (bracket [x2; x4; x5])
          (real_mul (bracket [x2; x9; x7])
          (real_mul (bracket [x2; x4; x7])
          (real_mul (bracket [x2; x6; x8])
          (real_mul (bracket [x3; x4; x6])
          (real_mul (bracket [x3; x5; x8])
          (real_mul (bracket [x1; x3; x5]) (bracket [x5; x8; x7]))))))))))))))) =
          real_mul (bracket [x1; x2; x6])
          (real_mul (bracket [x1; x3; x5])
          (real_mul (bracket [x2; x4; x5])
          (real_mul (bracket [x3; x4; x6])
          (real_mul (bracket [x1; x2; x5])
          (real_mul (bracket [x5; x9; x7])
          (real_mul (bracket [x1; x3; x6])
          (real_mul (bracket [x2; x6; x8])
          (real_mul (bracket [x2; x4; x7])
          (real_mul (bracket [x2; x5; x9])
          (real_mul (bracket [x2; x4; x6])
          (real_mul (bracket [x2; x8; x7])
          (real_mul (bracket [x3; x4; x5])
          (real_mul (bracket [x3; x6; x8])
          (real_mul (bracket [x1; x5; x7]) (bracket [x3; x5; x8])))))))))))))))
      ==> bracket [x7; x8; x9] = (real_of_num 0) [20]
      proof
        assume ~(bracket [x2; x5; x7] = (real_of_num 0)) /\
               ~(bracket [x1; x2; x5] = (real_of_num 0)) /\
               ~(bracket [x1; x3; x6] = (real_of_num 0)) /\
               ~(bracket [x2; x4; x6] = (real_of_num 0)) /\
               ~(bracket [x3; x4; x5] = (real_of_num 0)) /\
               ~(bracket [x1; x5; x7] = (real_of_num 0)) /\
               ~(bracket [x2; x5; x9] = (real_of_num 0)) /\
               ~(bracket [x1; x2; x6] = (real_of_num 0)) /\
               ~(bracket [x3; x6; x8] = (real_of_num 0)) /\
               ~(bracket [x2; x4; x5] = (real_of_num 0)) /\
               ~(bracket [x2; x4; x7] = (real_of_num 0)) /\
               ~(bracket [x2; x6; x8] = (real_of_num 0)) /\
               ~(bracket [x3; x4; x6] = (real_of_num 0)) /\
               ~(bracket [x3; x5; x8] = (real_of_num 0)) /\
               ~(bracket [x1; x3; x5] = (real_of_num 0)) [21];
        ~(real_add
          (real_mul (homop x2$1) (real_mul (homop x5$2) (homop x7$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x5$3) (homop x7$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x5$1) (homop x7$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x5$3) (homop x7$2))))
           (real_mul (homop x2$2) (real_mul (homop x5$1) (homop x7$3))))
          (real_mul (homop x2$3) (real_mul (homop x5$2) (homop x7$1))))) =
          (real_of_num 0))
        ==> real_mul
            (real_add
             (real_mul (homop x5$1)
             (real_mul (homop x8$2) (homop x7$3)))
            (real_add
             (real_mul (homop x5$2)
             (real_mul (homop x8$3) (homop x7$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x5$3)
               (real_mul (homop x8$1) (homop x7$2)))
              (real_mul (homop x5$1)
              (real_mul (homop x8$3) (homop x7$2))))
             (real_mul (homop x5$2)
             (real_mul (homop x8$1) (homop x7$3))))
            (real_mul (homop x5$3)
            (real_mul (homop x8$2) (homop x7$1))))))
            (real_add
             (real_mul (homop x2$1)
             (real_mul (homop x9$2) (homop x7$3)))
            (real_add
             (real_mul (homop x2$2)
             (real_mul (homop x9$3) (homop x7$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x2$3)
               (real_mul (homop x9$1) (homop x7$2)))
              (real_mul (homop x2$1)
              (real_mul (homop x9$3) (homop x7$2))))
             (real_mul (homop x2$2)
             (real_mul (homop x9$1) (homop x7$3))))
            (real_mul (homop x2$3)
            (real_mul (homop x9$2) (homop x7$1)))))) =
            real_mul
            (real_add
             (real_mul (homop x5$1)
             (real_mul (homop x9$2) (homop x7$3)))
            (real_add
             (real_mul (homop x5$2)
             (real_mul (homop x9$3) (homop x7$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x5$3)
               (real_mul (homop x9$1) (homop x7$2)))
              (real_mul (homop x5$1)
              (real_mul (homop x9$3) (homop x7$2))))
             (real_mul (homop x5$2)
             (real_mul (homop x9$1) (homop x7$3))))
            (real_mul (homop x5$3)
            (real_mul (homop x9$2) (homop x7$1))))))
            (real_add
             (real_mul (homop x2$1)
             (real_mul (homop x8$2) (homop x7$3)))
            (real_add
             (real_mul (homop x2$2)
             (real_mul (homop x8$3) (homop x7$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x2$3)
               (real_mul (homop x8$1) (homop x7$2)))
              (real_mul (homop x2$1)
              (real_mul (homop x8$3) (homop x7$2))))
             (real_mul (homop x2$2)
             (real_mul (homop x8$1) (homop x7$3))))
            (real_mul (homop x2$3)
            (real_mul (homop x8$2) (homop x7$1))))))
        ==> real_add
            (real_mul (homop x7$1)
            (real_mul (homop x8$2) (homop x9$3)))
            (real_add
             (real_mul (homop x7$2)
             (real_mul (homop x8$3) (homop x9$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x7$3)
               (real_mul (homop x8$1) (homop x9$2)))
              (real_mul (homop x7$1)
              (real_mul (homop x8$3) (homop x9$2))))
             (real_mul (homop x7$2)
             (real_mul (homop x8$1) (homop x9$3))))
            (real_mul (homop x7$3)
            (real_mul (homop x8$2) (homop x9$1))))) =
            (real_of_num 0) [22] from CONV_TAC REAL_RING;
        ~(bracket [x2; x5; x7] = (real_of_num 0))
        ==> real_mul (bracket [x5; x8; x7]) (bracket [x2; x9; x7]) =
            real_mul (bracket [x5; x9; x7]) (bracket [x2; x8; x7])
        ==> bracket [x7; x8; x9] = (real_of_num 0) [23]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [bracket; DET_3; VECTOR_3]),22;
        real_mul (bracket [x5; x8; x7]) (bracket [x2; x9; x7]) =
        real_mul (bracket [x5; x9; x7]) (bracket [x2; x8; x7])
        ==> bracket [x7; x8; x9] = (real_of_num 0) [24]
          by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM ((o) MP_TAC CONJUNCT1)),21,23;
        real_mul (bracket [x3; x4; x5])
        (real_mul (bracket [x3; x4; x6])
        (real_mul (bracket [x3; x5; x8])
        (real_mul (bracket [x3; x6; x8])
        (real_mul (bracket [x5; x8; x7]) (bracket [x2; x9; x7]))))) =
        real_mul (bracket [x3; x4; x5])
        (real_mul (bracket [x3; x4; x6])
        (real_mul (bracket [x3; x5; x8])
        (real_mul (bracket [x3; x6; x8])
        (real_mul (bracket [x5; x9; x7]) (bracket [x2; x8; x7])))))
        ==> bracket [x7; x8; x9] = (real_of_num 0) [25]
          by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [REAL_EQ_MUL_LCANCEL]),21,24;
        real_mul
        (real_mul (bracket [x3; x4; x5])
        (real_mul (bracket [x3; x4; x6])
        (real_mul (bracket [x3; x5; x8])
        (real_mul (bracket [x3; x6; x8]) (bracket [x5; x8; x7])))))
        (bracket [x2; x9; x7]) =
        real_mul
        (real_mul (bracket [x3; x4; x5])
        (real_mul (bracket [x3; x4; x6])
        (real_mul (bracket [x3; x5; x8])
        (real_mul (bracket [x3; x6; x8]) (bracket [x5; x9; x7])))))
        (bracket [x2; x8; x7])
        ==> bracket [x7; x8; x9] = (real_of_num 0) [26]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM REAL_MUL_ASSOC]),21,25;
        real_mul (bracket [x2; x9; x7])
        (real_mul (bracket [x3; x4; x5])
        (real_mul (bracket [x3; x4; x6])
        (real_mul (bracket [x3; x5; x8])
        (real_mul (bracket [x3; x6; x8]) (bracket [x5; x8; x7]))))) =
        real_mul (bracket [x2; x8; x7])
        (real_mul (bracket [x3; x4; x5])
        (real_mul (bracket [x3; x4; x6])
        (real_mul (bracket [x3; x5; x8])
        (real_mul (bracket [x3; x6; x8]) (bracket [x5; x9; x7])))))
        ==> bracket [x7; x8; x9] = (real_of_num 0) [27]
          by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [REAL_MUL_SYM]),21,26;
        real_mul (bracket [x1; x2; x5])
        (real_mul (bracket [x1; x2; x6])
        (real_mul (bracket [x1; x3; x5])
        (real_mul (bracket [x1; x3; x6])
        (real_mul (bracket [x1; x5; x7])
        (real_mul (bracket [x2; x4; x5])
        (real_mul (bracket [x2; x4; x6])
        (real_mul (bracket [x2; x4; x7])
        (real_mul (bracket [x2; x5; x9])
        (real_mul (bracket [x2; x6; x8])
        (real_mul (bracket [x2; x9; x7])
        (real_mul (bracket [x3; x4; x5])
        (real_mul (bracket [x3; x4; x6])
        (real_mul (bracket [x3; x5; x8])
        (real_mul (bracket [x3; x6; x8]) (bracket [x5; x8; x7]))))))))))))))) =
        real_mul (bracket [x1; x2; x5])
        (real_mul (bracket [x1; x2; x6])
        (real_mul (bracket [x1; x3; x5])
        (real_mul (bracket [x1; x3; x6])
        (real_mul (bracket [x1; x5; x7])
        (real_mul (bracket [x2; x4; x5])
        (real_mul (bracket [x2; x4; x6])
        (real_mul (bracket [x2; x4; x7])
        (real_mul (bracket [x2; x5; x9])
        (real_mul (bracket [x2; x6; x8])
        (real_mul (bracket [x2; x8; x7])
        (real_mul (bracket [x3; x4; x5])
        (real_mul (bracket [x3; x4; x6])
        (real_mul (bracket [x3; x5; x8])
        (real_mul (bracket [x3; x6; x8]) (bracket [x5; x9; x7])))))))))))))))
        ==> bracket [x7; x8; x9] = (real_of_num 0) [28]
          by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [REAL_EQ_MUL_LCANCEL]),21,27;
      qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_MUL_AC]),21,28;
      real_mul (bracket [x1; x2; x5])
      (real_mul (bracket [x1; x3; x6])
      (real_mul (bracket [x2; x4; x6])
      (real_mul (bracket [x3; x4; x5])
      (real_mul (bracket [x1; x5; x7])
      (real_mul (bracket [x2; x5; x9])
      (real_mul (bracket [x1; x2; x6])
      (real_mul (bracket [x3; x6; x8])
      (real_mul (bracket [x2; x4; x5])
      (real_mul (bracket [x2; x9; x7])
      (real_mul (bracket [x2; x4; x7])
      (real_mul (bracket [x2; x6; x8])
      (real_mul (bracket [x3; x4; x6])
      (real_mul (bracket [x3; x5; x8])
      (real_mul (bracket [x1; x3; x5]) (bracket [x5; x8; x7]))))))))))))))) =
      real_mul (bracket [x1; x2; x6])
      (real_mul (bracket [x1; x3; x5])
      (real_mul (bracket [x2; x4; x5])
      (real_mul (bracket [x3; x4; x6])
      (real_mul (bracket [x1; x2; x5])
      (real_mul (bracket [x5; x9; x7])
      (real_mul (bracket [x1; x3; x6])
      (real_mul (bracket [x2; x6; x8])
      (real_mul (bracket [x2; x4; x7])
      (real_mul (bracket [x2; x5; x9])
      (real_mul (bracket [x2; x4; x6])
      (real_mul (bracket [x2; x8; x7])
      (real_mul (bracket [x3; x4; x5])
      (real_mul (bracket [x3; x6; x8])
      (real_mul (bracket [x1; x5; x7]) (bracket [x3; x5; x8])))))))))))))))
      ==> bracket [x7; x8; x9] = (real_of_num 0) [29]
        by MIZ3_HOL_BRANCHES [""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [COLLINEAR_BRACKET])),4,20;
      real_mul (bracket [x1; x2; x5])
      (real_mul (bracket [x1; x3; x6])
      (real_mul (bracket [x2; x4; x6])
      (real_mul (bracket [x3; x4; x5])
      (real_mul (bracket [x1; x5; x7])
      (real_mul (bracket [x2; x5; x9])
      (real_mul (bracket [x1; x2; x6])
      (real_mul (bracket [x3; x6; x8])
      (real_mul (bracket [x2; x4; x5])
      (real_mul (bracket [x2; x9; x7])
      (real_mul (bracket [x2; x4; x7])
      (real_mul (bracket [x2; x6; x8])
      (real_mul (bracket [x3; x4; x6])
      (real_mul (bracket [x3; x5; x8])
      (real_mul (bracket [x1; x3; x5]) (bracket [x5; x8; x7]))))))))))))))) =
      real_neg
      (real_neg
      (real_neg
      (real_neg
      (real_mul (bracket [x1; x2; x6])
      (real_mul (bracket [x1; x3; x5])
      (real_mul (bracket [x2; x4; x5])
      (real_mul (bracket [x3; x4; x6])
      (real_mul (bracket [x1; x2; x5])
      (real_mul (bracket [x5; x9; x7])
      (real_mul (bracket [x1; x3; x6])
      (real_mul (bracket [x2; x6; x8])
      (real_mul (bracket [x2; x4; x7])
      (real_mul (bracket [x2; x5; x9])
      (real_mul (bracket [x2; x4; x6])
      (real_mul (bracket [x2; x8; x7])
      (real_mul (bracket [x3; x4; x5])
      (real_mul (bracket [x3; x6; x8])
      (real_mul (bracket [x1; x5; x7]) (bracket [x3; x5; x8])))))))))))))))))))
      ==> bracket [x7; x8; x9] = (real_of_num 0) [30]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_NEG_NEG]),4,29;
      real_mul
      (real_mul
       (real_mul
        (real_mul
         (real_mul
          (real_mul
           (real_mul (bracket [x1; x2; x5])
           (real_mul (bracket [x1; x3; x6])
           (real_mul (bracket [x2; x4; x6]) (bracket [x3; x4; x5]))))
          (real_mul (bracket [x1; x5; x7]) (bracket [x2; x5; x9])))
         (real_mul (bracket [x1; x2; x6]) (bracket [x3; x6; x8])))
        (real_mul (bracket [x2; x4; x5]) (bracket [x2; x9; x7])))
       (real_mul (bracket [x2; x4; x7]) (bracket [x2; x6; x8])))
      (real_mul (bracket [x3; x4; x6]) (bracket [x3; x5; x8])))
      (real_mul (bracket [x1; x3; x5]) (bracket [x5; x8; x7])) =
      real_mul
      (real_mul
       (real_mul
        (real_mul
         (real_mul
          (real_mul
           (real_mul (bracket [x1; x2; x6])
           (real_mul (bracket [x1; x3; x5])
           (real_mul (bracket [x2; x4; x5]) (bracket [x3; x4; x6]))))
          (real_mul (real_neg (bracket [x1; x2; x5]))
          (bracket [x5; x9; x7])))
         (real_mul (bracket [x1; x3; x6]) (bracket [x2; x6; x8])))
        (real_mul (real_neg (bracket [x2; x4; x7]))
        (bracket [x2; x5; x9])))
       (real_mul (real_neg (bracket [x2; x4; x6]))
       (bracket [x2; x8; x7])))
      (real_mul (bracket [x3; x4; x5]) (bracket [x3; x6; x8])))
      (real_mul (real_neg (bracket [x1; x5; x7]))
      (bracket [x3; x5; x8]))
      ==> bracket [x7; x8; x9] = (real_of_num 0) [31]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM REAL_MUL_ASSOC; REAL_MUL_LNEG; REAL_MUL_RNEG]),4,30;
      real_mul (bracket [x1; x2; x5])
      (real_mul (bracket [x1; x3; x6])
      (real_mul (bracket [x2; x4; x6]) (bracket [x3; x4; x5]))) =
      real_mul (bracket [x1; x2; x6])
      (real_mul (bracket [x1; x3; x5])
      (real_mul (bracket [x2; x4; x5]) (bracket [x3; x4; x6])))
      ==> real_mul (bracket [x1; x5; x7]) (bracket [x2; x5; x9]) =
          real_mul (real_neg (bracket [x1; x2; x5]))
          (bracket [x5; x9; x7])
      ==> real_mul (bracket [x1; x2; x6]) (bracket [x3; x6; x8]) =
          real_mul (bracket [x1; x3; x6]) (bracket [x2; x6; x8])
      ==> real_mul (bracket [x2; x4; x5]) (bracket [x2; x9; x7]) =
          real_mul (real_neg (bracket [x2; x4; x7]))
          (bracket [x2; x5; x9])
      ==> real_mul (bracket [x2; x4; x7]) (bracket [x2; x6; x8]) =
          real_mul (real_neg (bracket [x2; x4; x6]))
          (bracket [x2; x8; x7])
      ==> real_mul (bracket [x3; x4; x6]) (bracket [x3; x5; x8]) =
          real_mul (bracket [x3; x4; x5]) (bracket [x3; x6; x8])
      ==> real_mul (bracket [x1; x3; x5]) (bracket [x5; x8; x7]) =
          real_mul (real_neg (bracket [x1; x5; x7]))
          (bracket [x3; x5; x8])
      ==> bracket [x7; x8; x9] = (real_of_num 0) [32]
        by MIZ3_HOL_BRANCHES [""] 1 (REPEAT
  (then_ (ONCE_REWRITE_TAC [IMP_IMP])
     (DISCH_THEN
        ((o) MP_TAC
           (MATCH_MP
              (REAL_RING
                 (parse_term "a = b /\\ x:real = y ==> a * x = b * y"))))))),4,31;
      real_mul (bracket [x1; x2; x5])
      (real_mul (bracket [x1; x3; x6])
      (real_mul (bracket [x2; x4; x6]) (bracket [x3; x4; x5]))) =
      real_mul (bracket [x1; x2; x6])
      (real_mul (bracket [x1; x3; x5])
      (real_mul (bracket [x2; x4; x5]) (bracket [x3; x4; x6]))) /\
      real_mul (bracket [x1; x5; x7]) (bracket [x2; x5; x9]) =
      real_mul (real_neg (bracket [x1; x2; x5])) (bracket [x5; x9; x7]) /\
      real_mul (bracket [x1; x2; x6]) (bracket [x3; x6; x8]) =
      real_mul (bracket [x1; x3; x6]) (bracket [x2; x6; x8]) /\
      real_mul (bracket [x2; x4; x5]) (bracket [x2; x9; x7]) =
      real_mul (real_neg (bracket [x2; x4; x7])) (bracket [x2; x5; x9]) /\
      real_mul (bracket [x2; x4; x7]) (bracket [x2; x6; x8]) =
      real_mul (real_neg (bracket [x2; x4; x6])) (bracket [x2; x8; x7]) /\
      real_mul (bracket [x3; x4; x6]) (bracket [x3; x5; x8]) =
      real_mul (bracket [x3; x4; x5]) (bracket [x3; x6; x8]) /\
      real_mul (bracket [x1; x3; x5]) (bracket [x5; x8; x7]) =
      real_mul (real_neg (bracket [x1; x5; x7])) (bracket [x3; x5; x8])
      ==> bracket [x7; x8; x9] = (real_of_num 0) [33]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IMP_CONJ]),4,32;
      (real_mul (bracket [x6; x1; x4])
       (real_mul (bracket [x6; x2; x3])
       (real_mul (bracket [x5; x1; x3]) (bracket [x5; x2; x4]))) =
       real_mul (bracket [x6; x1; x3])
       (real_mul (bracket [x6; x2; x4])
       (real_mul (bracket [x5; x1; x4]) (bracket [x5; x2; x3]))) /\
       bracket [x1; x9; x5] = (real_of_num 0) /\
       bracket [x1; x8; x6] = (real_of_num 0) /\
       bracket [x2; x9; x4] = (real_of_num 0) /\
       bracket [x2; x7; x6] = (real_of_num 0) /\
       bracket [x3; x8; x4] = (real_of_num 0) /\
       bracket [x3; x7; x5] = (real_of_num 0)
       ==> real_mul (bracket [x1; x2; x5])
           (real_mul (bracket [x1; x3; x6])
           (real_mul (bracket [x2; x4; x6]) (bracket [x3; x4; x5]))) =
           real_mul (bracket [x1; x2; x6])
           (real_mul (bracket [x1; x3; x5])
           (real_mul (bracket [x2; x4; x5]) (bracket [x3; x4; x6]))) /\
           real_mul (bracket [x1; x5; x7]) (bracket [x2; x5; x9]) =
           real_mul (real_neg (bracket [x1; x2; x5]))
           (bracket [x5; x9; x7]) /\
           real_mul (bracket [x1; x2; x6]) (bracket [x3; x6; x8]) =
           real_mul (bracket [x1; x3; x6]) (bracket [x2; x6; x8]) /\
           real_mul (bracket [x2; x4; x5]) (bracket [x2; x9; x7]) =
           real_mul (real_neg (bracket [x2; x4; x7]))
           (bracket [x2; x5; x9]) /\
           real_mul (bracket [x2; x4; x7]) (bracket [x2; x6; x8]) =
           real_mul (real_neg (bracket [x2; x4; x6]))
           (bracket [x2; x8; x7]) /\
           real_mul (bracket [x3; x4; x6]) (bracket [x3; x5; x8]) =
           real_mul (bracket [x3; x4; x5]) (bracket [x3; x6; x8]) /\
           real_mul (bracket [x1; x3; x5]) (bracket [x5; x8; x7]) =
           real_mul (real_neg (bracket [x1; x5; x7]))
           (bracket [x3; x5; x8])) /\
      (real_mul (bracket [x1; x2; x5])
       (real_mul (bracket [x1; x3; x6])
       (real_mul (bracket [x2; x4; x6]) (bracket [x3; x4; x5]))) =
       real_mul (bracket [x1; x2; x6])
       (real_mul (bracket [x1; x3; x5])
       (real_mul (bracket [x2; x4; x5]) (bracket [x3; x4; x6]))) /\
       real_mul (bracket [x1; x5; x7]) (bracket [x2; x5; x9]) =
       real_mul (real_neg (bracket [x1; x2; x5]))
       (bracket [x5; x9; x7]) /\
       real_mul (bracket [x1; x2; x6]) (bracket [x3; x6; x8]) =
       real_mul (bracket [x1; x3; x6]) (bracket [x2; x6; x8]) /\
       real_mul (bracket [x2; x4; x5]) (bracket [x2; x9; x7]) =
       real_mul (real_neg (bracket [x2; x4; x7]))
       (bracket [x2; x5; x9]) /\
       real_mul (bracket [x2; x4; x7]) (bracket [x2; x6; x8]) =
       real_mul (real_neg (bracket [x2; x4; x6]))
       (bracket [x2; x8; x7]) /\
       real_mul (bracket [x3; x4; x6]) (bracket [x3; x5; x8]) =
       real_mul (bracket [x3; x4; x5]) (bracket [x3; x6; x8]) /\
       real_mul (bracket [x1; x3; x5]) (bracket [x5; x8; x7]) =
       real_mul (real_neg (bracket [x1; x5; x7]))
       (bracket [x3; x5; x8])
       ==> bracket [x7; x8; x9] = (real_of_num 0)) [34]
        by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),4,19,33;
      ?q.
          (real_mul (bracket [x6; x1; x4])
           (real_mul (bracket [x6; x2; x3])
           (real_mul (bracket [x5; x1; x3]) (bracket [x5; x2; x4]))) =
           real_mul (bracket [x6; x1; x3])
           (real_mul (bracket [x6; x2; x4])
           (real_mul (bracket [x5; x1; x4]) (bracket [x5; x2; x3]))) /\
           bracket [x1; x9; x5] = (real_of_num 0) /\
           bracket [x1; x8; x6] = (real_of_num 0) /\
           bracket [x2; x9; x4] = (real_of_num 0) /\
           bracket [x2; x7; x6] = (real_of_num 0) /\
           bracket [x3; x8; x4] = (real_of_num 0) /\
           bracket [x3; x7; x5] = (real_of_num 0)
           ==> q) /\
          (q ==> bracket [x7; x8; x9] = (real_of_num 0)) [35]
        by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC
  (parse_term
     "bracket[x1;x2;x5] * bracket[x1;x3;x6] *\n    bracket[x2;x4;x6] * bracket[x3;x4;x5] =\n    bracket[x1;x2;x6] * bracket[x1;x3;x5] *\n    bracket[x2;x4;x5] * bracket[x3;x4;x6] /\\\n    bracket[x1;x5;x7] * bracket[x2;x5;x9] =\n    --bracket[x1;x2;x5] * bracket[x5;x9;x7] /\\\n    bracket[x1;x2;x6] * bracket[x3;x6;x8] =\n    bracket[x1;x3;x6] * bracket[x2;x6;x8] /\\\n    bracket[x2;x4;x5] * bracket[x2;x9;x7] =\n    --bracket[x2;x4;x7] * bracket[x2;x5;x9] /\\\n    bracket[x2;x4;x7] * bracket[x2;x6;x8] =\n    --bracket[x2;x4;x6] * bracket[x2;x8;x7] /\\\n    bracket[x3;x4;x6] * bracket[x3;x5;x8] =\n    bracket[x3;x4;x5] * bracket[x3;x6;x8] /\\\n    bracket[x1;x3;x5] * bracket[x5;x8;x7] =\n    --bracket[x1;x5;x7] * bracket[x3;x5;x8]")),4,34;
      real_mul (bracket [x6; x1; x4])
      (real_mul (bracket [x6; x2; x3])
      (real_mul (bracket [x5; x1; x3]) (bracket [x5; x2; x4]))) =
      real_mul (bracket [x6; x1; x3])
      (real_mul (bracket [x6; x2; x4])
      (real_mul (bracket [x5; x1; x4]) (bracket [x5; x2; x3]))) /\
      bracket [x1; x9; x5] = (real_of_num 0) /\
      bracket [x1; x8; x6] = (real_of_num 0) /\
      bracket [x2; x9; x4] = (real_of_num 0) /\
      bracket [x2; x7; x6] = (real_of_num 0) /\
      bracket [x3; x8; x4] = (real_of_num 0) /\
      bracket [x3; x7; x5] = (real_of_num 0)
      ==> bracket [x7; x8; x9] = (real_of_num 0) [36]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC (TAUT (parse_term "!q. (p ==> q) /\\ (q ==> r) ==> p ==> r"))),4,35;
      real_mul (bracket [x6; x1; x4])
      (real_mul (bracket [x6; x2; x3])
      (real_mul (bracket [x5; x1; x3]) (bracket [x5; x2; x4]))) =
      real_mul (bracket [x6; x1; x3])
      (real_mul (bracket [x6; x2; x4])
      (real_mul (bracket [x5; x1; x4]) (bracket [x5; x2; x3])))
      ==> COLLINEAR {x1, x9, x5} /\
          COLLINEAR {x1, x8, x6} /\
          COLLINEAR {x2, x9, x4} /\
          COLLINEAR {x2, x7, x6} /\
          COLLINEAR {x3, x8, x4} /\
          COLLINEAR {x3, x7, x5}
      ==> COLLINEAR {x7, x8, x9} [37]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [COLLINEAR_BRACKET; IMP_IMP; GSYM CONJ_ASSOC]),4,36;
      projective_conic con /\
      x1 IN con /\
      x2 IN con /\
      x3 IN con /\
      x4 IN con /\
      x5 IN con /\
      x6 IN con
      ==> COLLINEAR {x1, x9, x5} /\
          COLLINEAR {x1, x8, x6} /\
          COLLINEAR {x2, x9, x4} /\
          COLLINEAR {x2, x7, x6} /\
          COLLINEAR {x3, x8, x4} /\
          COLLINEAR {x3, x7, x5}
      ==> COLLINEAR {x7, x8, x9} [38]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP PROJECTIVE_CONIC_BRACKET))),4,37;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [TAUT
     (parse_term
        "a /\\ b /\\ c /\\ d /\\ e /\\ f /\\ g /\\ h ==> p <=>\n                    a /\\ b /\\ c /\\ d /\\ e /\\ f /\\ g ==> h ==> p")]),4,38;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* With longer but more intuitive non-degeneracy conditions, basically that  *)
(* the 6 points divide into two groups of 3 and no 3 are collinear unless    *)
(* they are all in the same group.                                           *)
(* ------------------------------------------------------------------------- *)

let PASCAL = Miz3_inline.prove
 (`!con x1 x2 x3 x4 x5 x6 x6 x8 x9.
        ~COLLINEAR {x1,x2,x4} /\
        ~COLLINEAR {x1,x2,x5} /\
        ~COLLINEAR {x1,x2,x6} /\
        ~COLLINEAR {x1,x3,x4} /\
        ~COLLINEAR {x1,x3,x5} /\
        ~COLLINEAR {x1,x3,x6} /\
        ~COLLINEAR {x2,x3,x4} /\
        ~COLLINEAR {x2,x3,x5} /\
        ~COLLINEAR {x2,x3,x6} /\
        ~COLLINEAR {x4,x5,x1} /\
        ~COLLINEAR {x4,x5,x2} /\
        ~COLLINEAR {x4,x5,x3} /\
        ~COLLINEAR {x4,x6,x1} /\
        ~COLLINEAR {x4,x6,x2} /\
        ~COLLINEAR {x4,x6,x3} /\
        ~COLLINEAR {x5,x6,x1} /\
        ~COLLINEAR {x5,x6,x2} /\
        ~COLLINEAR {x5,x6,x3}
        ==> projective_conic con /\
            x1 IN con /\ x2 IN con /\ x3 IN con /\
            x4 IN con /\ x5 IN con /\ x6 IN con /\
            COLLINEAR {x1,x9,x5} /\
            COLLINEAR {x1,x8,x6} /\
            COLLINEAR {x2,x9,x4} /\
            COLLINEAR {x2,x7,x6} /\
            COLLINEAR {x3,x8,x4} /\
            COLLINEAR {x3,x7,x5}
            ==> COLLINEAR {x7,x8,x9}`,
  ("@binding:100/pascal.ml:423:4:PASCAL:0", {miz|parameter x7 be point;
!con x1 x2 x3 x4 x5 (x6 :?801296) x6 x8 x9.
    ~COLLINEAR {x1, x2, x4} /\
    ~COLLINEAR {x1, x2, x5} /\
    ~COLLINEAR {x1, x2, x6} /\
    ~COLLINEAR {x1, x3, x4} /\
    ~COLLINEAR {x1, x3, x5} /\
    ~COLLINEAR {x1, x3, x6} /\
    ~COLLINEAR {x2, x3, x4} /\
    ~COLLINEAR {x2, x3, x5} /\
    ~COLLINEAR {x2, x3, x6} /\
    ~COLLINEAR {x4, x5, x1} /\
    ~COLLINEAR {x4, x5, x2} /\
    ~COLLINEAR {x4, x5, x3} /\
    ~COLLINEAR {x4, x6, x1} /\
    ~COLLINEAR {x4, x6, x2} /\
    ~COLLINEAR {x4, x6, x3} /\
    ~COLLINEAR {x5, x6, x1} /\
    ~COLLINEAR {x5, x6, x2} /\
    ~COLLINEAR {x5, x6, x3}
    ==> projective_conic con /\
        x1 IN con /\
        x2 IN con /\
        x3 IN con /\
        x4 IN con /\
        x5 IN con /\
        x6 IN con /\
        COLLINEAR {x1, x9, x5} /\
        COLLINEAR {x1, x8, x6} /\
        COLLINEAR {x2, x9, x4} /\
        COLLINEAR {x2, x7, x6} /\
        COLLINEAR {x3, x8, x4} /\
        COLLINEAR {x3, x7, x5}
    ==> COLLINEAR {x7, x8, x9} [1]
proof
  !con x1 x2 x6 x4 x3 x5 x8 x9.
      ~COLLINEAR {x1, x2, x4} /\
      ~COLLINEAR {x1, x2, x5} /\
      ~COLLINEAR {x1, x2, x6} /\
      ~COLLINEAR {x1, x3, x4} /\
      ~COLLINEAR {x1, x3, x5} /\
      ~COLLINEAR {x1, x3, x6} /\
      ~COLLINEAR {x2, x3, x4} /\
      ~COLLINEAR {x2, x3, x5} /\
      ~COLLINEAR {x2, x3, x6} /\
      ~COLLINEAR {x4, x5, x1} /\
      ~COLLINEAR {x4, x5, x2} /\
      ~COLLINEAR {x4, x5, x3} /\
      ~COLLINEAR {x4, x6, x1} /\
      ~COLLINEAR {x4, x6, x2} /\
      ~COLLINEAR {x4, x6, x3} /\
      ~COLLINEAR {x5, x6, x1} /\
      ~COLLINEAR {x5, x6, x2} /\
      ~COLLINEAR {x5, x6, x3}
      ==> projective_conic con /\
          x1 IN con /\
          x2 IN con /\
          x3 IN con /\
          x4 IN con /\
          x5 IN con /\
          x6 IN con /\
          COLLINEAR {x1, x9, x5} /\
          COLLINEAR {x1, x8, x6} /\
          COLLINEAR {x2, x9, x4} /\
          COLLINEAR {x2, x7, x6} /\
          COLLINEAR {x3, x8, x4} /\
          COLLINEAR {x3, x7, x5}
      ==> COLLINEAR {x7, x8, x9} [2]
  proof
    let con be point->bool;
    let x1 x2 x6 x4 x3 x5 x8 x9 be point;
    ~COLLINEAR {x1, x2, x4} /\
    ~COLLINEAR {x1, x2, x5} /\
    ~COLLINEAR {x1, x2, x6} /\
    ~COLLINEAR {x1, x3, x4} /\
    ~COLLINEAR {x1, x3, x5} /\
    ~COLLINEAR {x1, x3, x6} /\
    ~COLLINEAR {x2, x3, x4} /\
    ~COLLINEAR {x2, x3, x5} /\
    ~COLLINEAR {x2, x3, x6} /\
    ~COLLINEAR {x4, x5, x1} /\
    ~COLLINEAR {x4, x5, x2} /\
    ~COLLINEAR {x4, x5, x3} /\
    ~COLLINEAR {x4, x6, x1} /\
    ~COLLINEAR {x4, x6, x2} /\
    ~COLLINEAR {x4, x6, x3} /\
    ~COLLINEAR {x5, x6, x1} /\
    ~COLLINEAR {x5, x6, x2} /\
    ~COLLINEAR {x5, x6, x3}
    ==> projective_conic con /\
    x1 IN con /\
    x2 IN con /\
    x3 IN con /\
    x4 IN con /\
    x5 IN con /\
    x6 IN con /\
    COLLINEAR {x1, x9, x5} /\
    COLLINEAR {x1, x8, x6} /\
    COLLINEAR {x2, x9, x4} /\
    COLLINEAR {x2, x7, x6} /\
    COLLINEAR {x3, x8, x4} /\
    COLLINEAR {x3, x7, x5}
    ==> COLLINEAR {x7, x8, x9} [3]
    proof
      assume ~COLLINEAR {x1, x2, x4} /\
             ~COLLINEAR {x1, x2, x5} /\
             ~COLLINEAR {x1, x2, x6} /\
             ~COLLINEAR {x1, x3, x4} /\
             ~COLLINEAR {x1, x3, x5} /\
             ~COLLINEAR {x1, x3, x6} /\
             ~COLLINEAR {x2, x3, x4} /\
             ~COLLINEAR {x2, x3, x5} /\
             ~COLLINEAR {x2, x3, x6} /\
             ~COLLINEAR {x4, x5, x1} /\
             ~COLLINEAR {x4, x5, x2} /\
             ~COLLINEAR {x4, x5, x3} /\
             ~COLLINEAR {x4, x6, x1} /\
             ~COLLINEAR {x4, x6, x2} /\
             ~COLLINEAR {x4, x6, x3} /\
             ~COLLINEAR {x5, x6, x1} /\
             ~COLLINEAR {x5, x6, x2} /\
             ~COLLINEAR {x5, x6, x3} [4];
      COLLINEAR {x1, x9, x5} /\
      COLLINEAR {x1, x8, x6} /\
      COLLINEAR {x2, x9, x4} /\
      COLLINEAR {x2, x7, x6} /\
      COLLINEAR {x3, x8, x4} /\
      COLLINEAR {x3, x7, x5}
      ==> ~COLLINEAR {x7, x8, x9}
      ==> ~COLLINEAR {x2, x5, x7} /\
          ~COLLINEAR {x1, x2, x5} /\
          ~COLLINEAR {x1, x3, x6} /\
          ~COLLINEAR {x2, x4, x6} /\
          ~COLLINEAR {x3, x4, x5} /\
          ~COLLINEAR {x1, x5, x7} /\
          ~COLLINEAR {x2, x5, x9} /\
          ~COLLINEAR {x1, x2, x6} /\
          ~COLLINEAR {x3, x6, x8} /\
          ~COLLINEAR {x2, x4, x5} /\
          ~COLLINEAR {x2, x4, x7} /\
          ~COLLINEAR {x2, x6, x8} /\
          ~COLLINEAR {x3, x4, x6} /\
          ~COLLINEAR {x3, x5, x8} /\
          ~COLLINEAR {x1, x3, x5} [5]
      proof
        assume COLLINEAR {x1, x9, x5} /\
               COLLINEAR {x1, x8, x6} /\
               COLLINEAR {x2, x9, x4} /\
               COLLINEAR {x2, x7, x6} /\
               COLLINEAR {x3, x8, x4} /\
               COLLINEAR {x3, x7, x5} [6];
        assume ~COLLINEAR {x7, x8, x9} [7];
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x2$2) (homop x4$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x2$3) (homop x4$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x2$1) (homop x4$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x2$3) (homop x4$2))))
           (real_mul (homop x1$2) (real_mul (homop x2$1) (homop x4$3))))
          (real_mul (homop x1$3) (real_mul (homop x2$2) (homop x4$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x2$2) (homop x5$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x2$3) (homop x5$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x2$1) (homop x5$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x2$3) (homop x5$2))))
           (real_mul (homop x1$2) (real_mul (homop x2$1) (homop x5$3))))
          (real_mul (homop x1$3) (real_mul (homop x2$2) (homop x5$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x2$2) (homop x6$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x2$3) (homop x6$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x2$1) (homop x6$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x2$3) (homop x6$2))))
           (real_mul (homop x1$2) (real_mul (homop x2$1) (homop x6$3))))
          (real_mul (homop x1$3) (real_mul (homop x2$2) (homop x6$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x3$2) (homop x4$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x3$3) (homop x4$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x3$1) (homop x4$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x3$3) (homop x4$2))))
           (real_mul (homop x1$2) (real_mul (homop x3$1) (homop x4$3))))
          (real_mul (homop x1$3) (real_mul (homop x3$2) (homop x4$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x3$2) (homop x5$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x3$3) (homop x5$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x3$1) (homop x5$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x3$3) (homop x5$2))))
           (real_mul (homop x1$2) (real_mul (homop x3$1) (homop x5$3))))
          (real_mul (homop x1$3) (real_mul (homop x3$2) (homop x5$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x3$2) (homop x6$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x3$3) (homop x6$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x3$1) (homop x6$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x3$3) (homop x6$2))))
           (real_mul (homop x1$2) (real_mul (homop x3$1) (homop x6$3))))
          (real_mul (homop x1$3) (real_mul (homop x3$2) (homop x6$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x2$1) (real_mul (homop x3$2) (homop x4$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x3$3) (homop x4$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x3$1) (homop x4$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x3$3) (homop x4$2))))
           (real_mul (homop x2$2) (real_mul (homop x3$1) (homop x4$3))))
          (real_mul (homop x2$3) (real_mul (homop x3$2) (homop x4$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x2$1) (real_mul (homop x3$2) (homop x5$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x3$3) (homop x5$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x3$1) (homop x5$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x3$3) (homop x5$2))))
           (real_mul (homop x2$2) (real_mul (homop x3$1) (homop x5$3))))
          (real_mul (homop x2$3) (real_mul (homop x3$2) (homop x5$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x2$1) (real_mul (homop x3$2) (homop x6$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x3$3) (homop x6$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x3$1) (homop x6$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x3$3) (homop x6$2))))
           (real_mul (homop x2$2) (real_mul (homop x3$1) (homop x6$3))))
          (real_mul (homop x2$3) (real_mul (homop x3$2) (homop x6$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x5$2) (homop x1$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x5$3) (homop x1$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x5$1) (homop x1$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x5$3) (homop x1$2))))
           (real_mul (homop x4$2) (real_mul (homop x5$1) (homop x1$3))))
          (real_mul (homop x4$3) (real_mul (homop x5$2) (homop x1$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x5$2) (homop x2$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x5$3) (homop x2$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x5$1) (homop x2$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x5$3) (homop x2$2))))
           (real_mul (homop x4$2) (real_mul (homop x5$1) (homop x2$3))))
          (real_mul (homop x4$3) (real_mul (homop x5$2) (homop x2$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x5$2) (homop x3$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x5$3) (homop x3$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x5$1) (homop x3$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x5$3) (homop x3$2))))
           (real_mul (homop x4$2) (real_mul (homop x5$1) (homop x3$3))))
          (real_mul (homop x4$3) (real_mul (homop x5$2) (homop x3$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x6$2) (homop x1$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x6$3) (homop x1$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x6$1) (homop x1$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x6$3) (homop x1$2))))
           (real_mul (homop x4$2) (real_mul (homop x6$1) (homop x1$3))))
          (real_mul (homop x4$3) (real_mul (homop x6$2) (homop x1$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x6$2) (homop x2$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x6$3) (homop x2$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x6$1) (homop x2$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x6$3) (homop x2$2))))
           (real_mul (homop x4$2) (real_mul (homop x6$1) (homop x2$3))))
          (real_mul (homop x4$3) (real_mul (homop x6$2) (homop x2$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x6$2) (homop x3$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x6$3) (homop x3$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x6$1) (homop x3$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x6$3) (homop x3$2))))
           (real_mul (homop x4$2) (real_mul (homop x6$1) (homop x3$3))))
          (real_mul (homop x4$3) (real_mul (homop x6$2) (homop x3$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x5$1) (real_mul (homop x6$2) (homop x1$3)))
          (real_add
           (real_mul (homop x5$2) (real_mul (homop x6$3) (homop x1$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x5$3)
             (real_mul (homop x6$1) (homop x1$2)))
            (real_mul (homop x5$1)
            (real_mul (homop x6$3) (homop x1$2))))
           (real_mul (homop x5$2) (real_mul (homop x6$1) (homop x1$3))))
          (real_mul (homop x5$3) (real_mul (homop x6$2) (homop x1$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x5$1) (real_mul (homop x6$2) (homop x2$3)))
          (real_add
           (real_mul (homop x5$2) (real_mul (homop x6$3) (homop x2$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x5$3)
             (real_mul (homop x6$1) (homop x2$2)))
            (real_mul (homop x5$1)
            (real_mul (homop x6$3) (homop x2$2))))
           (real_mul (homop x5$2) (real_mul (homop x6$1) (homop x2$3))))
          (real_mul (homop x5$3) (real_mul (homop x6$2) (homop x2$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x5$1) (real_mul (homop x6$2) (homop x3$3)))
          (real_add
           (real_mul (homop x5$2) (real_mul (homop x6$3) (homop x3$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x5$3)
             (real_mul (homop x6$1) (homop x3$2)))
            (real_mul (homop x5$1)
            (real_mul (homop x6$3) (homop x3$2))))
           (real_mul (homop x5$2) (real_mul (homop x6$1) (homop x3$3))))
          (real_mul (homop x5$3) (real_mul (homop x6$2) (homop x3$1))))) =
          (real_of_num 0))
        ==> ~(real_add
              (real_mul (homop x7$1)
              (real_mul (homop x8$2) (homop x9$3)))
              (real_add
               (real_mul (homop x7$2)
               (real_mul (homop x8$3) (homop x9$1)))
              (real_sub
               (real_sub
                (real_sub
                 (real_mul (homop x7$3)
                 (real_mul (homop x8$1) (homop x9$2)))
                (real_mul (homop x7$1)
                (real_mul (homop x8$3) (homop x9$2))))
               (real_mul (homop x7$2)
               (real_mul (homop x8$1) (homop x9$3))))
              (real_mul (homop x7$3)
              (real_mul (homop x8$2) (homop x9$1))))) =
              (real_of_num 0))
        ==> real_add
            (real_mul (homop x1$1)
            (real_mul (homop x9$2) (homop x5$3)))
            (real_add
             (real_mul (homop x1$2)
             (real_mul (homop x9$3) (homop x5$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x1$3)
               (real_mul (homop x9$1) (homop x5$2)))
              (real_mul (homop x1$1)
              (real_mul (homop x9$3) (homop x5$2))))
             (real_mul (homop x1$2)
             (real_mul (homop x9$1) (homop x5$3))))
            (real_mul (homop x1$3)
            (real_mul (homop x9$2) (homop x5$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x1$1)
            (real_mul (homop x8$2) (homop x6$3)))
            (real_add
             (real_mul (homop x1$2)
             (real_mul (homop x8$3) (homop x6$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x1$3)
               (real_mul (homop x8$1) (homop x6$2)))
              (real_mul (homop x1$1)
              (real_mul (homop x8$3) (homop x6$2))))
             (real_mul (homop x1$2)
             (real_mul (homop x8$1) (homop x6$3))))
            (real_mul (homop x1$3)
            (real_mul (homop x8$2) (homop x6$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x2$1)
            (real_mul (homop x9$2) (homop x4$3)))
            (real_add
             (real_mul (homop x2$2)
             (real_mul (homop x9$3) (homop x4$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x2$3)
               (real_mul (homop x9$1) (homop x4$2)))
              (real_mul (homop x2$1)
              (real_mul (homop x9$3) (homop x4$2))))
             (real_mul (homop x2$2)
             (real_mul (homop x9$1) (homop x4$3))))
            (real_mul (homop x2$3)
            (real_mul (homop x9$2) (homop x4$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x2$1)
            (real_mul (homop x7$2) (homop x6$3)))
            (real_add
             (real_mul (homop x2$2)
             (real_mul (homop x7$3) (homop x6$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x2$3)
               (real_mul (homop x7$1) (homop x6$2)))
              (real_mul (homop x2$1)
              (real_mul (homop x7$3) (homop x6$2))))
             (real_mul (homop x2$2)
             (real_mul (homop x7$1) (homop x6$3))))
            (real_mul (homop x2$3)
            (real_mul (homop x7$2) (homop x6$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x3$1)
            (real_mul (homop x8$2) (homop x4$3)))
            (real_add
             (real_mul (homop x3$2)
             (real_mul (homop x8$3) (homop x4$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x3$3)
               (real_mul (homop x8$1) (homop x4$2)))
              (real_mul (homop x3$1)
              (real_mul (homop x8$3) (homop x4$2))))
             (real_mul (homop x3$2)
             (real_mul (homop x8$1) (homop x4$3))))
            (real_mul (homop x3$3)
            (real_mul (homop x8$2) (homop x4$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x3$1)
            (real_mul (homop x7$2) (homop x5$3)))
            (real_add
             (real_mul (homop x3$2)
             (real_mul (homop x7$3) (homop x5$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x3$3)
               (real_mul (homop x7$1) (homop x5$2)))
              (real_mul (homop x3$1)
              (real_mul (homop x7$3) (homop x5$2))))
             (real_mul (homop x3$2)
             (real_mul (homop x7$1) (homop x5$3))))
            (real_mul (homop x3$3)
            (real_mul (homop x7$2) (homop x5$1))))) =
            (real_of_num 0)
        ==> ~(real_add
              (real_mul (homop x2$1)
              (real_mul (homop x5$2) (homop x7$3)))
              (real_add
               (real_mul (homop x2$2)
               (real_mul (homop x5$3) (homop x7$1)))
              (real_sub
               (real_sub
                (real_sub
                 (real_mul (homop x2$3)
                 (real_mul (homop x5$1) (homop x7$2)))
                (real_mul (homop x2$1)
                (real_mul (homop x5$3) (homop x7$2))))
               (real_mul (homop x2$2)
               (real_mul (homop x5$1) (homop x7$3))))
              (real_mul (homop x2$3)
              (real_mul (homop x5$2) (homop x7$1))))) =
              (real_of_num 0)) [8] from CONV_TAC REAL_RING;
        ~COLLINEAR {x1, x2, x4} /\
        ~COLLINEAR {x1, x2, x5} /\
        ~COLLINEAR {x1, x2, x6} /\
        ~COLLINEAR {x1, x3, x4} /\
        ~COLLINEAR {x1, x3, x5} /\
        ~COLLINEAR {x1, x3, x6} /\
        ~COLLINEAR {x2, x3, x4} /\
        ~COLLINEAR {x2, x3, x5} /\
        ~COLLINEAR {x2, x3, x6} /\
        ~COLLINEAR {x4, x5, x1} /\
        ~COLLINEAR {x4, x5, x2} /\
        ~COLLINEAR {x4, x5, x3} /\
        ~COLLINEAR {x4, x6, x1} /\
        ~COLLINEAR {x4, x6, x2} /\
        ~COLLINEAR {x4, x6, x3} /\
        ~COLLINEAR {x5, x6, x1} /\
        ~COLLINEAR {x5, x6, x2} /\
        ~COLLINEAR {x5, x6, x3}
        ==> ~COLLINEAR {x7, x8, x9}
        ==> COLLINEAR {x1, x9, x5} /\
            COLLINEAR {x1, x8, x6} /\
            COLLINEAR {x2, x9, x4} /\
            COLLINEAR {x2, x7, x6} /\
            COLLINEAR {x3, x8, x4} /\
            COLLINEAR {x3, x7, x5}
        ==> ~COLLINEAR {x2, x5, x7} [9]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [COLLINEAR_BRACKET; bracket; DET_3; VECTOR_3]),8;
        ~COLLINEAR {x2, x5, x7} [10]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),4,7,6,9;
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x2$2) (homop x4$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x2$3) (homop x4$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x2$1) (homop x4$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x2$3) (homop x4$2))))
           (real_mul (homop x1$2) (real_mul (homop x2$1) (homop x4$3))))
          (real_mul (homop x1$3) (real_mul (homop x2$2) (homop x4$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x2$2) (homop x5$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x2$3) (homop x5$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x2$1) (homop x5$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x2$3) (homop x5$2))))
           (real_mul (homop x1$2) (real_mul (homop x2$1) (homop x5$3))))
          (real_mul (homop x1$3) (real_mul (homop x2$2) (homop x5$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x2$2) (homop x6$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x2$3) (homop x6$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x2$1) (homop x6$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x2$3) (homop x6$2))))
           (real_mul (homop x1$2) (real_mul (homop x2$1) (homop x6$3))))
          (real_mul (homop x1$3) (real_mul (homop x2$2) (homop x6$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x3$2) (homop x4$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x3$3) (homop x4$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x3$1) (homop x4$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x3$3) (homop x4$2))))
           (real_mul (homop x1$2) (real_mul (homop x3$1) (homop x4$3))))
          (real_mul (homop x1$3) (real_mul (homop x3$2) (homop x4$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x3$2) (homop x5$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x3$3) (homop x5$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x3$1) (homop x5$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x3$3) (homop x5$2))))
           (real_mul (homop x1$2) (real_mul (homop x3$1) (homop x5$3))))
          (real_mul (homop x1$3) (real_mul (homop x3$2) (homop x5$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x3$2) (homop x6$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x3$3) (homop x6$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x3$1) (homop x6$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x3$3) (homop x6$2))))
           (real_mul (homop x1$2) (real_mul (homop x3$1) (homop x6$3))))
          (real_mul (homop x1$3) (real_mul (homop x3$2) (homop x6$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x2$1) (real_mul (homop x3$2) (homop x4$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x3$3) (homop x4$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x3$1) (homop x4$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x3$3) (homop x4$2))))
           (real_mul (homop x2$2) (real_mul (homop x3$1) (homop x4$3))))
          (real_mul (homop x2$3) (real_mul (homop x3$2) (homop x4$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x2$1) (real_mul (homop x3$2) (homop x5$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x3$3) (homop x5$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x3$1) (homop x5$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x3$3) (homop x5$2))))
           (real_mul (homop x2$2) (real_mul (homop x3$1) (homop x5$3))))
          (real_mul (homop x2$3) (real_mul (homop x3$2) (homop x5$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x2$1) (real_mul (homop x3$2) (homop x6$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x3$3) (homop x6$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x3$1) (homop x6$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x3$3) (homop x6$2))))
           (real_mul (homop x2$2) (real_mul (homop x3$1) (homop x6$3))))
          (real_mul (homop x2$3) (real_mul (homop x3$2) (homop x6$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x5$2) (homop x1$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x5$3) (homop x1$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x5$1) (homop x1$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x5$3) (homop x1$2))))
           (real_mul (homop x4$2) (real_mul (homop x5$1) (homop x1$3))))
          (real_mul (homop x4$3) (real_mul (homop x5$2) (homop x1$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x5$2) (homop x2$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x5$3) (homop x2$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x5$1) (homop x2$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x5$3) (homop x2$2))))
           (real_mul (homop x4$2) (real_mul (homop x5$1) (homop x2$3))))
          (real_mul (homop x4$3) (real_mul (homop x5$2) (homop x2$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x5$2) (homop x3$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x5$3) (homop x3$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x5$1) (homop x3$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x5$3) (homop x3$2))))
           (real_mul (homop x4$2) (real_mul (homop x5$1) (homop x3$3))))
          (real_mul (homop x4$3) (real_mul (homop x5$2) (homop x3$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x6$2) (homop x1$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x6$3) (homop x1$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x6$1) (homop x1$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x6$3) (homop x1$2))))
           (real_mul (homop x4$2) (real_mul (homop x6$1) (homop x1$3))))
          (real_mul (homop x4$3) (real_mul (homop x6$2) (homop x1$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x6$2) (homop x2$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x6$3) (homop x2$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x6$1) (homop x2$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x6$3) (homop x2$2))))
           (real_mul (homop x4$2) (real_mul (homop x6$1) (homop x2$3))))
          (real_mul (homop x4$3) (real_mul (homop x6$2) (homop x2$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x6$2) (homop x3$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x6$3) (homop x3$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x6$1) (homop x3$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x6$3) (homop x3$2))))
           (real_mul (homop x4$2) (real_mul (homop x6$1) (homop x3$3))))
          (real_mul (homop x4$3) (real_mul (homop x6$2) (homop x3$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x5$1) (real_mul (homop x6$2) (homop x1$3)))
          (real_add
           (real_mul (homop x5$2) (real_mul (homop x6$3) (homop x1$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x5$3)
             (real_mul (homop x6$1) (homop x1$2)))
            (real_mul (homop x5$1)
            (real_mul (homop x6$3) (homop x1$2))))
           (real_mul (homop x5$2) (real_mul (homop x6$1) (homop x1$3))))
          (real_mul (homop x5$3) (real_mul (homop x6$2) (homop x1$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x5$1) (real_mul (homop x6$2) (homop x2$3)))
          (real_add
           (real_mul (homop x5$2) (real_mul (homop x6$3) (homop x2$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x5$3)
             (real_mul (homop x6$1) (homop x2$2)))
            (real_mul (homop x5$1)
            (real_mul (homop x6$3) (homop x2$2))))
           (real_mul (homop x5$2) (real_mul (homop x6$1) (homop x2$3))))
          (real_mul (homop x5$3) (real_mul (homop x6$2) (homop x2$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x5$1) (real_mul (homop x6$2) (homop x3$3)))
          (real_add
           (real_mul (homop x5$2) (real_mul (homop x6$3) (homop x3$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x5$3)
             (real_mul (homop x6$1) (homop x3$2)))
            (real_mul (homop x5$1)
            (real_mul (homop x6$3) (homop x3$2))))
           (real_mul (homop x5$2) (real_mul (homop x6$1) (homop x3$3))))
          (real_mul (homop x5$3) (real_mul (homop x6$2) (homop x3$1))))) =
          (real_of_num 0))
        ==> ~(real_add
              (real_mul (homop x7$1)
              (real_mul (homop x8$2) (homop x9$3)))
              (real_add
               (real_mul (homop x7$2)
               (real_mul (homop x8$3) (homop x9$1)))
              (real_sub
               (real_sub
                (real_sub
                 (real_mul (homop x7$3)
                 (real_mul (homop x8$1) (homop x9$2)))
                (real_mul (homop x7$1)
                (real_mul (homop x8$3) (homop x9$2))))
               (real_mul (homop x7$2)
               (real_mul (homop x8$1) (homop x9$3))))
              (real_mul (homop x7$3)
              (real_mul (homop x8$2) (homop x9$1))))) =
              (real_of_num 0))
        ==> real_add
            (real_mul (homop x1$1)
            (real_mul (homop x9$2) (homop x5$3)))
            (real_add
             (real_mul (homop x1$2)
             (real_mul (homop x9$3) (homop x5$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x1$3)
               (real_mul (homop x9$1) (homop x5$2)))
              (real_mul (homop x1$1)
              (real_mul (homop x9$3) (homop x5$2))))
             (real_mul (homop x1$2)
             (real_mul (homop x9$1) (homop x5$3))))
            (real_mul (homop x1$3)
            (real_mul (homop x9$2) (homop x5$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x1$1)
            (real_mul (homop x8$2) (homop x6$3)))
            (real_add
             (real_mul (homop x1$2)
             (real_mul (homop x8$3) (homop x6$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x1$3)
               (real_mul (homop x8$1) (homop x6$2)))
              (real_mul (homop x1$1)
              (real_mul (homop x8$3) (homop x6$2))))
             (real_mul (homop x1$2)
             (real_mul (homop x8$1) (homop x6$3))))
            (real_mul (homop x1$3)
            (real_mul (homop x8$2) (homop x6$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x2$1)
            (real_mul (homop x9$2) (homop x4$3)))
            (real_add
             (real_mul (homop x2$2)
             (real_mul (homop x9$3) (homop x4$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x2$3)
               (real_mul (homop x9$1) (homop x4$2)))
              (real_mul (homop x2$1)
              (real_mul (homop x9$3) (homop x4$2))))
             (real_mul (homop x2$2)
             (real_mul (homop x9$1) (homop x4$3))))
            (real_mul (homop x2$3)
            (real_mul (homop x9$2) (homop x4$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x2$1)
            (real_mul (homop x7$2) (homop x6$3)))
            (real_add
             (real_mul (homop x2$2)
             (real_mul (homop x7$3) (homop x6$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x2$3)
               (real_mul (homop x7$1) (homop x6$2)))
              (real_mul (homop x2$1)
              (real_mul (homop x7$3) (homop x6$2))))
             (real_mul (homop x2$2)
             (real_mul (homop x7$1) (homop x6$3))))
            (real_mul (homop x2$3)
            (real_mul (homop x7$2) (homop x6$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x3$1)
            (real_mul (homop x8$2) (homop x4$3)))
            (real_add
             (real_mul (homop x3$2)
             (real_mul (homop x8$3) (homop x4$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x3$3)
               (real_mul (homop x8$1) (homop x4$2)))
              (real_mul (homop x3$1)
              (real_mul (homop x8$3) (homop x4$2))))
             (real_mul (homop x3$2)
             (real_mul (homop x8$1) (homop x4$3))))
            (real_mul (homop x3$3)
            (real_mul (homop x8$2) (homop x4$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x3$1)
            (real_mul (homop x7$2) (homop x5$3)))
            (real_add
             (real_mul (homop x3$2)
             (real_mul (homop x7$3) (homop x5$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x3$3)
               (real_mul (homop x7$1) (homop x5$2)))
              (real_mul (homop x3$1)
              (real_mul (homop x7$3) (homop x5$2))))
             (real_mul (homop x3$2)
             (real_mul (homop x7$1) (homop x5$3))))
            (real_mul (homop x3$3)
            (real_mul (homop x7$2) (homop x5$1))))) =
            (real_of_num 0)
        ==> ~(real_add
              (real_mul (homop x1$1)
              (real_mul (homop x2$2) (homop x5$3)))
              (real_add
               (real_mul (homop x1$2)
               (real_mul (homop x2$3) (homop x5$1)))
              (real_sub
               (real_sub
                (real_sub
                 (real_mul (homop x1$3)
                 (real_mul (homop x2$1) (homop x5$2)))
                (real_mul (homop x1$1)
                (real_mul (homop x2$3) (homop x5$2))))
               (real_mul (homop x1$2)
               (real_mul (homop x2$1) (homop x5$3))))
              (real_mul (homop x1$3)
              (real_mul (homop x2$2) (homop x5$1))))) =
              (real_of_num 0)) [11] from CONV_TAC REAL_RING;
        ~COLLINEAR {x1, x2, x4} /\
        ~COLLINEAR {x1, x2, x5} /\
        ~COLLINEAR {x1, x2, x6} /\
        ~COLLINEAR {x1, x3, x4} /\
        ~COLLINEAR {x1, x3, x5} /\
        ~COLLINEAR {x1, x3, x6} /\
        ~COLLINEAR {x2, x3, x4} /\
        ~COLLINEAR {x2, x3, x5} /\
        ~COLLINEAR {x2, x3, x6} /\
        ~COLLINEAR {x4, x5, x1} /\
        ~COLLINEAR {x4, x5, x2} /\
        ~COLLINEAR {x4, x5, x3} /\
        ~COLLINEAR {x4, x6, x1} /\
        ~COLLINEAR {x4, x6, x2} /\
        ~COLLINEAR {x4, x6, x3} /\
        ~COLLINEAR {x5, x6, x1} /\
        ~COLLINEAR {x5, x6, x2} /\
        ~COLLINEAR {x5, x6, x3}
        ==> ~COLLINEAR {x7, x8, x9}
        ==> COLLINEAR {x1, x9, x5} /\
            COLLINEAR {x1, x8, x6} /\
            COLLINEAR {x2, x9, x4} /\
            COLLINEAR {x2, x7, x6} /\
            COLLINEAR {x3, x8, x4} /\
            COLLINEAR {x3, x7, x5}
        ==> ~COLLINEAR {x1, x2, x5} [12]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [COLLINEAR_BRACKET; bracket; DET_3; VECTOR_3]),11;
        ~COLLINEAR {x1, x2, x5} [13]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),4,7,6,12;
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x2$2) (homop x4$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x2$3) (homop x4$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x2$1) (homop x4$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x2$3) (homop x4$2))))
           (real_mul (homop x1$2) (real_mul (homop x2$1) (homop x4$3))))
          (real_mul (homop x1$3) (real_mul (homop x2$2) (homop x4$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x2$2) (homop x5$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x2$3) (homop x5$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x2$1) (homop x5$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x2$3) (homop x5$2))))
           (real_mul (homop x1$2) (real_mul (homop x2$1) (homop x5$3))))
          (real_mul (homop x1$3) (real_mul (homop x2$2) (homop x5$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x2$2) (homop x6$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x2$3) (homop x6$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x2$1) (homop x6$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x2$3) (homop x6$2))))
           (real_mul (homop x1$2) (real_mul (homop x2$1) (homop x6$3))))
          (real_mul (homop x1$3) (real_mul (homop x2$2) (homop x6$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x3$2) (homop x4$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x3$3) (homop x4$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x3$1) (homop x4$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x3$3) (homop x4$2))))
           (real_mul (homop x1$2) (real_mul (homop x3$1) (homop x4$3))))
          (real_mul (homop x1$3) (real_mul (homop x3$2) (homop x4$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x3$2) (homop x5$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x3$3) (homop x5$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x3$1) (homop x5$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x3$3) (homop x5$2))))
           (real_mul (homop x1$2) (real_mul (homop x3$1) (homop x5$3))))
          (real_mul (homop x1$3) (real_mul (homop x3$2) (homop x5$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x3$2) (homop x6$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x3$3) (homop x6$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x3$1) (homop x6$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x3$3) (homop x6$2))))
           (real_mul (homop x1$2) (real_mul (homop x3$1) (homop x6$3))))
          (real_mul (homop x1$3) (real_mul (homop x3$2) (homop x6$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x2$1) (real_mul (homop x3$2) (homop x4$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x3$3) (homop x4$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x3$1) (homop x4$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x3$3) (homop x4$2))))
           (real_mul (homop x2$2) (real_mul (homop x3$1) (homop x4$3))))
          (real_mul (homop x2$3) (real_mul (homop x3$2) (homop x4$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x2$1) (real_mul (homop x3$2) (homop x5$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x3$3) (homop x5$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x3$1) (homop x5$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x3$3) (homop x5$2))))
           (real_mul (homop x2$2) (real_mul (homop x3$1) (homop x5$3))))
          (real_mul (homop x2$3) (real_mul (homop x3$2) (homop x5$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x2$1) (real_mul (homop x3$2) (homop x6$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x3$3) (homop x6$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x3$1) (homop x6$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x3$3) (homop x6$2))))
           (real_mul (homop x2$2) (real_mul (homop x3$1) (homop x6$3))))
          (real_mul (homop x2$3) (real_mul (homop x3$2) (homop x6$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x5$2) (homop x1$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x5$3) (homop x1$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x5$1) (homop x1$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x5$3) (homop x1$2))))
           (real_mul (homop x4$2) (real_mul (homop x5$1) (homop x1$3))))
          (real_mul (homop x4$3) (real_mul (homop x5$2) (homop x1$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x5$2) (homop x2$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x5$3) (homop x2$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x5$1) (homop x2$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x5$3) (homop x2$2))))
           (real_mul (homop x4$2) (real_mul (homop x5$1) (homop x2$3))))
          (real_mul (homop x4$3) (real_mul (homop x5$2) (homop x2$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x5$2) (homop x3$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x5$3) (homop x3$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x5$1) (homop x3$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x5$3) (homop x3$2))))
           (real_mul (homop x4$2) (real_mul (homop x5$1) (homop x3$3))))
          (real_mul (homop x4$3) (real_mul (homop x5$2) (homop x3$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x6$2) (homop x1$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x6$3) (homop x1$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x6$1) (homop x1$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x6$3) (homop x1$2))))
           (real_mul (homop x4$2) (real_mul (homop x6$1) (homop x1$3))))
          (real_mul (homop x4$3) (real_mul (homop x6$2) (homop x1$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x6$2) (homop x2$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x6$3) (homop x2$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x6$1) (homop x2$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x6$3) (homop x2$2))))
           (real_mul (homop x4$2) (real_mul (homop x6$1) (homop x2$3))))
          (real_mul (homop x4$3) (real_mul (homop x6$2) (homop x2$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x6$2) (homop x3$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x6$3) (homop x3$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x6$1) (homop x3$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x6$3) (homop x3$2))))
           (real_mul (homop x4$2) (real_mul (homop x6$1) (homop x3$3))))
          (real_mul (homop x4$3) (real_mul (homop x6$2) (homop x3$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x5$1) (real_mul (homop x6$2) (homop x1$3)))
          (real_add
           (real_mul (homop x5$2) (real_mul (homop x6$3) (homop x1$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x5$3)
             (real_mul (homop x6$1) (homop x1$2)))
            (real_mul (homop x5$1)
            (real_mul (homop x6$3) (homop x1$2))))
           (real_mul (homop x5$2) (real_mul (homop x6$1) (homop x1$3))))
          (real_mul (homop x5$3) (real_mul (homop x6$2) (homop x1$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x5$1) (real_mul (homop x6$2) (homop x2$3)))
          (real_add
           (real_mul (homop x5$2) (real_mul (homop x6$3) (homop x2$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x5$3)
             (real_mul (homop x6$1) (homop x2$2)))
            (real_mul (homop x5$1)
            (real_mul (homop x6$3) (homop x2$2))))
           (real_mul (homop x5$2) (real_mul (homop x6$1) (homop x2$3))))
          (real_mul (homop x5$3) (real_mul (homop x6$2) (homop x2$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x5$1) (real_mul (homop x6$2) (homop x3$3)))
          (real_add
           (real_mul (homop x5$2) (real_mul (homop x6$3) (homop x3$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x5$3)
             (real_mul (homop x6$1) (homop x3$2)))
            (real_mul (homop x5$1)
            (real_mul (homop x6$3) (homop x3$2))))
           (real_mul (homop x5$2) (real_mul (homop x6$1) (homop x3$3))))
          (real_mul (homop x5$3) (real_mul (homop x6$2) (homop x3$1))))) =
          (real_of_num 0))
        ==> ~(real_add
              (real_mul (homop x7$1)
              (real_mul (homop x8$2) (homop x9$3)))
              (real_add
               (real_mul (homop x7$2)
               (real_mul (homop x8$3) (homop x9$1)))
              (real_sub
               (real_sub
                (real_sub
                 (real_mul (homop x7$3)
                 (real_mul (homop x8$1) (homop x9$2)))
                (real_mul (homop x7$1)
                (real_mul (homop x8$3) (homop x9$2))))
               (real_mul (homop x7$2)
               (real_mul (homop x8$1) (homop x9$3))))
              (real_mul (homop x7$3)
              (real_mul (homop x8$2) (homop x9$1))))) =
              (real_of_num 0))
        ==> real_add
            (real_mul (homop x1$1)
            (real_mul (homop x9$2) (homop x5$3)))
            (real_add
             (real_mul (homop x1$2)
             (real_mul (homop x9$3) (homop x5$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x1$3)
               (real_mul (homop x9$1) (homop x5$2)))
              (real_mul (homop x1$1)
              (real_mul (homop x9$3) (homop x5$2))))
             (real_mul (homop x1$2)
             (real_mul (homop x9$1) (homop x5$3))))
            (real_mul (homop x1$3)
            (real_mul (homop x9$2) (homop x5$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x1$1)
            (real_mul (homop x8$2) (homop x6$3)))
            (real_add
             (real_mul (homop x1$2)
             (real_mul (homop x8$3) (homop x6$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x1$3)
               (real_mul (homop x8$1) (homop x6$2)))
              (real_mul (homop x1$1)
              (real_mul (homop x8$3) (homop x6$2))))
             (real_mul (homop x1$2)
             (real_mul (homop x8$1) (homop x6$3))))
            (real_mul (homop x1$3)
            (real_mul (homop x8$2) (homop x6$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x2$1)
            (real_mul (homop x9$2) (homop x4$3)))
            (real_add
             (real_mul (homop x2$2)
             (real_mul (homop x9$3) (homop x4$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x2$3)
               (real_mul (homop x9$1) (homop x4$2)))
              (real_mul (homop x2$1)
              (real_mul (homop x9$3) (homop x4$2))))
             (real_mul (homop x2$2)
             (real_mul (homop x9$1) (homop x4$3))))
            (real_mul (homop x2$3)
            (real_mul (homop x9$2) (homop x4$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x2$1)
            (real_mul (homop x7$2) (homop x6$3)))
            (real_add
             (real_mul (homop x2$2)
             (real_mul (homop x7$3) (homop x6$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x2$3)
               (real_mul (homop x7$1) (homop x6$2)))
              (real_mul (homop x2$1)
              (real_mul (homop x7$3) (homop x6$2))))
             (real_mul (homop x2$2)
             (real_mul (homop x7$1) (homop x6$3))))
            (real_mul (homop x2$3)
            (real_mul (homop x7$2) (homop x6$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x3$1)
            (real_mul (homop x8$2) (homop x4$3)))
            (real_add
             (real_mul (homop x3$2)
             (real_mul (homop x8$3) (homop x4$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x3$3)
               (real_mul (homop x8$1) (homop x4$2)))
              (real_mul (homop x3$1)
              (real_mul (homop x8$3) (homop x4$2))))
             (real_mul (homop x3$2)
             (real_mul (homop x8$1) (homop x4$3))))
            (real_mul (homop x3$3)
            (real_mul (homop x8$2) (homop x4$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x3$1)
            (real_mul (homop x7$2) (homop x5$3)))
            (real_add
             (real_mul (homop x3$2)
             (real_mul (homop x7$3) (homop x5$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x3$3)
               (real_mul (homop x7$1) (homop x5$2)))
              (real_mul (homop x3$1)
              (real_mul (homop x7$3) (homop x5$2))))
             (real_mul (homop x3$2)
             (real_mul (homop x7$1) (homop x5$3))))
            (real_mul (homop x3$3)
            (real_mul (homop x7$2) (homop x5$1))))) =
            (real_of_num 0)
        ==> ~(real_add
              (real_mul (homop x1$1)
              (real_mul (homop x3$2) (homop x6$3)))
              (real_add
               (real_mul (homop x1$2)
               (real_mul (homop x3$3) (homop x6$1)))
              (real_sub
               (real_sub
                (real_sub
                 (real_mul (homop x1$3)
                 (real_mul (homop x3$1) (homop x6$2)))
                (real_mul (homop x1$1)
                (real_mul (homop x3$3) (homop x6$2))))
               (real_mul (homop x1$2)
               (real_mul (homop x3$1) (homop x6$3))))
              (real_mul (homop x1$3)
              (real_mul (homop x3$2) (homop x6$1))))) =
              (real_of_num 0)) [14] from CONV_TAC REAL_RING;
        ~COLLINEAR {x1, x2, x4} /\
        ~COLLINEAR {x1, x2, x5} /\
        ~COLLINEAR {x1, x2, x6} /\
        ~COLLINEAR {x1, x3, x4} /\
        ~COLLINEAR {x1, x3, x5} /\
        ~COLLINEAR {x1, x3, x6} /\
        ~COLLINEAR {x2, x3, x4} /\
        ~COLLINEAR {x2, x3, x5} /\
        ~COLLINEAR {x2, x3, x6} /\
        ~COLLINEAR {x4, x5, x1} /\
        ~COLLINEAR {x4, x5, x2} /\
        ~COLLINEAR {x4, x5, x3} /\
        ~COLLINEAR {x4, x6, x1} /\
        ~COLLINEAR {x4, x6, x2} /\
        ~COLLINEAR {x4, x6, x3} /\
        ~COLLINEAR {x5, x6, x1} /\
        ~COLLINEAR {x5, x6, x2} /\
        ~COLLINEAR {x5, x6, x3}
        ==> ~COLLINEAR {x7, x8, x9}
        ==> COLLINEAR {x1, x9, x5} /\
            COLLINEAR {x1, x8, x6} /\
            COLLINEAR {x2, x9, x4} /\
            COLLINEAR {x2, x7, x6} /\
            COLLINEAR {x3, x8, x4} /\
            COLLINEAR {x3, x7, x5}
        ==> ~COLLINEAR {x1, x3, x6} [15]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [COLLINEAR_BRACKET; bracket; DET_3; VECTOR_3]),14;
        ~COLLINEAR {x1, x3, x6} [16]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),4,7,6,15;
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x2$2) (homop x4$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x2$3) (homop x4$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x2$1) (homop x4$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x2$3) (homop x4$2))))
           (real_mul (homop x1$2) (real_mul (homop x2$1) (homop x4$3))))
          (real_mul (homop x1$3) (real_mul (homop x2$2) (homop x4$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x2$2) (homop x5$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x2$3) (homop x5$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x2$1) (homop x5$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x2$3) (homop x5$2))))
           (real_mul (homop x1$2) (real_mul (homop x2$1) (homop x5$3))))
          (real_mul (homop x1$3) (real_mul (homop x2$2) (homop x5$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x2$2) (homop x6$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x2$3) (homop x6$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x2$1) (homop x6$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x2$3) (homop x6$2))))
           (real_mul (homop x1$2) (real_mul (homop x2$1) (homop x6$3))))
          (real_mul (homop x1$3) (real_mul (homop x2$2) (homop x6$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x3$2) (homop x4$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x3$3) (homop x4$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x3$1) (homop x4$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x3$3) (homop x4$2))))
           (real_mul (homop x1$2) (real_mul (homop x3$1) (homop x4$3))))
          (real_mul (homop x1$3) (real_mul (homop x3$2) (homop x4$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x3$2) (homop x5$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x3$3) (homop x5$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x3$1) (homop x5$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x3$3) (homop x5$2))))
           (real_mul (homop x1$2) (real_mul (homop x3$1) (homop x5$3))))
          (real_mul (homop x1$3) (real_mul (homop x3$2) (homop x5$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x3$2) (homop x6$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x3$3) (homop x6$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x3$1) (homop x6$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x3$3) (homop x6$2))))
           (real_mul (homop x1$2) (real_mul (homop x3$1) (homop x6$3))))
          (real_mul (homop x1$3) (real_mul (homop x3$2) (homop x6$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x2$1) (real_mul (homop x3$2) (homop x4$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x3$3) (homop x4$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x3$1) (homop x4$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x3$3) (homop x4$2))))
           (real_mul (homop x2$2) (real_mul (homop x3$1) (homop x4$3))))
          (real_mul (homop x2$3) (real_mul (homop x3$2) (homop x4$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x2$1) (real_mul (homop x3$2) (homop x5$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x3$3) (homop x5$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x3$1) (homop x5$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x3$3) (homop x5$2))))
           (real_mul (homop x2$2) (real_mul (homop x3$1) (homop x5$3))))
          (real_mul (homop x2$3) (real_mul (homop x3$2) (homop x5$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x2$1) (real_mul (homop x3$2) (homop x6$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x3$3) (homop x6$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x3$1) (homop x6$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x3$3) (homop x6$2))))
           (real_mul (homop x2$2) (real_mul (homop x3$1) (homop x6$3))))
          (real_mul (homop x2$3) (real_mul (homop x3$2) (homop x6$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x5$2) (homop x1$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x5$3) (homop x1$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x5$1) (homop x1$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x5$3) (homop x1$2))))
           (real_mul (homop x4$2) (real_mul (homop x5$1) (homop x1$3))))
          (real_mul (homop x4$3) (real_mul (homop x5$2) (homop x1$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x5$2) (homop x2$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x5$3) (homop x2$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x5$1) (homop x2$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x5$3) (homop x2$2))))
           (real_mul (homop x4$2) (real_mul (homop x5$1) (homop x2$3))))
          (real_mul (homop x4$3) (real_mul (homop x5$2) (homop x2$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x5$2) (homop x3$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x5$3) (homop x3$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x5$1) (homop x3$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x5$3) (homop x3$2))))
           (real_mul (homop x4$2) (real_mul (homop x5$1) (homop x3$3))))
          (real_mul (homop x4$3) (real_mul (homop x5$2) (homop x3$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x6$2) (homop x1$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x6$3) (homop x1$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x6$1) (homop x1$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x6$3) (homop x1$2))))
           (real_mul (homop x4$2) (real_mul (homop x6$1) (homop x1$3))))
          (real_mul (homop x4$3) (real_mul (homop x6$2) (homop x1$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x6$2) (homop x2$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x6$3) (homop x2$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x6$1) (homop x2$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x6$3) (homop x2$2))))
           (real_mul (homop x4$2) (real_mul (homop x6$1) (homop x2$3))))
          (real_mul (homop x4$3) (real_mul (homop x6$2) (homop x2$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x6$2) (homop x3$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x6$3) (homop x3$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x6$1) (homop x3$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x6$3) (homop x3$2))))
           (real_mul (homop x4$2) (real_mul (homop x6$1) (homop x3$3))))
          (real_mul (homop x4$3) (real_mul (homop x6$2) (homop x3$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x5$1) (real_mul (homop x6$2) (homop x1$3)))
          (real_add
           (real_mul (homop x5$2) (real_mul (homop x6$3) (homop x1$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x5$3)
             (real_mul (homop x6$1) (homop x1$2)))
            (real_mul (homop x5$1)
            (real_mul (homop x6$3) (homop x1$2))))
           (real_mul (homop x5$2) (real_mul (homop x6$1) (homop x1$3))))
          (real_mul (homop x5$3) (real_mul (homop x6$2) (homop x1$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x5$1) (real_mul (homop x6$2) (homop x2$3)))
          (real_add
           (real_mul (homop x5$2) (real_mul (homop x6$3) (homop x2$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x5$3)
             (real_mul (homop x6$1) (homop x2$2)))
            (real_mul (homop x5$1)
            (real_mul (homop x6$3) (homop x2$2))))
           (real_mul (homop x5$2) (real_mul (homop x6$1) (homop x2$3))))
          (real_mul (homop x5$3) (real_mul (homop x6$2) (homop x2$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x5$1) (real_mul (homop x6$2) (homop x3$3)))
          (real_add
           (real_mul (homop x5$2) (real_mul (homop x6$3) (homop x3$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x5$3)
             (real_mul (homop x6$1) (homop x3$2)))
            (real_mul (homop x5$1)
            (real_mul (homop x6$3) (homop x3$2))))
           (real_mul (homop x5$2) (real_mul (homop x6$1) (homop x3$3))))
          (real_mul (homop x5$3) (real_mul (homop x6$2) (homop x3$1))))) =
          (real_of_num 0))
        ==> ~(real_add
              (real_mul (homop x7$1)
              (real_mul (homop x8$2) (homop x9$3)))
              (real_add
               (real_mul (homop x7$2)
               (real_mul (homop x8$3) (homop x9$1)))
              (real_sub
               (real_sub
                (real_sub
                 (real_mul (homop x7$3)
                 (real_mul (homop x8$1) (homop x9$2)))
                (real_mul (homop x7$1)
                (real_mul (homop x8$3) (homop x9$2))))
               (real_mul (homop x7$2)
               (real_mul (homop x8$1) (homop x9$3))))
              (real_mul (homop x7$3)
              (real_mul (homop x8$2) (homop x9$1))))) =
              (real_of_num 0))
        ==> real_add
            (real_mul (homop x1$1)
            (real_mul (homop x9$2) (homop x5$3)))
            (real_add
             (real_mul (homop x1$2)
             (real_mul (homop x9$3) (homop x5$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x1$3)
               (real_mul (homop x9$1) (homop x5$2)))
              (real_mul (homop x1$1)
              (real_mul (homop x9$3) (homop x5$2))))
             (real_mul (homop x1$2)
             (real_mul (homop x9$1) (homop x5$3))))
            (real_mul (homop x1$3)
            (real_mul (homop x9$2) (homop x5$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x1$1)
            (real_mul (homop x8$2) (homop x6$3)))
            (real_add
             (real_mul (homop x1$2)
             (real_mul (homop x8$3) (homop x6$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x1$3)
               (real_mul (homop x8$1) (homop x6$2)))
              (real_mul (homop x1$1)
              (real_mul (homop x8$3) (homop x6$2))))
             (real_mul (homop x1$2)
             (real_mul (homop x8$1) (homop x6$3))))
            (real_mul (homop x1$3)
            (real_mul (homop x8$2) (homop x6$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x2$1)
            (real_mul (homop x9$2) (homop x4$3)))
            (real_add
             (real_mul (homop x2$2)
             (real_mul (homop x9$3) (homop x4$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x2$3)
               (real_mul (homop x9$1) (homop x4$2)))
              (real_mul (homop x2$1)
              (real_mul (homop x9$3) (homop x4$2))))
             (real_mul (homop x2$2)
             (real_mul (homop x9$1) (homop x4$3))))
            (real_mul (homop x2$3)
            (real_mul (homop x9$2) (homop x4$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x2$1)
            (real_mul (homop x7$2) (homop x6$3)))
            (real_add
             (real_mul (homop x2$2)
             (real_mul (homop x7$3) (homop x6$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x2$3)
               (real_mul (homop x7$1) (homop x6$2)))
              (real_mul (homop x2$1)
              (real_mul (homop x7$3) (homop x6$2))))
             (real_mul (homop x2$2)
             (real_mul (homop x7$1) (homop x6$3))))
            (real_mul (homop x2$3)
            (real_mul (homop x7$2) (homop x6$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x3$1)
            (real_mul (homop x8$2) (homop x4$3)))
            (real_add
             (real_mul (homop x3$2)
             (real_mul (homop x8$3) (homop x4$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x3$3)
               (real_mul (homop x8$1) (homop x4$2)))
              (real_mul (homop x3$1)
              (real_mul (homop x8$3) (homop x4$2))))
             (real_mul (homop x3$2)
             (real_mul (homop x8$1) (homop x4$3))))
            (real_mul (homop x3$3)
            (real_mul (homop x8$2) (homop x4$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x3$1)
            (real_mul (homop x7$2) (homop x5$3)))
            (real_add
             (real_mul (homop x3$2)
             (real_mul (homop x7$3) (homop x5$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x3$3)
               (real_mul (homop x7$1) (homop x5$2)))
              (real_mul (homop x3$1)
              (real_mul (homop x7$3) (homop x5$2))))
             (real_mul (homop x3$2)
             (real_mul (homop x7$1) (homop x5$3))))
            (real_mul (homop x3$3)
            (real_mul (homop x7$2) (homop x5$1))))) =
            (real_of_num 0)
        ==> ~(real_add
              (real_mul (homop x2$1)
              (real_mul (homop x4$2) (homop x6$3)))
              (real_add
               (real_mul (homop x2$2)
               (real_mul (homop x4$3) (homop x6$1)))
              (real_sub
               (real_sub
                (real_sub
                 (real_mul (homop x2$3)
                 (real_mul (homop x4$1) (homop x6$2)))
                (real_mul (homop x2$1)
                (real_mul (homop x4$3) (homop x6$2))))
               (real_mul (homop x2$2)
               (real_mul (homop x4$1) (homop x6$3))))
              (real_mul (homop x2$3)
              (real_mul (homop x4$2) (homop x6$1))))) =
              (real_of_num 0)) [17] from CONV_TAC REAL_RING;
        ~COLLINEAR {x1, x2, x4} /\
        ~COLLINEAR {x1, x2, x5} /\
        ~COLLINEAR {x1, x2, x6} /\
        ~COLLINEAR {x1, x3, x4} /\
        ~COLLINEAR {x1, x3, x5} /\
        ~COLLINEAR {x1, x3, x6} /\
        ~COLLINEAR {x2, x3, x4} /\
        ~COLLINEAR {x2, x3, x5} /\
        ~COLLINEAR {x2, x3, x6} /\
        ~COLLINEAR {x4, x5, x1} /\
        ~COLLINEAR {x4, x5, x2} /\
        ~COLLINEAR {x4, x5, x3} /\
        ~COLLINEAR {x4, x6, x1} /\
        ~COLLINEAR {x4, x6, x2} /\
        ~COLLINEAR {x4, x6, x3} /\
        ~COLLINEAR {x5, x6, x1} /\
        ~COLLINEAR {x5, x6, x2} /\
        ~COLLINEAR {x5, x6, x3}
        ==> ~COLLINEAR {x7, x8, x9}
        ==> COLLINEAR {x1, x9, x5} /\
            COLLINEAR {x1, x8, x6} /\
            COLLINEAR {x2, x9, x4} /\
            COLLINEAR {x2, x7, x6} /\
            COLLINEAR {x3, x8, x4} /\
            COLLINEAR {x3, x7, x5}
        ==> ~COLLINEAR {x2, x4, x6} [18]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [COLLINEAR_BRACKET; bracket; DET_3; VECTOR_3]),17;
        ~COLLINEAR {x2, x4, x6} [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),4,7,6,18;
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x2$2) (homop x4$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x2$3) (homop x4$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x2$1) (homop x4$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x2$3) (homop x4$2))))
           (real_mul (homop x1$2) (real_mul (homop x2$1) (homop x4$3))))
          (real_mul (homop x1$3) (real_mul (homop x2$2) (homop x4$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x2$2) (homop x5$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x2$3) (homop x5$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x2$1) (homop x5$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x2$3) (homop x5$2))))
           (real_mul (homop x1$2) (real_mul (homop x2$1) (homop x5$3))))
          (real_mul (homop x1$3) (real_mul (homop x2$2) (homop x5$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x2$2) (homop x6$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x2$3) (homop x6$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x2$1) (homop x6$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x2$3) (homop x6$2))))
           (real_mul (homop x1$2) (real_mul (homop x2$1) (homop x6$3))))
          (real_mul (homop x1$3) (real_mul (homop x2$2) (homop x6$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x3$2) (homop x4$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x3$3) (homop x4$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x3$1) (homop x4$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x3$3) (homop x4$2))))
           (real_mul (homop x1$2) (real_mul (homop x3$1) (homop x4$3))))
          (real_mul (homop x1$3) (real_mul (homop x3$2) (homop x4$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x3$2) (homop x5$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x3$3) (homop x5$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x3$1) (homop x5$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x3$3) (homop x5$2))))
           (real_mul (homop x1$2) (real_mul (homop x3$1) (homop x5$3))))
          (real_mul (homop x1$3) (real_mul (homop x3$2) (homop x5$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x3$2) (homop x6$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x3$3) (homop x6$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x3$1) (homop x6$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x3$3) (homop x6$2))))
           (real_mul (homop x1$2) (real_mul (homop x3$1) (homop x6$3))))
          (real_mul (homop x1$3) (real_mul (homop x3$2) (homop x6$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x2$1) (real_mul (homop x3$2) (homop x4$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x3$3) (homop x4$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x3$1) (homop x4$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x3$3) (homop x4$2))))
           (real_mul (homop x2$2) (real_mul (homop x3$1) (homop x4$3))))
          (real_mul (homop x2$3) (real_mul (homop x3$2) (homop x4$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x2$1) (real_mul (homop x3$2) (homop x5$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x3$3) (homop x5$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x3$1) (homop x5$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x3$3) (homop x5$2))))
           (real_mul (homop x2$2) (real_mul (homop x3$1) (homop x5$3))))
          (real_mul (homop x2$3) (real_mul (homop x3$2) (homop x5$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x2$1) (real_mul (homop x3$2) (homop x6$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x3$3) (homop x6$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x3$1) (homop x6$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x3$3) (homop x6$2))))
           (real_mul (homop x2$2) (real_mul (homop x3$1) (homop x6$3))))
          (real_mul (homop x2$3) (real_mul (homop x3$2) (homop x6$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x5$2) (homop x1$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x5$3) (homop x1$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x5$1) (homop x1$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x5$3) (homop x1$2))))
           (real_mul (homop x4$2) (real_mul (homop x5$1) (homop x1$3))))
          (real_mul (homop x4$3) (real_mul (homop x5$2) (homop x1$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x5$2) (homop x2$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x5$3) (homop x2$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x5$1) (homop x2$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x5$3) (homop x2$2))))
           (real_mul (homop x4$2) (real_mul (homop x5$1) (homop x2$3))))
          (real_mul (homop x4$3) (real_mul (homop x5$2) (homop x2$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x5$2) (homop x3$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x5$3) (homop x3$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x5$1) (homop x3$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x5$3) (homop x3$2))))
           (real_mul (homop x4$2) (real_mul (homop x5$1) (homop x3$3))))
          (real_mul (homop x4$3) (real_mul (homop x5$2) (homop x3$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x6$2) (homop x1$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x6$3) (homop x1$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x6$1) (homop x1$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x6$3) (homop x1$2))))
           (real_mul (homop x4$2) (real_mul (homop x6$1) (homop x1$3))))
          (real_mul (homop x4$3) (real_mul (homop x6$2) (homop x1$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x6$2) (homop x2$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x6$3) (homop x2$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x6$1) (homop x2$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x6$3) (homop x2$2))))
           (real_mul (homop x4$2) (real_mul (homop x6$1) (homop x2$3))))
          (real_mul (homop x4$3) (real_mul (homop x6$2) (homop x2$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x6$2) (homop x3$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x6$3) (homop x3$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x6$1) (homop x3$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x6$3) (homop x3$2))))
           (real_mul (homop x4$2) (real_mul (homop x6$1) (homop x3$3))))
          (real_mul (homop x4$3) (real_mul (homop x6$2) (homop x3$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x5$1) (real_mul (homop x6$2) (homop x1$3)))
          (real_add
           (real_mul (homop x5$2) (real_mul (homop x6$3) (homop x1$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x5$3)
             (real_mul (homop x6$1) (homop x1$2)))
            (real_mul (homop x5$1)
            (real_mul (homop x6$3) (homop x1$2))))
           (real_mul (homop x5$2) (real_mul (homop x6$1) (homop x1$3))))
          (real_mul (homop x5$3) (real_mul (homop x6$2) (homop x1$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x5$1) (real_mul (homop x6$2) (homop x2$3)))
          (real_add
           (real_mul (homop x5$2) (real_mul (homop x6$3) (homop x2$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x5$3)
             (real_mul (homop x6$1) (homop x2$2)))
            (real_mul (homop x5$1)
            (real_mul (homop x6$3) (homop x2$2))))
           (real_mul (homop x5$2) (real_mul (homop x6$1) (homop x2$3))))
          (real_mul (homop x5$3) (real_mul (homop x6$2) (homop x2$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x5$1) (real_mul (homop x6$2) (homop x3$3)))
          (real_add
           (real_mul (homop x5$2) (real_mul (homop x6$3) (homop x3$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x5$3)
             (real_mul (homop x6$1) (homop x3$2)))
            (real_mul (homop x5$1)
            (real_mul (homop x6$3) (homop x3$2))))
           (real_mul (homop x5$2) (real_mul (homop x6$1) (homop x3$3))))
          (real_mul (homop x5$3) (real_mul (homop x6$2) (homop x3$1))))) =
          (real_of_num 0))
        ==> ~(real_add
              (real_mul (homop x7$1)
              (real_mul (homop x8$2) (homop x9$3)))
              (real_add
               (real_mul (homop x7$2)
               (real_mul (homop x8$3) (homop x9$1)))
              (real_sub
               (real_sub
                (real_sub
                 (real_mul (homop x7$3)
                 (real_mul (homop x8$1) (homop x9$2)))
                (real_mul (homop x7$1)
                (real_mul (homop x8$3) (homop x9$2))))
               (real_mul (homop x7$2)
               (real_mul (homop x8$1) (homop x9$3))))
              (real_mul (homop x7$3)
              (real_mul (homop x8$2) (homop x9$1))))) =
              (real_of_num 0))
        ==> real_add
            (real_mul (homop x1$1)
            (real_mul (homop x9$2) (homop x5$3)))
            (real_add
             (real_mul (homop x1$2)
             (real_mul (homop x9$3) (homop x5$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x1$3)
               (real_mul (homop x9$1) (homop x5$2)))
              (real_mul (homop x1$1)
              (real_mul (homop x9$3) (homop x5$2))))
             (real_mul (homop x1$2)
             (real_mul (homop x9$1) (homop x5$3))))
            (real_mul (homop x1$3)
            (real_mul (homop x9$2) (homop x5$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x1$1)
            (real_mul (homop x8$2) (homop x6$3)))
            (real_add
             (real_mul (homop x1$2)
             (real_mul (homop x8$3) (homop x6$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x1$3)
               (real_mul (homop x8$1) (homop x6$2)))
              (real_mul (homop x1$1)
              (real_mul (homop x8$3) (homop x6$2))))
             (real_mul (homop x1$2)
             (real_mul (homop x8$1) (homop x6$3))))
            (real_mul (homop x1$3)
            (real_mul (homop x8$2) (homop x6$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x2$1)
            (real_mul (homop x9$2) (homop x4$3)))
            (real_add
             (real_mul (homop x2$2)
             (real_mul (homop x9$3) (homop x4$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x2$3)
               (real_mul (homop x9$1) (homop x4$2)))
              (real_mul (homop x2$1)
              (real_mul (homop x9$3) (homop x4$2))))
             (real_mul (homop x2$2)
             (real_mul (homop x9$1) (homop x4$3))))
            (real_mul (homop x2$3)
            (real_mul (homop x9$2) (homop x4$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x2$1)
            (real_mul (homop x7$2) (homop x6$3)))
            (real_add
             (real_mul (homop x2$2)
             (real_mul (homop x7$3) (homop x6$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x2$3)
               (real_mul (homop x7$1) (homop x6$2)))
              (real_mul (homop x2$1)
              (real_mul (homop x7$3) (homop x6$2))))
             (real_mul (homop x2$2)
             (real_mul (homop x7$1) (homop x6$3))))
            (real_mul (homop x2$3)
            (real_mul (homop x7$2) (homop x6$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x3$1)
            (real_mul (homop x8$2) (homop x4$3)))
            (real_add
             (real_mul (homop x3$2)
             (real_mul (homop x8$3) (homop x4$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x3$3)
               (real_mul (homop x8$1) (homop x4$2)))
              (real_mul (homop x3$1)
              (real_mul (homop x8$3) (homop x4$2))))
             (real_mul (homop x3$2)
             (real_mul (homop x8$1) (homop x4$3))))
            (real_mul (homop x3$3)
            (real_mul (homop x8$2) (homop x4$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x3$1)
            (real_mul (homop x7$2) (homop x5$3)))
            (real_add
             (real_mul (homop x3$2)
             (real_mul (homop x7$3) (homop x5$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x3$3)
               (real_mul (homop x7$1) (homop x5$2)))
              (real_mul (homop x3$1)
              (real_mul (homop x7$3) (homop x5$2))))
             (real_mul (homop x3$2)
             (real_mul (homop x7$1) (homop x5$3))))
            (real_mul (homop x3$3)
            (real_mul (homop x7$2) (homop x5$1))))) =
            (real_of_num 0)
        ==> ~(real_add
              (real_mul (homop x3$1)
              (real_mul (homop x4$2) (homop x5$3)))
              (real_add
               (real_mul (homop x3$2)
               (real_mul (homop x4$3) (homop x5$1)))
              (real_sub
               (real_sub
                (real_sub
                 (real_mul (homop x3$3)
                 (real_mul (homop x4$1) (homop x5$2)))
                (real_mul (homop x3$1)
                (real_mul (homop x4$3) (homop x5$2))))
               (real_mul (homop x3$2)
               (real_mul (homop x4$1) (homop x5$3))))
              (real_mul (homop x3$3)
              (real_mul (homop x4$2) (homop x5$1))))) =
              (real_of_num 0)) [20] from CONV_TAC REAL_RING;
        ~COLLINEAR {x1, x2, x4} /\
        ~COLLINEAR {x1, x2, x5} /\
        ~COLLINEAR {x1, x2, x6} /\
        ~COLLINEAR {x1, x3, x4} /\
        ~COLLINEAR {x1, x3, x5} /\
        ~COLLINEAR {x1, x3, x6} /\
        ~COLLINEAR {x2, x3, x4} /\
        ~COLLINEAR {x2, x3, x5} /\
        ~COLLINEAR {x2, x3, x6} /\
        ~COLLINEAR {x4, x5, x1} /\
        ~COLLINEAR {x4, x5, x2} /\
        ~COLLINEAR {x4, x5, x3} /\
        ~COLLINEAR {x4, x6, x1} /\
        ~COLLINEAR {x4, x6, x2} /\
        ~COLLINEAR {x4, x6, x3} /\
        ~COLLINEAR {x5, x6, x1} /\
        ~COLLINEAR {x5, x6, x2} /\
        ~COLLINEAR {x5, x6, x3}
        ==> ~COLLINEAR {x7, x8, x9}
        ==> COLLINEAR {x1, x9, x5} /\
            COLLINEAR {x1, x8, x6} /\
            COLLINEAR {x2, x9, x4} /\
            COLLINEAR {x2, x7, x6} /\
            COLLINEAR {x3, x8, x4} /\
            COLLINEAR {x3, x7, x5}
        ==> ~COLLINEAR {x3, x4, x5} [21]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [COLLINEAR_BRACKET; bracket; DET_3; VECTOR_3]),20;
        ~COLLINEAR {x3, x4, x5} [22]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),4,7,6,21;
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x2$2) (homop x4$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x2$3) (homop x4$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x2$1) (homop x4$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x2$3) (homop x4$2))))
           (real_mul (homop x1$2) (real_mul (homop x2$1) (homop x4$3))))
          (real_mul (homop x1$3) (real_mul (homop x2$2) (homop x4$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x2$2) (homop x5$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x2$3) (homop x5$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x2$1) (homop x5$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x2$3) (homop x5$2))))
           (real_mul (homop x1$2) (real_mul (homop x2$1) (homop x5$3))))
          (real_mul (homop x1$3) (real_mul (homop x2$2) (homop x5$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x2$2) (homop x6$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x2$3) (homop x6$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x2$1) (homop x6$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x2$3) (homop x6$2))))
           (real_mul (homop x1$2) (real_mul (homop x2$1) (homop x6$3))))
          (real_mul (homop x1$3) (real_mul (homop x2$2) (homop x6$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x3$2) (homop x4$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x3$3) (homop x4$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x3$1) (homop x4$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x3$3) (homop x4$2))))
           (real_mul (homop x1$2) (real_mul (homop x3$1) (homop x4$3))))
          (real_mul (homop x1$3) (real_mul (homop x3$2) (homop x4$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x3$2) (homop x5$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x3$3) (homop x5$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x3$1) (homop x5$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x3$3) (homop x5$2))))
           (real_mul (homop x1$2) (real_mul (homop x3$1) (homop x5$3))))
          (real_mul (homop x1$3) (real_mul (homop x3$2) (homop x5$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x3$2) (homop x6$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x3$3) (homop x6$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x3$1) (homop x6$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x3$3) (homop x6$2))))
           (real_mul (homop x1$2) (real_mul (homop x3$1) (homop x6$3))))
          (real_mul (homop x1$3) (real_mul (homop x3$2) (homop x6$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x2$1) (real_mul (homop x3$2) (homop x4$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x3$3) (homop x4$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x3$1) (homop x4$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x3$3) (homop x4$2))))
           (real_mul (homop x2$2) (real_mul (homop x3$1) (homop x4$3))))
          (real_mul (homop x2$3) (real_mul (homop x3$2) (homop x4$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x2$1) (real_mul (homop x3$2) (homop x5$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x3$3) (homop x5$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x3$1) (homop x5$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x3$3) (homop x5$2))))
           (real_mul (homop x2$2) (real_mul (homop x3$1) (homop x5$3))))
          (real_mul (homop x2$3) (real_mul (homop x3$2) (homop x5$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x2$1) (real_mul (homop x3$2) (homop x6$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x3$3) (homop x6$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x3$1) (homop x6$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x3$3) (homop x6$2))))
           (real_mul (homop x2$2) (real_mul (homop x3$1) (homop x6$3))))
          (real_mul (homop x2$3) (real_mul (homop x3$2) (homop x6$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x5$2) (homop x1$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x5$3) (homop x1$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x5$1) (homop x1$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x5$3) (homop x1$2))))
           (real_mul (homop x4$2) (real_mul (homop x5$1) (homop x1$3))))
          (real_mul (homop x4$3) (real_mul (homop x5$2) (homop x1$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x5$2) (homop x2$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x5$3) (homop x2$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x5$1) (homop x2$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x5$3) (homop x2$2))))
           (real_mul (homop x4$2) (real_mul (homop x5$1) (homop x2$3))))
          (real_mul (homop x4$3) (real_mul (homop x5$2) (homop x2$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x5$2) (homop x3$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x5$3) (homop x3$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x5$1) (homop x3$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x5$3) (homop x3$2))))
           (real_mul (homop x4$2) (real_mul (homop x5$1) (homop x3$3))))
          (real_mul (homop x4$3) (real_mul (homop x5$2) (homop x3$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x6$2) (homop x1$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x6$3) (homop x1$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x6$1) (homop x1$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x6$3) (homop x1$2))))
           (real_mul (homop x4$2) (real_mul (homop x6$1) (homop x1$3))))
          (real_mul (homop x4$3) (real_mul (homop x6$2) (homop x1$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x6$2) (homop x2$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x6$3) (homop x2$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x6$1) (homop x2$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x6$3) (homop x2$2))))
           (real_mul (homop x4$2) (real_mul (homop x6$1) (homop x2$3))))
          (real_mul (homop x4$3) (real_mul (homop x6$2) (homop x2$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x6$2) (homop x3$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x6$3) (homop x3$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x6$1) (homop x3$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x6$3) (homop x3$2))))
           (real_mul (homop x4$2) (real_mul (homop x6$1) (homop x3$3))))
          (real_mul (homop x4$3) (real_mul (homop x6$2) (homop x3$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x5$1) (real_mul (homop x6$2) (homop x1$3)))
          (real_add
           (real_mul (homop x5$2) (real_mul (homop x6$3) (homop x1$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x5$3)
             (real_mul (homop x6$1) (homop x1$2)))
            (real_mul (homop x5$1)
            (real_mul (homop x6$3) (homop x1$2))))
           (real_mul (homop x5$2) (real_mul (homop x6$1) (homop x1$3))))
          (real_mul (homop x5$3) (real_mul (homop x6$2) (homop x1$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x5$1) (real_mul (homop x6$2) (homop x2$3)))
          (real_add
           (real_mul (homop x5$2) (real_mul (homop x6$3) (homop x2$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x5$3)
             (real_mul (homop x6$1) (homop x2$2)))
            (real_mul (homop x5$1)
            (real_mul (homop x6$3) (homop x2$2))))
           (real_mul (homop x5$2) (real_mul (homop x6$1) (homop x2$3))))
          (real_mul (homop x5$3) (real_mul (homop x6$2) (homop x2$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x5$1) (real_mul (homop x6$2) (homop x3$3)))
          (real_add
           (real_mul (homop x5$2) (real_mul (homop x6$3) (homop x3$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x5$3)
             (real_mul (homop x6$1) (homop x3$2)))
            (real_mul (homop x5$1)
            (real_mul (homop x6$3) (homop x3$2))))
           (real_mul (homop x5$2) (real_mul (homop x6$1) (homop x3$3))))
          (real_mul (homop x5$3) (real_mul (homop x6$2) (homop x3$1))))) =
          (real_of_num 0))
        ==> ~(real_add
              (real_mul (homop x7$1)
              (real_mul (homop x8$2) (homop x9$3)))
              (real_add
               (real_mul (homop x7$2)
               (real_mul (homop x8$3) (homop x9$1)))
              (real_sub
               (real_sub
                (real_sub
                 (real_mul (homop x7$3)
                 (real_mul (homop x8$1) (homop x9$2)))
                (real_mul (homop x7$1)
                (real_mul (homop x8$3) (homop x9$2))))
               (real_mul (homop x7$2)
               (real_mul (homop x8$1) (homop x9$3))))
              (real_mul (homop x7$3)
              (real_mul (homop x8$2) (homop x9$1))))) =
              (real_of_num 0))
        ==> real_add
            (real_mul (homop x1$1)
            (real_mul (homop x9$2) (homop x5$3)))
            (real_add
             (real_mul (homop x1$2)
             (real_mul (homop x9$3) (homop x5$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x1$3)
               (real_mul (homop x9$1) (homop x5$2)))
              (real_mul (homop x1$1)
              (real_mul (homop x9$3) (homop x5$2))))
             (real_mul (homop x1$2)
             (real_mul (homop x9$1) (homop x5$3))))
            (real_mul (homop x1$3)
            (real_mul (homop x9$2) (homop x5$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x1$1)
            (real_mul (homop x8$2) (homop x6$3)))
            (real_add
             (real_mul (homop x1$2)
             (real_mul (homop x8$3) (homop x6$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x1$3)
               (real_mul (homop x8$1) (homop x6$2)))
              (real_mul (homop x1$1)
              (real_mul (homop x8$3) (homop x6$2))))
             (real_mul (homop x1$2)
             (real_mul (homop x8$1) (homop x6$3))))
            (real_mul (homop x1$3)
            (real_mul (homop x8$2) (homop x6$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x2$1)
            (real_mul (homop x9$2) (homop x4$3)))
            (real_add
             (real_mul (homop x2$2)
             (real_mul (homop x9$3) (homop x4$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x2$3)
               (real_mul (homop x9$1) (homop x4$2)))
              (real_mul (homop x2$1)
              (real_mul (homop x9$3) (homop x4$2))))
             (real_mul (homop x2$2)
             (real_mul (homop x9$1) (homop x4$3))))
            (real_mul (homop x2$3)
            (real_mul (homop x9$2) (homop x4$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x2$1)
            (real_mul (homop x7$2) (homop x6$3)))
            (real_add
             (real_mul (homop x2$2)
             (real_mul (homop x7$3) (homop x6$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x2$3)
               (real_mul (homop x7$1) (homop x6$2)))
              (real_mul (homop x2$1)
              (real_mul (homop x7$3) (homop x6$2))))
             (real_mul (homop x2$2)
             (real_mul (homop x7$1) (homop x6$3))))
            (real_mul (homop x2$3)
            (real_mul (homop x7$2) (homop x6$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x3$1)
            (real_mul (homop x8$2) (homop x4$3)))
            (real_add
             (real_mul (homop x3$2)
             (real_mul (homop x8$3) (homop x4$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x3$3)
               (real_mul (homop x8$1) (homop x4$2)))
              (real_mul (homop x3$1)
              (real_mul (homop x8$3) (homop x4$2))))
             (real_mul (homop x3$2)
             (real_mul (homop x8$1) (homop x4$3))))
            (real_mul (homop x3$3)
            (real_mul (homop x8$2) (homop x4$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x3$1)
            (real_mul (homop x7$2) (homop x5$3)))
            (real_add
             (real_mul (homop x3$2)
             (real_mul (homop x7$3) (homop x5$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x3$3)
               (real_mul (homop x7$1) (homop x5$2)))
              (real_mul (homop x3$1)
              (real_mul (homop x7$3) (homop x5$2))))
             (real_mul (homop x3$2)
             (real_mul (homop x7$1) (homop x5$3))))
            (real_mul (homop x3$3)
            (real_mul (homop x7$2) (homop x5$1))))) =
            (real_of_num 0)
        ==> ~(real_add
              (real_mul (homop x1$1)
              (real_mul (homop x5$2) (homop x7$3)))
              (real_add
               (real_mul (homop x1$2)
               (real_mul (homop x5$3) (homop x7$1)))
              (real_sub
               (real_sub
                (real_sub
                 (real_mul (homop x1$3)
                 (real_mul (homop x5$1) (homop x7$2)))
                (real_mul (homop x1$1)
                (real_mul (homop x5$3) (homop x7$2))))
               (real_mul (homop x1$2)
               (real_mul (homop x5$1) (homop x7$3))))
              (real_mul (homop x1$3)
              (real_mul (homop x5$2) (homop x7$1))))) =
              (real_of_num 0)) [23] from CONV_TAC REAL_RING;
        ~COLLINEAR {x1, x2, x4} /\
        ~COLLINEAR {x1, x2, x5} /\
        ~COLLINEAR {x1, x2, x6} /\
        ~COLLINEAR {x1, x3, x4} /\
        ~COLLINEAR {x1, x3, x5} /\
        ~COLLINEAR {x1, x3, x6} /\
        ~COLLINEAR {x2, x3, x4} /\
        ~COLLINEAR {x2, x3, x5} /\
        ~COLLINEAR {x2, x3, x6} /\
        ~COLLINEAR {x4, x5, x1} /\
        ~COLLINEAR {x4, x5, x2} /\
        ~COLLINEAR {x4, x5, x3} /\
        ~COLLINEAR {x4, x6, x1} /\
        ~COLLINEAR {x4, x6, x2} /\
        ~COLLINEAR {x4, x6, x3} /\
        ~COLLINEAR {x5, x6, x1} /\
        ~COLLINEAR {x5, x6, x2} /\
        ~COLLINEAR {x5, x6, x3}
        ==> ~COLLINEAR {x7, x8, x9}
        ==> COLLINEAR {x1, x9, x5} /\
            COLLINEAR {x1, x8, x6} /\
            COLLINEAR {x2, x9, x4} /\
            COLLINEAR {x2, x7, x6} /\
            COLLINEAR {x3, x8, x4} /\
            COLLINEAR {x3, x7, x5}
        ==> ~COLLINEAR {x1, x5, x7} [24]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [COLLINEAR_BRACKET; bracket; DET_3; VECTOR_3]),23;
        ~COLLINEAR {x1, x5, x7} [25]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),4,7,6,24;
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x2$2) (homop x4$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x2$3) (homop x4$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x2$1) (homop x4$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x2$3) (homop x4$2))))
           (real_mul (homop x1$2) (real_mul (homop x2$1) (homop x4$3))))
          (real_mul (homop x1$3) (real_mul (homop x2$2) (homop x4$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x2$2) (homop x5$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x2$3) (homop x5$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x2$1) (homop x5$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x2$3) (homop x5$2))))
           (real_mul (homop x1$2) (real_mul (homop x2$1) (homop x5$3))))
          (real_mul (homop x1$3) (real_mul (homop x2$2) (homop x5$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x2$2) (homop x6$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x2$3) (homop x6$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x2$1) (homop x6$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x2$3) (homop x6$2))))
           (real_mul (homop x1$2) (real_mul (homop x2$1) (homop x6$3))))
          (real_mul (homop x1$3) (real_mul (homop x2$2) (homop x6$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x3$2) (homop x4$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x3$3) (homop x4$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x3$1) (homop x4$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x3$3) (homop x4$2))))
           (real_mul (homop x1$2) (real_mul (homop x3$1) (homop x4$3))))
          (real_mul (homop x1$3) (real_mul (homop x3$2) (homop x4$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x3$2) (homop x5$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x3$3) (homop x5$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x3$1) (homop x5$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x3$3) (homop x5$2))))
           (real_mul (homop x1$2) (real_mul (homop x3$1) (homop x5$3))))
          (real_mul (homop x1$3) (real_mul (homop x3$2) (homop x5$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x3$2) (homop x6$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x3$3) (homop x6$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x3$1) (homop x6$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x3$3) (homop x6$2))))
           (real_mul (homop x1$2) (real_mul (homop x3$1) (homop x6$3))))
          (real_mul (homop x1$3) (real_mul (homop x3$2) (homop x6$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x2$1) (real_mul (homop x3$2) (homop x4$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x3$3) (homop x4$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x3$1) (homop x4$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x3$3) (homop x4$2))))
           (real_mul (homop x2$2) (real_mul (homop x3$1) (homop x4$3))))
          (real_mul (homop x2$3) (real_mul (homop x3$2) (homop x4$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x2$1) (real_mul (homop x3$2) (homop x5$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x3$3) (homop x5$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x3$1) (homop x5$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x3$3) (homop x5$2))))
           (real_mul (homop x2$2) (real_mul (homop x3$1) (homop x5$3))))
          (real_mul (homop x2$3) (real_mul (homop x3$2) (homop x5$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x2$1) (real_mul (homop x3$2) (homop x6$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x3$3) (homop x6$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x3$1) (homop x6$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x3$3) (homop x6$2))))
           (real_mul (homop x2$2) (real_mul (homop x3$1) (homop x6$3))))
          (real_mul (homop x2$3) (real_mul (homop x3$2) (homop x6$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x5$2) (homop x1$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x5$3) (homop x1$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x5$1) (homop x1$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x5$3) (homop x1$2))))
           (real_mul (homop x4$2) (real_mul (homop x5$1) (homop x1$3))))
          (real_mul (homop x4$3) (real_mul (homop x5$2) (homop x1$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x5$2) (homop x2$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x5$3) (homop x2$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x5$1) (homop x2$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x5$3) (homop x2$2))))
           (real_mul (homop x4$2) (real_mul (homop x5$1) (homop x2$3))))
          (real_mul (homop x4$3) (real_mul (homop x5$2) (homop x2$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x5$2) (homop x3$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x5$3) (homop x3$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x5$1) (homop x3$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x5$3) (homop x3$2))))
           (real_mul (homop x4$2) (real_mul (homop x5$1) (homop x3$3))))
          (real_mul (homop x4$3) (real_mul (homop x5$2) (homop x3$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x6$2) (homop x1$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x6$3) (homop x1$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x6$1) (homop x1$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x6$3) (homop x1$2))))
           (real_mul (homop x4$2) (real_mul (homop x6$1) (homop x1$3))))
          (real_mul (homop x4$3) (real_mul (homop x6$2) (homop x1$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x6$2) (homop x2$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x6$3) (homop x2$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x6$1) (homop x2$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x6$3) (homop x2$2))))
           (real_mul (homop x4$2) (real_mul (homop x6$1) (homop x2$3))))
          (real_mul (homop x4$3) (real_mul (homop x6$2) (homop x2$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x6$2) (homop x3$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x6$3) (homop x3$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x6$1) (homop x3$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x6$3) (homop x3$2))))
           (real_mul (homop x4$2) (real_mul (homop x6$1) (homop x3$3))))
          (real_mul (homop x4$3) (real_mul (homop x6$2) (homop x3$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x5$1) (real_mul (homop x6$2) (homop x1$3)))
          (real_add
           (real_mul (homop x5$2) (real_mul (homop x6$3) (homop x1$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x5$3)
             (real_mul (homop x6$1) (homop x1$2)))
            (real_mul (homop x5$1)
            (real_mul (homop x6$3) (homop x1$2))))
           (real_mul (homop x5$2) (real_mul (homop x6$1) (homop x1$3))))
          (real_mul (homop x5$3) (real_mul (homop x6$2) (homop x1$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x5$1) (real_mul (homop x6$2) (homop x2$3)))
          (real_add
           (real_mul (homop x5$2) (real_mul (homop x6$3) (homop x2$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x5$3)
             (real_mul (homop x6$1) (homop x2$2)))
            (real_mul (homop x5$1)
            (real_mul (homop x6$3) (homop x2$2))))
           (real_mul (homop x5$2) (real_mul (homop x6$1) (homop x2$3))))
          (real_mul (homop x5$3) (real_mul (homop x6$2) (homop x2$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x5$1) (real_mul (homop x6$2) (homop x3$3)))
          (real_add
           (real_mul (homop x5$2) (real_mul (homop x6$3) (homop x3$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x5$3)
             (real_mul (homop x6$1) (homop x3$2)))
            (real_mul (homop x5$1)
            (real_mul (homop x6$3) (homop x3$2))))
           (real_mul (homop x5$2) (real_mul (homop x6$1) (homop x3$3))))
          (real_mul (homop x5$3) (real_mul (homop x6$2) (homop x3$1))))) =
          (real_of_num 0))
        ==> ~(real_add
              (real_mul (homop x7$1)
              (real_mul (homop x8$2) (homop x9$3)))
              (real_add
               (real_mul (homop x7$2)
               (real_mul (homop x8$3) (homop x9$1)))
              (real_sub
               (real_sub
                (real_sub
                 (real_mul (homop x7$3)
                 (real_mul (homop x8$1) (homop x9$2)))
                (real_mul (homop x7$1)
                (real_mul (homop x8$3) (homop x9$2))))
               (real_mul (homop x7$2)
               (real_mul (homop x8$1) (homop x9$3))))
              (real_mul (homop x7$3)
              (real_mul (homop x8$2) (homop x9$1))))) =
              (real_of_num 0))
        ==> real_add
            (real_mul (homop x1$1)
            (real_mul (homop x9$2) (homop x5$3)))
            (real_add
             (real_mul (homop x1$2)
             (real_mul (homop x9$3) (homop x5$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x1$3)
               (real_mul (homop x9$1) (homop x5$2)))
              (real_mul (homop x1$1)
              (real_mul (homop x9$3) (homop x5$2))))
             (real_mul (homop x1$2)
             (real_mul (homop x9$1) (homop x5$3))))
            (real_mul (homop x1$3)
            (real_mul (homop x9$2) (homop x5$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x1$1)
            (real_mul (homop x8$2) (homop x6$3)))
            (real_add
             (real_mul (homop x1$2)
             (real_mul (homop x8$3) (homop x6$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x1$3)
               (real_mul (homop x8$1) (homop x6$2)))
              (real_mul (homop x1$1)
              (real_mul (homop x8$3) (homop x6$2))))
             (real_mul (homop x1$2)
             (real_mul (homop x8$1) (homop x6$3))))
            (real_mul (homop x1$3)
            (real_mul (homop x8$2) (homop x6$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x2$1)
            (real_mul (homop x9$2) (homop x4$3)))
            (real_add
             (real_mul (homop x2$2)
             (real_mul (homop x9$3) (homop x4$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x2$3)
               (real_mul (homop x9$1) (homop x4$2)))
              (real_mul (homop x2$1)
              (real_mul (homop x9$3) (homop x4$2))))
             (real_mul (homop x2$2)
             (real_mul (homop x9$1) (homop x4$3))))
            (real_mul (homop x2$3)
            (real_mul (homop x9$2) (homop x4$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x2$1)
            (real_mul (homop x7$2) (homop x6$3)))
            (real_add
             (real_mul (homop x2$2)
             (real_mul (homop x7$3) (homop x6$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x2$3)
               (real_mul (homop x7$1) (homop x6$2)))
              (real_mul (homop x2$1)
              (real_mul (homop x7$3) (homop x6$2))))
             (real_mul (homop x2$2)
             (real_mul (homop x7$1) (homop x6$3))))
            (real_mul (homop x2$3)
            (real_mul (homop x7$2) (homop x6$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x3$1)
            (real_mul (homop x8$2) (homop x4$3)))
            (real_add
             (real_mul (homop x3$2)
             (real_mul (homop x8$3) (homop x4$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x3$3)
               (real_mul (homop x8$1) (homop x4$2)))
              (real_mul (homop x3$1)
              (real_mul (homop x8$3) (homop x4$2))))
             (real_mul (homop x3$2)
             (real_mul (homop x8$1) (homop x4$3))))
            (real_mul (homop x3$3)
            (real_mul (homop x8$2) (homop x4$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x3$1)
            (real_mul (homop x7$2) (homop x5$3)))
            (real_add
             (real_mul (homop x3$2)
             (real_mul (homop x7$3) (homop x5$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x3$3)
               (real_mul (homop x7$1) (homop x5$2)))
              (real_mul (homop x3$1)
              (real_mul (homop x7$3) (homop x5$2))))
             (real_mul (homop x3$2)
             (real_mul (homop x7$1) (homop x5$3))))
            (real_mul (homop x3$3)
            (real_mul (homop x7$2) (homop x5$1))))) =
            (real_of_num 0)
        ==> ~(real_add
              (real_mul (homop x2$1)
              (real_mul (homop x5$2) (homop x9$3)))
              (real_add
               (real_mul (homop x2$2)
               (real_mul (homop x5$3) (homop x9$1)))
              (real_sub
               (real_sub
                (real_sub
                 (real_mul (homop x2$3)
                 (real_mul (homop x5$1) (homop x9$2)))
                (real_mul (homop x2$1)
                (real_mul (homop x5$3) (homop x9$2))))
               (real_mul (homop x2$2)
               (real_mul (homop x5$1) (homop x9$3))))
              (real_mul (homop x2$3)
              (real_mul (homop x5$2) (homop x9$1))))) =
              (real_of_num 0)) [26] from CONV_TAC REAL_RING;
        ~COLLINEAR {x1, x2, x4} /\
        ~COLLINEAR {x1, x2, x5} /\
        ~COLLINEAR {x1, x2, x6} /\
        ~COLLINEAR {x1, x3, x4} /\
        ~COLLINEAR {x1, x3, x5} /\
        ~COLLINEAR {x1, x3, x6} /\
        ~COLLINEAR {x2, x3, x4} /\
        ~COLLINEAR {x2, x3, x5} /\
        ~COLLINEAR {x2, x3, x6} /\
        ~COLLINEAR {x4, x5, x1} /\
        ~COLLINEAR {x4, x5, x2} /\
        ~COLLINEAR {x4, x5, x3} /\
        ~COLLINEAR {x4, x6, x1} /\
        ~COLLINEAR {x4, x6, x2} /\
        ~COLLINEAR {x4, x6, x3} /\
        ~COLLINEAR {x5, x6, x1} /\
        ~COLLINEAR {x5, x6, x2} /\
        ~COLLINEAR {x5, x6, x3}
        ==> ~COLLINEAR {x7, x8, x9}
        ==> COLLINEAR {x1, x9, x5} /\
            COLLINEAR {x1, x8, x6} /\
            COLLINEAR {x2, x9, x4} /\
            COLLINEAR {x2, x7, x6} /\
            COLLINEAR {x3, x8, x4} /\
            COLLINEAR {x3, x7, x5}
        ==> ~COLLINEAR {x2, x5, x9} [27]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [COLLINEAR_BRACKET; bracket; DET_3; VECTOR_3]),26;
        ~COLLINEAR {x2, x5, x9} [28]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),4,7,6,27;
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x2$2) (homop x4$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x2$3) (homop x4$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x2$1) (homop x4$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x2$3) (homop x4$2))))
           (real_mul (homop x1$2) (real_mul (homop x2$1) (homop x4$3))))
          (real_mul (homop x1$3) (real_mul (homop x2$2) (homop x4$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x2$2) (homop x5$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x2$3) (homop x5$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x2$1) (homop x5$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x2$3) (homop x5$2))))
           (real_mul (homop x1$2) (real_mul (homop x2$1) (homop x5$3))))
          (real_mul (homop x1$3) (real_mul (homop x2$2) (homop x5$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x2$2) (homop x6$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x2$3) (homop x6$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x2$1) (homop x6$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x2$3) (homop x6$2))))
           (real_mul (homop x1$2) (real_mul (homop x2$1) (homop x6$3))))
          (real_mul (homop x1$3) (real_mul (homop x2$2) (homop x6$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x3$2) (homop x4$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x3$3) (homop x4$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x3$1) (homop x4$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x3$3) (homop x4$2))))
           (real_mul (homop x1$2) (real_mul (homop x3$1) (homop x4$3))))
          (real_mul (homop x1$3) (real_mul (homop x3$2) (homop x4$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x3$2) (homop x5$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x3$3) (homop x5$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x3$1) (homop x5$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x3$3) (homop x5$2))))
           (real_mul (homop x1$2) (real_mul (homop x3$1) (homop x5$3))))
          (real_mul (homop x1$3) (real_mul (homop x3$2) (homop x5$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x3$2) (homop x6$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x3$3) (homop x6$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x3$1) (homop x6$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x3$3) (homop x6$2))))
           (real_mul (homop x1$2) (real_mul (homop x3$1) (homop x6$3))))
          (real_mul (homop x1$3) (real_mul (homop x3$2) (homop x6$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x2$1) (real_mul (homop x3$2) (homop x4$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x3$3) (homop x4$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x3$1) (homop x4$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x3$3) (homop x4$2))))
           (real_mul (homop x2$2) (real_mul (homop x3$1) (homop x4$3))))
          (real_mul (homop x2$3) (real_mul (homop x3$2) (homop x4$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x2$1) (real_mul (homop x3$2) (homop x5$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x3$3) (homop x5$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x3$1) (homop x5$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x3$3) (homop x5$2))))
           (real_mul (homop x2$2) (real_mul (homop x3$1) (homop x5$3))))
          (real_mul (homop x2$3) (real_mul (homop x3$2) (homop x5$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x2$1) (real_mul (homop x3$2) (homop x6$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x3$3) (homop x6$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x3$1) (homop x6$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x3$3) (homop x6$2))))
           (real_mul (homop x2$2) (real_mul (homop x3$1) (homop x6$3))))
          (real_mul (homop x2$3) (real_mul (homop x3$2) (homop x6$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x5$2) (homop x1$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x5$3) (homop x1$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x5$1) (homop x1$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x5$3) (homop x1$2))))
           (real_mul (homop x4$2) (real_mul (homop x5$1) (homop x1$3))))
          (real_mul (homop x4$3) (real_mul (homop x5$2) (homop x1$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x5$2) (homop x2$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x5$3) (homop x2$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x5$1) (homop x2$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x5$3) (homop x2$2))))
           (real_mul (homop x4$2) (real_mul (homop x5$1) (homop x2$3))))
          (real_mul (homop x4$3) (real_mul (homop x5$2) (homop x2$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x5$2) (homop x3$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x5$3) (homop x3$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x5$1) (homop x3$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x5$3) (homop x3$2))))
           (real_mul (homop x4$2) (real_mul (homop x5$1) (homop x3$3))))
          (real_mul (homop x4$3) (real_mul (homop x5$2) (homop x3$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x6$2) (homop x1$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x6$3) (homop x1$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x6$1) (homop x1$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x6$3) (homop x1$2))))
           (real_mul (homop x4$2) (real_mul (homop x6$1) (homop x1$3))))
          (real_mul (homop x4$3) (real_mul (homop x6$2) (homop x1$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x6$2) (homop x2$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x6$3) (homop x2$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x6$1) (homop x2$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x6$3) (homop x2$2))))
           (real_mul (homop x4$2) (real_mul (homop x6$1) (homop x2$3))))
          (real_mul (homop x4$3) (real_mul (homop x6$2) (homop x2$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x6$2) (homop x3$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x6$3) (homop x3$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x6$1) (homop x3$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x6$3) (homop x3$2))))
           (real_mul (homop x4$2) (real_mul (homop x6$1) (homop x3$3))))
          (real_mul (homop x4$3) (real_mul (homop x6$2) (homop x3$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x5$1) (real_mul (homop x6$2) (homop x1$3)))
          (real_add
           (real_mul (homop x5$2) (real_mul (homop x6$3) (homop x1$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x5$3)
             (real_mul (homop x6$1) (homop x1$2)))
            (real_mul (homop x5$1)
            (real_mul (homop x6$3) (homop x1$2))))
           (real_mul (homop x5$2) (real_mul (homop x6$1) (homop x1$3))))
          (real_mul (homop x5$3) (real_mul (homop x6$2) (homop x1$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x5$1) (real_mul (homop x6$2) (homop x2$3)))
          (real_add
           (real_mul (homop x5$2) (real_mul (homop x6$3) (homop x2$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x5$3)
             (real_mul (homop x6$1) (homop x2$2)))
            (real_mul (homop x5$1)
            (real_mul (homop x6$3) (homop x2$2))))
           (real_mul (homop x5$2) (real_mul (homop x6$1) (homop x2$3))))
          (real_mul (homop x5$3) (real_mul (homop x6$2) (homop x2$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x5$1) (real_mul (homop x6$2) (homop x3$3)))
          (real_add
           (real_mul (homop x5$2) (real_mul (homop x6$3) (homop x3$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x5$3)
             (real_mul (homop x6$1) (homop x3$2)))
            (real_mul (homop x5$1)
            (real_mul (homop x6$3) (homop x3$2))))
           (real_mul (homop x5$2) (real_mul (homop x6$1) (homop x3$3))))
          (real_mul (homop x5$3) (real_mul (homop x6$2) (homop x3$1))))) =
          (real_of_num 0))
        ==> ~(real_add
              (real_mul (homop x7$1)
              (real_mul (homop x8$2) (homop x9$3)))
              (real_add
               (real_mul (homop x7$2)
               (real_mul (homop x8$3) (homop x9$1)))
              (real_sub
               (real_sub
                (real_sub
                 (real_mul (homop x7$3)
                 (real_mul (homop x8$1) (homop x9$2)))
                (real_mul (homop x7$1)
                (real_mul (homop x8$3) (homop x9$2))))
               (real_mul (homop x7$2)
               (real_mul (homop x8$1) (homop x9$3))))
              (real_mul (homop x7$3)
              (real_mul (homop x8$2) (homop x9$1))))) =
              (real_of_num 0))
        ==> real_add
            (real_mul (homop x1$1)
            (real_mul (homop x9$2) (homop x5$3)))
            (real_add
             (real_mul (homop x1$2)
             (real_mul (homop x9$3) (homop x5$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x1$3)
               (real_mul (homop x9$1) (homop x5$2)))
              (real_mul (homop x1$1)
              (real_mul (homop x9$3) (homop x5$2))))
             (real_mul (homop x1$2)
             (real_mul (homop x9$1) (homop x5$3))))
            (real_mul (homop x1$3)
            (real_mul (homop x9$2) (homop x5$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x1$1)
            (real_mul (homop x8$2) (homop x6$3)))
            (real_add
             (real_mul (homop x1$2)
             (real_mul (homop x8$3) (homop x6$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x1$3)
               (real_mul (homop x8$1) (homop x6$2)))
              (real_mul (homop x1$1)
              (real_mul (homop x8$3) (homop x6$2))))
             (real_mul (homop x1$2)
             (real_mul (homop x8$1) (homop x6$3))))
            (real_mul (homop x1$3)
            (real_mul (homop x8$2) (homop x6$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x2$1)
            (real_mul (homop x9$2) (homop x4$3)))
            (real_add
             (real_mul (homop x2$2)
             (real_mul (homop x9$3) (homop x4$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x2$3)
               (real_mul (homop x9$1) (homop x4$2)))
              (real_mul (homop x2$1)
              (real_mul (homop x9$3) (homop x4$2))))
             (real_mul (homop x2$2)
             (real_mul (homop x9$1) (homop x4$3))))
            (real_mul (homop x2$3)
            (real_mul (homop x9$2) (homop x4$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x2$1)
            (real_mul (homop x7$2) (homop x6$3)))
            (real_add
             (real_mul (homop x2$2)
             (real_mul (homop x7$3) (homop x6$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x2$3)
               (real_mul (homop x7$1) (homop x6$2)))
              (real_mul (homop x2$1)
              (real_mul (homop x7$3) (homop x6$2))))
             (real_mul (homop x2$2)
             (real_mul (homop x7$1) (homop x6$3))))
            (real_mul (homop x2$3)
            (real_mul (homop x7$2) (homop x6$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x3$1)
            (real_mul (homop x8$2) (homop x4$3)))
            (real_add
             (real_mul (homop x3$2)
             (real_mul (homop x8$3) (homop x4$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x3$3)
               (real_mul (homop x8$1) (homop x4$2)))
              (real_mul (homop x3$1)
              (real_mul (homop x8$3) (homop x4$2))))
             (real_mul (homop x3$2)
             (real_mul (homop x8$1) (homop x4$3))))
            (real_mul (homop x3$3)
            (real_mul (homop x8$2) (homop x4$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x3$1)
            (real_mul (homop x7$2) (homop x5$3)))
            (real_add
             (real_mul (homop x3$2)
             (real_mul (homop x7$3) (homop x5$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x3$3)
               (real_mul (homop x7$1) (homop x5$2)))
              (real_mul (homop x3$1)
              (real_mul (homop x7$3) (homop x5$2))))
             (real_mul (homop x3$2)
             (real_mul (homop x7$1) (homop x5$3))))
            (real_mul (homop x3$3)
            (real_mul (homop x7$2) (homop x5$1))))) =
            (real_of_num 0)
        ==> ~(real_add
              (real_mul (homop x1$1)
              (real_mul (homop x2$2) (homop x6$3)))
              (real_add
               (real_mul (homop x1$2)
               (real_mul (homop x2$3) (homop x6$1)))
              (real_sub
               (real_sub
                (real_sub
                 (real_mul (homop x1$3)
                 (real_mul (homop x2$1) (homop x6$2)))
                (real_mul (homop x1$1)
                (real_mul (homop x2$3) (homop x6$2))))
               (real_mul (homop x1$2)
               (real_mul (homop x2$1) (homop x6$3))))
              (real_mul (homop x1$3)
              (real_mul (homop x2$2) (homop x6$1))))) =
              (real_of_num 0)) [29] from CONV_TAC REAL_RING;
        ~COLLINEAR {x1, x2, x4} /\
        ~COLLINEAR {x1, x2, x5} /\
        ~COLLINEAR {x1, x2, x6} /\
        ~COLLINEAR {x1, x3, x4} /\
        ~COLLINEAR {x1, x3, x5} /\
        ~COLLINEAR {x1, x3, x6} /\
        ~COLLINEAR {x2, x3, x4} /\
        ~COLLINEAR {x2, x3, x5} /\
        ~COLLINEAR {x2, x3, x6} /\
        ~COLLINEAR {x4, x5, x1} /\
        ~COLLINEAR {x4, x5, x2} /\
        ~COLLINEAR {x4, x5, x3} /\
        ~COLLINEAR {x4, x6, x1} /\
        ~COLLINEAR {x4, x6, x2} /\
        ~COLLINEAR {x4, x6, x3} /\
        ~COLLINEAR {x5, x6, x1} /\
        ~COLLINEAR {x5, x6, x2} /\
        ~COLLINEAR {x5, x6, x3}
        ==> ~COLLINEAR {x7, x8, x9}
        ==> COLLINEAR {x1, x9, x5} /\
            COLLINEAR {x1, x8, x6} /\
            COLLINEAR {x2, x9, x4} /\
            COLLINEAR {x2, x7, x6} /\
            COLLINEAR {x3, x8, x4} /\
            COLLINEAR {x3, x7, x5}
        ==> ~COLLINEAR {x1, x2, x6} [30]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [COLLINEAR_BRACKET; bracket; DET_3; VECTOR_3]),29;
        ~COLLINEAR {x1, x2, x6} [31]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),4,7,6,30;
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x2$2) (homop x4$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x2$3) (homop x4$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x2$1) (homop x4$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x2$3) (homop x4$2))))
           (real_mul (homop x1$2) (real_mul (homop x2$1) (homop x4$3))))
          (real_mul (homop x1$3) (real_mul (homop x2$2) (homop x4$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x2$2) (homop x5$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x2$3) (homop x5$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x2$1) (homop x5$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x2$3) (homop x5$2))))
           (real_mul (homop x1$2) (real_mul (homop x2$1) (homop x5$3))))
          (real_mul (homop x1$3) (real_mul (homop x2$2) (homop x5$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x2$2) (homop x6$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x2$3) (homop x6$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x2$1) (homop x6$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x2$3) (homop x6$2))))
           (real_mul (homop x1$2) (real_mul (homop x2$1) (homop x6$3))))
          (real_mul (homop x1$3) (real_mul (homop x2$2) (homop x6$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x3$2) (homop x4$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x3$3) (homop x4$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x3$1) (homop x4$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x3$3) (homop x4$2))))
           (real_mul (homop x1$2) (real_mul (homop x3$1) (homop x4$3))))
          (real_mul (homop x1$3) (real_mul (homop x3$2) (homop x4$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x3$2) (homop x5$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x3$3) (homop x5$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x3$1) (homop x5$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x3$3) (homop x5$2))))
           (real_mul (homop x1$2) (real_mul (homop x3$1) (homop x5$3))))
          (real_mul (homop x1$3) (real_mul (homop x3$2) (homop x5$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x3$2) (homop x6$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x3$3) (homop x6$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x3$1) (homop x6$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x3$3) (homop x6$2))))
           (real_mul (homop x1$2) (real_mul (homop x3$1) (homop x6$3))))
          (real_mul (homop x1$3) (real_mul (homop x3$2) (homop x6$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x2$1) (real_mul (homop x3$2) (homop x4$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x3$3) (homop x4$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x3$1) (homop x4$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x3$3) (homop x4$2))))
           (real_mul (homop x2$2) (real_mul (homop x3$1) (homop x4$3))))
          (real_mul (homop x2$3) (real_mul (homop x3$2) (homop x4$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x2$1) (real_mul (homop x3$2) (homop x5$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x3$3) (homop x5$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x3$1) (homop x5$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x3$3) (homop x5$2))))
           (real_mul (homop x2$2) (real_mul (homop x3$1) (homop x5$3))))
          (real_mul (homop x2$3) (real_mul (homop x3$2) (homop x5$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x2$1) (real_mul (homop x3$2) (homop x6$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x3$3) (homop x6$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x3$1) (homop x6$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x3$3) (homop x6$2))))
           (real_mul (homop x2$2) (real_mul (homop x3$1) (homop x6$3))))
          (real_mul (homop x2$3) (real_mul (homop x3$2) (homop x6$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x5$2) (homop x1$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x5$3) (homop x1$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x5$1) (homop x1$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x5$3) (homop x1$2))))
           (real_mul (homop x4$2) (real_mul (homop x5$1) (homop x1$3))))
          (real_mul (homop x4$3) (real_mul (homop x5$2) (homop x1$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x5$2) (homop x2$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x5$3) (homop x2$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x5$1) (homop x2$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x5$3) (homop x2$2))))
           (real_mul (homop x4$2) (real_mul (homop x5$1) (homop x2$3))))
          (real_mul (homop x4$3) (real_mul (homop x5$2) (homop x2$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x5$2) (homop x3$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x5$3) (homop x3$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x5$1) (homop x3$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x5$3) (homop x3$2))))
           (real_mul (homop x4$2) (real_mul (homop x5$1) (homop x3$3))))
          (real_mul (homop x4$3) (real_mul (homop x5$2) (homop x3$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x6$2) (homop x1$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x6$3) (homop x1$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x6$1) (homop x1$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x6$3) (homop x1$2))))
           (real_mul (homop x4$2) (real_mul (homop x6$1) (homop x1$3))))
          (real_mul (homop x4$3) (real_mul (homop x6$2) (homop x1$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x6$2) (homop x2$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x6$3) (homop x2$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x6$1) (homop x2$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x6$3) (homop x2$2))))
           (real_mul (homop x4$2) (real_mul (homop x6$1) (homop x2$3))))
          (real_mul (homop x4$3) (real_mul (homop x6$2) (homop x2$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x6$2) (homop x3$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x6$3) (homop x3$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x6$1) (homop x3$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x6$3) (homop x3$2))))
           (real_mul (homop x4$2) (real_mul (homop x6$1) (homop x3$3))))
          (real_mul (homop x4$3) (real_mul (homop x6$2) (homop x3$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x5$1) (real_mul (homop x6$2) (homop x1$3)))
          (real_add
           (real_mul (homop x5$2) (real_mul (homop x6$3) (homop x1$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x5$3)
             (real_mul (homop x6$1) (homop x1$2)))
            (real_mul (homop x5$1)
            (real_mul (homop x6$3) (homop x1$2))))
           (real_mul (homop x5$2) (real_mul (homop x6$1) (homop x1$3))))
          (real_mul (homop x5$3) (real_mul (homop x6$2) (homop x1$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x5$1) (real_mul (homop x6$2) (homop x2$3)))
          (real_add
           (real_mul (homop x5$2) (real_mul (homop x6$3) (homop x2$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x5$3)
             (real_mul (homop x6$1) (homop x2$2)))
            (real_mul (homop x5$1)
            (real_mul (homop x6$3) (homop x2$2))))
           (real_mul (homop x5$2) (real_mul (homop x6$1) (homop x2$3))))
          (real_mul (homop x5$3) (real_mul (homop x6$2) (homop x2$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x5$1) (real_mul (homop x6$2) (homop x3$3)))
          (real_add
           (real_mul (homop x5$2) (real_mul (homop x6$3) (homop x3$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x5$3)
             (real_mul (homop x6$1) (homop x3$2)))
            (real_mul (homop x5$1)
            (real_mul (homop x6$3) (homop x3$2))))
           (real_mul (homop x5$2) (real_mul (homop x6$1) (homop x3$3))))
          (real_mul (homop x5$3) (real_mul (homop x6$2) (homop x3$1))))) =
          (real_of_num 0))
        ==> ~(real_add
              (real_mul (homop x7$1)
              (real_mul (homop x8$2) (homop x9$3)))
              (real_add
               (real_mul (homop x7$2)
               (real_mul (homop x8$3) (homop x9$1)))
              (real_sub
               (real_sub
                (real_sub
                 (real_mul (homop x7$3)
                 (real_mul (homop x8$1) (homop x9$2)))
                (real_mul (homop x7$1)
                (real_mul (homop x8$3) (homop x9$2))))
               (real_mul (homop x7$2)
               (real_mul (homop x8$1) (homop x9$3))))
              (real_mul (homop x7$3)
              (real_mul (homop x8$2) (homop x9$1))))) =
              (real_of_num 0))
        ==> real_add
            (real_mul (homop x1$1)
            (real_mul (homop x9$2) (homop x5$3)))
            (real_add
             (real_mul (homop x1$2)
             (real_mul (homop x9$3) (homop x5$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x1$3)
               (real_mul (homop x9$1) (homop x5$2)))
              (real_mul (homop x1$1)
              (real_mul (homop x9$3) (homop x5$2))))
             (real_mul (homop x1$2)
             (real_mul (homop x9$1) (homop x5$3))))
            (real_mul (homop x1$3)
            (real_mul (homop x9$2) (homop x5$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x1$1)
            (real_mul (homop x8$2) (homop x6$3)))
            (real_add
             (real_mul (homop x1$2)
             (real_mul (homop x8$3) (homop x6$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x1$3)
               (real_mul (homop x8$1) (homop x6$2)))
              (real_mul (homop x1$1)
              (real_mul (homop x8$3) (homop x6$2))))
             (real_mul (homop x1$2)
             (real_mul (homop x8$1) (homop x6$3))))
            (real_mul (homop x1$3)
            (real_mul (homop x8$2) (homop x6$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x2$1)
            (real_mul (homop x9$2) (homop x4$3)))
            (real_add
             (real_mul (homop x2$2)
             (real_mul (homop x9$3) (homop x4$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x2$3)
               (real_mul (homop x9$1) (homop x4$2)))
              (real_mul (homop x2$1)
              (real_mul (homop x9$3) (homop x4$2))))
             (real_mul (homop x2$2)
             (real_mul (homop x9$1) (homop x4$3))))
            (real_mul (homop x2$3)
            (real_mul (homop x9$2) (homop x4$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x2$1)
            (real_mul (homop x7$2) (homop x6$3)))
            (real_add
             (real_mul (homop x2$2)
             (real_mul (homop x7$3) (homop x6$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x2$3)
               (real_mul (homop x7$1) (homop x6$2)))
              (real_mul (homop x2$1)
              (real_mul (homop x7$3) (homop x6$2))))
             (real_mul (homop x2$2)
             (real_mul (homop x7$1) (homop x6$3))))
            (real_mul (homop x2$3)
            (real_mul (homop x7$2) (homop x6$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x3$1)
            (real_mul (homop x8$2) (homop x4$3)))
            (real_add
             (real_mul (homop x3$2)
             (real_mul (homop x8$3) (homop x4$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x3$3)
               (real_mul (homop x8$1) (homop x4$2)))
              (real_mul (homop x3$1)
              (real_mul (homop x8$3) (homop x4$2))))
             (real_mul (homop x3$2)
             (real_mul (homop x8$1) (homop x4$3))))
            (real_mul (homop x3$3)
            (real_mul (homop x8$2) (homop x4$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x3$1)
            (real_mul (homop x7$2) (homop x5$3)))
            (real_add
             (real_mul (homop x3$2)
             (real_mul (homop x7$3) (homop x5$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x3$3)
               (real_mul (homop x7$1) (homop x5$2)))
              (real_mul (homop x3$1)
              (real_mul (homop x7$3) (homop x5$2))))
             (real_mul (homop x3$2)
             (real_mul (homop x7$1) (homop x5$3))))
            (real_mul (homop x3$3)
            (real_mul (homop x7$2) (homop x5$1))))) =
            (real_of_num 0)
        ==> ~(real_add
              (real_mul (homop x3$1)
              (real_mul (homop x6$2) (homop x8$3)))
              (real_add
               (real_mul (homop x3$2)
               (real_mul (homop x6$3) (homop x8$1)))
              (real_sub
               (real_sub
                (real_sub
                 (real_mul (homop x3$3)
                 (real_mul (homop x6$1) (homop x8$2)))
                (real_mul (homop x3$1)
                (real_mul (homop x6$3) (homop x8$2))))
               (real_mul (homop x3$2)
               (real_mul (homop x6$1) (homop x8$3))))
              (real_mul (homop x3$3)
              (real_mul (homop x6$2) (homop x8$1))))) =
              (real_of_num 0)) [32] from CONV_TAC REAL_RING;
        ~COLLINEAR {x1, x2, x4} /\
        ~COLLINEAR {x1, x2, x5} /\
        ~COLLINEAR {x1, x2, x6} /\
        ~COLLINEAR {x1, x3, x4} /\
        ~COLLINEAR {x1, x3, x5} /\
        ~COLLINEAR {x1, x3, x6} /\
        ~COLLINEAR {x2, x3, x4} /\
        ~COLLINEAR {x2, x3, x5} /\
        ~COLLINEAR {x2, x3, x6} /\
        ~COLLINEAR {x4, x5, x1} /\
        ~COLLINEAR {x4, x5, x2} /\
        ~COLLINEAR {x4, x5, x3} /\
        ~COLLINEAR {x4, x6, x1} /\
        ~COLLINEAR {x4, x6, x2} /\
        ~COLLINEAR {x4, x6, x3} /\
        ~COLLINEAR {x5, x6, x1} /\
        ~COLLINEAR {x5, x6, x2} /\
        ~COLLINEAR {x5, x6, x3}
        ==> ~COLLINEAR {x7, x8, x9}
        ==> COLLINEAR {x1, x9, x5} /\
            COLLINEAR {x1, x8, x6} /\
            COLLINEAR {x2, x9, x4} /\
            COLLINEAR {x2, x7, x6} /\
            COLLINEAR {x3, x8, x4} /\
            COLLINEAR {x3, x7, x5}
        ==> ~COLLINEAR {x3, x6, x8} [33]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [COLLINEAR_BRACKET; bracket; DET_3; VECTOR_3]),32;
        ~COLLINEAR {x3, x6, x8} [34]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),4,7,6,33;
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x2$2) (homop x4$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x2$3) (homop x4$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x2$1) (homop x4$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x2$3) (homop x4$2))))
           (real_mul (homop x1$2) (real_mul (homop x2$1) (homop x4$3))))
          (real_mul (homop x1$3) (real_mul (homop x2$2) (homop x4$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x2$2) (homop x5$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x2$3) (homop x5$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x2$1) (homop x5$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x2$3) (homop x5$2))))
           (real_mul (homop x1$2) (real_mul (homop x2$1) (homop x5$3))))
          (real_mul (homop x1$3) (real_mul (homop x2$2) (homop x5$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x2$2) (homop x6$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x2$3) (homop x6$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x2$1) (homop x6$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x2$3) (homop x6$2))))
           (real_mul (homop x1$2) (real_mul (homop x2$1) (homop x6$3))))
          (real_mul (homop x1$3) (real_mul (homop x2$2) (homop x6$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x3$2) (homop x4$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x3$3) (homop x4$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x3$1) (homop x4$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x3$3) (homop x4$2))))
           (real_mul (homop x1$2) (real_mul (homop x3$1) (homop x4$3))))
          (real_mul (homop x1$3) (real_mul (homop x3$2) (homop x4$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x3$2) (homop x5$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x3$3) (homop x5$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x3$1) (homop x5$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x3$3) (homop x5$2))))
           (real_mul (homop x1$2) (real_mul (homop x3$1) (homop x5$3))))
          (real_mul (homop x1$3) (real_mul (homop x3$2) (homop x5$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x3$2) (homop x6$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x3$3) (homop x6$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x3$1) (homop x6$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x3$3) (homop x6$2))))
           (real_mul (homop x1$2) (real_mul (homop x3$1) (homop x6$3))))
          (real_mul (homop x1$3) (real_mul (homop x3$2) (homop x6$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x2$1) (real_mul (homop x3$2) (homop x4$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x3$3) (homop x4$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x3$1) (homop x4$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x3$3) (homop x4$2))))
           (real_mul (homop x2$2) (real_mul (homop x3$1) (homop x4$3))))
          (real_mul (homop x2$3) (real_mul (homop x3$2) (homop x4$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x2$1) (real_mul (homop x3$2) (homop x5$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x3$3) (homop x5$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x3$1) (homop x5$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x3$3) (homop x5$2))))
           (real_mul (homop x2$2) (real_mul (homop x3$1) (homop x5$3))))
          (real_mul (homop x2$3) (real_mul (homop x3$2) (homop x5$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x2$1) (real_mul (homop x3$2) (homop x6$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x3$3) (homop x6$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x3$1) (homop x6$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x3$3) (homop x6$2))))
           (real_mul (homop x2$2) (real_mul (homop x3$1) (homop x6$3))))
          (real_mul (homop x2$3) (real_mul (homop x3$2) (homop x6$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x5$2) (homop x1$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x5$3) (homop x1$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x5$1) (homop x1$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x5$3) (homop x1$2))))
           (real_mul (homop x4$2) (real_mul (homop x5$1) (homop x1$3))))
          (real_mul (homop x4$3) (real_mul (homop x5$2) (homop x1$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x5$2) (homop x2$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x5$3) (homop x2$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x5$1) (homop x2$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x5$3) (homop x2$2))))
           (real_mul (homop x4$2) (real_mul (homop x5$1) (homop x2$3))))
          (real_mul (homop x4$3) (real_mul (homop x5$2) (homop x2$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x5$2) (homop x3$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x5$3) (homop x3$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x5$1) (homop x3$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x5$3) (homop x3$2))))
           (real_mul (homop x4$2) (real_mul (homop x5$1) (homop x3$3))))
          (real_mul (homop x4$3) (real_mul (homop x5$2) (homop x3$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x6$2) (homop x1$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x6$3) (homop x1$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x6$1) (homop x1$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x6$3) (homop x1$2))))
           (real_mul (homop x4$2) (real_mul (homop x6$1) (homop x1$3))))
          (real_mul (homop x4$3) (real_mul (homop x6$2) (homop x1$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x6$2) (homop x2$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x6$3) (homop x2$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x6$1) (homop x2$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x6$3) (homop x2$2))))
           (real_mul (homop x4$2) (real_mul (homop x6$1) (homop x2$3))))
          (real_mul (homop x4$3) (real_mul (homop x6$2) (homop x2$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x6$2) (homop x3$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x6$3) (homop x3$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x6$1) (homop x3$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x6$3) (homop x3$2))))
           (real_mul (homop x4$2) (real_mul (homop x6$1) (homop x3$3))))
          (real_mul (homop x4$3) (real_mul (homop x6$2) (homop x3$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x5$1) (real_mul (homop x6$2) (homop x1$3)))
          (real_add
           (real_mul (homop x5$2) (real_mul (homop x6$3) (homop x1$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x5$3)
             (real_mul (homop x6$1) (homop x1$2)))
            (real_mul (homop x5$1)
            (real_mul (homop x6$3) (homop x1$2))))
           (real_mul (homop x5$2) (real_mul (homop x6$1) (homop x1$3))))
          (real_mul (homop x5$3) (real_mul (homop x6$2) (homop x1$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x5$1) (real_mul (homop x6$2) (homop x2$3)))
          (real_add
           (real_mul (homop x5$2) (real_mul (homop x6$3) (homop x2$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x5$3)
             (real_mul (homop x6$1) (homop x2$2)))
            (real_mul (homop x5$1)
            (real_mul (homop x6$3) (homop x2$2))))
           (real_mul (homop x5$2) (real_mul (homop x6$1) (homop x2$3))))
          (real_mul (homop x5$3) (real_mul (homop x6$2) (homop x2$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x5$1) (real_mul (homop x6$2) (homop x3$3)))
          (real_add
           (real_mul (homop x5$2) (real_mul (homop x6$3) (homop x3$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x5$3)
             (real_mul (homop x6$1) (homop x3$2)))
            (real_mul (homop x5$1)
            (real_mul (homop x6$3) (homop x3$2))))
           (real_mul (homop x5$2) (real_mul (homop x6$1) (homop x3$3))))
          (real_mul (homop x5$3) (real_mul (homop x6$2) (homop x3$1))))) =
          (real_of_num 0))
        ==> ~(real_add
              (real_mul (homop x7$1)
              (real_mul (homop x8$2) (homop x9$3)))
              (real_add
               (real_mul (homop x7$2)
               (real_mul (homop x8$3) (homop x9$1)))
              (real_sub
               (real_sub
                (real_sub
                 (real_mul (homop x7$3)
                 (real_mul (homop x8$1) (homop x9$2)))
                (real_mul (homop x7$1)
                (real_mul (homop x8$3) (homop x9$2))))
               (real_mul (homop x7$2)
               (real_mul (homop x8$1) (homop x9$3))))
              (real_mul (homop x7$3)
              (real_mul (homop x8$2) (homop x9$1))))) =
              (real_of_num 0))
        ==> real_add
            (real_mul (homop x1$1)
            (real_mul (homop x9$2) (homop x5$3)))
            (real_add
             (real_mul (homop x1$2)
             (real_mul (homop x9$3) (homop x5$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x1$3)
               (real_mul (homop x9$1) (homop x5$2)))
              (real_mul (homop x1$1)
              (real_mul (homop x9$3) (homop x5$2))))
             (real_mul (homop x1$2)
             (real_mul (homop x9$1) (homop x5$3))))
            (real_mul (homop x1$3)
            (real_mul (homop x9$2) (homop x5$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x1$1)
            (real_mul (homop x8$2) (homop x6$3)))
            (real_add
             (real_mul (homop x1$2)
             (real_mul (homop x8$3) (homop x6$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x1$3)
               (real_mul (homop x8$1) (homop x6$2)))
              (real_mul (homop x1$1)
              (real_mul (homop x8$3) (homop x6$2))))
             (real_mul (homop x1$2)
             (real_mul (homop x8$1) (homop x6$3))))
            (real_mul (homop x1$3)
            (real_mul (homop x8$2) (homop x6$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x2$1)
            (real_mul (homop x9$2) (homop x4$3)))
            (real_add
             (real_mul (homop x2$2)
             (real_mul (homop x9$3) (homop x4$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x2$3)
               (real_mul (homop x9$1) (homop x4$2)))
              (real_mul (homop x2$1)
              (real_mul (homop x9$3) (homop x4$2))))
             (real_mul (homop x2$2)
             (real_mul (homop x9$1) (homop x4$3))))
            (real_mul (homop x2$3)
            (real_mul (homop x9$2) (homop x4$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x2$1)
            (real_mul (homop x7$2) (homop x6$3)))
            (real_add
             (real_mul (homop x2$2)
             (real_mul (homop x7$3) (homop x6$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x2$3)
               (real_mul (homop x7$1) (homop x6$2)))
              (real_mul (homop x2$1)
              (real_mul (homop x7$3) (homop x6$2))))
             (real_mul (homop x2$2)
             (real_mul (homop x7$1) (homop x6$3))))
            (real_mul (homop x2$3)
            (real_mul (homop x7$2) (homop x6$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x3$1)
            (real_mul (homop x8$2) (homop x4$3)))
            (real_add
             (real_mul (homop x3$2)
             (real_mul (homop x8$3) (homop x4$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x3$3)
               (real_mul (homop x8$1) (homop x4$2)))
              (real_mul (homop x3$1)
              (real_mul (homop x8$3) (homop x4$2))))
             (real_mul (homop x3$2)
             (real_mul (homop x8$1) (homop x4$3))))
            (real_mul (homop x3$3)
            (real_mul (homop x8$2) (homop x4$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x3$1)
            (real_mul (homop x7$2) (homop x5$3)))
            (real_add
             (real_mul (homop x3$2)
             (real_mul (homop x7$3) (homop x5$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x3$3)
               (real_mul (homop x7$1) (homop x5$2)))
              (real_mul (homop x3$1)
              (real_mul (homop x7$3) (homop x5$2))))
             (real_mul (homop x3$2)
             (real_mul (homop x7$1) (homop x5$3))))
            (real_mul (homop x3$3)
            (real_mul (homop x7$2) (homop x5$1))))) =
            (real_of_num 0)
        ==> ~(real_add
              (real_mul (homop x2$1)
              (real_mul (homop x4$2) (homop x5$3)))
              (real_add
               (real_mul (homop x2$2)
               (real_mul (homop x4$3) (homop x5$1)))
              (real_sub
               (real_sub
                (real_sub
                 (real_mul (homop x2$3)
                 (real_mul (homop x4$1) (homop x5$2)))
                (real_mul (homop x2$1)
                (real_mul (homop x4$3) (homop x5$2))))
               (real_mul (homop x2$2)
               (real_mul (homop x4$1) (homop x5$3))))
              (real_mul (homop x2$3)
              (real_mul (homop x4$2) (homop x5$1))))) =
              (real_of_num 0)) [35] from CONV_TAC REAL_RING;
        ~COLLINEAR {x1, x2, x4} /\
        ~COLLINEAR {x1, x2, x5} /\
        ~COLLINEAR {x1, x2, x6} /\
        ~COLLINEAR {x1, x3, x4} /\
        ~COLLINEAR {x1, x3, x5} /\
        ~COLLINEAR {x1, x3, x6} /\
        ~COLLINEAR {x2, x3, x4} /\
        ~COLLINEAR {x2, x3, x5} /\
        ~COLLINEAR {x2, x3, x6} /\
        ~COLLINEAR {x4, x5, x1} /\
        ~COLLINEAR {x4, x5, x2} /\
        ~COLLINEAR {x4, x5, x3} /\
        ~COLLINEAR {x4, x6, x1} /\
        ~COLLINEAR {x4, x6, x2} /\
        ~COLLINEAR {x4, x6, x3} /\
        ~COLLINEAR {x5, x6, x1} /\
        ~COLLINEAR {x5, x6, x2} /\
        ~COLLINEAR {x5, x6, x3}
        ==> ~COLLINEAR {x7, x8, x9}
        ==> COLLINEAR {x1, x9, x5} /\
            COLLINEAR {x1, x8, x6} /\
            COLLINEAR {x2, x9, x4} /\
            COLLINEAR {x2, x7, x6} /\
            COLLINEAR {x3, x8, x4} /\
            COLLINEAR {x3, x7, x5}
        ==> ~COLLINEAR {x2, x4, x5} [36]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [COLLINEAR_BRACKET; bracket; DET_3; VECTOR_3]),35;
        ~COLLINEAR {x2, x4, x5} [37]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),4,7,6,36;
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x2$2) (homop x4$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x2$3) (homop x4$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x2$1) (homop x4$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x2$3) (homop x4$2))))
           (real_mul (homop x1$2) (real_mul (homop x2$1) (homop x4$3))))
          (real_mul (homop x1$3) (real_mul (homop x2$2) (homop x4$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x2$2) (homop x5$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x2$3) (homop x5$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x2$1) (homop x5$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x2$3) (homop x5$2))))
           (real_mul (homop x1$2) (real_mul (homop x2$1) (homop x5$3))))
          (real_mul (homop x1$3) (real_mul (homop x2$2) (homop x5$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x2$2) (homop x6$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x2$3) (homop x6$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x2$1) (homop x6$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x2$3) (homop x6$2))))
           (real_mul (homop x1$2) (real_mul (homop x2$1) (homop x6$3))))
          (real_mul (homop x1$3) (real_mul (homop x2$2) (homop x6$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x3$2) (homop x4$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x3$3) (homop x4$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x3$1) (homop x4$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x3$3) (homop x4$2))))
           (real_mul (homop x1$2) (real_mul (homop x3$1) (homop x4$3))))
          (real_mul (homop x1$3) (real_mul (homop x3$2) (homop x4$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x3$2) (homop x5$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x3$3) (homop x5$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x3$1) (homop x5$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x3$3) (homop x5$2))))
           (real_mul (homop x1$2) (real_mul (homop x3$1) (homop x5$3))))
          (real_mul (homop x1$3) (real_mul (homop x3$2) (homop x5$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x3$2) (homop x6$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x3$3) (homop x6$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x3$1) (homop x6$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x3$3) (homop x6$2))))
           (real_mul (homop x1$2) (real_mul (homop x3$1) (homop x6$3))))
          (real_mul (homop x1$3) (real_mul (homop x3$2) (homop x6$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x2$1) (real_mul (homop x3$2) (homop x4$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x3$3) (homop x4$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x3$1) (homop x4$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x3$3) (homop x4$2))))
           (real_mul (homop x2$2) (real_mul (homop x3$1) (homop x4$3))))
          (real_mul (homop x2$3) (real_mul (homop x3$2) (homop x4$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x2$1) (real_mul (homop x3$2) (homop x5$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x3$3) (homop x5$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x3$1) (homop x5$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x3$3) (homop x5$2))))
           (real_mul (homop x2$2) (real_mul (homop x3$1) (homop x5$3))))
          (real_mul (homop x2$3) (real_mul (homop x3$2) (homop x5$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x2$1) (real_mul (homop x3$2) (homop x6$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x3$3) (homop x6$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x3$1) (homop x6$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x3$3) (homop x6$2))))
           (real_mul (homop x2$2) (real_mul (homop x3$1) (homop x6$3))))
          (real_mul (homop x2$3) (real_mul (homop x3$2) (homop x6$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x5$2) (homop x1$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x5$3) (homop x1$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x5$1) (homop x1$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x5$3) (homop x1$2))))
           (real_mul (homop x4$2) (real_mul (homop x5$1) (homop x1$3))))
          (real_mul (homop x4$3) (real_mul (homop x5$2) (homop x1$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x5$2) (homop x2$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x5$3) (homop x2$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x5$1) (homop x2$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x5$3) (homop x2$2))))
           (real_mul (homop x4$2) (real_mul (homop x5$1) (homop x2$3))))
          (real_mul (homop x4$3) (real_mul (homop x5$2) (homop x2$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x5$2) (homop x3$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x5$3) (homop x3$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x5$1) (homop x3$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x5$3) (homop x3$2))))
           (real_mul (homop x4$2) (real_mul (homop x5$1) (homop x3$3))))
          (real_mul (homop x4$3) (real_mul (homop x5$2) (homop x3$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x6$2) (homop x1$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x6$3) (homop x1$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x6$1) (homop x1$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x6$3) (homop x1$2))))
           (real_mul (homop x4$2) (real_mul (homop x6$1) (homop x1$3))))
          (real_mul (homop x4$3) (real_mul (homop x6$2) (homop x1$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x6$2) (homop x2$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x6$3) (homop x2$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x6$1) (homop x2$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x6$3) (homop x2$2))))
           (real_mul (homop x4$2) (real_mul (homop x6$1) (homop x2$3))))
          (real_mul (homop x4$3) (real_mul (homop x6$2) (homop x2$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x6$2) (homop x3$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x6$3) (homop x3$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x6$1) (homop x3$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x6$3) (homop x3$2))))
           (real_mul (homop x4$2) (real_mul (homop x6$1) (homop x3$3))))
          (real_mul (homop x4$3) (real_mul (homop x6$2) (homop x3$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x5$1) (real_mul (homop x6$2) (homop x1$3)))
          (real_add
           (real_mul (homop x5$2) (real_mul (homop x6$3) (homop x1$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x5$3)
             (real_mul (homop x6$1) (homop x1$2)))
            (real_mul (homop x5$1)
            (real_mul (homop x6$3) (homop x1$2))))
           (real_mul (homop x5$2) (real_mul (homop x6$1) (homop x1$3))))
          (real_mul (homop x5$3) (real_mul (homop x6$2) (homop x1$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x5$1) (real_mul (homop x6$2) (homop x2$3)))
          (real_add
           (real_mul (homop x5$2) (real_mul (homop x6$3) (homop x2$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x5$3)
             (real_mul (homop x6$1) (homop x2$2)))
            (real_mul (homop x5$1)
            (real_mul (homop x6$3) (homop x2$2))))
           (real_mul (homop x5$2) (real_mul (homop x6$1) (homop x2$3))))
          (real_mul (homop x5$3) (real_mul (homop x6$2) (homop x2$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x5$1) (real_mul (homop x6$2) (homop x3$3)))
          (real_add
           (real_mul (homop x5$2) (real_mul (homop x6$3) (homop x3$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x5$3)
             (real_mul (homop x6$1) (homop x3$2)))
            (real_mul (homop x5$1)
            (real_mul (homop x6$3) (homop x3$2))))
           (real_mul (homop x5$2) (real_mul (homop x6$1) (homop x3$3))))
          (real_mul (homop x5$3) (real_mul (homop x6$2) (homop x3$1))))) =
          (real_of_num 0))
        ==> ~(real_add
              (real_mul (homop x7$1)
              (real_mul (homop x8$2) (homop x9$3)))
              (real_add
               (real_mul (homop x7$2)
               (real_mul (homop x8$3) (homop x9$1)))
              (real_sub
               (real_sub
                (real_sub
                 (real_mul (homop x7$3)
                 (real_mul (homop x8$1) (homop x9$2)))
                (real_mul (homop x7$1)
                (real_mul (homop x8$3) (homop x9$2))))
               (real_mul (homop x7$2)
               (real_mul (homop x8$1) (homop x9$3))))
              (real_mul (homop x7$3)
              (real_mul (homop x8$2) (homop x9$1))))) =
              (real_of_num 0))
        ==> real_add
            (real_mul (homop x1$1)
            (real_mul (homop x9$2) (homop x5$3)))
            (real_add
             (real_mul (homop x1$2)
             (real_mul (homop x9$3) (homop x5$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x1$3)
               (real_mul (homop x9$1) (homop x5$2)))
              (real_mul (homop x1$1)
              (real_mul (homop x9$3) (homop x5$2))))
             (real_mul (homop x1$2)
             (real_mul (homop x9$1) (homop x5$3))))
            (real_mul (homop x1$3)
            (real_mul (homop x9$2) (homop x5$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x1$1)
            (real_mul (homop x8$2) (homop x6$3)))
            (real_add
             (real_mul (homop x1$2)
             (real_mul (homop x8$3) (homop x6$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x1$3)
               (real_mul (homop x8$1) (homop x6$2)))
              (real_mul (homop x1$1)
              (real_mul (homop x8$3) (homop x6$2))))
             (real_mul (homop x1$2)
             (real_mul (homop x8$1) (homop x6$3))))
            (real_mul (homop x1$3)
            (real_mul (homop x8$2) (homop x6$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x2$1)
            (real_mul (homop x9$2) (homop x4$3)))
            (real_add
             (real_mul (homop x2$2)
             (real_mul (homop x9$3) (homop x4$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x2$3)
               (real_mul (homop x9$1) (homop x4$2)))
              (real_mul (homop x2$1)
              (real_mul (homop x9$3) (homop x4$2))))
             (real_mul (homop x2$2)
             (real_mul (homop x9$1) (homop x4$3))))
            (real_mul (homop x2$3)
            (real_mul (homop x9$2) (homop x4$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x2$1)
            (real_mul (homop x7$2) (homop x6$3)))
            (real_add
             (real_mul (homop x2$2)
             (real_mul (homop x7$3) (homop x6$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x2$3)
               (real_mul (homop x7$1) (homop x6$2)))
              (real_mul (homop x2$1)
              (real_mul (homop x7$3) (homop x6$2))))
             (real_mul (homop x2$2)
             (real_mul (homop x7$1) (homop x6$3))))
            (real_mul (homop x2$3)
            (real_mul (homop x7$2) (homop x6$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x3$1)
            (real_mul (homop x8$2) (homop x4$3)))
            (real_add
             (real_mul (homop x3$2)
             (real_mul (homop x8$3) (homop x4$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x3$3)
               (real_mul (homop x8$1) (homop x4$2)))
              (real_mul (homop x3$1)
              (real_mul (homop x8$3) (homop x4$2))))
             (real_mul (homop x3$2)
             (real_mul (homop x8$1) (homop x4$3))))
            (real_mul (homop x3$3)
            (real_mul (homop x8$2) (homop x4$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x3$1)
            (real_mul (homop x7$2) (homop x5$3)))
            (real_add
             (real_mul (homop x3$2)
             (real_mul (homop x7$3) (homop x5$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x3$3)
               (real_mul (homop x7$1) (homop x5$2)))
              (real_mul (homop x3$1)
              (real_mul (homop x7$3) (homop x5$2))))
             (real_mul (homop x3$2)
             (real_mul (homop x7$1) (homop x5$3))))
            (real_mul (homop x3$3)
            (real_mul (homop x7$2) (homop x5$1))))) =
            (real_of_num 0)
        ==> ~(real_add
              (real_mul (homop x2$1)
              (real_mul (homop x4$2) (homop x7$3)))
              (real_add
               (real_mul (homop x2$2)
               (real_mul (homop x4$3) (homop x7$1)))
              (real_sub
               (real_sub
                (real_sub
                 (real_mul (homop x2$3)
                 (real_mul (homop x4$1) (homop x7$2)))
                (real_mul (homop x2$1)
                (real_mul (homop x4$3) (homop x7$2))))
               (real_mul (homop x2$2)
               (real_mul (homop x4$1) (homop x7$3))))
              (real_mul (homop x2$3)
              (real_mul (homop x4$2) (homop x7$1))))) =
              (real_of_num 0)) [38] from CONV_TAC REAL_RING;
        ~COLLINEAR {x1, x2, x4} /\
        ~COLLINEAR {x1, x2, x5} /\
        ~COLLINEAR {x1, x2, x6} /\
        ~COLLINEAR {x1, x3, x4} /\
        ~COLLINEAR {x1, x3, x5} /\
        ~COLLINEAR {x1, x3, x6} /\
        ~COLLINEAR {x2, x3, x4} /\
        ~COLLINEAR {x2, x3, x5} /\
        ~COLLINEAR {x2, x3, x6} /\
        ~COLLINEAR {x4, x5, x1} /\
        ~COLLINEAR {x4, x5, x2} /\
        ~COLLINEAR {x4, x5, x3} /\
        ~COLLINEAR {x4, x6, x1} /\
        ~COLLINEAR {x4, x6, x2} /\
        ~COLLINEAR {x4, x6, x3} /\
        ~COLLINEAR {x5, x6, x1} /\
        ~COLLINEAR {x5, x6, x2} /\
        ~COLLINEAR {x5, x6, x3}
        ==> ~COLLINEAR {x7, x8, x9}
        ==> COLLINEAR {x1, x9, x5} /\
            COLLINEAR {x1, x8, x6} /\
            COLLINEAR {x2, x9, x4} /\
            COLLINEAR {x2, x7, x6} /\
            COLLINEAR {x3, x8, x4} /\
            COLLINEAR {x3, x7, x5}
        ==> ~COLLINEAR {x2, x4, x7} [39]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [COLLINEAR_BRACKET; bracket; DET_3; VECTOR_3]),38;
        ~COLLINEAR {x2, x4, x7} [40]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),4,7,6,39;
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x2$2) (homop x4$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x2$3) (homop x4$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x2$1) (homop x4$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x2$3) (homop x4$2))))
           (real_mul (homop x1$2) (real_mul (homop x2$1) (homop x4$3))))
          (real_mul (homop x1$3) (real_mul (homop x2$2) (homop x4$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x2$2) (homop x5$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x2$3) (homop x5$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x2$1) (homop x5$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x2$3) (homop x5$2))))
           (real_mul (homop x1$2) (real_mul (homop x2$1) (homop x5$3))))
          (real_mul (homop x1$3) (real_mul (homop x2$2) (homop x5$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x2$2) (homop x6$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x2$3) (homop x6$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x2$1) (homop x6$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x2$3) (homop x6$2))))
           (real_mul (homop x1$2) (real_mul (homop x2$1) (homop x6$3))))
          (real_mul (homop x1$3) (real_mul (homop x2$2) (homop x6$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x3$2) (homop x4$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x3$3) (homop x4$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x3$1) (homop x4$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x3$3) (homop x4$2))))
           (real_mul (homop x1$2) (real_mul (homop x3$1) (homop x4$3))))
          (real_mul (homop x1$3) (real_mul (homop x3$2) (homop x4$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x3$2) (homop x5$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x3$3) (homop x5$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x3$1) (homop x5$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x3$3) (homop x5$2))))
           (real_mul (homop x1$2) (real_mul (homop x3$1) (homop x5$3))))
          (real_mul (homop x1$3) (real_mul (homop x3$2) (homop x5$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x3$2) (homop x6$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x3$3) (homop x6$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x3$1) (homop x6$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x3$3) (homop x6$2))))
           (real_mul (homop x1$2) (real_mul (homop x3$1) (homop x6$3))))
          (real_mul (homop x1$3) (real_mul (homop x3$2) (homop x6$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x2$1) (real_mul (homop x3$2) (homop x4$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x3$3) (homop x4$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x3$1) (homop x4$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x3$3) (homop x4$2))))
           (real_mul (homop x2$2) (real_mul (homop x3$1) (homop x4$3))))
          (real_mul (homop x2$3) (real_mul (homop x3$2) (homop x4$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x2$1) (real_mul (homop x3$2) (homop x5$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x3$3) (homop x5$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x3$1) (homop x5$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x3$3) (homop x5$2))))
           (real_mul (homop x2$2) (real_mul (homop x3$1) (homop x5$3))))
          (real_mul (homop x2$3) (real_mul (homop x3$2) (homop x5$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x2$1) (real_mul (homop x3$2) (homop x6$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x3$3) (homop x6$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x3$1) (homop x6$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x3$3) (homop x6$2))))
           (real_mul (homop x2$2) (real_mul (homop x3$1) (homop x6$3))))
          (real_mul (homop x2$3) (real_mul (homop x3$2) (homop x6$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x5$2) (homop x1$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x5$3) (homop x1$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x5$1) (homop x1$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x5$3) (homop x1$2))))
           (real_mul (homop x4$2) (real_mul (homop x5$1) (homop x1$3))))
          (real_mul (homop x4$3) (real_mul (homop x5$2) (homop x1$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x5$2) (homop x2$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x5$3) (homop x2$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x5$1) (homop x2$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x5$3) (homop x2$2))))
           (real_mul (homop x4$2) (real_mul (homop x5$1) (homop x2$3))))
          (real_mul (homop x4$3) (real_mul (homop x5$2) (homop x2$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x5$2) (homop x3$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x5$3) (homop x3$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x5$1) (homop x3$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x5$3) (homop x3$2))))
           (real_mul (homop x4$2) (real_mul (homop x5$1) (homop x3$3))))
          (real_mul (homop x4$3) (real_mul (homop x5$2) (homop x3$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x6$2) (homop x1$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x6$3) (homop x1$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x6$1) (homop x1$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x6$3) (homop x1$2))))
           (real_mul (homop x4$2) (real_mul (homop x6$1) (homop x1$3))))
          (real_mul (homop x4$3) (real_mul (homop x6$2) (homop x1$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x6$2) (homop x2$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x6$3) (homop x2$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x6$1) (homop x2$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x6$3) (homop x2$2))))
           (real_mul (homop x4$2) (real_mul (homop x6$1) (homop x2$3))))
          (real_mul (homop x4$3) (real_mul (homop x6$2) (homop x2$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x6$2) (homop x3$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x6$3) (homop x3$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x6$1) (homop x3$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x6$3) (homop x3$2))))
           (real_mul (homop x4$2) (real_mul (homop x6$1) (homop x3$3))))
          (real_mul (homop x4$3) (real_mul (homop x6$2) (homop x3$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x5$1) (real_mul (homop x6$2) (homop x1$3)))
          (real_add
           (real_mul (homop x5$2) (real_mul (homop x6$3) (homop x1$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x5$3)
             (real_mul (homop x6$1) (homop x1$2)))
            (real_mul (homop x5$1)
            (real_mul (homop x6$3) (homop x1$2))))
           (real_mul (homop x5$2) (real_mul (homop x6$1) (homop x1$3))))
          (real_mul (homop x5$3) (real_mul (homop x6$2) (homop x1$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x5$1) (real_mul (homop x6$2) (homop x2$3)))
          (real_add
           (real_mul (homop x5$2) (real_mul (homop x6$3) (homop x2$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x5$3)
             (real_mul (homop x6$1) (homop x2$2)))
            (real_mul (homop x5$1)
            (real_mul (homop x6$3) (homop x2$2))))
           (real_mul (homop x5$2) (real_mul (homop x6$1) (homop x2$3))))
          (real_mul (homop x5$3) (real_mul (homop x6$2) (homop x2$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x5$1) (real_mul (homop x6$2) (homop x3$3)))
          (real_add
           (real_mul (homop x5$2) (real_mul (homop x6$3) (homop x3$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x5$3)
             (real_mul (homop x6$1) (homop x3$2)))
            (real_mul (homop x5$1)
            (real_mul (homop x6$3) (homop x3$2))))
           (real_mul (homop x5$2) (real_mul (homop x6$1) (homop x3$3))))
          (real_mul (homop x5$3) (real_mul (homop x6$2) (homop x3$1))))) =
          (real_of_num 0))
        ==> ~(real_add
              (real_mul (homop x7$1)
              (real_mul (homop x8$2) (homop x9$3)))
              (real_add
               (real_mul (homop x7$2)
               (real_mul (homop x8$3) (homop x9$1)))
              (real_sub
               (real_sub
                (real_sub
                 (real_mul (homop x7$3)
                 (real_mul (homop x8$1) (homop x9$2)))
                (real_mul (homop x7$1)
                (real_mul (homop x8$3) (homop x9$2))))
               (real_mul (homop x7$2)
               (real_mul (homop x8$1) (homop x9$3))))
              (real_mul (homop x7$3)
              (real_mul (homop x8$2) (homop x9$1))))) =
              (real_of_num 0))
        ==> real_add
            (real_mul (homop x1$1)
            (real_mul (homop x9$2) (homop x5$3)))
            (real_add
             (real_mul (homop x1$2)
             (real_mul (homop x9$3) (homop x5$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x1$3)
               (real_mul (homop x9$1) (homop x5$2)))
              (real_mul (homop x1$1)
              (real_mul (homop x9$3) (homop x5$2))))
             (real_mul (homop x1$2)
             (real_mul (homop x9$1) (homop x5$3))))
            (real_mul (homop x1$3)
            (real_mul (homop x9$2) (homop x5$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x1$1)
            (real_mul (homop x8$2) (homop x6$3)))
            (real_add
             (real_mul (homop x1$2)
             (real_mul (homop x8$3) (homop x6$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x1$3)
               (real_mul (homop x8$1) (homop x6$2)))
              (real_mul (homop x1$1)
              (real_mul (homop x8$3) (homop x6$2))))
             (real_mul (homop x1$2)
             (real_mul (homop x8$1) (homop x6$3))))
            (real_mul (homop x1$3)
            (real_mul (homop x8$2) (homop x6$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x2$1)
            (real_mul (homop x9$2) (homop x4$3)))
            (real_add
             (real_mul (homop x2$2)
             (real_mul (homop x9$3) (homop x4$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x2$3)
               (real_mul (homop x9$1) (homop x4$2)))
              (real_mul (homop x2$1)
              (real_mul (homop x9$3) (homop x4$2))))
             (real_mul (homop x2$2)
             (real_mul (homop x9$1) (homop x4$3))))
            (real_mul (homop x2$3)
            (real_mul (homop x9$2) (homop x4$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x2$1)
            (real_mul (homop x7$2) (homop x6$3)))
            (real_add
             (real_mul (homop x2$2)
             (real_mul (homop x7$3) (homop x6$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x2$3)
               (real_mul (homop x7$1) (homop x6$2)))
              (real_mul (homop x2$1)
              (real_mul (homop x7$3) (homop x6$2))))
             (real_mul (homop x2$2)
             (real_mul (homop x7$1) (homop x6$3))))
            (real_mul (homop x2$3)
            (real_mul (homop x7$2) (homop x6$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x3$1)
            (real_mul (homop x8$2) (homop x4$3)))
            (real_add
             (real_mul (homop x3$2)
             (real_mul (homop x8$3) (homop x4$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x3$3)
               (real_mul (homop x8$1) (homop x4$2)))
              (real_mul (homop x3$1)
              (real_mul (homop x8$3) (homop x4$2))))
             (real_mul (homop x3$2)
             (real_mul (homop x8$1) (homop x4$3))))
            (real_mul (homop x3$3)
            (real_mul (homop x8$2) (homop x4$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x3$1)
            (real_mul (homop x7$2) (homop x5$3)))
            (real_add
             (real_mul (homop x3$2)
             (real_mul (homop x7$3) (homop x5$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x3$3)
               (real_mul (homop x7$1) (homop x5$2)))
              (real_mul (homop x3$1)
              (real_mul (homop x7$3) (homop x5$2))))
             (real_mul (homop x3$2)
             (real_mul (homop x7$1) (homop x5$3))))
            (real_mul (homop x3$3)
            (real_mul (homop x7$2) (homop x5$1))))) =
            (real_of_num 0)
        ==> ~(real_add
              (real_mul (homop x2$1)
              (real_mul (homop x6$2) (homop x8$3)))
              (real_add
               (real_mul (homop x2$2)
               (real_mul (homop x6$3) (homop x8$1)))
              (real_sub
               (real_sub
                (real_sub
                 (real_mul (homop x2$3)
                 (real_mul (homop x6$1) (homop x8$2)))
                (real_mul (homop x2$1)
                (real_mul (homop x6$3) (homop x8$2))))
               (real_mul (homop x2$2)
               (real_mul (homop x6$1) (homop x8$3))))
              (real_mul (homop x2$3)
              (real_mul (homop x6$2) (homop x8$1))))) =
              (real_of_num 0)) [41] from CONV_TAC REAL_RING;
        ~COLLINEAR {x1, x2, x4} /\
        ~COLLINEAR {x1, x2, x5} /\
        ~COLLINEAR {x1, x2, x6} /\
        ~COLLINEAR {x1, x3, x4} /\
        ~COLLINEAR {x1, x3, x5} /\
        ~COLLINEAR {x1, x3, x6} /\
        ~COLLINEAR {x2, x3, x4} /\
        ~COLLINEAR {x2, x3, x5} /\
        ~COLLINEAR {x2, x3, x6} /\
        ~COLLINEAR {x4, x5, x1} /\
        ~COLLINEAR {x4, x5, x2} /\
        ~COLLINEAR {x4, x5, x3} /\
        ~COLLINEAR {x4, x6, x1} /\
        ~COLLINEAR {x4, x6, x2} /\
        ~COLLINEAR {x4, x6, x3} /\
        ~COLLINEAR {x5, x6, x1} /\
        ~COLLINEAR {x5, x6, x2} /\
        ~COLLINEAR {x5, x6, x3}
        ==> ~COLLINEAR {x7, x8, x9}
        ==> COLLINEAR {x1, x9, x5} /\
            COLLINEAR {x1, x8, x6} /\
            COLLINEAR {x2, x9, x4} /\
            COLLINEAR {x2, x7, x6} /\
            COLLINEAR {x3, x8, x4} /\
            COLLINEAR {x3, x7, x5}
        ==> ~COLLINEAR {x2, x6, x8} [42]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [COLLINEAR_BRACKET; bracket; DET_3; VECTOR_3]),41;
        ~COLLINEAR {x2, x6, x8} [43]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),4,7,6,42;
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x2$2) (homop x4$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x2$3) (homop x4$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x2$1) (homop x4$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x2$3) (homop x4$2))))
           (real_mul (homop x1$2) (real_mul (homop x2$1) (homop x4$3))))
          (real_mul (homop x1$3) (real_mul (homop x2$2) (homop x4$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x2$2) (homop x5$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x2$3) (homop x5$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x2$1) (homop x5$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x2$3) (homop x5$2))))
           (real_mul (homop x1$2) (real_mul (homop x2$1) (homop x5$3))))
          (real_mul (homop x1$3) (real_mul (homop x2$2) (homop x5$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x2$2) (homop x6$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x2$3) (homop x6$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x2$1) (homop x6$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x2$3) (homop x6$2))))
           (real_mul (homop x1$2) (real_mul (homop x2$1) (homop x6$3))))
          (real_mul (homop x1$3) (real_mul (homop x2$2) (homop x6$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x3$2) (homop x4$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x3$3) (homop x4$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x3$1) (homop x4$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x3$3) (homop x4$2))))
           (real_mul (homop x1$2) (real_mul (homop x3$1) (homop x4$3))))
          (real_mul (homop x1$3) (real_mul (homop x3$2) (homop x4$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x3$2) (homop x5$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x3$3) (homop x5$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x3$1) (homop x5$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x3$3) (homop x5$2))))
           (real_mul (homop x1$2) (real_mul (homop x3$1) (homop x5$3))))
          (real_mul (homop x1$3) (real_mul (homop x3$2) (homop x5$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x3$2) (homop x6$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x3$3) (homop x6$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x3$1) (homop x6$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x3$3) (homop x6$2))))
           (real_mul (homop x1$2) (real_mul (homop x3$1) (homop x6$3))))
          (real_mul (homop x1$3) (real_mul (homop x3$2) (homop x6$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x2$1) (real_mul (homop x3$2) (homop x4$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x3$3) (homop x4$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x3$1) (homop x4$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x3$3) (homop x4$2))))
           (real_mul (homop x2$2) (real_mul (homop x3$1) (homop x4$3))))
          (real_mul (homop x2$3) (real_mul (homop x3$2) (homop x4$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x2$1) (real_mul (homop x3$2) (homop x5$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x3$3) (homop x5$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x3$1) (homop x5$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x3$3) (homop x5$2))))
           (real_mul (homop x2$2) (real_mul (homop x3$1) (homop x5$3))))
          (real_mul (homop x2$3) (real_mul (homop x3$2) (homop x5$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x2$1) (real_mul (homop x3$2) (homop x6$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x3$3) (homop x6$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x3$1) (homop x6$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x3$3) (homop x6$2))))
           (real_mul (homop x2$2) (real_mul (homop x3$1) (homop x6$3))))
          (real_mul (homop x2$3) (real_mul (homop x3$2) (homop x6$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x5$2) (homop x1$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x5$3) (homop x1$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x5$1) (homop x1$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x5$3) (homop x1$2))))
           (real_mul (homop x4$2) (real_mul (homop x5$1) (homop x1$3))))
          (real_mul (homop x4$3) (real_mul (homop x5$2) (homop x1$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x5$2) (homop x2$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x5$3) (homop x2$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x5$1) (homop x2$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x5$3) (homop x2$2))))
           (real_mul (homop x4$2) (real_mul (homop x5$1) (homop x2$3))))
          (real_mul (homop x4$3) (real_mul (homop x5$2) (homop x2$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x5$2) (homop x3$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x5$3) (homop x3$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x5$1) (homop x3$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x5$3) (homop x3$2))))
           (real_mul (homop x4$2) (real_mul (homop x5$1) (homop x3$3))))
          (real_mul (homop x4$3) (real_mul (homop x5$2) (homop x3$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x6$2) (homop x1$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x6$3) (homop x1$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x6$1) (homop x1$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x6$3) (homop x1$2))))
           (real_mul (homop x4$2) (real_mul (homop x6$1) (homop x1$3))))
          (real_mul (homop x4$3) (real_mul (homop x6$2) (homop x1$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x6$2) (homop x2$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x6$3) (homop x2$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x6$1) (homop x2$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x6$3) (homop x2$2))))
           (real_mul (homop x4$2) (real_mul (homop x6$1) (homop x2$3))))
          (real_mul (homop x4$3) (real_mul (homop x6$2) (homop x2$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x6$2) (homop x3$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x6$3) (homop x3$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x6$1) (homop x3$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x6$3) (homop x3$2))))
           (real_mul (homop x4$2) (real_mul (homop x6$1) (homop x3$3))))
          (real_mul (homop x4$3) (real_mul (homop x6$2) (homop x3$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x5$1) (real_mul (homop x6$2) (homop x1$3)))
          (real_add
           (real_mul (homop x5$2) (real_mul (homop x6$3) (homop x1$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x5$3)
             (real_mul (homop x6$1) (homop x1$2)))
            (real_mul (homop x5$1)
            (real_mul (homop x6$3) (homop x1$2))))
           (real_mul (homop x5$2) (real_mul (homop x6$1) (homop x1$3))))
          (real_mul (homop x5$3) (real_mul (homop x6$2) (homop x1$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x5$1) (real_mul (homop x6$2) (homop x2$3)))
          (real_add
           (real_mul (homop x5$2) (real_mul (homop x6$3) (homop x2$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x5$3)
             (real_mul (homop x6$1) (homop x2$2)))
            (real_mul (homop x5$1)
            (real_mul (homop x6$3) (homop x2$2))))
           (real_mul (homop x5$2) (real_mul (homop x6$1) (homop x2$3))))
          (real_mul (homop x5$3) (real_mul (homop x6$2) (homop x2$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x5$1) (real_mul (homop x6$2) (homop x3$3)))
          (real_add
           (real_mul (homop x5$2) (real_mul (homop x6$3) (homop x3$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x5$3)
             (real_mul (homop x6$1) (homop x3$2)))
            (real_mul (homop x5$1)
            (real_mul (homop x6$3) (homop x3$2))))
           (real_mul (homop x5$2) (real_mul (homop x6$1) (homop x3$3))))
          (real_mul (homop x5$3) (real_mul (homop x6$2) (homop x3$1))))) =
          (real_of_num 0))
        ==> ~(real_add
              (real_mul (homop x7$1)
              (real_mul (homop x8$2) (homop x9$3)))
              (real_add
               (real_mul (homop x7$2)
               (real_mul (homop x8$3) (homop x9$1)))
              (real_sub
               (real_sub
                (real_sub
                 (real_mul (homop x7$3)
                 (real_mul (homop x8$1) (homop x9$2)))
                (real_mul (homop x7$1)
                (real_mul (homop x8$3) (homop x9$2))))
               (real_mul (homop x7$2)
               (real_mul (homop x8$1) (homop x9$3))))
              (real_mul (homop x7$3)
              (real_mul (homop x8$2) (homop x9$1))))) =
              (real_of_num 0))
        ==> real_add
            (real_mul (homop x1$1)
            (real_mul (homop x9$2) (homop x5$3)))
            (real_add
             (real_mul (homop x1$2)
             (real_mul (homop x9$3) (homop x5$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x1$3)
               (real_mul (homop x9$1) (homop x5$2)))
              (real_mul (homop x1$1)
              (real_mul (homop x9$3) (homop x5$2))))
             (real_mul (homop x1$2)
             (real_mul (homop x9$1) (homop x5$3))))
            (real_mul (homop x1$3)
            (real_mul (homop x9$2) (homop x5$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x1$1)
            (real_mul (homop x8$2) (homop x6$3)))
            (real_add
             (real_mul (homop x1$2)
             (real_mul (homop x8$3) (homop x6$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x1$3)
               (real_mul (homop x8$1) (homop x6$2)))
              (real_mul (homop x1$1)
              (real_mul (homop x8$3) (homop x6$2))))
             (real_mul (homop x1$2)
             (real_mul (homop x8$1) (homop x6$3))))
            (real_mul (homop x1$3)
            (real_mul (homop x8$2) (homop x6$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x2$1)
            (real_mul (homop x9$2) (homop x4$3)))
            (real_add
             (real_mul (homop x2$2)
             (real_mul (homop x9$3) (homop x4$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x2$3)
               (real_mul (homop x9$1) (homop x4$2)))
              (real_mul (homop x2$1)
              (real_mul (homop x9$3) (homop x4$2))))
             (real_mul (homop x2$2)
             (real_mul (homop x9$1) (homop x4$3))))
            (real_mul (homop x2$3)
            (real_mul (homop x9$2) (homop x4$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x2$1)
            (real_mul (homop x7$2) (homop x6$3)))
            (real_add
             (real_mul (homop x2$2)
             (real_mul (homop x7$3) (homop x6$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x2$3)
               (real_mul (homop x7$1) (homop x6$2)))
              (real_mul (homop x2$1)
              (real_mul (homop x7$3) (homop x6$2))))
             (real_mul (homop x2$2)
             (real_mul (homop x7$1) (homop x6$3))))
            (real_mul (homop x2$3)
            (real_mul (homop x7$2) (homop x6$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x3$1)
            (real_mul (homop x8$2) (homop x4$3)))
            (real_add
             (real_mul (homop x3$2)
             (real_mul (homop x8$3) (homop x4$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x3$3)
               (real_mul (homop x8$1) (homop x4$2)))
              (real_mul (homop x3$1)
              (real_mul (homop x8$3) (homop x4$2))))
             (real_mul (homop x3$2)
             (real_mul (homop x8$1) (homop x4$3))))
            (real_mul (homop x3$3)
            (real_mul (homop x8$2) (homop x4$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x3$1)
            (real_mul (homop x7$2) (homop x5$3)))
            (real_add
             (real_mul (homop x3$2)
             (real_mul (homop x7$3) (homop x5$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x3$3)
               (real_mul (homop x7$1) (homop x5$2)))
              (real_mul (homop x3$1)
              (real_mul (homop x7$3) (homop x5$2))))
             (real_mul (homop x3$2)
             (real_mul (homop x7$1) (homop x5$3))))
            (real_mul (homop x3$3)
            (real_mul (homop x7$2) (homop x5$1))))) =
            (real_of_num 0)
        ==> ~(real_add
              (real_mul (homop x3$1)
              (real_mul (homop x4$2) (homop x6$3)))
              (real_add
               (real_mul (homop x3$2)
               (real_mul (homop x4$3) (homop x6$1)))
              (real_sub
               (real_sub
                (real_sub
                 (real_mul (homop x3$3)
                 (real_mul (homop x4$1) (homop x6$2)))
                (real_mul (homop x3$1)
                (real_mul (homop x4$3) (homop x6$2))))
               (real_mul (homop x3$2)
               (real_mul (homop x4$1) (homop x6$3))))
              (real_mul (homop x3$3)
              (real_mul (homop x4$2) (homop x6$1))))) =
              (real_of_num 0)) [44] from CONV_TAC REAL_RING;
        ~COLLINEAR {x1, x2, x4} /\
        ~COLLINEAR {x1, x2, x5} /\
        ~COLLINEAR {x1, x2, x6} /\
        ~COLLINEAR {x1, x3, x4} /\
        ~COLLINEAR {x1, x3, x5} /\
        ~COLLINEAR {x1, x3, x6} /\
        ~COLLINEAR {x2, x3, x4} /\
        ~COLLINEAR {x2, x3, x5} /\
        ~COLLINEAR {x2, x3, x6} /\
        ~COLLINEAR {x4, x5, x1} /\
        ~COLLINEAR {x4, x5, x2} /\
        ~COLLINEAR {x4, x5, x3} /\
        ~COLLINEAR {x4, x6, x1} /\
        ~COLLINEAR {x4, x6, x2} /\
        ~COLLINEAR {x4, x6, x3} /\
        ~COLLINEAR {x5, x6, x1} /\
        ~COLLINEAR {x5, x6, x2} /\
        ~COLLINEAR {x5, x6, x3}
        ==> ~COLLINEAR {x7, x8, x9}
        ==> COLLINEAR {x1, x9, x5} /\
            COLLINEAR {x1, x8, x6} /\
            COLLINEAR {x2, x9, x4} /\
            COLLINEAR {x2, x7, x6} /\
            COLLINEAR {x3, x8, x4} /\
            COLLINEAR {x3, x7, x5}
        ==> ~COLLINEAR {x3, x4, x6} [45]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [COLLINEAR_BRACKET; bracket; DET_3; VECTOR_3]),44;
        ~COLLINEAR {x3, x4, x6} [46]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),4,7,6,45;
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x2$2) (homop x4$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x2$3) (homop x4$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x2$1) (homop x4$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x2$3) (homop x4$2))))
           (real_mul (homop x1$2) (real_mul (homop x2$1) (homop x4$3))))
          (real_mul (homop x1$3) (real_mul (homop x2$2) (homop x4$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x2$2) (homop x5$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x2$3) (homop x5$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x2$1) (homop x5$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x2$3) (homop x5$2))))
           (real_mul (homop x1$2) (real_mul (homop x2$1) (homop x5$3))))
          (real_mul (homop x1$3) (real_mul (homop x2$2) (homop x5$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x2$2) (homop x6$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x2$3) (homop x6$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x2$1) (homop x6$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x2$3) (homop x6$2))))
           (real_mul (homop x1$2) (real_mul (homop x2$1) (homop x6$3))))
          (real_mul (homop x1$3) (real_mul (homop x2$2) (homop x6$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x3$2) (homop x4$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x3$3) (homop x4$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x3$1) (homop x4$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x3$3) (homop x4$2))))
           (real_mul (homop x1$2) (real_mul (homop x3$1) (homop x4$3))))
          (real_mul (homop x1$3) (real_mul (homop x3$2) (homop x4$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x3$2) (homop x5$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x3$3) (homop x5$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x3$1) (homop x5$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x3$3) (homop x5$2))))
           (real_mul (homop x1$2) (real_mul (homop x3$1) (homop x5$3))))
          (real_mul (homop x1$3) (real_mul (homop x3$2) (homop x5$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x3$2) (homop x6$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x3$3) (homop x6$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x3$1) (homop x6$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x3$3) (homop x6$2))))
           (real_mul (homop x1$2) (real_mul (homop x3$1) (homop x6$3))))
          (real_mul (homop x1$3) (real_mul (homop x3$2) (homop x6$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x2$1) (real_mul (homop x3$2) (homop x4$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x3$3) (homop x4$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x3$1) (homop x4$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x3$3) (homop x4$2))))
           (real_mul (homop x2$2) (real_mul (homop x3$1) (homop x4$3))))
          (real_mul (homop x2$3) (real_mul (homop x3$2) (homop x4$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x2$1) (real_mul (homop x3$2) (homop x5$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x3$3) (homop x5$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x3$1) (homop x5$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x3$3) (homop x5$2))))
           (real_mul (homop x2$2) (real_mul (homop x3$1) (homop x5$3))))
          (real_mul (homop x2$3) (real_mul (homop x3$2) (homop x5$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x2$1) (real_mul (homop x3$2) (homop x6$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x3$3) (homop x6$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x3$1) (homop x6$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x3$3) (homop x6$2))))
           (real_mul (homop x2$2) (real_mul (homop x3$1) (homop x6$3))))
          (real_mul (homop x2$3) (real_mul (homop x3$2) (homop x6$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x5$2) (homop x1$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x5$3) (homop x1$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x5$1) (homop x1$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x5$3) (homop x1$2))))
           (real_mul (homop x4$2) (real_mul (homop x5$1) (homop x1$3))))
          (real_mul (homop x4$3) (real_mul (homop x5$2) (homop x1$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x5$2) (homop x2$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x5$3) (homop x2$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x5$1) (homop x2$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x5$3) (homop x2$2))))
           (real_mul (homop x4$2) (real_mul (homop x5$1) (homop x2$3))))
          (real_mul (homop x4$3) (real_mul (homop x5$2) (homop x2$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x5$2) (homop x3$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x5$3) (homop x3$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x5$1) (homop x3$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x5$3) (homop x3$2))))
           (real_mul (homop x4$2) (real_mul (homop x5$1) (homop x3$3))))
          (real_mul (homop x4$3) (real_mul (homop x5$2) (homop x3$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x6$2) (homop x1$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x6$3) (homop x1$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x6$1) (homop x1$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x6$3) (homop x1$2))))
           (real_mul (homop x4$2) (real_mul (homop x6$1) (homop x1$3))))
          (real_mul (homop x4$3) (real_mul (homop x6$2) (homop x1$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x6$2) (homop x2$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x6$3) (homop x2$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x6$1) (homop x2$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x6$3) (homop x2$2))))
           (real_mul (homop x4$2) (real_mul (homop x6$1) (homop x2$3))))
          (real_mul (homop x4$3) (real_mul (homop x6$2) (homop x2$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x6$2) (homop x3$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x6$3) (homop x3$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x6$1) (homop x3$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x6$3) (homop x3$2))))
           (real_mul (homop x4$2) (real_mul (homop x6$1) (homop x3$3))))
          (real_mul (homop x4$3) (real_mul (homop x6$2) (homop x3$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x5$1) (real_mul (homop x6$2) (homop x1$3)))
          (real_add
           (real_mul (homop x5$2) (real_mul (homop x6$3) (homop x1$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x5$3)
             (real_mul (homop x6$1) (homop x1$2)))
            (real_mul (homop x5$1)
            (real_mul (homop x6$3) (homop x1$2))))
           (real_mul (homop x5$2) (real_mul (homop x6$1) (homop x1$3))))
          (real_mul (homop x5$3) (real_mul (homop x6$2) (homop x1$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x5$1) (real_mul (homop x6$2) (homop x2$3)))
          (real_add
           (real_mul (homop x5$2) (real_mul (homop x6$3) (homop x2$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x5$3)
             (real_mul (homop x6$1) (homop x2$2)))
            (real_mul (homop x5$1)
            (real_mul (homop x6$3) (homop x2$2))))
           (real_mul (homop x5$2) (real_mul (homop x6$1) (homop x2$3))))
          (real_mul (homop x5$3) (real_mul (homop x6$2) (homop x2$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x5$1) (real_mul (homop x6$2) (homop x3$3)))
          (real_add
           (real_mul (homop x5$2) (real_mul (homop x6$3) (homop x3$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x5$3)
             (real_mul (homop x6$1) (homop x3$2)))
            (real_mul (homop x5$1)
            (real_mul (homop x6$3) (homop x3$2))))
           (real_mul (homop x5$2) (real_mul (homop x6$1) (homop x3$3))))
          (real_mul (homop x5$3) (real_mul (homop x6$2) (homop x3$1))))) =
          (real_of_num 0))
        ==> ~(real_add
              (real_mul (homop x7$1)
              (real_mul (homop x8$2) (homop x9$3)))
              (real_add
               (real_mul (homop x7$2)
               (real_mul (homop x8$3) (homop x9$1)))
              (real_sub
               (real_sub
                (real_sub
                 (real_mul (homop x7$3)
                 (real_mul (homop x8$1) (homop x9$2)))
                (real_mul (homop x7$1)
                (real_mul (homop x8$3) (homop x9$2))))
               (real_mul (homop x7$2)
               (real_mul (homop x8$1) (homop x9$3))))
              (real_mul (homop x7$3)
              (real_mul (homop x8$2) (homop x9$1))))) =
              (real_of_num 0))
        ==> real_add
            (real_mul (homop x1$1)
            (real_mul (homop x9$2) (homop x5$3)))
            (real_add
             (real_mul (homop x1$2)
             (real_mul (homop x9$3) (homop x5$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x1$3)
               (real_mul (homop x9$1) (homop x5$2)))
              (real_mul (homop x1$1)
              (real_mul (homop x9$3) (homop x5$2))))
             (real_mul (homop x1$2)
             (real_mul (homop x9$1) (homop x5$3))))
            (real_mul (homop x1$3)
            (real_mul (homop x9$2) (homop x5$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x1$1)
            (real_mul (homop x8$2) (homop x6$3)))
            (real_add
             (real_mul (homop x1$2)
             (real_mul (homop x8$3) (homop x6$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x1$3)
               (real_mul (homop x8$1) (homop x6$2)))
              (real_mul (homop x1$1)
              (real_mul (homop x8$3) (homop x6$2))))
             (real_mul (homop x1$2)
             (real_mul (homop x8$1) (homop x6$3))))
            (real_mul (homop x1$3)
            (real_mul (homop x8$2) (homop x6$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x2$1)
            (real_mul (homop x9$2) (homop x4$3)))
            (real_add
             (real_mul (homop x2$2)
             (real_mul (homop x9$3) (homop x4$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x2$3)
               (real_mul (homop x9$1) (homop x4$2)))
              (real_mul (homop x2$1)
              (real_mul (homop x9$3) (homop x4$2))))
             (real_mul (homop x2$2)
             (real_mul (homop x9$1) (homop x4$3))))
            (real_mul (homop x2$3)
            (real_mul (homop x9$2) (homop x4$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x2$1)
            (real_mul (homop x7$2) (homop x6$3)))
            (real_add
             (real_mul (homop x2$2)
             (real_mul (homop x7$3) (homop x6$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x2$3)
               (real_mul (homop x7$1) (homop x6$2)))
              (real_mul (homop x2$1)
              (real_mul (homop x7$3) (homop x6$2))))
             (real_mul (homop x2$2)
             (real_mul (homop x7$1) (homop x6$3))))
            (real_mul (homop x2$3)
            (real_mul (homop x7$2) (homop x6$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x3$1)
            (real_mul (homop x8$2) (homop x4$3)))
            (real_add
             (real_mul (homop x3$2)
             (real_mul (homop x8$3) (homop x4$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x3$3)
               (real_mul (homop x8$1) (homop x4$2)))
              (real_mul (homop x3$1)
              (real_mul (homop x8$3) (homop x4$2))))
             (real_mul (homop x3$2)
             (real_mul (homop x8$1) (homop x4$3))))
            (real_mul (homop x3$3)
            (real_mul (homop x8$2) (homop x4$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x3$1)
            (real_mul (homop x7$2) (homop x5$3)))
            (real_add
             (real_mul (homop x3$2)
             (real_mul (homop x7$3) (homop x5$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x3$3)
               (real_mul (homop x7$1) (homop x5$2)))
              (real_mul (homop x3$1)
              (real_mul (homop x7$3) (homop x5$2))))
             (real_mul (homop x3$2)
             (real_mul (homop x7$1) (homop x5$3))))
            (real_mul (homop x3$3)
            (real_mul (homop x7$2) (homop x5$1))))) =
            (real_of_num 0)
        ==> ~(real_add
              (real_mul (homop x3$1)
              (real_mul (homop x5$2) (homop x8$3)))
              (real_add
               (real_mul (homop x3$2)
               (real_mul (homop x5$3) (homop x8$1)))
              (real_sub
               (real_sub
                (real_sub
                 (real_mul (homop x3$3)
                 (real_mul (homop x5$1) (homop x8$2)))
                (real_mul (homop x3$1)
                (real_mul (homop x5$3) (homop x8$2))))
               (real_mul (homop x3$2)
               (real_mul (homop x5$1) (homop x8$3))))
              (real_mul (homop x3$3)
              (real_mul (homop x5$2) (homop x8$1))))) =
              (real_of_num 0)) [47] from CONV_TAC REAL_RING;
        ~COLLINEAR {x1, x2, x4} /\
        ~COLLINEAR {x1, x2, x5} /\
        ~COLLINEAR {x1, x2, x6} /\
        ~COLLINEAR {x1, x3, x4} /\
        ~COLLINEAR {x1, x3, x5} /\
        ~COLLINEAR {x1, x3, x6} /\
        ~COLLINEAR {x2, x3, x4} /\
        ~COLLINEAR {x2, x3, x5} /\
        ~COLLINEAR {x2, x3, x6} /\
        ~COLLINEAR {x4, x5, x1} /\
        ~COLLINEAR {x4, x5, x2} /\
        ~COLLINEAR {x4, x5, x3} /\
        ~COLLINEAR {x4, x6, x1} /\
        ~COLLINEAR {x4, x6, x2} /\
        ~COLLINEAR {x4, x6, x3} /\
        ~COLLINEAR {x5, x6, x1} /\
        ~COLLINEAR {x5, x6, x2} /\
        ~COLLINEAR {x5, x6, x3}
        ==> ~COLLINEAR {x7, x8, x9}
        ==> COLLINEAR {x1, x9, x5} /\
            COLLINEAR {x1, x8, x6} /\
            COLLINEAR {x2, x9, x4} /\
            COLLINEAR {x2, x7, x6} /\
            COLLINEAR {x3, x8, x4} /\
            COLLINEAR {x3, x7, x5}
        ==> ~COLLINEAR {x3, x5, x8} [48]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [COLLINEAR_BRACKET; bracket; DET_3; VECTOR_3]),47;
        ~COLLINEAR {x3, x5, x8} [49]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),4,7,6,48;
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x2$2) (homop x4$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x2$3) (homop x4$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x2$1) (homop x4$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x2$3) (homop x4$2))))
           (real_mul (homop x1$2) (real_mul (homop x2$1) (homop x4$3))))
          (real_mul (homop x1$3) (real_mul (homop x2$2) (homop x4$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x2$2) (homop x5$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x2$3) (homop x5$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x2$1) (homop x5$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x2$3) (homop x5$2))))
           (real_mul (homop x1$2) (real_mul (homop x2$1) (homop x5$3))))
          (real_mul (homop x1$3) (real_mul (homop x2$2) (homop x5$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x2$2) (homop x6$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x2$3) (homop x6$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x2$1) (homop x6$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x2$3) (homop x6$2))))
           (real_mul (homop x1$2) (real_mul (homop x2$1) (homop x6$3))))
          (real_mul (homop x1$3) (real_mul (homop x2$2) (homop x6$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x3$2) (homop x4$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x3$3) (homop x4$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x3$1) (homop x4$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x3$3) (homop x4$2))))
           (real_mul (homop x1$2) (real_mul (homop x3$1) (homop x4$3))))
          (real_mul (homop x1$3) (real_mul (homop x3$2) (homop x4$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x3$2) (homop x5$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x3$3) (homop x5$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x3$1) (homop x5$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x3$3) (homop x5$2))))
           (real_mul (homop x1$2) (real_mul (homop x3$1) (homop x5$3))))
          (real_mul (homop x1$3) (real_mul (homop x3$2) (homop x5$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x1$1) (real_mul (homop x3$2) (homop x6$3)))
          (real_add
           (real_mul (homop x1$2) (real_mul (homop x3$3) (homop x6$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x1$3)
             (real_mul (homop x3$1) (homop x6$2)))
            (real_mul (homop x1$1)
            (real_mul (homop x3$3) (homop x6$2))))
           (real_mul (homop x1$2) (real_mul (homop x3$1) (homop x6$3))))
          (real_mul (homop x1$3) (real_mul (homop x3$2) (homop x6$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x2$1) (real_mul (homop x3$2) (homop x4$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x3$3) (homop x4$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x3$1) (homop x4$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x3$3) (homop x4$2))))
           (real_mul (homop x2$2) (real_mul (homop x3$1) (homop x4$3))))
          (real_mul (homop x2$3) (real_mul (homop x3$2) (homop x4$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x2$1) (real_mul (homop x3$2) (homop x5$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x3$3) (homop x5$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x3$1) (homop x5$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x3$3) (homop x5$2))))
           (real_mul (homop x2$2) (real_mul (homop x3$1) (homop x5$3))))
          (real_mul (homop x2$3) (real_mul (homop x3$2) (homop x5$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x2$1) (real_mul (homop x3$2) (homop x6$3)))
          (real_add
           (real_mul (homop x2$2) (real_mul (homop x3$3) (homop x6$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x2$3)
             (real_mul (homop x3$1) (homop x6$2)))
            (real_mul (homop x2$1)
            (real_mul (homop x3$3) (homop x6$2))))
           (real_mul (homop x2$2) (real_mul (homop x3$1) (homop x6$3))))
          (real_mul (homop x2$3) (real_mul (homop x3$2) (homop x6$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x5$2) (homop x1$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x5$3) (homop x1$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x5$1) (homop x1$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x5$3) (homop x1$2))))
           (real_mul (homop x4$2) (real_mul (homop x5$1) (homop x1$3))))
          (real_mul (homop x4$3) (real_mul (homop x5$2) (homop x1$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x5$2) (homop x2$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x5$3) (homop x2$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x5$1) (homop x2$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x5$3) (homop x2$2))))
           (real_mul (homop x4$2) (real_mul (homop x5$1) (homop x2$3))))
          (real_mul (homop x4$3) (real_mul (homop x5$2) (homop x2$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x5$2) (homop x3$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x5$3) (homop x3$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x5$1) (homop x3$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x5$3) (homop x3$2))))
           (real_mul (homop x4$2) (real_mul (homop x5$1) (homop x3$3))))
          (real_mul (homop x4$3) (real_mul (homop x5$2) (homop x3$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x6$2) (homop x1$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x6$3) (homop x1$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x6$1) (homop x1$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x6$3) (homop x1$2))))
           (real_mul (homop x4$2) (real_mul (homop x6$1) (homop x1$3))))
          (real_mul (homop x4$3) (real_mul (homop x6$2) (homop x1$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x6$2) (homop x2$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x6$3) (homop x2$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x6$1) (homop x2$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x6$3) (homop x2$2))))
           (real_mul (homop x4$2) (real_mul (homop x6$1) (homop x2$3))))
          (real_mul (homop x4$3) (real_mul (homop x6$2) (homop x2$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x4$1) (real_mul (homop x6$2) (homop x3$3)))
          (real_add
           (real_mul (homop x4$2) (real_mul (homop x6$3) (homop x3$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x4$3)
             (real_mul (homop x6$1) (homop x3$2)))
            (real_mul (homop x4$1)
            (real_mul (homop x6$3) (homop x3$2))))
           (real_mul (homop x4$2) (real_mul (homop x6$1) (homop x3$3))))
          (real_mul (homop x4$3) (real_mul (homop x6$2) (homop x3$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x5$1) (real_mul (homop x6$2) (homop x1$3)))
          (real_add
           (real_mul (homop x5$2) (real_mul (homop x6$3) (homop x1$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x5$3)
             (real_mul (homop x6$1) (homop x1$2)))
            (real_mul (homop x5$1)
            (real_mul (homop x6$3) (homop x1$2))))
           (real_mul (homop x5$2) (real_mul (homop x6$1) (homop x1$3))))
          (real_mul (homop x5$3) (real_mul (homop x6$2) (homop x1$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x5$1) (real_mul (homop x6$2) (homop x2$3)))
          (real_add
           (real_mul (homop x5$2) (real_mul (homop x6$3) (homop x2$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x5$3)
             (real_mul (homop x6$1) (homop x2$2)))
            (real_mul (homop x5$1)
            (real_mul (homop x6$3) (homop x2$2))))
           (real_mul (homop x5$2) (real_mul (homop x6$1) (homop x2$3))))
          (real_mul (homop x5$3) (real_mul (homop x6$2) (homop x2$1))))) =
          (real_of_num 0)) /\
        ~(real_add
          (real_mul (homop x5$1) (real_mul (homop x6$2) (homop x3$3)))
          (real_add
           (real_mul (homop x5$2) (real_mul (homop x6$3) (homop x3$1)))
          (real_sub
           (real_sub
            (real_sub
             (real_mul (homop x5$3)
             (real_mul (homop x6$1) (homop x3$2)))
            (real_mul (homop x5$1)
            (real_mul (homop x6$3) (homop x3$2))))
           (real_mul (homop x5$2) (real_mul (homop x6$1) (homop x3$3))))
          (real_mul (homop x5$3) (real_mul (homop x6$2) (homop x3$1))))) =
          (real_of_num 0))
        ==> ~(real_add
              (real_mul (homop x7$1)
              (real_mul (homop x8$2) (homop x9$3)))
              (real_add
               (real_mul (homop x7$2)
               (real_mul (homop x8$3) (homop x9$1)))
              (real_sub
               (real_sub
                (real_sub
                 (real_mul (homop x7$3)
                 (real_mul (homop x8$1) (homop x9$2)))
                (real_mul (homop x7$1)
                (real_mul (homop x8$3) (homop x9$2))))
               (real_mul (homop x7$2)
               (real_mul (homop x8$1) (homop x9$3))))
              (real_mul (homop x7$3)
              (real_mul (homop x8$2) (homop x9$1))))) =
              (real_of_num 0))
        ==> real_add
            (real_mul (homop x1$1)
            (real_mul (homop x9$2) (homop x5$3)))
            (real_add
             (real_mul (homop x1$2)
             (real_mul (homop x9$3) (homop x5$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x1$3)
               (real_mul (homop x9$1) (homop x5$2)))
              (real_mul (homop x1$1)
              (real_mul (homop x9$3) (homop x5$2))))
             (real_mul (homop x1$2)
             (real_mul (homop x9$1) (homop x5$3))))
            (real_mul (homop x1$3)
            (real_mul (homop x9$2) (homop x5$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x1$1)
            (real_mul (homop x8$2) (homop x6$3)))
            (real_add
             (real_mul (homop x1$2)
             (real_mul (homop x8$3) (homop x6$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x1$3)
               (real_mul (homop x8$1) (homop x6$2)))
              (real_mul (homop x1$1)
              (real_mul (homop x8$3) (homop x6$2))))
             (real_mul (homop x1$2)
             (real_mul (homop x8$1) (homop x6$3))))
            (real_mul (homop x1$3)
            (real_mul (homop x8$2) (homop x6$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x2$1)
            (real_mul (homop x9$2) (homop x4$3)))
            (real_add
             (real_mul (homop x2$2)
             (real_mul (homop x9$3) (homop x4$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x2$3)
               (real_mul (homop x9$1) (homop x4$2)))
              (real_mul (homop x2$1)
              (real_mul (homop x9$3) (homop x4$2))))
             (real_mul (homop x2$2)
             (real_mul (homop x9$1) (homop x4$3))))
            (real_mul (homop x2$3)
            (real_mul (homop x9$2) (homop x4$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x2$1)
            (real_mul (homop x7$2) (homop x6$3)))
            (real_add
             (real_mul (homop x2$2)
             (real_mul (homop x7$3) (homop x6$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x2$3)
               (real_mul (homop x7$1) (homop x6$2)))
              (real_mul (homop x2$1)
              (real_mul (homop x7$3) (homop x6$2))))
             (real_mul (homop x2$2)
             (real_mul (homop x7$1) (homop x6$3))))
            (real_mul (homop x2$3)
            (real_mul (homop x7$2) (homop x6$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x3$1)
            (real_mul (homop x8$2) (homop x4$3)))
            (real_add
             (real_mul (homop x3$2)
             (real_mul (homop x8$3) (homop x4$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x3$3)
               (real_mul (homop x8$1) (homop x4$2)))
              (real_mul (homop x3$1)
              (real_mul (homop x8$3) (homop x4$2))))
             (real_mul (homop x3$2)
             (real_mul (homop x8$1) (homop x4$3))))
            (real_mul (homop x3$3)
            (real_mul (homop x8$2) (homop x4$1))))) =
            (real_of_num 0) /\
            real_add
            (real_mul (homop x3$1)
            (real_mul (homop x7$2) (homop x5$3)))
            (real_add
             (real_mul (homop x3$2)
             (real_mul (homop x7$3) (homop x5$1)))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (homop x3$3)
               (real_mul (homop x7$1) (homop x5$2)))
              (real_mul (homop x3$1)
              (real_mul (homop x7$3) (homop x5$2))))
             (real_mul (homop x3$2)
             (real_mul (homop x7$1) (homop x5$3))))
            (real_mul (homop x3$3)
            (real_mul (homop x7$2) (homop x5$1))))) =
            (real_of_num 0)
        ==> ~(real_add
              (real_mul (homop x1$1)
              (real_mul (homop x3$2) (homop x5$3)))
              (real_add
               (real_mul (homop x1$2)
               (real_mul (homop x3$3) (homop x5$1)))
              (real_sub
               (real_sub
                (real_sub
                 (real_mul (homop x1$3)
                 (real_mul (homop x3$1) (homop x5$2)))
                (real_mul (homop x1$1)
                (real_mul (homop x3$3) (homop x5$2))))
               (real_mul (homop x1$2)
               (real_mul (homop x3$1) (homop x5$3))))
              (real_mul (homop x1$3)
              (real_mul (homop x3$2) (homop x5$1))))) =
              (real_of_num 0)) [50] from CONV_TAC REAL_RING;
        ~COLLINEAR {x1, x2, x4} /\
        ~COLLINEAR {x1, x2, x5} /\
        ~COLLINEAR {x1, x2, x6} /\
        ~COLLINEAR {x1, x3, x4} /\
        ~COLLINEAR {x1, x3, x5} /\
        ~COLLINEAR {x1, x3, x6} /\
        ~COLLINEAR {x2, x3, x4} /\
        ~COLLINEAR {x2, x3, x5} /\
        ~COLLINEAR {x2, x3, x6} /\
        ~COLLINEAR {x4, x5, x1} /\
        ~COLLINEAR {x4, x5, x2} /\
        ~COLLINEAR {x4, x5, x3} /\
        ~COLLINEAR {x4, x6, x1} /\
        ~COLLINEAR {x4, x6, x2} /\
        ~COLLINEAR {x4, x6, x3} /\
        ~COLLINEAR {x5, x6, x1} /\
        ~COLLINEAR {x5, x6, x2} /\
        ~COLLINEAR {x5, x6, x3}
        ==> ~COLLINEAR {x7, x8, x9}
        ==> COLLINEAR {x1, x9, x5} /\
            COLLINEAR {x1, x8, x6} /\
            COLLINEAR {x2, x9, x4} /\
            COLLINEAR {x2, x7, x6} /\
            COLLINEAR {x3, x8, x4} /\
            COLLINEAR {x3, x7, x5}
        ==> ~COLLINEAR {x1, x3, x5} [51]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [COLLINEAR_BRACKET; bracket; DET_3; VECTOR_3]),50;
        ~COLLINEAR {x1, x3, x5} [52]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),4,7,6,51;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 15 (REPEAT CONJ_TAC),4,7,6,10,13,16,19,22,25,28,31,34,37,40,43,46,49,52;
    qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  (fun th ->
     then_
       (then_
          (then_
             (then_ (MATCH_MP_TAC (TAUT (parse_term "(~p ==> p) ==> p")))
                DISCH_TAC) (MP_TAC th)) (MATCH_MP_TAC PASCAL_DIRECT))
       (ASSUME_TAC (funpow 7 CONJUNCT2 th)))),4,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Homogenization and hence mapping from affine to projective plane.         *)
(* ------------------------------------------------------------------------- *)

let homogenize = new_definition
 `(homogenize:real^2->real^3) x = vector[x$1; x$2; &1]`;;

let projectivize = new_definition
 `projectivize = projp o homogenize`;;

let HOMOGENIZE_NONZERO = Miz3_inline.prove
 (`!x. ~(homogenize x = vec 0)`,
  ("@binding:100/pascal.ml:473:4:HOMOGENIZE_NONZERO:0", {miz|forall x. ~(homogenize x = vec 0) by (REWRITE_TAC
  [CART_EQ; DIMINDEX_3; FORALL_3; VEC_COMPONENT; VECTOR_3; homogenize] THEN REAL_ARITH_TAC);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Conic in affine plane.                                                    *)
(* ------------------------------------------------------------------------- *)

let affine_conic = new_definition
 `affine_conic con <=>
    ?a b c d e f.
       ~(a = &0 /\ b = &0 /\ c = &0 /\ d = &0 /\ e = &0 /\ f = &0) /\
       con = {x:real^2 | a * x$1 pow 2 + b * x$2 pow 2 + c * x$1 * x$2 +
                         d * x$1 + e * x$2 + f = &0}`;;

(* ------------------------------------------------------------------------- *)
(* Relationships between affine and projective notions.                      *)
(* ------------------------------------------------------------------------- *)

let COLLINEAR_PROJECTIVIZE = Miz3_inline.prove
 (`!a b c. collinear{a,b,c} <=>
           COLLINEAR{projectivize a,projectivize b,projectivize c}`,
  ("@binding:100/pascal.ml:494:4:COLLINEAR_PROJECTIVIZE:0", {miz|forall a b c.
    collinear {a, b, c} <=>
    COLLINEAR {projectivize a, projectivize b, projectivize c} by thenl_
  (then_
     (then_
        (then_
           (then_
              (then_
                 (then_ (REPEAT GEN_TAC) (ONCE_REWRITE_TAC [COLLINEAR_3]))
                 (REWRITE_TAC [GSYM DOT_CAUCHY_SCHWARZ_EQUAL]))
              (REWRITE_TAC [COLLINEAR_BRACKET; projectivize; o_THM; bracket]))
           (MATCH_MP_TAC EQ_TRANS))
        (EXISTS_TAC
           `det(vector[homogenize a; homogenize b; homogenize c]) = &0`))
     CONJ_TAC)
  [then_
     (REWRITE_TAC [homogenize; DOT_2; VECTOR_SUB_COMPONENT; DET_3; VECTOR_3])
     (CONV_TAC REAL_RING);
  then_
    (then_
       (then_
          (then_
             (MAP_EVERY ((o) MP_TAC (C SPEC PARALLEL_PROJP_HOMOP))
                [`homogenize a`;
                `homogenize b`;
                `homogenize c`])
             (MAP_EVERY ((o) MP_TAC (C SPEC HOMOGENIZE_NONZERO))
                [`a:real^2`;
                `b:real^2`;
                `c:real^2`]))
          (MAP_EVERY ((o) ((o) MP_TAC CONJUNCT1) (C SPEC homop))
             [`projp(homogenize a)`;
             `projp(homogenize b)`;
             `projp(homogenize c)`]))
       (REWRITE_TAC
          [parallel;
          cross;
          CART_EQ;
          DIMINDEX_3;
          FORALL_3;
          VECTOR_3;
          DET_3;
          VEC_COMPONENT])) (CONV_TAC REAL_RING)];
|miz}));;

let AFFINE_PROJECTIVE_CONIC = Miz3_inline.prove
 (`!con. affine_conic con <=> ?con'. projective_conic con' /\
                                     con = {x | projectivize x IN con'}`,
  ("@binding:100/pascal.ml:515:4:AFFINE_PROJECTIVE_CONIC:0", {miz|!con. (affine_conic con <=>
(exists con'.
     projective_conic con' /\ con = {x | projectivize x IN con'}))
proof
  forall con.
      (exists a b c d e f.
           ~(a = &0 /\ b = &0 /\ c = &0 /\ d = &0 /\ e = &0 /\ f = &0) /\
           con =
           {x | a * x$1 pow 2 +
                b * x$2 pow 2 +
                c * x$1 * x$2 +
                d * x$1 +
                e * x$2 +
                f =
                &0}) <=>
      (exists con'.
           (exists c.
                (exists a b c' d e f.
                     ~(a = &0 /\
                       b = &0 /\
                       c' = &0 /\
                       d = &0 /\
                       e = &0 /\
                       f = &0) /\
                     c =
                     {x | a * x$1 pow 2 +
                          b * x$2 pow 2 +
                          c' * x$3 pow 2 +
                          d * x$1 * x$2 +
                          e * x$1 * x$3 +
                          f * x$2 * x$3 =
                          &0}) /\
                con' = {p | homop p IN c}) /\
           con = {x | projectivize x IN con'}) [sufficient]
  proof
    let con be real^2->bool;
    now [sufficient4]
      let a b f c d e be real;
      thus ~(a = &0 /\ b = &0 /\ c = &0 /\ d = &0 /\ e = &0 /\ f = &0) /\
      con =
      {x | a * x$1 pow 2 +
           b * x$2 pow 2 +
           c * x$1 * x$2 +
           d * x$1 +
           e * x$2 +
           f =
           &0} <=>
      (exists con' c'.
           ((~(a = &0 /\ b = &0 /\ f = &0 /\ c = &0 /\ d = &0 /\ e = &0) /\
             c' =
             {x | a * x$1 pow 2 +
                  b * x$2 pow 2 +
                  f * x$3 pow 2 +
                  c * x$1 * x$2 +
                  d * x$1 * x$3 +
                  e * x$2 * x$3 =
                  &0}) /\
            con' = {p | homop p IN c'}) /\
           con = {x | projectivize x IN con'})
      proof
        ~(a = &0 /\ b = &0 /\ c = &0 /\ d = &0 /\ e = &0 /\ f = &0) <=>
        ~(a = &0 /\ b = &0 /\ f = &0 /\ c = &0 /\ d = &0 /\ e = &0) [first] by CONV_TAC TAUT;
        con =
        {x | a * x$1 pow 2 +
             b * x$2 pow 2 +
             c * x$1 * x$2 +
             d * x$1 +
             e * x$2 +
             f =
             &0} <=>
        con =
        {x | a * homop (projp (homogenize x))$1 pow 2 +
             b * homop (projp (homogenize x))$2 pow 2 +
             f * homop (projp (homogenize x))$3 pow 2 +
             c *
             homop (projp (homogenize x))$1 *
             homop (projp (homogenize x))$2 +
             d *
             homop (projp (homogenize x))$1 *
             homop (projp (homogenize x))$3 +
             e *
             homop (projp (homogenize x))$2 *
             homop (projp (homogenize x))$3 =
             &0} [second]
        proof
          forall x.
              x IN
              {x | a * x$1 pow 2 +
                   b * x$2 pow 2 +
                   c * x$1 * x$2 +
                   d * x$1 +
                   e * x$2 +
                   f =
                   &0} <=>
              x IN
              {x | a * homop (projp (homogenize x))$1 pow 2 +
                   b * homop (projp (homogenize x))$2 pow 2 +
                   f * homop (projp (homogenize x))$3 pow 2 +
                   c *
                   homop (projp (homogenize x))$1 *
                   homop (projp (homogenize x))$2 +
                   d *
                   homop (projp (homogenize x))$1 *
                   homop (projp (homogenize x))$3 +
                   e *
                   homop (projp (homogenize x))$2 *
                   homop (projp (homogenize x))$3 =
                   &0} [sufficient8]
          proof
            let x be real^2;
            now [sufficient11]
              let k be real;
              assume ~(k = &0) [hyp];
              assume homop (projp (homogenize x)) = k % homogenize x [hyp2];
              thus x IN
              {x | a * x$1 pow 2 +
                   b * x$2 pow 2 +
                   c * x$1 * x$2 +
                   d * x$1 +
                   e * x$2 +
                   f =
                   &0} <=>
              x IN
              {x | a * homop (projp (homogenize x))$1 pow 2 +
                   b * homop (projp (homogenize x))$2 pow 2 +
                   f * homop (projp (homogenize x))$3 pow 2 +
                   c *
                   homop (projp (homogenize x))$1 *
                   homop (projp (homogenize x))$2 +
                   d *
                   homop (projp (homogenize x))$1 *
                   homop (projp (homogenize x))$3 +
                   e *
                   homop (projp (homogenize x))$2 *
                   homop (projp (homogenize x))$3 =
                   &0}
              proof
                ~(k = &0)
                ==> (a * x$1 pow 2 +
                     b * x$2 pow 2 +
                     c * x$1 * x$2 +
                     d * x$1 +
                     e * x$2 +
                     f =
                     &0 <=>
                     a * (k * x$1) pow 2 +
                     b * (k * x$2) pow 2 +
                     f * (k * &1) pow 2 +
                     c * (k * x$1) * k * x$2 +
                     d * (k * x$1) * k * &1 +
                     e * (k * x$2) * k * &1 =
                     &0) [sufficient14] by CONV_TAC REAL_RING, hyp2;
                a * x$1 pow 2 + b * x$2 pow 2 + c * x$1 * x$2 + d * x$1 + e * x$2 + f =
                &0 <=>
                a * (k * x$1) pow 2 +
                b * (k * x$2) pow 2 +
                f * (k * &1) pow 2 +
                c * (k * x$1) * k * x$2 +
                d * (k * x$1) * k * &1 +
                e * (k * x$2) * k * &1 =
                &0 [sufficient13] by MATCH_MP_TAC, sufficient14, hyp;
                a * x$1 pow 2 + b * x$2 pow 2 + c * x$1 * x$2 + d * x$1 + e * x$2 + f =
                &0 <=>
                a * (k * homogenize x$1) pow 2 +
                b * (k * homogenize x$2) pow 2 +
                f * (k * homogenize x$3) pow 2 +
                c * (k * homogenize x$1) * k * homogenize x$2 +
                d * (k * homogenize x$1) * k * homogenize x$3 +
                e * (k * homogenize x$2) * k * homogenize x$3 =
                &0 [sufficient12] by REWRITE_TAC [homogenize; VECTOR_3], sufficient13;
              qed by ASM_REWRITE_TAC [IN_ELIM_THM; VECTOR_MUL_COMPONENT], hyp, hyp2, sufficient12;
            end;
            (exists a.
                 ~(a = &0) /\ homop (projp (homogenize x)) = a % homogenize x)
            ==> (x IN
                 {x | a * x$1 pow 2 +
                      b * x$2 pow 2 +
                      c * x$1 * x$2 +
                      d * x$1 +
                      e * x$2 +
                      f =
                      &0} <=>
                 x IN
                 {x | a * homop (projp (homogenize x))$1 pow 2 +
                      b * homop (projp (homogenize x))$2 pow 2 +
                      f * homop (projp (homogenize x))$3 pow 2 +
                      c *
                      homop (projp (homogenize x))$1 *
                      homop (projp (homogenize x))$2 +
                      d *
                      homop (projp (homogenize x))$1 *
                      homop (projp (homogenize x))$3 +
                      e *
                      homop (projp (homogenize x))$2 *
                      homop (projp (homogenize x))$3 =
                      &0}) [sufficient10] by DISCH_THEN (X_CHOOSE_THEN `k:real` STRIP_ASSUME_TAC), sufficient11;
            ~(homogenize x = vec 0)
            ==> (x IN
                 {x | a * x$1 pow 2 +
                      b * x$2 pow 2 +
                      c * x$1 * x$2 +
                      d * x$1 +
                      e * x$2 +
                      f =
                      &0} <=>
                 x IN
                 {x | a * homop (projp (homogenize x))$1 pow 2 +
                      b * homop (projp (homogenize x))$2 pow 2 +
                      f * homop (projp (homogenize x))$3 pow 2 +
                      c *
                      homop (projp (homogenize x))$1 *
                      homop (projp (homogenize x))$2 +
                      d *
                      homop (projp (homogenize x))$1 *
                      homop (projp (homogenize x))$3 +
                      e *
                      homop (projp (homogenize x))$2 *
                      homop (projp (homogenize x))$3 =
                      &0}) [sufficient9] by DISCH_THEN ((o) MP_TAC (MATCH_MP PARALLEL_PROJP_HOMOP_EXPLICIT)), sufficient10;
          qed by MP_TAC (SPEC `x:real^2` HOMOGENIZE_NONZERO), sufficient9;
          {x | a * x$1 pow 2 +
               b * x$2 pow 2 +
               c * x$1 * x$2 +
               d * x$1 +
               e * x$2 +
               f =
               &0} =
          {x | a * homop (projp (homogenize x))$1 pow 2 +
               b * homop (projp (homogenize x))$2 pow 2 +
               f * homop (projp (homogenize x))$3 pow 2 +
               c *
               homop (projp (homogenize x))$1 *
               homop (projp (homogenize x))$2 +
               d *
               homop (projp (homogenize x))$1 *
               homop (projp (homogenize x))$3 +
               e *
               homop (projp (homogenize x))$2 *
               homop (projp (homogenize x))$3 =
               &0} [sufficient7] by REWRITE_TAC [EXTENSION], sufficient8;
        qed by AP_TERM_TAC, sufficient7;
        ~(a = &0 /\ b = &0 /\ c = &0 /\ d = &0 /\ e = &0 /\ f = &0) /\
        con =
        {x | a * x$1 pow 2 +
             b * x$2 pow 2 +
             c * x$1 * x$2 +
             d * x$1 +
             e * x$2 +
             f =
             &0} <=>
        ~(a = &0 /\ b = &0 /\ f = &0 /\ c = &0 /\ d = &0 /\ e = &0) /\
        con =
        {x | a * homop (projp (homogenize x))$1 pow 2 +
             b * homop (projp (homogenize x))$2 pow 2 +
             f * homop (projp (homogenize x))$3 pow 2 +
             c *
             homop (projp (homogenize x))$1 *
             homop (projp (homogenize x))$2 +
             d *
             homop (projp (homogenize x))$1 *
             homop (projp (homogenize x))$3 +
             e *
             homop (projp (homogenize x))$2 *
             homop (projp (homogenize x))$3 =
             &0} [sufficient6] by BINOP_TAC, first, second;
        ~(a = &0 /\ b = &0 /\ c = &0 /\ d = &0 /\ e = &0 /\ f = &0) /\
        con =
        {x | a * x$1 pow 2 +
             b * x$2 pow 2 +
             c * x$1 * x$2 +
             d * x$1 +
             e * x$2 +
             f =
             &0} <=>
        ~(a = &0 /\ b = &0 /\ f = &0 /\ c = &0 /\ d = &0 /\ e = &0) /\
        con =
        {x | projectivize x IN
             {p | homop p IN
                  {x | a * x$1 pow 2 +
                       b * x$2 pow 2 +
                       f * x$3 pow 2 +
                       c * x$1 * x$2 +
                       d * x$1 * x$3 +
                       e * x$2 * x$3 =
                       &0}}} [sufficient5] by REWRITE_TAC [IN_ELIM_THM; projectivize; o_THM], sufficient6;
      qed by REWRITE_TAC [RIGHT_EXISTS_AND_THM; UNWIND_THM2; GSYM CONJ_ASSOC], sufficient5;
    end;
    (exists a b c d e f.
         ~(a = &0 /\ b = &0 /\ c = &0 /\ d = &0 /\ e = &0 /\ f = &0) /\
         con =
         {x | a * x$1 pow 2 +
              b * x$2 pow 2 +
              c * x$1 * x$2 +
              d * x$1 +
              e * x$2 +
              f =
              &0}) <=>
    (exists a b d e f c con' c'.
         ((~(a = &0 /\ b = &0 /\ c = &0 /\ d = &0 /\ e = &0 /\ f = &0) /\
           c' =
           {x | a * x$1 pow 2 +
                b * x$2 pow 2 +
                c * x$3 pow 2 +
                d * x$1 * x$2 +
                e * x$1 * x$3 +
                f * x$2 * x$3 =
                &0}) /\
          con' = {p | homop p IN c'}) /\
         con = {x | projectivize x IN con'}) [sufficient3] by MAP_EVERY
      (fun s ->
         then_
           (then_ (then_ AP_TERM_TAC (GEN_REWRITE_TAC I [FUN_EQ_THM]))
              (X_GEN_TAC (mk_var (s, (parse_type "real"))))) (REWRITE_TAC []))
      ["a"; "b"; "c"; "d"; "e"; "f"], sufficient4;
    (exists a b c d e f.
         ~(a = &0 /\ b = &0 /\ c = &0 /\ d = &0 /\ e = &0 /\ f = &0) /\
         con =
         {x | a * x$1 pow 2 +
              b * x$2 pow 2 +
              c * x$1 * x$2 +
              d * x$1 +
              e * x$2 +
              f =
              &0}) <=>
    (exists con' c a b c' d e f.
         ((~(a = &0 /\ b = &0 /\ c' = &0 /\ d = &0 /\ e = &0 /\ f = &0) /\
           c =
           {x | a * x$1 pow 2 +
                b * x$2 pow 2 +
                c' * x$3 pow 2 +
                d * x$1 * x$2 +
                e * x$1 * x$3 +
                f * x$2 * x$3 =
                &0}) /\
          con' = {p | homop p IN c}) /\
         con = {x | projectivize x IN con'}) [sufficient2] by ONCE_REWRITE_TAC
      [MESON []
         `(?con' con a b c d e f. P con' con a b c d e f) <=>
        (?a b d e f c con' con. P con' con a b c d e f)`], sufficient3;
  qed by REWRITE_TAC [LEFT_AND_EXISTS_THM], sufficient2;
qed by REWRITE_TAC [affine_conic; projective_conic; homogeneous_conic], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence Pascal's theorem for the affine plane.                              *)
(* ------------------------------------------------------------------------- *)

let PASCAL_AFFINE = Miz3_inline.prove
 (`!con x1 x2 x3 x4 x5 x6 x7 x8 x9:real^2.
        ~collinear {x1,x2,x4} /\
        ~collinear {x1,x2,x5} /\
        ~collinear {x1,x2,x6} /\
        ~collinear {x1,x3,x4} /\
        ~collinear {x1,x3,x5} /\
        ~collinear {x1,x3,x6} /\
        ~collinear {x2,x3,x4} /\
        ~collinear {x2,x3,x5} /\
        ~collinear {x2,x3,x6} /\
        ~collinear {x4,x5,x1} /\
        ~collinear {x4,x5,x2} /\
        ~collinear {x4,x5,x3} /\
        ~collinear {x4,x6,x1} /\
        ~collinear {x4,x6,x2} /\
        ~collinear {x4,x6,x3} /\
        ~collinear {x5,x6,x1} /\
        ~collinear {x5,x6,x2} /\
        ~collinear {x5,x6,x3}
        ==> affine_conic con /\
            x1 IN con /\ x2 IN con /\ x3 IN con /\
            x4 IN con /\ x5 IN con /\ x6 IN con /\
            collinear {x1,x9,x5} /\
            collinear {x1,x8,x6} /\
            collinear {x2,x9,x4} /\
            collinear {x2,x7,x6} /\
            collinear {x3,x8,x4} /\
            collinear {x3,x7,x5}
            ==> collinear {x7,x8,x9}`,
  ("@binding:100/pascal.ml:542:4:PASCAL_AFFINE:0", {miz|!con x1 x2 x3 x4 x5 x6 x7 x8 x9. (~collinear {x1, x2, x4} /\
~collinear {x1, x2, x5} /\
~collinear {x1, x2, x6} /\
~collinear {x1, x3, x4} /\
~collinear {x1, x3, x5} /\
~collinear {x1, x3, x6} /\
~collinear {x2, x3, x4} /\
~collinear {x2, x3, x5} /\
~collinear {x2, x3, x6} /\
~collinear {x4, x5, x1} /\
~collinear {x4, x5, x2} /\
~collinear {x4, x5, x3} /\
~collinear {x4, x6, x1} /\
~collinear {x4, x6, x2} /\
~collinear {x4, x6, x3} /\
~collinear {x5, x6, x1} /\
~collinear {x5, x6, x2} /\
~collinear {x5, x6, x3}
==> affine_conic con /\
    x1 IN con /\
    x2 IN con /\
    x3 IN con /\
    x4 IN con /\
    x5 IN con /\
    x6 IN con /\
    collinear {x1, x9, x5} /\
    collinear {x1, x8, x6} /\
    collinear {x2, x9, x4} /\
    collinear {x2, x7, x6} /\
    collinear {x3, x8, x4} /\
    collinear {x3, x7, x5}
==> collinear {x7, x8, x9})
proof
  forall con x1 x2 x3 x4 x5 x6 x7 x8 x9.
      ~COLLINEAR {projectivize x1, projectivize x2, projectivize x4} /\
      ~COLLINEAR {projectivize x1, projectivize x2, projectivize x5} /\
      ~COLLINEAR {projectivize x1, projectivize x2, projectivize x6} /\
      ~COLLINEAR {projectivize x1, projectivize x3, projectivize x4} /\
      ~COLLINEAR {projectivize x1, projectivize x3, projectivize x5} /\
      ~COLLINEAR {projectivize x1, projectivize x3, projectivize x6} /\
      ~COLLINEAR {projectivize x2, projectivize x3, projectivize x4} /\
      ~COLLINEAR {projectivize x2, projectivize x3, projectivize x5} /\
      ~COLLINEAR {projectivize x2, projectivize x3, projectivize x6} /\
      ~COLLINEAR {projectivize x4, projectivize x5, projectivize x1} /\
      ~COLLINEAR {projectivize x4, projectivize x5, projectivize x2} /\
      ~COLLINEAR {projectivize x4, projectivize x5, projectivize x3} /\
      ~COLLINEAR {projectivize x4, projectivize x6, projectivize x1} /\
      ~COLLINEAR {projectivize x4, projectivize x6, projectivize x2} /\
      ~COLLINEAR {projectivize x4, projectivize x6, projectivize x3} /\
      ~COLLINEAR {projectivize x5, projectivize x6, projectivize x1} /\
      ~COLLINEAR {projectivize x5, projectivize x6, projectivize x2} /\
      ~COLLINEAR {projectivize x5, projectivize x6, projectivize x3}
      ==> (exists con'.
               projective_conic con' /\
               con = {x | projectivize x IN con'}) /\
          x1 IN con /\
          x2 IN con /\
          x3 IN con /\
          x4 IN con /\
          x5 IN con /\
          x6 IN con /\
          COLLINEAR {projectivize x1, projectivize x9, projectivize x5} /\
          COLLINEAR {projectivize x1, projectivize x8, projectivize x6} /\
          COLLINEAR {projectivize x2, projectivize x9, projectivize x4} /\
          COLLINEAR {projectivize x2, projectivize x7, projectivize x6} /\
          COLLINEAR {projectivize x3, projectivize x8, projectivize x4} /\
          COLLINEAR {projectivize x3, projectivize x7, projectivize x5}
      ==> COLLINEAR {projectivize x7, projectivize x8, projectivize x9} [sufficient]
  proof
    let con be real^2->bool;
    let x1 x2 x3 x4 x5 x6 x7 x8 x9 be real^2;
    assume ~COLLINEAR {projectivize x1, projectivize x2, projectivize x4} /\
    ~COLLINEAR {projectivize x1, projectivize x2, projectivize x5} /\
    ~COLLINEAR {projectivize x1, projectivize x2, projectivize x6} /\
    ~COLLINEAR {projectivize x1, projectivize x3, projectivize x4} /\
    ~COLLINEAR {projectivize x1, projectivize x3, projectivize x5} /\
    ~COLLINEAR {projectivize x1, projectivize x3, projectivize x6} /\
    ~COLLINEAR {projectivize x2, projectivize x3, projectivize x4} /\
    ~COLLINEAR {projectivize x2, projectivize x3, projectivize x5} /\
    ~COLLINEAR {projectivize x2, projectivize x3, projectivize x6} /\
    ~COLLINEAR {projectivize x4, projectivize x5, projectivize x1} /\
    ~COLLINEAR {projectivize x4, projectivize x5, projectivize x2} /\
    ~COLLINEAR {projectivize x4, projectivize x5, projectivize x3} /\
    ~COLLINEAR {projectivize x4, projectivize x6, projectivize x1} /\
    ~COLLINEAR {projectivize x4, projectivize x6, projectivize x2} /\
    ~COLLINEAR {projectivize x4, projectivize x6, projectivize x3} /\
    ~COLLINEAR {projectivize x5, projectivize x6, projectivize x1} /\
    ~COLLINEAR {projectivize x5, projectivize x6, projectivize x2} /\
    ~COLLINEAR {projectivize x5, projectivize x6, projectivize x3} [hyp];
    assume (exists con'.
         projective_conic con' /\ con = {x | projectivize x IN con'}) /\
    x1 IN con /\
    x2 IN con /\
    x3 IN con /\
    x4 IN con /\
    x5 IN con /\
    x6 IN con /\
    COLLINEAR {projectivize x1, projectivize x9, projectivize x5} /\
    COLLINEAR {projectivize x1, projectivize x8, projectivize x6} /\
    COLLINEAR {projectivize x2, projectivize x9, projectivize x4} /\
    COLLINEAR {projectivize x2, projectivize x7, projectivize x6} /\
    COLLINEAR {projectivize x3, projectivize x8, projectivize x4} /\
    COLLINEAR {projectivize x3, projectivize x7, projectivize x5} [hyp2];
    now [sufficient4]
      assume x1 IN con /\
      x2 IN con /\
      x3 IN con /\
      x4 IN con /\
      x5 IN con /\
      x6 IN con /\
      COLLINEAR {projectivize x1, projectivize x9, projectivize x5} /\
      COLLINEAR {projectivize x1, projectivize x8, projectivize x6} /\
      COLLINEAR {projectivize x2, projectivize x9, projectivize x4} /\
      COLLINEAR {projectivize x2, projectivize x7, projectivize x6} /\
      COLLINEAR {projectivize x3, projectivize x8, projectivize x4} /\
      COLLINEAR {projectivize x3, projectivize x7, projectivize x5} [hyp3];
      thus (exists con'.
           projective_conic con' /\ con = {x | projectivize x IN con'})
      ==> (exists con.
               projective_conic con /\
               projectivize x1 IN con /\
               projectivize x2 IN con /\
               projectivize x3 IN con /\
               projectivize x4 IN con /\
               projectivize x5 IN con /\
               projectivize x6 IN con)
      proof
        forall con'.
            projective_conic con' /\ con = {x | projectivize x IN con'}
            ==> projective_conic con' /\
                projectivize x1 IN con' /\
                projectivize x2 IN con' /\
                projectivize x3 IN con' /\
                projectivize x4 IN con' /\
                projectivize x5 IN con' /\
                projectivize x6 IN con' [sufficient5] by ASM SET_TAC [], hyp3;
      qed by MATCH_MP_TAC MONO_EXISTS, sufficient5;
    end;
    exists con.
        projective_conic con /\
        projectivize x1 IN con /\
        projectivize x2 IN con /\
        projectivize x3 IN con /\
        projectivize x4 IN con /\
        projectivize x5 IN con /\
        projectivize x6 IN con [sufficient3] by FIRST_X_ASSUM (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC), hyp2, sufficient4;
    exists con.
        projective_conic con /\
        projectivize x1 IN con /\
        projectivize x2 IN con /\
        projectivize x3 IN con /\
        projectivize x4 IN con /\
        projectivize x5 IN con /\
        projectivize x6 IN con /\
        COLLINEAR {projectivize x1, projectivize x9, projectivize x5} /\
        COLLINEAR {projectivize x1, projectivize x8, projectivize x6} /\
        COLLINEAR {projectivize x2, projectivize x9, projectivize x4} /\
        COLLINEAR {projectivize x2, projectivize x7, projectivize x6} /\
        COLLINEAR {projectivize x3, projectivize x8, projectivize x4} /\
        COLLINEAR {projectivize x3, projectivize x7, projectivize x5} [sufficient2] by ASM_REWRITE_TAC [], hyp2, sufficient3;
  qed by FIRST_X_ASSUM ((o) MATCH_MP_TAC (MATCH_MP PASCAL)), hyp, hyp2, sufficient2;
qed by REWRITE_TAC [COLLINEAR_PROJECTIVIZE; AFFINE_PROJECTIVE_CONIC], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Special case of a circle where nondegeneracy is simpler.                  *)
(* ------------------------------------------------------------------------- *)

let COLLINEAR_NOT_COCIRCULAR = Miz3_inline.prove
 (`!r c x y z:real^2.
        dist(c,x) = r /\ dist(c,y) = r /\ dist(c,z) = r /\
        ~(x = y) /\ ~(x = z) /\ ~(y = z)
        ==> ~collinear {x,y,z}`,
  ("@binding:100/pascal.ml:583:4:COLLINEAR_NOT_COCIRCULAR:0", {miz|!r (c:real^2) x y z. (dist (c,x) = r /\
dist (c,y) = r /\
dist (c,z) = r /\
~(x = y) /\
~(x = z) /\
~(y = z)
==> ~collinear {x, y, z})
proof
  forall r c x y z.
      (dist :real^2#real^2->real) (c,x) = r /\
      (dist :real^2#real^2->real) (c,y) = r /\
      (dist :real^2#real^2->real) (c,z) = r /\
      ~((x - y)$1 * (x - y)$1 + (x - y)$2 * (x - y)$2 = &0) /\
      ~((x - z)$1 * (x - z)$1 + (x - z)$2 * (x - z)$2 = &0) /\
      ~((y - z)$1 * (y - z)$1 + (y - z)$2 * (y - z)$2 = &0)
      ==> ~(((x - y)$1 * (z - y)$1 + (x - y)$2 * (z - y)$2) pow 2 =
            ((x - y)$1 * (x - y)$1 + (x - y)$2 * (x - y)$2) *
            ((z - y)$1 * (z - y)$1 + (z - y)$2 * (z - y)$2)) [sufficient4] by (REWRITE_TAC
    [dist;
    NORM_EQ_SQUARE;
    CART_EQ;
    DIMINDEX_2;
    FORALL_2;
    DOT_2;
    VECTOR_SUB_COMPONENT] THEN CONV_TAC REAL_RING);
  forall r c x y z.
      (dist :real^2#real^2->real) (c,x) = r /\
      (dist :real^2#real^2->real) (c,y) = r /\
      (dist :real^2#real^2->real) (c,z) = r /\
      ~((x - y) dot (x - y) = &0) /\
      ~((x - z) dot (x - z) = &0) /\
      ~((y - z) dot (y - z) = &0)
      ==> ~collinear {vec 0, x - y, z - y} [sufficient3] by REWRITE_TAC [GSYM DOT_CAUCHY_SCHWARZ_EQUAL; DOT_2], sufficient4;
  forall r c x y z.
      (dist :real^2#real^2->real) (c,x) = r /\
      (dist :real^2#real^2->real) (c,y) = r /\
      (dist :real^2#real^2->real) (c,z) = r /\
      ~((x - y) dot (x - y) = &0) /\
      ~((x - z) dot (x - z) = &0) /\
      ~((y - z) dot (y - z) = &0)
      ==> ~collinear {x, y, z} [sufficient2] by ONCE_REWRITE_TAC [COLLINEAR_3], sufficient3;
  forall r c x y z.
      (dist :real^2#real^2->real) (c,x) = r /\
      (dist :real^2#real^2->real) (c,y) = r /\
      (dist :real^2#real^2->real) (c,z) = r /\
      ~(x - y = vec 0) /\
      ~(x - z = vec 0) /\
      ~(y - z = vec 0)
      ==> ~collinear {x, y, z} [sufficient] by REWRITE_TAC [GSYM DOT_EQ_0], sufficient2;
qed by ONCE_REWRITE_TAC [GSYM VECTOR_SUB_EQ], sufficient;
|miz}));;

let PASCAL_AFFINE_CIRCLE = Miz3_inline.prove
 (`!c r x1 x2 x3 x4 x5 x6 x7 x8 x9:real^2.
        PAIRWISE (\x y. ~(x = y)) [x1;x2;x3;x4;x5;x6] /\
        dist(c,x1) = r /\ dist(c,x2) = r /\ dist(c,x3) = r /\
        dist(c,x4) = r /\ dist(c,x5) = r /\ dist(c,x6) = r /\
        collinear {x1,x9,x5} /\
        collinear {x1,x8,x6} /\
        collinear {x2,x9,x4} /\
        collinear {x2,x7,x6} /\
        collinear {x3,x8,x4} /\
        collinear {x3,x7,x5}
        ==> collinear {x7,x8,x9}`,
  ("@binding:100/pascal.ml:596:4:PASCAL_AFFINE_CIRCLE:0", {miz|!(c:real^2) r x1 x2 x3 x4 x5 x6 x7 x8 x9. (PAIRWISE (\x y. ~(x = y)) [x1; x2; x3; x4; x5; x6] /\
dist (c,x1) = r /\
dist (c,x2) = r /\
dist (c,x3) = r /\
dist (c,x4) = r /\
dist (c,x5) = r /\
dist (c,x6) = r /\
collinear {x1, x9, x5} /\
collinear {x1, x8, x6} /\
collinear {x2, x9, x4} /\
collinear {x2, x7, x6} /\
collinear {x3, x8, x4} /\
collinear {x3, x7, x5}
==> collinear {x7, x8, x9}) by thenl_
  (then_
     (then_
        (then_
           (then_
              (then_
                 (then_
                    (then_
                       (then_
                          (then_ (then_ GEN_TAC GEN_TAC)
                             (MP_TAC
                                (SPEC
                                   `{x:real^2 | dist(c,x) = r}`
                                   PASCAL_AFFINE)))
                          (REPEAT (then_ (MATCH_MP_TAC MONO_FORALL) GEN_TAC)))
                       (REWRITE_TAC [PAIRWISE; ALL; IN_ELIM_THM]))
                    (GEN_REWRITE_TAC LAND_CONV [IMP_IMP])) DISCH_TAC)
              STRIP_TAC) (FIRST_X_ASSUM MATCH_MP_TAC)) (ASM_REWRITE_TAC []))
     CONJ_TAC)
  [then_
     (then_ (then_ (REPEAT CONJ_TAC) (MATCH_MP_TAC COLLINEAR_NOT_COCIRCULAR))
        (MAP_EVERY EXISTS_TAC [`r:real`; `c:real^2`]))
     (ASM_REWRITE_TAC []);
  thenl_
    (then_
       (then_ (REWRITE_TAC [affine_conic; dist; NORM_EQ_SQUARE])
          (ASM_CASES_TAC `&0 <= r`)) (ASM_REWRITE_TAC []))
    [then_
       (then_
          (then_
             (MAP_EVERY EXISTS_TAC
                [`&1`;
                `&1`;
                `&0`;
                `-- &2 * (c:real^2)$1`;
                `-- &2 * (c:real^2)$2`;
                `(c:real^2)$1 pow 2 + (c:real^2)$2 pow 2 - r pow 2`])
             (REWRITE_TAC [EXTENSION; IN_ELIM_THM]))
          (REWRITE_TAC [DOT_2; VECTOR_SUB_COMPONENT])) REAL_ARITH_TAC;
    then_
      (then_
         (then_ (REPLICATE_TAC 5 (EXISTS_TAC `&0`))
            (EXISTS_TAC `&1`))
         (REWRITE_TAC [EXTENSION; IN_ELIM_THM])) REAL_ARITH_TAC]];
|miz}));;

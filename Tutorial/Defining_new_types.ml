needs "Tutorial/Vectors.ml";;

let direction_tybij = new_type_definition "direction" ("mk_dir","dest_dir")
 (MESON[LEMMA_0] `?x:real^3. ~(x = vec 0)`);;

parse_as_infix("||",(11,"right"));;
parse_as_infix("_|_",(11,"right"));;

let perpdir = new_definition
 `x _|_ y <=> orthogonal (dest_dir x) (dest_dir y)`;;

let pardir = new_definition
 `x || y <=> (dest_dir x) cross (dest_dir y) = vec 0`;;

let DIRECTION_CLAUSES = Miz3_inline.prove
 (`((!x. P(dest_dir x)) <=> (!x. ~(x = vec 0) ==> P x)) /\
   ((?x. P(dest_dir x)) <=> (?x. ~(x = vec 0) /\ P x))`,
  ("@binding:Tutorial/Defining_new_types.ml:15:4:DIRECTION_CLAUSES:0", {miz|parameter P be real^3->bool;
((forall x. P (dest_dir x)) <=> (forall x. ~(x = vec 0) ==> P x)) /\
((exists x. P (dest_dir x)) <=> (exists x. ~(x = vec 0) /\ P x)) by MESON_TAC [direction_tybij];
|miz}));;

let [PARDIR_REFL; PARDIR_SYM; PARDIR_TRANS] = [(Miz3_inline.theorem "@binding:Tutorial/Defining_new_types.ml:20:5:PARDIR_REFL:0" {miz|!(x:direction). (x:direction) || (x:direction) [1]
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
|miz});(Miz3_inline.theorem "@binding:Tutorial/Defining_new_types.ml:20:18:PARDIR_SYM:0" {miz|!(x:direction) (y:direction).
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
|miz});(Miz3_inline.theorem "@binding:Tutorial/Defining_new_types.ml:20:30:PARDIR_TRANS:0" {miz|!(x:direction) (y:direction) (z:direction).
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

let DIRECTION_AXIOM_1 = Miz3_inline.prove
 (`!p p'. ~(p || p') ==> ?l. p _|_ l /\ p' _|_ l /\
                             !l'. p _|_ l' /\ p' _|_ l' ==> l' || l`,
  ("@binding:Tutorial/Defining_new_types.ml:26:4:DIRECTION_AXIOM_1:0", {miz|!(p:direction) (p':direction).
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
  ("@binding:Tutorial/Defining_new_types.ml:34:4:DIRECTION_AXIOM_2:0", {miz|forall l l'. exists p. p _|_ l /\ p _|_ l' by (REWRITE_TAC [perpdir; DIRECTION_CLAUSES] THEN MESON_TAC [NORMAL_EXISTS; ORTHOGONAL_SYM]);
|miz}));;

let DIRECTION_AXIOM_3 = Miz3_inline.prove
 (`?p p' p''.
        ~(p || p') /\ ~(p' || p'') /\ ~(p || p'') /\
        ~(?l. p _|_ l /\ p' _|_ l /\ p'' _|_ l)`,
  ("@binding:Tutorial/Defining_new_types.ml:39:4:DIRECTION_AXIOM_3:0", {miz|exists p p' p''.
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
                      orthogonal p'' l))) [sufficient] by MAP_EVERY (fun t -> then_ (EXISTS_TAC t) (REWRITE_TAC [LEMMA_0]))
    [`basis 1 :real^3`;
    `basis 2 : real^3`;
    `basis 3 :real^3`], sufficient2;
qed by REWRITE_TAC [perpdir; pardir; DIRECTION_CLAUSES], sufficient;
|miz}));;

let CROSS_0 = (Miz3_inline.theorem "@binding:Tutorial/Defining_new_types.ml:48:4:CROSS_0:0" {miz|parameter x be real^3;
x cross vec 0 = vec 0 /\ vec 0 cross x = vec 0 by VEC3_RULE;
|miz});;

let DIRECTION_AXIOM_4_WEAK = Miz3_inline.prove
 (`!l. ?p p'. ~(p || p') /\ p _|_ l /\ p' _|_ l`,
  ("@binding:Tutorial/Defining_new_types.ml:50:4:DIRECTION_AXIOM_4_WEAK:0", {miz|!(l:direction).
    ?(p:direction) (p':direction).
        ~((p:direction) || (p':direction)) /\
        (p:direction) _|_ (l:direction) /\
        (p':direction) _|_ (l:direction) [1]
proof
  !(l:real^3).
      ~((l:real^3) = (vec:num->real^3) 0)
      ==> (?(p:real^3).
               ~((p:real^3) = (vec:num->real^3) 0) /\
               (?(p':real^3).
                    ~((p':real^3) = (vec:num->real^3) 0) /\
                    ~((p:real^3) cross (p':real^3) =
                      (vec:num->real^3) 0) /\
                    (orthogonal:real^3->real^3->bool) (p:real^3)
                    (l:real^3) /\
                    (orthogonal:real^3->real^3->bool) (p':real^3)
                    (l:real^3))) [2]
  proof
    let l be real^3;
    assume ~((l:real^3) = (vec:num->real^3) 0) [3];
    ~((l:real^3) = (vec:num->real^3) 0)
    ==> (orthogonal:real^3->real^3->bool)
    ((l:real^3) cross (basis:num->real^3) 1)
    (l:real^3) /\
    (orthogonal:real^3->real^3->bool)
    ((l:real^3) cross (basis:num->real^3) 2)
    (l:real^3) /\
    ~(((l:real^3) cross (basis:num->real^3) 1) cross
    (l:real^3) cross
    (basis:num->real^3) 2 =
    (vec:num->real^3) 0) \/
    (orthogonal:real^3->real^3->bool)
    ((l:real^3) cross (basis:num->real^3) 1)
    (l:real^3) /\
    (orthogonal:real^3->real^3->bool)
    ((l:real^3) cross (basis:num->real^3) 3)
    (l:real^3) /\
    ~(((l:real^3) cross (basis:num->real^3) 1) cross
    (l:real^3) cross
    (basis:num->real^3) 3 =
    (vec:num->real^3) 0) \/
    (orthogonal:real^3->real^3->bool)
    ((l:real^3) cross (basis:num->real^3) 2)
    (l:real^3) /\
    (orthogonal:real^3->real^3->bool)
    ((l:real^3) cross (basis:num->real^3) 3)
    (l:real^3) /\
    ~(((l:real^3) cross (basis:num->real^3) 2) cross
    (l:real^3) cross
    (basis:num->real^3) 3 =
    (vec:num->real^3) 0) [4] from VEC3_TAC;
    (orthogonal:real^3->real^3->bool) ((l:real^3) cross (basis:num->real^3) 1)
    (l:real^3) /\
    (orthogonal:real^3->real^3->bool) ((l:real^3) cross (basis:num->real^3) 2)
    (l:real^3) /\
    ~(((l:real^3) cross (basis:num->real^3) 1) cross
    (l:real^3) cross
    (basis:num->real^3) 2 =
    (vec:num->real^3) 0) \/
    (orthogonal:real^3->real^3->bool) ((l:real^3) cross (basis:num->real^3) 1)
    (l:real^3) /\
    (orthogonal:real^3->real^3->bool) ((l:real^3) cross (basis:num->real^3) 3)
    (l:real^3) /\
    ~(((l:real^3) cross (basis:num->real^3) 1) cross
    (l:real^3) cross
    (basis:num->real^3) 3 =
    (vec:num->real^3) 0) \/
    (orthogonal:real^3->real^3->bool) ((l:real^3) cross (basis:num->real^3) 2)
    (l:real^3) /\
    (orthogonal:real^3->real^3->bool) ((l:real^3) cross (basis:num->real^3) 3)
    (l:real^3) /\
    ~(((l:real^3) cross (basis:num->real^3) 2) cross
    (l:real^3) cross
    (basis:num->real^3) 3 =
    (vec:num->real^3) 0) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),3,4;
    (orthogonal:real^3->real^3->bool) ((l:real^3) cross (basis:num->real^3) 1)
    (l:real^3) /\
    (orthogonal:real^3->real^3->bool) ((l:real^3) cross (basis:num->real^3) 2)
    (l:real^3) /\
    ~(((l:real^3) cross (basis:num->real^3) 1) cross
    (l:real^3) cross
    (basis:num->real^3) 2 =
    (vec:num->real^3) 0) \/
    (orthogonal:real^3->real^3->bool) ((l:real^3) cross (basis:num->real^3) 1)
    (l:real^3) /\
    (orthogonal:real^3->real^3->bool) ((l:real^3) cross (basis:num->real^3) 3)
    (l:real^3) /\
    ~(((l:real^3) cross (basis:num->real^3) 1) cross
    (l:real^3) cross
    (basis:num->real^3) 3 =
    (vec:num->real^3) 0) \/
    (orthogonal:real^3->real^3->bool) ((l:real^3) cross (basis:num->real^3) 2)
    (l:real^3) /\
    (orthogonal:real^3->real^3->bool) ((l:real^3) cross (basis:num->real^3) 3)
    (l:real^3) /\
    ~(((l:real^3) cross (basis:num->real^3) 2) cross
    (l:real^3) cross
    (basis:num->real^3) 3 =
    (vec:num->real^3) 0)
    ==> (?(p:real^3).
    ~((p:real^3) = (vec:num->real^3) 0) /\
    (?(p':real^3).
        ~((p':real^3) = (vec:num->real^3) 0) /\
        ~((p:real^3) cross (p':real^3) = (vec:num->real^3) 0) /\
        (orthogonal:real^3->real^3->bool) (p:real^3) (l:real^3) /\
        (orthogonal:real^3->real^3->bool) (p':real^3) (l:real^3))) [6]
      by MIZ3_HOL_CONTEXT [""] (MESON_TAC [CROSS_0]),3;
  qed by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN
  (parse_term
     "orthogonal (l cross basis 1) l /\\ orthogonal (l cross basis 2) l /\\\n    ~((l cross basis 1) cross (l cross basis 2) = vec 0) \\/\n    orthogonal (l cross basis 1) l /\\ orthogonal (l cross basis 3) l /\\\n    ~((l cross basis 1) cross (l cross basis 3) = vec 0) \\/\n    orthogonal (l cross basis 2) l /\\ orthogonal (l cross basis 3) l /\\\n    ~((l cross basis 2) cross (l cross basis 3) = vec 0)")
  MP_TAC),3,5,6;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [DIRECTION_CLAUSES; pardir; perpdir]),2;
|miz}));;

let ORTHOGONAL_COMBINE = Miz3_inline.prove
 (`!x a b. a _|_ x /\ b _|_ x /\ ~(a || b)
           ==> ?c. c _|_ x /\ ~(a || c) /\ ~(b || c)`,
  ("@binding:Tutorial/Defining_new_types.ml:62:4:ORTHOGONAL_COMBINE:0", {miz|!(x:direction) (a:direction) (b:direction).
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
  ("@binding:Tutorial/Defining_new_types.ml:69:4:DIRECTION_AXIOM_4:0", {miz|!l. (exists p p' p''.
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
  ("@binding:Tutorial/Defining_new_types.ml:76:4:PERPDIR_WELLDEF:0", {miz|!(x:direction) (y:direction) (x':direction) (y':direction).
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

let LINE_AXIOM_1 = (Miz3_inline.theorem "@binding:Tutorial/Defining_new_types.ml:87:4:LINE_AXIOM_1:0" {miz|!p p'. (~(p = p')
==> (exists l.
         perpl p l /\
         perpl p' l /\
         (forall l'. perpl p l' /\ perpl p' l' ==> l' = l))) by line_lift_thm DIRECTION_AXIOM_1;
|miz});;
let LINE_AXIOM_2 = (Miz3_inline.theorem "@binding:Tutorial/Defining_new_types.ml:88:4:LINE_AXIOM_2:0" {miz|forall l l'. exists p. perpl p l /\ perpl p l' by line_lift_thm DIRECTION_AXIOM_2;
|miz});;
let LINE_AXIOM_3 = (Miz3_inline.theorem "@binding:Tutorial/Defining_new_types.ml:89:4:LINE_AXIOM_3:0" {miz|exists p p' p''.
    ~(p = p') /\
    ~(p' = p'') /\
    ~(p = p'') /\
    ~(exists l. perpl p l /\ perpl p' l /\ perpl p'' l) by line_lift_thm DIRECTION_AXIOM_3;
|miz});;
let LINE_AXIOM_4 = (Miz3_inline.theorem "@binding:Tutorial/Defining_new_types.ml:90:4:LINE_AXIOM_4:0" {miz|!l. (exists p p' p''.
    ~(p = p') /\
    ~(p' = p'') /\
    ~(p = p'') /\
    perpl p l /\
    perpl p' l /\
    perpl p'' l) by line_lift_thm DIRECTION_AXIOM_4;
|miz});;

let point_tybij = new_type_definition "point" ("mk_point","dest_point")
 (Miz3_inline.prove(`?x:line. T`,("@binding:Tutorial/Defining_new_types.ml:93:1:__miz3_local_3655:0", {miz|exists (x :line). true by REWRITE_TAC [];
|miz})));;

parse_as_infix("on",(11,"right"));;

let on = new_definition `p on l <=> perpl (dest_point p) l`;;

let POINT_CLAUSES = Miz3_inline.prove
 (`((p = p') <=> (dest_point p = dest_point p')) /\
   ((!p. P (dest_point p)) <=> (!l. P l)) /\
   ((?p. P (dest_point p)) <=> (?l. P l))`,
  ("@binding:Tutorial/Defining_new_types.ml:99:4:POINT_CLAUSES:0", {miz|parameter p p' be point;
parameter P be line->bool;
(p = p' <=> dest_point p = dest_point p') /\
((forall p. P (dest_point p)) <=> (forall l. P l)) /\
((exists p. P (dest_point p)) <=> (exists l. P l)) by MESON_TAC [point_tybij];
|miz}));;

let POINT_TAC th = REWRITE_TAC[on; POINT_CLAUSES] THEN ACCEPT_TAC th;;

let AXIOM_1 = Miz3_inline.prove
 (`!p p'. ~(p = p') ==> ?l. p on l /\ p' on l /\
          !l'. p on l' /\ p' on l' ==> (l' = l)`,
  ("@binding:Tutorial/Defining_new_types.ml:107:4:AXIOM_1:0", {miz|!p p'. (~(p = p')
==> (exists l.
         p on l /\
         p' on l /\
         (forall l'. p on l' /\ p' on l' ==> l' = l))) by POINT_TAC LINE_AXIOM_1;
|miz}));;

let AXIOM_2 = Miz3_inline.prove
 (`!l l'. ?p. p on l /\ p on l'`,
  ("@binding:Tutorial/Defining_new_types.ml:112:4:AXIOM_2:0", {miz|forall l l'. exists p. p on l /\ p on l' by POINT_TAC LINE_AXIOM_2;
|miz}));;

let AXIOM_3 = Miz3_inline.prove
 (`?p p' p''. ~(p = p') /\ ~(p' = p'') /\ ~(p = p'') /\
    ~(?l. p on l /\ p' on l /\ p'' on l)`,
  ("@binding:Tutorial/Defining_new_types.ml:116:4:AXIOM_3:0", {miz|exists p p' p''.
    ~(p = p') /\
    ~(p' = p'') /\
    ~(p = p'') /\
    ~(exists l. p on l /\ p' on l /\ p'' on l) by POINT_TAC LINE_AXIOM_3;
|miz}));;

let AXIOM_4 = Miz3_inline.prove
 (`!l. ?p p' p''. ~(p = p') /\ ~(p' = p'') /\ ~(p = p'') /\
    p on l /\ p' on l /\ p'' on l`,
  ("@binding:Tutorial/Defining_new_types.ml:121:4:AXIOM_4:0", {miz|!l. (exists p p' p''.
    ~(p = p') /\
    ~(p' = p'') /\
    ~(p = p'') /\
    p on l /\
    p' on l /\
    p'' on l) by POINT_TAC LINE_AXIOM_4;
|miz}));;

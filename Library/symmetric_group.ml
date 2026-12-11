(* ========================================================================= *)
(* The symmetric group, of permutations on a set under composition.          *)
(*                                                                           *)
(* Definition and basic properties, plus the key theorem that S_n is not     *)
(* solvable for n >= 5, following Stillwell's "Galois Theory for Beginners". *)
(* ========================================================================= *)

needs "Library/permutations.ml";;
needs "Library/grouptheory.ml";;

(* ------------------------------------------------------------------------- *)
(* Basic definition and properties                                           *)
(* ------------------------------------------------------------------------- *)

let symmetric_group = new_definition
 `symmetric_group (s:A->bool) =
    group({p:A->A | p permutes s}, I:(A->A), (inverse:(A->A)->A->A), (o))`;;

let SYMMETRIC_GROUP = Miz3_inline.prove_block
 (`(!s:A->bool.
     group_carrier(symmetric_group s) = {p | p permutes s}) /\
   (!s:A->bool. group_id(symmetric_group s) = I) /\
   (!s:A->bool. group_inv(symmetric_group s) = (inverse:(A->A)->A->A)) /\
   (!s:A->bool. group_mul(symmetric_group s) = (o))`,
  ("@binding:Library/symmetric_group.ml:19:4:SYMMETRIC_GROUP:0", {miz|proof
  forall s (x :A->A).
      (x :A->A) permutes s
      ==> inverse (x :A->A) o (x :A->A) = I /\
          (x :A->A) o inverse (x :A->A) = I [sufficient4] by MESON_TAC [PERMUTES_INVERSES_o];
  forall s.
      I IN {(p :A->A) | (p :A->A) permutes s} /\
      (forall x.
           x IN {(p :A->A) | (p :A->A) permutes s}
           ==> inverse x IN {(p :A->A) | (p :A->A) permutes s}) /\
      (forall x y.
           x IN {(p :A->A) | (p :A->A) permutes s} /\
           y IN {(p :A->A) | (p :A->A) permutes s}
           ==> x o y IN {(p :A->A) | (p :A->A) permutes s}) /\
      (forall x y z.
           x IN {(p :A->A) | (p :A->A) permutes s} /\
           y IN {(p :A->A) | (p :A->A) permutes s} /\
           z IN {(p :A->A) | (p :A->A) permutes s}
           ==> x o y o z = (x o y) o z) /\
      (forall x.
           x IN {(p :A->A) | (p :A->A) permutes s}
           ==> I o x = x /\ x o I = x) /\
      (forall x.
           x IN {(p :A->A) | (p :A->A) permutes s}
           ==> inverse x o x = I /\ x o inverse x = I) [sufficient3] by SIMP_TAC
    [o_ASSOC;
    I_O_ID;
    IN_ELIM_THM;
    PERMUTES_COMPOSE;
    PERMUTES_I;
    PERMUTES_INVERSE], sufficient4;
  forall (s :A->bool).
      group_operations (symmetric_group (s :A->bool)) =
      {p | p permutes (s :A->bool)},I,inverse,(o) [sufficient2] by REWRITE_TAC [symmetric_group; GSYM (CONJUNCT2 group_tybij)], sufficient3;
  forall (s :A->bool).
      group_carrier (symmetric_group (s :A->bool)),
      group_id (symmetric_group (s :A->bool)),
      group_inv (symmetric_group (s :A->bool)),
      group_mul (symmetric_group (s :A->bool)) =
      {p | p permutes (s :A->bool)},I,inverse,(o) [sufficient] by REWRITE_TAC [group_carrier; group_id; group_inv; group_mul], sufficient2;
qed by REWRITE_TAC [AND_FORALL_THM; GSYM PAIR_EQ], sufficient;
|miz}));;

let FINITE_SYMMETRIC_GROUP = Miz3_inline.prove_block
 (`!s:A->bool. FINITE s ==> FINITE(group_carrier(symmetric_group s))`,
  ("@binding:Library/symmetric_group.ml:32:4:FINITE_SYMMETRIC_GROUP:0", {miz|by SIMP_TAC [SYMMETRIC_GROUP; FINITE_PERMUTATIONS];
|miz}));;

let CARD_SYMMETRIC_GROUP = Miz3_inline.prove_block
 (`!s:A->bool. FINITE s
    ==> CARD(group_carrier(symmetric_group s)) = FACT(CARD s)`,
  ("@binding:Library/symmetric_group.ml:36:4:CARD_SYMMETRIC_GROUP:0", {miz|by SIMP_TAC [SYMMETRIC_GROUP; CARD_PERMUTATIONS];
|miz}));;

let SYMMETRIC_GROUP_MUL = Miz3_inline.prove_block
 (`!s (p:A->A) q. group_mul (symmetric_group s) p q = p o q`,
  ("@binding:Library/symmetric_group.ml:41:4:SYMMETRIC_GROUP_MUL:0", {miz|by REWRITE_TAC [SYMMETRIC_GROUP];
|miz}));;

let SYMMETRIC_GROUP_INV = Miz3_inline.prove_block
 (`!s (p:A->A). group_inv (symmetric_group s) p = inverse p`,
  ("@binding:Library/symmetric_group.ml:45:4:SYMMETRIC_GROUP_INV:0", {miz|by REWRITE_TAC [SYMMETRIC_GROUP];
|miz}));;

let SYMMETRIC_GROUP_ID = Miz3_inline.prove_block
 (`!s:A->bool. group_id (symmetric_group s) = I`,
  ("@binding:Library/symmetric_group.ml:49:4:SYMMETRIC_GROUP_ID:0", {miz|by REWRITE_TAC [SYMMETRIC_GROUP];
|miz}));;

let SWAP_IN_SYMMETRIC_GROUP = Miz3_inline.prove_block
 (`!s a b:A. a IN s /\ b IN s
             ==> swap(a,b) IN group_carrier(symmetric_group s)`,
  ("@binding:Library/symmetric_group.ml:53:4:SWAP_IN_SYMMETRIC_GROUP:0", {miz|by SIMP_TAC [SYMMETRIC_GROUP; IN_ELIM_THM; PERMUTES_SWAP];
|miz}));;

let THREE_CYCLE_IN_SYMMETRIC = Miz3_inline.prove_block
 (`!s a b c:A. a IN s /\ b IN s /\ c IN s /\
               ~(a = b) /\ ~(b = c) /\ ~(a = c)
               ==> three_cycle a b c IN
                   group_carrier(symmetric_group s)`,
  ("@binding:Library/symmetric_group.ml:58:4:THREE_CYCLE_IN_SYMMETRIC:0", {miz|by SIMP_TAC [SYMMETRIC_GROUP; IN_ELIM_THM; PERMUTES_THREE_CYCLE];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Cayley's theorem: every group embeds into the symmetric group on          *)
(* its carrier via left multiplication                                       *)
(* ------------------------------------------------------------------------- *)

let CAYLEY_THEOREM_EXPLICIT = Miz3_inline.prove_block
 (`!G:A group.
        group_monomorphism (G,symmetric_group(group_carrier G))
                           (\a x. if x IN group_carrier G
                                  then group_mul G a x else x)`,
  ("@binding:Library/symmetric_group.ml:70:4:CAYLEY_THEOREM_EXPLICIT:0", {miz|proof
  let G be (A)group;
  (forall x.
       x IN group_carrier G
       ==> (exists q.
                (forall x'.
                     x' IN group_carrier G
                     ==> group_mul G x x' IN group_carrier G) /\
                (forall x'.
                     x' IN group_carrier G
                     ==> (if q x' IN group_carrier G
                          then group_mul G x (q x')
                          else q x') =
                         x' /\
                         q (group_mul G x x') = x'))) /\
  (forall x y.
       x IN group_carrier G /\ y IN group_carrier G
       ==> (forall x'.
                (if x' IN group_carrier G
                 then group_mul G (group_mul G x y) x'
                 else x') =
                (if (if x' IN group_carrier G
                     then group_mul G y x'
                     else x') IN
                    group_carrier G
                 then group_mul G x
                      (if x' IN group_carrier G
                       then group_mul G y x'
                       else x')
                 else if x' IN group_carrier G
                      then group_mul G y x'
                      else x'))) /\
  (forall x.
       x IN group_carrier G /\
       (forall x'.
            (if x' IN group_carrier G then group_mul G x x' else x') = x')
       ==> x = group_id G) [sufficient4]
  proof
    thus forall x.
        x IN group_carrier G
        ==> (exists q.
                 (forall x'.
                      x' IN group_carrier G
                      ==> group_mul G x x' IN group_carrier G) /\
                 (forall x'.
                      x' IN group_carrier G
                      ==> (if q x' IN group_carrier G
                           then group_mul G x (q x')
                           else q x') =
                          x' /\
                          q (group_mul G x x') = x'))
    proof
      now [sufficient5]
        let a be A;
        thus a IN group_carrier G
        ==> (exists q.
                 (forall x'.
                      x' IN group_carrier G
                      ==> group_mul G a x' IN group_carrier G) /\
                 (forall x'.
                      x' IN group_carrier G
                      ==> (if q x' IN group_carrier G
                           then group_mul G a (q x')
                           else q x') =
                          x' /\
                          q (group_mul G a x') = x'))
        proof
          assume a IN group_carrier G [hyp];
          now [first]
            let x' be A;
            assume x' IN group_carrier G [hyp2];
            thus group_mul G a (group_mul G (group_inv G a) x') = x' by (W ((o) ((o) MATCH_MP_TAC GROUP_RULE) snd) THEN ASM_REWRITE_TAC []), hyp, hyp2;
          end;
          now [second]
            let x' be A;
            assume x' IN group_carrier G [hyp3];
            thus group_mul G (group_inv G a) (group_mul G a x') = x' by (W ((o) ((o) MATCH_MP_TAC GROUP_RULE) snd) THEN ASM_REWRITE_TAC []), hyp, hyp3;
          end;
          forall x'.
              x' IN group_carrier G
              ==> group_mul G a (group_mul G (group_inv G a) x') = x' /\
                  group_mul G (group_inv G a) (group_mul G a x') = x' [sufficient7] by REPEAT STRIP_TAC, hyp, first, second;
          (forall x'.
               x' IN group_carrier G ==> group_mul G a x' IN group_carrier G) /\
          (forall x'.
               x' IN group_carrier G
               ==> (if group_mul G (group_inv G a) x' IN group_carrier G
                    then group_mul G a (group_mul G (group_inv G a) x')
                    else group_mul G (group_inv G a) x') =
                   x' /\
                   group_mul G (group_inv G a) (group_mul G a x') = x') [sufficient6] by ASM_SIMP_TAC [GROUP_MUL; GROUP_INV], hyp, sufficient7;
        qed by EXISTS_TAC `group_mul G (group_inv G a:A)`, hyp, sufficient6;
      end;
    qed by X_GEN_TAC `a:A`, sufficient5;
    thus (forall x y.
         x IN group_carrier G /\ y IN group_carrier G
         ==> (forall x'.
                  (if x' IN group_carrier G
                   then group_mul G (group_mul G x y) x'
                   else x') =
                  (if (if x' IN group_carrier G
                       then group_mul G y x'
                       else x') IN
                      group_carrier G
                   then group_mul G x
                        (if x' IN group_carrier G
                         then group_mul G y x'
                         else x')
                   else if x' IN group_carrier G
                        then group_mul G y x'
                        else x'))) /\
    (forall x.
         x IN group_carrier G /\
         (forall x'.
              (if x' IN group_carrier G then group_mul G x x' else x') = x')
         ==> x = group_id G) by MESON_TAC [GROUP_MUL_ASSOC; GROUP_MUL_RID; GROUP_MUL; GROUP_ID];
  end;
  ((forall x.
        x IN group_carrier G
        ==> (\x'. if x' IN group_carrier G then group_mul G x x' else x') permutes
            group_carrier G) /\
   (forall x y.
        x IN group_carrier G /\ y IN group_carrier G
        ==> (forall x'.
                 (if x' IN group_carrier G
                  then group_mul G (group_mul G x y) x'
                  else x') =
                 (if (if x' IN group_carrier G
                      then group_mul G y x'
                      else x') IN
                     group_carrier G
                  then group_mul G x
                       (if x' IN group_carrier G
                        then group_mul G y x'
                        else x')
                  else if x' IN group_carrier G
                       then group_mul G y x'
                       else x')))) /\
  (forall x.
       x IN group_carrier G /\
       (forall x'.
            (if x' IN group_carrier G then group_mul G x x' else x') = x')
       ==> x = group_id G) [sufficient3] by SIMP_TAC [PERMUTES_INVERSE_FUNCTION; GSYM CONJ_ASSOC], sufficient4;
  ((forall x.
        x IN group_carrier G
        ==> (\x'. if x' IN group_carrier G then group_mul G x x' else x') IN
            {p | p permutes group_carrier G}) /\
   (forall x y.
        x IN group_carrier G /\ y IN group_carrier G
        ==> (\x'.
                 if x' IN group_carrier G
                 then group_mul G (group_mul G x y) x'
                 else x') =
            (\x'. if x' IN group_carrier G then group_mul G x x' else x') o
            (\x. if x IN group_carrier G then group_mul G y x else x))) /\
  (forall x.
       x IN group_carrier G /\
       (\x'. if x' IN group_carrier G then group_mul G x x' else x') = I
       ==> x = group_id G) [sufficient2] by REWRITE_TAC [FUN_EQ_THM; o_THM; IN_ELIM_THM; I_THM], sufficient3;
  (IMAGE (\a x. if x IN group_carrier G then group_mul G a x else x)
   (group_carrier G) SUBSET
   group_carrier (symmetric_group (group_carrier G)) /\
   (forall x y.
        x IN group_carrier G /\ y IN group_carrier G
        ==> (\x'.
                 if x' IN group_carrier G
                 then group_mul G (group_mul G x y) x'
                 else x') =
            group_mul (symmetric_group (group_carrier G))
            (\x'. if x' IN group_carrier G then group_mul G x x' else x')
            (\x. if x IN group_carrier G then group_mul G y x else x))) /\
  (forall x.
       x IN group_carrier G /\
       (\x'. if x' IN group_carrier G then group_mul G x x' else x') =
       group_id (symmetric_group (group_carrier G))
       ==> x = group_id G) [sufficient] by REWRITE_TAC [SUBSET; FORALL_IN_IMAGE; SYMMETRIC_GROUP], sufficient2;
qed by REWRITE_TAC [GROUP_MONOMORPHISM_ALT; GROUP_HOMOMORPHISM], sufficient;
|miz}));;

let CAYLEY_THEOREM = Miz3_inline.prove_block
 (`!G:A group.
        ?h. h subgroup_of symmetric_group(group_carrier G) /\
            subgroup_generated (symmetric_group(group_carrier G)) h
            isomorphic_group G`,
  ("@binding:Library/symmetric_group.ml:87:4:CAYLEY_THEOREM:0", {miz|proof
  let G be (A)group;
  exists h.
      h subgroup_of symmetric_group (group_carrier G) /\
      G isomorphic_group
      subgroup_generated (symmetric_group (group_carrier G)) h [sufficient]
  proof
    take group_image (G,symmetric_group (group_carrier G))
    (\a x. if x IN group_carrier G then group_mul G a x else x);
    thus group_image (G,symmetric_group (group_carrier G))
    (\a x. if x IN group_carrier G then group_mul G a x else x) subgroup_of
    symmetric_group (group_carrier G)
    proof
      group_monomorphism (G,symmetric_group (group_carrier G))
      (\a x. if x IN group_carrier G then group_mul G a x else x) [sufficient4] by REWRITE_TAC [CAYLEY_THEOREM_EXPLICIT];
      group_homomorphism (G,symmetric_group (group_carrier G))
      (\a x. if x IN group_carrier G then group_mul G a x else x) [sufficient3] by MATCH_MP_TAC GROUP_MONOMORPHISM_IMP_HOMOMORPHISM, sufficient4;
    qed by MATCH_MP_TAC SUBGROUP_GROUP_IMAGE, sufficient3;
    thus G isomorphic_group
    subgroup_generated (symmetric_group (group_carrier G))
    (group_image (G,symmetric_group (group_carrier G))
    (\a x. if x IN group_carrier G then group_mul G a x else x))
    proof
      exists f.
          group_isomorphism
          (G,
           subgroup_generated (symmetric_group (group_carrier G))
           (group_image (G,symmetric_group (group_carrier G))
           (\a x. if x IN group_carrier G then group_mul G a x else x)))
          f [sufficient2]
      proof
        take \a x. if x IN group_carrier G then group_mul G a x else x;
      qed by REWRITE_TAC [GROUP_ISOMORPHISM_ONTO_IMAGE; CAYLEY_THEOREM_EXPLICIT];
    qed by REWRITE_TAC [isomorphic_group], sufficient2;
  end;
qed by ONCE_REWRITE_TAC [ISOMORPHIC_GROUP_SYM], sufficient;
|miz}));;

let SYMMETRIC_GROUP_ACTION = Miz3_inline.prove_block
 (`!s:A->bool. group_action (symmetric_group s) s (\f x. (f:A->A) x)`,
  ("@binding:Library/symmetric_group.ml:108:4:SYMMETRIC_GROUP_ACTION:0", {miz|proof
  let s be A->bool;
  forall g x. g permutes s /\ x IN s ==> g x IN s [branch] by MESON_TAC [PERMUTES_IN_IMAGE];
  forall x. x IN s ==> I x = x [branch2]
  proof
    let x be A;
  qed by REWRITE_TAC [I_THM];
  forall g h x.
      g permutes s /\ h permutes s /\ x IN s ==> (g o h) x = g (h x) [branch3]
  proof
    let g h be A->A;
    let x be A;
    assume g permutes s /\ h permutes s /\ x IN s [hyp];
  qed by REWRITE_TAC [o_THM];
  (forall g x. g permutes s /\ x IN s ==> g x IN s) /\
  (forall x. x IN s ==> I x = x) /\
  (forall g h x.
       g permutes s /\ h permutes s /\ x IN s ==> (g o h) x = g (h x)) [sufficient] by REPEAT CONJ_TAC, branch, branch2, branch3;
qed by REWRITE_TAC [group_action; SYMMETRIC_GROUP; IN_ELIM_THM], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* S_n is not solvable for n >= 5                                            *)
(* ------------------------------------------------------------------------- *)

(* Stillwell p.26-27 (within proof of Theorem 3): "We use [the commutator   *)
(* fact] to prove by induction on i that, if n >= 5, each G_i contains all  *)
(* 3-cycles. [...] But G_k = {1} contains no 3-cycles, contradiction."      *)
(* Stillwell credits this argument to Milgram's appendix to Artin [1].       *)

(* Generalized chain step: works for any group with composition/inverse *)

let CHAIN_STEP_THREE_CYCLES_GEN = Miz3_inline.prove_block
 (`!s:A->bool (H:(A->A) group) (n:(A->A)->bool).
     5 <= CARD s /\ FINITE s /\
     n normal_subgroup_of H /\
     abelian_group(quotient_group H n) /\
     group_mul H = (o) /\ group_inv H = (inverse:(A->A)->A->A) /\
     (!a b c. a IN s /\ b IN s /\ c IN s /\
              ~(a = b) /\ ~(b = c) /\ ~(a = c)
              ==> three_cycle a b c IN group_carrier H)
     ==> (!a b c. a IN s /\ b IN s /\ c IN s /\
                   ~(a = b) /\ ~(b = c) /\ ~(a = c)
                   ==> three_cycle a b c IN n)`,
  ("@binding:Library/symmetric_group.ml:127:4:CHAIN_STEP_THREE_CYCLES_GEN:0", {miz|proof
  let s be A->bool;
  let H be (A->A)group;
  let n be (A->A)->bool;
  assume 5 <= CARD s /\
  FINITE s /\
  n normal_subgroup_of H /\
  abelian_group (quotient_group H n) /\
  group_mul H = (o) /\
  group_inv H = inverse /\
  (forall a b c.
       a IN s /\ b IN s /\ c IN s /\ ~(a = b) /\ ~(b = c) /\ ~(a = c)
       ==> three_cycle a b c IN group_carrier H) [hyp];
  let a b c be A;
  assume a IN s /\ b IN s /\ c IN s /\ ~(a = b) /\ ~(b = c) /\ ~(a = c) [hyp2];
  exists d. d IN s /\ ~(d = a) /\ ~(d = b) /\ ~(d = c) [first]
  proof
    ~(CARD s <= CARD {a, b, c}) [sufficient3] by (MP_TAC
      (ISPECL [`a:A`; `b:A`; `c:A`] CARD_LE_3) THEN ASM_ARITH_TAC), hyp, hyp2;
    (FINITE {a, b, c} ==> CARD s <= CARD {a, b, c}) ==> false [sufficient2] by REWRITE_TAC [FINITE_INSERT; FINITE_EMPTY], sufficient3;
    ~(s SUBSET {a, b, c}) [sufficient] by DISCH_THEN ((o) MP_TAC (MATCH_MP (REWRITE_RULE [IMP_CONJ] CARD_SUBSET))), hyp, hyp2, sufficient2;
  qed by MATCH_MP_TAC
    (SET_RULE
       `~(s SUBSET {a,b,c:A})
         ==> ?d. d IN s /\ ~(d = a) /\ ~(d = b) /\ ~(d = c)`), sufficient;
  now [second]
    let d be A;
    assume d IN s [hyp3];
    assume ~(d = a) [hyp4];
    assume ~(d = b) [hyp5];
    assume ~(d = c) [hyp6];
    thus three_cycle a b c IN n
    proof
      exists e. e IN s /\ ~(e = a) /\ ~(e = b) /\ ~(e = c) /\ ~(e = d) [first2]
      proof
        ~(CARD s <= CARD {a, b, c, d}) [sufficient6] by (MP_TAC
          (ISPECL
             [`a:A`; `b:A`; `c:A`; `d:A`]
             CARD_LE_4) THEN ASM_ARITH_TAC), hyp, hyp2, hyp3, hyp4, hyp5, hyp6;
        (FINITE {a, b, c, d} ==> CARD s <= CARD {a, b, c, d}) ==> false [sufficient5] by REWRITE_TAC [FINITE_INSERT; FINITE_EMPTY], sufficient6;
        ~(s SUBSET {a, b, c, d}) [sufficient4] by DISCH_THEN ((o) MP_TAC (MATCH_MP (REWRITE_RULE [IMP_CONJ] CARD_SUBSET))), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient5;
      qed by MATCH_MP_TAC
        (SET_RULE
           `~(s SUBSET {a,b,c,d:A})
             ==> ?e. e IN s /\ ~(e = a) /\ ~(e = b) /\ ~(e = c) /\ ~(e = d)`), sufficient4;
      now [second2]
        let e be A;
        assume e IN s [hyp7];
        assume ~(e = a) [hyp8];
        assume ~(e = b) [hyp9];
        assume ~(e = c) [hyp10];
        assume ~(e = d) [hyp11];
        thus three_cycle a b c IN n
        proof
          n normal_subgroup_of H /\
          abelian_group (quotient_group H n) /\
          three_cycle d a c IN group_carrier H /\
          three_cycle c e b IN group_carrier H [first3] by ASM_MESON_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, hyp11;
          group_mul H (group_inv H (three_cycle d a c))
          (group_mul H (group_inv H (three_cycle c e b))
          (group_mul H (three_cycle d a c) (three_cycle c e b))) IN
          n
          ==> three_cycle a b c IN n [second3]
          proof
            inverse (three_cycle d a c) o
            inverse (three_cycle c e b) o
            three_cycle d a c o
            three_cycle c e b IN
            n
            ==> three_cycle a b c IN n [sufficient8]
            proof
              assume inverse (three_cycle d a c) o
              inverse (three_cycle c e b) o
              three_cycle d a c o
              three_cycle c e b IN
              n [hyp12];
              three_cycle a b c =
              inverse (three_cycle d a c) o
              inverse (three_cycle c e b) o
              three_cycle d a c o
              three_cycle c e b [first4]
              proof
                ~(a = b) /\
                ~(a = c) /\
                ~(a = d) /\
                ~(a = e) /\
                ~(b = c) /\
                ~(b = d) /\
                ~(b = e) /\
                ~(c = d) /\
                ~(c = e) /\
                ~(d = e) [sufficient9] by ASM_MESON_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, hyp11, hyp12;
              qed by MATCH_MP_TAC THREE_CYCLE_COMMUTATOR, sufficient9;
            qed by SUBGOAL_THEN
              `three_cycle a b (c:A) =
                inverse(three_cycle d a c) o
                (inverse(three_cycle c e b) o
                (three_cycle d a c o three_cycle c e b))`
              SUBST1_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, hyp11, hyp12, first4;
          qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, hyp11, sufficient8;
          (n normal_subgroup_of H /\
           abelian_group (quotient_group H n) /\
           three_cycle d a c IN group_carrier H /\
           three_cycle c e b IN group_carrier H
           ==> group_mul H (group_inv H (three_cycle d a c))
               (group_mul H (group_inv H (three_cycle c e b))
               (group_mul H (three_cycle d a c) (three_cycle c e b))) IN
               n)
          ==> three_cycle a b c IN n [sufficient7] by ANTS_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, hyp11, first3, second3;
        qed by MP_TAC
          (ISPECL
             [`H:(A->A) group`;
             `n:(A->A)->bool`;
             `three_cycle d a (c:A)`;
             `three_cycle c e (b:A)`] ABELIAN_QUOTIENT_COMMUTATOR), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, hyp11, sufficient7;
      end;
    qed by SUBGOAL_THEN
      `?e:A. e IN s /\ ~(e = a) /\ ~(e = b) /\ ~(e = c) /\ ~(e = d)`
      STRIP_ASSUME_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, first2, second2;
  end;
qed by SUBGOAL_THEN
  `?d:A. d IN s /\ ~(d = a) /\ ~(d = b) /\ ~(d = c)`
  STRIP_ASSUME_TAC, hyp, hyp2, first, second;
|miz}));;

(* Stillwell p.26-27 (Theorem 3 proof, second half): S_n is not solvable   *)
(* for n >= 5. The proof shows that any solvability chain                  *)
(* G_0 > G_1 > ... > G_k = {1} must have all 3-cycles in every G_i,        *)
(* contradicting G_k = {1}.                                                *)

let NOT_SOLVABLE_SYMMETRIC_GROUP = Miz3_inline.prove
 (`!s:A->bool. FINITE s /\ 5 <= CARD s
               ==> ~(solvable_group(symmetric_group s))`,
  ("@binding:Library/symmetric_group.ml:176:4:NOT_SOLVABLE_SYMMETRIC_GROUP:0", {miz|!(s:A->bool).
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    5 <= (CARD:(A->bool)->num) (s:A->bool)
    ==> ~(solvable_group:(A->A)group->bool)
         ((symmetric_group:(A->bool)->(A->A)group) (s:A->bool)) [1]
proof
  !(s:A->bool).
      (solvable_group:(A->A)group->bool)
      ((symmetric_group:(A->bool)->(A->A)group) (s:A->bool))
      ==> 5 <= (CARD:(A->bool)->num) (s:A->bool)
      ==> (FINITE:(A->bool)->bool) (s:A->bool)
      ==> (F:bool) [2]
  proof
    let s be A->bool;
    assume (solvable_group:(A->A)group->bool)
           ((symmetric_group:(A->bool)->(A->A)group) (s:A->bool)) [3];
    assume 5 <= (CARD:(A->bool)->num) (s:A->bool) [4];
    assume (FINITE:(A->bool)->bool) (s:A->bool) [5];
    !(k:num) (c:num->(A->A)->bool).
    (!(i:num).
    (i:num) < (k:num)
    ==> (c:num->(A->A)->bool) ((SUC:num->num) (i:num)) normal_subgroup_of
       (subgroup_generated:(A->A)group->((A->A)->bool)->(A->A)group)
       ((symmetric_group:(A->bool)->(A->A)group) (s:A->bool))
       ((c:num->(A->A)->bool) (i:num)) /\
       (abelian_group:((A->A)->bool)group->bool)
       ((quotient_group:(A->A)group->((A->A)->bool)->((A->A)->bool)group)
        ((subgroup_generated:(A->A)group->((A->A)->bool)->(A->A)group)
         ((symmetric_group:(A->bool)->(A->A)group) (s:A->bool))
        ((c:num->(A->A)->bool) (i:num)))
       ((c:num->(A->A)->bool) ((SUC:num->num) (i:num)))))
    ==> (c:num->(A->A)->bool) (k:num) = {(I:A->A)}
    ==> (c:num->(A->A)->bool) 0 =
    (group_carrier:(A->A)group->(A->A)->bool)
    ((symmetric_group:(A->bool)->(A->A)group) (s:A->bool))
    ==> (F:bool) [6]
    proof
      let k be num;
      let c be num->(A->A)->bool;
      assume !(i:num).
                 (i:num) < (k:num)
                 ==> (c:num->(A->A)->bool) ((SUC:num->num) (i:num)) normal_subgroup_of
                     (subgroup_generated:(A->A)group->((A->A)->bool)->(A->A)group)
                     ((symmetric_group:(A->bool)->(A->A)group)
                     (s:A->bool))
                     ((c:num->(A->A)->bool) (i:num)) /\
                     (abelian_group:((A->A)->bool)group->bool)
                     ((quotient_group:(A->A)group->((A->A)->bool)->((A->A)->bool)group)
                      ((subgroup_generated:(A->A)group->((A->A)->bool)->(A->A)group)
                       ((symmetric_group:(A->bool)->(A->A)group)
                       (s:A->bool))
                      ((c:num->(A->A)->bool) (i:num)))
                     ((c:num->(A->A)->bool) ((SUC:num->num) (i:num)))) [7];
      assume (c:num->(A->A)->bool) (k:num) = {(I:A->A)} [8];
      assume (c:num->(A->A)->bool) 0 =
             (group_carrier:(A->A)group->(A->A)->bool)
             ((symmetric_group:(A->bool)->(A->A)group) (s:A->bool)) [9];
      0 <= (k:num)
      ==> (c:num->(A->A)->bool) 0 subgroup_of
          (symmetric_group:(A->bool)->(A->A)group) (s:A->bool) /\
          (!(a:A) (b:A) (c':A).
               (a:A) IN (s:A->bool) /\
               (b:A) IN (s:A->bool) /\
               (c':A) IN (s:A->bool) /\
               ~((a:A) = (b:A)) /\
               ~((b:A) = (c':A)) /\
               ~((a:A) = (c':A))
               ==> (three_cycle:A->A->A->A->A) (a:A) (b:A) (c':A) IN
                   (c:num->(A->A)->bool) 0) [10]
      proof
        assume 0 <= (k:num) [11];
        !(a:A) (b:A) (c':A).
            (a:A) IN (s:A->bool) /\
            (b:A) IN (s:A->bool) /\
            (c':A) IN (s:A->bool) /\
            ~((a:A) = (b:A)) /\
            ~((b:A) = (c':A)) /\
            ~((a:A) = (c':A))
            ==> (three_cycle:A->A->A->A->A) (a:A) (b:A) (c':A) IN
                (group_carrier:(A->A)group->(A->A)->bool)
                ((symmetric_group:(A->bool)->(A->A)group) (s:A->bool)) [12]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (SIMP_TAC [THREE_CYCLE_IN_SYMMETRIC]),5,4,9,8,7,11;
        (group_carrier:(A->A)group->(A->A)->bool)
        ((symmetric_group:(A->bool)->(A->A)group) (s:A->bool)) subgroup_of
        (symmetric_group:(A->bool)->(A->A)group) (s:A->bool) /\
        (!(a:A) (b:A) (c':A).
             (a:A) IN (s:A->bool) /\
             (b:A) IN (s:A->bool) /\
             (c':A) IN (s:A->bool) /\
             ~((a:A) = (b:A)) /\
             ~((b:A) = (c':A)) /\
             ~((a:A) = (c':A))
             ==> (three_cycle:A->A->A->A->A) (a:A) (b:A) (c':A) IN
                 (group_carrier:(A->A)group->(A->A)->bool)
                 ((symmetric_group:(A->bool)->(A->A)group) (s:A->bool))) [13]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CARRIER_SUBGROUP_OF]),5,4,9,8,7,11,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,9,8,7,11,13;
      !(i:num).
          ((i:num) <= (k:num)
           ==> (c:num->(A->A)->bool) (i:num) subgroup_of
               (symmetric_group:(A->bool)->(A->A)group) (s:A->bool) /\
               (!(a:A) (b:A) (c':A).
                    (a:A) IN (s:A->bool) /\
                    (b:A) IN (s:A->bool) /\
                    (c':A) IN (s:A->bool) /\
                    ~((a:A) = (b:A)) /\
                    ~((b:A) = (c':A)) /\
                    ~((a:A) = (c':A))
                    ==> (three_cycle:A->A->A->A->A) (a:A) (b:A) (c':A) IN
                        (c:num->(A->A)->bool) (i:num)))
          ==> (SUC:num->num) (i:num) <= (k:num)
          ==> (c:num->(A->A)->bool) ((SUC:num->num) (i:num)) subgroup_of
              (symmetric_group:(A->bool)->(A->A)group) (s:A->bool) /\
              (!(a:A) (b:A) (c':A).
                   (a:A) IN (s:A->bool) /\
                   (b:A) IN (s:A->bool) /\
                   (c':A) IN (s:A->bool) /\
                   ~((a:A) = (b:A)) /\
                   ~((b:A) = (c':A)) /\
                   ~((a:A) = (c':A))
                   ==> (three_cycle:A->A->A->A->A) (a:A) (b:A) (c':A) IN
                       (c:num->(A->A)->bool) ((SUC:num->num) (i:num))) [14]
      proof
        let i be num;
        assume (i:num) <= (k:num)
               ==> (c:num->(A->A)->bool) (i:num) subgroup_of
                   (symmetric_group:(A->bool)->(A->A)group) (s:A->bool) /\
                   (!(a:A) (b:A) (c':A).
                        (a:A) IN (s:A->bool) /\
                        (b:A) IN (s:A->bool) /\
                        (c':A) IN (s:A->bool) /\
                        ~((a:A) = (b:A)) /\
                        ~((b:A) = (c':A)) /\
                        ~((a:A) = (c':A))
                        ==> (three_cycle:A->A->A->A->A) (a:A) (b:A)
                            (c':A) IN
                            (c:num->(A->A)->bool) (i:num)) [15];
        (SUC:num->num) (i:num) <= (k:num)
        ==> (c:num->(A->A)->bool) ((SUC:num->num) (i:num)) subgroup_of
            (symmetric_group:(A->bool)->(A->A)group) (s:A->bool) /\
            (!(a:A) (b:A) (c':A).
                 (a:A) IN (s:A->bool) /\
                 (b:A) IN (s:A->bool) /\
                 (c':A) IN (s:A->bool) /\
                 ~((a:A) = (b:A)) /\
                 ~((b:A) = (c':A)) /\
                 ~((a:A) = (c':A))
                 ==> (three_cycle:A->A->A->A->A) (a:A) (b:A) (c':A) IN
                     (c:num->(A->A)->bool) ((SUC:num->num) (i:num))) [16]
        proof
          assume (SUC:num->num) (i:num) <= (k:num) [17];
          (i:num) <= (k:num) [18]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),5,4,9,8,7,15,17;
          (i:num) <= (k:num)
          ==> (c:num->(A->A)->bool) ((SUC:num->num) (i:num)) subgroup_of
              (symmetric_group:(A->bool)->(A->A)group) (s:A->bool) /\
              (!(a:A) (b:A) (c':A).
                   (a:A) IN (s:A->bool) /\
                   (b:A) IN (s:A->bool) /\
                   (c':A) IN (s:A->bool) /\
                   ~((a:A) = (b:A)) /\
                   ~((b:A) = (c':A)) /\
                   ~((a:A) = (c':A))
                   ==> (three_cycle:A->A->A->A->A) (a:A) (b:A) (c':A) IN
                       (c:num->(A->A)->bool) ((SUC:num->num) (i:num))) [19]
          proof
            assume (i:num) <= (k:num) [20];
            (!(a:A) (b:A) (c':A).
                 (a:A) IN (s:A->bool) /\
                 (b:A) IN (s:A->bool) /\
                 (c':A) IN (s:A->bool) /\
                 ~((a:A) = (b:A)) /\
                 ~((b:A) = (c':A)) /\
                 ~((a:A) = (c':A))
                 ==> (three_cycle:A->A->A->A->A) (a:A) (b:A) (c':A) IN
                     (c:num->(A->A)->bool) (i:num))
            ==> (c:num->(A->A)->bool) (i:num) subgroup_of
                (symmetric_group:(A->bool)->(A->A)group) (s:A->bool)
            ==> (c:num->(A->A)->bool) ((SUC:num->num) (i:num)) subgroup_of
                (symmetric_group:(A->bool)->(A->A)group) (s:A->bool) /\
                (!(a:A) (b:A) (c':A).
                     (a:A) IN (s:A->bool) /\
                     (b:A) IN (s:A->bool) /\
                     (c':A) IN (s:A->bool) /\
                     ~((a:A) = (b:A)) /\
                     ~((b:A) = (c':A)) /\
                     ~((a:A) = (c':A))
                     ==> (three_cycle:A->A->A->A->A) (a:A) (b:A) (c':A) IN
                         (c:num->(A->A)->bool) ((SUC:num->num) (i:num))) [21]
            proof
              assume !(a:A) (b:A) (c':A).
                         (a:A) IN (s:A->bool) /\
                         (b:A) IN (s:A->bool) /\
                         (c':A) IN (s:A->bool) /\
                         ~((a:A) = (b:A)) /\
                         ~((b:A) = (c':A)) /\
                         ~((a:A) = (c':A))
                         ==> (three_cycle:A->A->A->A->A) (a:A) (b:A)
                             (c':A) IN
                             (c:num->(A->A)->bool) (i:num) [22];
              assume (c:num->(A->A)->bool) (i:num) subgroup_of
                     (symmetric_group:(A->bool)->(A->A)group)
                     (s:A->bool) [23];
              (i:num) < (k:num) [24]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),5,4,9,8,7,17,20,23,22;
              (i:num) < (k:num)
              ==> (c:num->(A->A)->bool) ((SUC:num->num) (i:num)) subgroup_of
                  (symmetric_group:(A->bool)->(A->A)group) (s:A->bool) /\
                  (!(a:A) (b:A) (c':A).
                       (a:A) IN (s:A->bool) /\
                       (b:A) IN (s:A->bool) /\
                       (c':A) IN (s:A->bool) /\
                       ~((a:A) = (b:A)) /\
                       ~((b:A) = (c':A)) /\
                       ~((a:A) = (c':A))
                       ==> (three_cycle:A->A->A->A->A) (a:A) (b:A)
                           (c':A) IN
                           (c:num->(A->A)->bool)
                           ((SUC:num->num) (i:num))) [25]
              proof
                assume (i:num) < (k:num) [26];
                ((i:num) < (k:num)
                 ==> (c:num->(A->A)->bool) ((SUC:num->num) (i:num)) normal_subgroup_of
                     (subgroup_generated:(A->A)group->((A->A)->bool)->(A->A)group)
                     ((symmetric_group:(A->bool)->(A->A)group)
                     (s:A->bool))
                     ((c:num->(A->A)->bool) (i:num)) /\
                     (abelian_group:((A->A)->bool)group->bool)
                     ((quotient_group:(A->A)group->((A->A)->bool)->((A->A)->bool)group)
                      ((subgroup_generated:(A->A)group->((A->A)->bool)->(A->A)group)
                       ((symmetric_group:(A->bool)->(A->A)group)
                       (s:A->bool))
                      ((c:num->(A->A)->bool) (i:num)))
                     ((c:num->(A->A)->bool) ((SUC:num->num) (i:num)))))
                ==> (c:num->(A->A)->bool) ((SUC:num->num) (i:num)) normal_subgroup_of
                    (subgroup_generated:(A->A)group->((A->A)->bool)->(A->A)group)
                    ((symmetric_group:(A->bool)->(A->A)group)
                    (s:A->bool))
                    ((c:num->(A->A)->bool) (i:num)) /\
                    (abelian_group:((A->A)->bool)group->bool)
                    ((quotient_group:(A->A)group->((A->A)->bool)->((A->A)->bool)group)
                     ((subgroup_generated:(A->A)group->((A->A)->bool)->(A->A)group)
                      ((symmetric_group:(A->bool)->(A->A)group)
                      (s:A->bool))
                     ((c:num->(A->A)->bool) (i:num)))
                    ((c:num->(A->A)->bool) ((SUC:num->num) (i:num)))) [27]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,9,8,17,20,23,22,26;
                (c:num->(A->A)->bool) ((SUC:num->num) (i:num)) normal_subgroup_of
                (subgroup_generated:(A->A)group->((A->A)->bool)->(A->A)group)
                ((symmetric_group:(A->bool)->(A->A)group) (s:A->bool))
                ((c:num->(A->A)->bool) (i:num)) /\
                (abelian_group:((A->A)->bool)group->bool)
                ((quotient_group:(A->A)group->((A->A)->bool)->((A->A)->bool)group)
                 ((subgroup_generated:(A->A)group->((A->A)->bool)->(A->A)group)
                  ((symmetric_group:(A->bool)->(A->A)group)
                  (s:A->bool))
                 ((c:num->(A->A)->bool) (i:num)))
                ((c:num->(A->A)->bool) ((SUC:num->num) (i:num)))) [28]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "i:num")))),5,4,9,8,7,17,20,23,22,26,27;
                (abelian_group:((A->A)->bool)group->bool)
                ((quotient_group:(A->A)group->((A->A)->bool)->((A->A)->bool)group)
                 ((subgroup_generated:(A->A)group->((A->A)->bool)->(A->A)group)
                  ((symmetric_group:(A->bool)->(A->A)group)
                  (s:A->bool))
                 ((c:num->(A->A)->bool) (i:num)))
                ((c:num->(A->A)->bool) ((SUC:num->num) (i:num))))
                ==> (c:num->(A->A)->bool) ((SUC:num->num) (i:num)) normal_subgroup_of
                    (subgroup_generated:(A->A)group->((A->A)->bool)->(A->A)group)
                    ((symmetric_group:(A->bool)->(A->A)group)
                    (s:A->bool))
                    ((c:num->(A->A)->bool) (i:num))
                ==> (c:num->(A->A)->bool) ((SUC:num->num) (i:num)) subgroup_of
                    (symmetric_group:(A->bool)->(A->A)group)
                    (s:A->bool) /\
                    (!(a:A) (b:A) (c':A).
                         (a:A) IN (s:A->bool) /\
                         (b:A) IN (s:A->bool) /\
                         (c':A) IN (s:A->bool) /\
                         ~((a:A) = (b:A)) /\
                         ~((b:A) = (c':A)) /\
                         ~((a:A) = (c':A))
                         ==> (three_cycle:A->A->A->A->A) (a:A) (b:A)
                             (c':A) IN
                             (c:num->(A->A)->bool)
                             ((SUC:num->num) (i:num))) [29]
                proof
                  assume (abelian_group:((A->A)->bool)group->bool)
                         ((quotient_group:(A->A)group->((A->A)->bool)->((A->A)->bool)group)
                          ((subgroup_generated:(A->A)group->((A->A)->bool)->(A->A)group)
                           ((symmetric_group:(A->bool)->(A->A)group)
                           (s:A->bool))
                          ((c:num->(A->A)->bool) (i:num)))
                         ((c:num->(A->A)->bool)
                         ((SUC:num->num) (i:num)))) [30];
                  assume (c:num->(A->A)->bool) ((SUC:num->num) (i:num)) normal_subgroup_of
                         (subgroup_generated:(A->A)group->((A->A)->bool)->(A->A)group)
                         ((symmetric_group:(A->bool)->(A->A)group)
                         (s:A->bool))
                         ((c:num->(A->A)->bool) (i:num)) [31];
                  (c:num->(A->A)->bool) ((SUC:num->num) (i:num)) subgroup_of
                  (subgroup_generated:(A->A)group->((A->A)->bool)->(A->A)group)
                  ((symmetric_group:(A->bool)->(A->A)group)
                  (s:A->bool))
                  ((c:num->(A->A)->bool) (i:num)) [32]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [NORMAL_SUBGROUP_IMP_SUBGROUP]),5,4,9,8,7,17,20,23,22,26,31,30;
                  (c:num->(A->A)->bool) ((SUC:num->num) (i:num)) subgroup_of
                  (subgroup_generated:(A->A)group->((A->A)->bool)->(A->A)group)
                  ((symmetric_group:(A->bool)->(A->A)group)
                  (s:A->bool))
                  ((c:num->(A->A)->bool) (i:num))
                  ==> (c:num->(A->A)->bool) ((SUC:num->num) (i:num)) subgroup_of
                      (symmetric_group:(A->bool)->(A->A)group)
                      (s:A->bool) /\
                      (!(a:A) (b:A) (c':A).
                           (a:A) IN (s:A->bool) /\
                           (b:A) IN (s:A->bool) /\
                           (c':A) IN (s:A->bool) /\
                           ~((a:A) = (b:A)) /\
                           ~((b:A) = (c':A)) /\
                           ~((a:A) = (c':A))
                           ==> (three_cycle:A->A->A->A->A) (a:A) (b:A)
                               (c':A) IN
                               (c:num->(A->A)->bool)
                               ((SUC:num->num) (i:num))) [33]
                  proof
                    assume (c:num->(A->A)->bool)
                           ((SUC:num->num) (i:num)) subgroup_of
                           (subgroup_generated:(A->A)group->((A->A)->bool)->(A->A)group)
                           ((symmetric_group:(A->bool)->(A->A)group)
                           (s:A->bool))
                           ((c:num->(A->A)->bool) (i:num)) [34];
                    ((c:num->(A->A)->bool) (i:num) subgroup_of
                     (symmetric_group:(A->bool)->(A->A)group)
                     (s:A->bool)
                     ==> ((c:num->(A->A)->bool)
                          ((SUC:num->num) (i:num)) subgroup_of
                          (subgroup_generated:(A->A)group->((A->A)->bool)->(A->A)group)
                          ((symmetric_group:(A->bool)->(A->A)group)
                          (s:A->bool))
                          ((c:num->(A->A)->bool) (i:num))) =
                         ((c:num->(A->A)->bool)
                          ((SUC:num->num) (i:num)) subgroup_of
                          (symmetric_group:(A->bool)->(A->A)group)
                          (s:A->bool) /\
                          (c:num->(A->A)->bool)
                          ((SUC:num->num) (i:num)) SUBSET
                          (c:num->(A->A)->bool) (i:num)))
                    ==> (c:num->(A->A)->bool) ((SUC:num->num) (i:num)) subgroup_of
                        (symmetric_group:(A->bool)->(A->A)group)
                        (s:A->bool) /\
                        (c:num->(A->A)->bool) ((SUC:num->num) (i:num)) SUBSET
                        (c:num->(A->A)->bool) (i:num) [35]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,9,8,7,17,20,23,22,26,31,30,34;
                    (c:num->(A->A)->bool) ((SUC:num->num) (i:num)) subgroup_of
                    (symmetric_group:(A->bool)->(A->A)group)
                    (s:A->bool) /\
                    (c:num->(A->A)->bool) ((SUC:num->num) (i:num)) SUBSET
                    (c:num->(A->A)->bool) (i:num) [36]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "symmetric_group (s:A->bool)";
     parse_term "(c:num->(A->A)->bool) (SUC i)";
     parse_term "(c:num->(A->A)->bool) i"]
     SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ)),5,4,9,8,7,17,20,23,22,26,31,30,34,35;
                    (c:num->(A->A)->bool) ((SUC:num->num) (i:num)) SUBSET
                    (c:num->(A->A)->bool) (i:num)
                    ==> (c:num->(A->A)->bool) ((SUC:num->num) (i:num)) subgroup_of
                        (symmetric_group:(A->bool)->(A->A)group)
                        (s:A->bool)
                    ==> (c:num->(A->A)->bool) ((SUC:num->num) (i:num)) subgroup_of
                        (symmetric_group:(A->bool)->(A->A)group)
                        (s:A->bool) /\
                        (!(a:A) (b:A) (c':A).
                             (a:A) IN (s:A->bool) /\
                             (b:A) IN (s:A->bool) /\
                             (c':A) IN (s:A->bool) /\
                             ~((a:A) = (b:A)) /\
                             ~((b:A) = (c':A)) /\
                             ~((a:A) = (c':A))
                             ==> (three_cycle:A->A->A->A->A) (a:A)
                                 (b:A)
                                 (c':A) IN
                                 (c:num->(A->A)->bool)
                                 ((SUC:num->num) (i:num))) [37]
                    proof
                      assume (c:num->(A->A)->bool)
                             ((SUC:num->num) (i:num)) SUBSET
                             (c:num->(A->A)->bool) (i:num) [38];
                      assume (c:num->(A->A)->bool)
                             ((SUC:num->num) (i:num)) subgroup_of
                             (symmetric_group:(A->bool)->(A->A)group)
                             (s:A->bool) [39];
                      (group_mul:(A->A)group->(A->A)->(A->A)->A->A)
                      ((subgroup_generated:(A->A)group->((A->A)->bool)->(A->A)group)
                       ((symmetric_group:(A->bool)->(A->A)group)
                       (s:A->bool))
                      ((c:num->(A->A)->bool) (i:num))) =
                      ((o):(A->A)->(A->A)->A->A) [40]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [SUBGROUP_GENERATED; SYMMETRIC_GROUP]),5,4,9,8,7,17,20,23,22,26,31,30,34,39,38;
                      (group_inv:(A->A)group->(A->A)->A->A)
                      ((subgroup_generated:(A->A)group->((A->A)->bool)->(A->A)group)
                       ((symmetric_group:(A->bool)->(A->A)group)
                       (s:A->bool))
                      ((c:num->(A->A)->bool) (i:num))) =
                      (inverse:(A->A)->A->A) [41]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [SUBGROUP_GENERATED; SYMMETRIC_GROUP]),5,4,9,8,7,17,20,23,22,26,31,30,34,39,38;
                      !(a:A) (b:A) (c':A).
                          (a:A) IN (s:A->bool) /\
                          (b:A) IN (s:A->bool) /\
                          (c':A) IN (s:A->bool) /\
                          ~((a:A) = (b:A)) /\
                          ~((b:A) = (c':A)) /\
                          ~((a:A) = (c':A))
                          ==> (three_cycle:A->A->A->A->A) (a:A) (b:A)
                              (c':A) IN
                              (group_carrier:(A->A)group->(A->A)->bool)
                              ((subgroup_generated:(A->A)group->((A->A)->bool)->(A->A)group)
                               ((symmetric_group:(A->bool)->(A->A)group)
                               (s:A->bool))
                              ((c:num->(A->A)->bool) (i:num))) [42]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [CARRIER_SUBGROUP_GENERATED_SUBGROUP]),5,4,9,8,7,17,20,23,22,26,31,30,34,39,38;
                      (group_mul:(A->A)group->(A->A)->(A->A)->A->A)
                      ((subgroup_generated:(A->A)group->((A->A)->bool)->(A->A)group)
                       ((symmetric_group:(A->bool)->(A->A)group)
                       (s:A->bool))
                      ((c:num->(A->A)->bool) (i:num))) =
                      ((o):(A->A)->(A->A)->A->A) /\
                      (group_inv:(A->A)group->(A->A)->A->A)
                      ((subgroup_generated:(A->A)group->((A->A)->bool)->(A->A)group)
                       ((symmetric_group:(A->bool)->(A->A)group)
                       (s:A->bool))
                      ((c:num->(A->A)->bool) (i:num))) =
                      (inverse:(A->A)->A->A) /\
                      (!(a:A) (b:A) (c':A).
                           (a:A) IN (s:A->bool) /\
                           (b:A) IN (s:A->bool) /\
                           (c':A) IN (s:A->bool) /\
                           ~((a:A) = (b:A)) /\
                           ~((b:A) = (c':A)) /\
                           ~((a:A) = (c':A))
                           ==> (three_cycle:A->A->A->A->A) (a:A) (b:A)
                               (c':A) IN
                               (group_carrier:(A->A)group->(A->A)->bool)
                               ((subgroup_generated:(A->A)group->((A->A)->bool)->(A->A)group)
                                ((symmetric_group:(A->bool)->(A->A)group)
                                (s:A->bool))
                               ((c:num->(A->A)->bool) (i:num)))) [43]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),5,4,9,8,7,17,20,23,22,26,31,30,34,39,38,40,41,42;
                      5 <= (CARD:(A->bool)->num) (s:A->bool) /\
                      (FINITE:(A->bool)->bool) (s:A->bool) /\
                      (c:num->(A->A)->bool) ((SUC:num->num) (i:num)) normal_subgroup_of
                      (subgroup_generated:(A->A)group->((A->A)->bool)->(A->A)group)
                      ((symmetric_group:(A->bool)->(A->A)group)
                      (s:A->bool))
                      ((c:num->(A->A)->bool) (i:num)) /\
                      (abelian_group:((A->A)->bool)group->bool)
                      ((quotient_group:(A->A)group->((A->A)->bool)->((A->A)->bool)group)
                       ((subgroup_generated:(A->A)group->((A->A)->bool)->(A->A)group)
                        ((symmetric_group:(A->bool)->(A->A)group)
                        (s:A->bool))
                       ((c:num->(A->A)->bool) (i:num)))
                      ((c:num->(A->A)->bool) ((SUC:num->num) (i:num)))) /\
                      (group_mul:(A->A)group->(A->A)->(A->A)->A->A)
                      ((subgroup_generated:(A->A)group->((A->A)->bool)->(A->A)group)
                       ((symmetric_group:(A->bool)->(A->A)group)
                       (s:A->bool))
                      ((c:num->(A->A)->bool) (i:num))) =
                      ((o):(A->A)->(A->A)->A->A) /\
                      (group_inv:(A->A)group->(A->A)->A->A)
                      ((subgroup_generated:(A->A)group->((A->A)->bool)->(A->A)group)
                       ((symmetric_group:(A->bool)->(A->A)group)
                       (s:A->bool))
                      ((c:num->(A->A)->bool) (i:num))) =
                      (inverse:(A->A)->A->A) /\
                      (!(a:A) (b:A) (c':A).
                           (a:A) IN (s:A->bool) /\
                           (b:A) IN (s:A->bool) /\
                           (c':A) IN (s:A->bool) /\
                           ~((a:A) = (b:A)) /\
                           ~((b:A) = (c':A)) /\
                           ~((a:A) = (c':A))
                           ==> (three_cycle:A->A->A->A->A) (a:A) (b:A)
                               (c':A) IN
                               (group_carrier:(A->A)group->(A->A)->bool)
                               ((subgroup_generated:(A->A)group->((A->A)->bool)->(A->A)group)
                                ((symmetric_group:(A->bool)->(A->A)group)
                                (s:A->bool))
                               ((c:num->(A->A)->bool) (i:num)))) [44]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,9,8,7,17,20,23,22,26,31,30,34,39,38,43;
                      ?(H:(A->A)group).
                          5 <= (CARD:(A->bool)->num) (s:A->bool) /\
                          (FINITE:(A->bool)->bool) (s:A->bool) /\
                          (c:num->(A->A)->bool)
                          ((SUC:num->num) (i:num)) normal_subgroup_of
                          (H:(A->A)group) /\
                          (abelian_group:((A->A)->bool)group->bool)
                          ((quotient_group:(A->A)group->((A->A)->bool)->((A->A)->bool)group)
                           (H:(A->A)group)
                          ((c:num->(A->A)->bool)
                          ((SUC:num->num) (i:num)))) /\
                          (group_mul:(A->A)group->(A->A)->(A->A)->A->A)
                          (H:(A->A)group) =
                          ((o):(A->A)->(A->A)->A->A) /\
                          (group_inv:(A->A)group->(A->A)->A->A)
                          (H:(A->A)group) =
                          (inverse:(A->A)->A->A) /\
                          (!(a:A) (b:A) (c':A).
                               (a:A) IN (s:A->bool) /\
                               (b:A) IN (s:A->bool) /\
                               (c':A) IN (s:A->bool) /\
                               ~((a:A) = (b:A)) /\
                               ~((b:A) = (c':A)) /\
                               ~((a:A) = (c':A))
                               ==> (three_cycle:A->A->A->A->A) (a:A)
                                   (b:A)
                                   (c':A) IN
                                   (group_carrier:(A->A)group->(A->A)->bool)
                                   (H:(A->A)group)) [45]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "subgroup_generated (symmetric_group (s:A->bool))\n                    ((c:num->(A->A)->bool) i)")),5,4,9,8,7,17,20,23,22,26,31,30,34,39,38,44;
                      !(a:A) (b:A) (c':A).
                          (a:A) IN (s:A->bool) /\
                          (b:A) IN (s:A->bool) /\
                          (c':A) IN (s:A->bool) /\
                          ~((a:A) = (b:A)) /\
                          ~((b:A) = (c':A)) /\
                          ~((a:A) = (c':A))
                          ==> (three_cycle:A->A->A->A->A) (a:A) (b:A)
                              (c':A) IN
                              (c:num->(A->A)->bool)
                              ((SUC:num->num) (i:num)) [46]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CHAIN_STEP_THREE_CYCLES_GEN),5,4,9,8,7,17,20,23,22,26,31,30,34,39,38,45;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,9,8,7,17,20,23,22,26,31,30,34,39,38,39,46;
                  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(c:num->(A->A)->bool) (SUC i) subgroup_of\n         symmetric_group (s:A->bool) /\\\n         c(SUC i) SUBSET c i")
  STRIP_ASSUME_TAC),5,4,9,8,7,17,20,23,22,26,31,30,34,36,37;
                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(c:num->(A->A)->bool) (SUC i) subgroup_of\n         subgroup_generated (symmetric_group (s:A->bool)) (c i)")
  ASSUME_TAC),5,4,9,8,7,17,20,23,22,26,31,30,32,33;
              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(c:num->(A->A)->bool) (SUC i) normal_subgroup_of\n         subgroup_generated (symmetric_group (s:A->bool)) (c i) /\\\n         abelian_group(quotient_group\n           (subgroup_generated (symmetric_group s) (c i)) (c(SUC i)))")
  STRIP_ASSUME_TAC),5,4,9,8,7,17,20,23,22,26,28,29;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "i < (k:num)") ASSUME_TAC),5,4,9,8,7,17,20,23,22,24,25;
            (c:num->(A->A)->bool) (i:num) subgroup_of
            (symmetric_group:(A->bool)->(A->A)group) (s:A->bool) /\
            (!(a:A) (b:A) (c':A).
                 (a:A) IN (s:A->bool) /\
                 (b:A) IN (s:A->bool) /\
                 (c':A) IN (s:A->bool) /\
                 ~((a:A) = (b:A)) /\
                 ~((b:A) = (c':A)) /\
                 ~((a:A) = (c':A))
                 ==> (three_cycle:A->A->A->A->A) (a:A) (b:A) (c':A) IN
                     (c:num->(A->A)->bool) (i:num))
            ==> (c:num->(A->A)->bool) ((SUC:num->num) (i:num)) subgroup_of
                (symmetric_group:(A->bool)->(A->A)group) (s:A->bool) /\
                (!(a:A) (b:A) (c':A).
                     (a:A) IN (s:A->bool) /\
                     (b:A) IN (s:A->bool) /\
                     (c':A) IN (s:A->bool) /\
                     ~((a:A) = (b:A)) /\
                     ~((b:A) = (c':A)) /\
                     ~((a:A) = (c':A))
                     ==> (three_cycle:A->A->A->A->A) (a:A) (b:A) (c':A) IN
                         (c:num->(A->A)->bool) ((SUC:num->num) (i:num))) [47]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),5,4,9,8,7,17,20,21;
            ((i:num) <= (k:num)
             ==> (c:num->(A->A)->bool) (i:num) subgroup_of
                 (symmetric_group:(A->bool)->(A->A)group) (s:A->bool) /\
                 (!(a:A) (b:A) (c':A).
                      (a:A) IN (s:A->bool) /\
                      (b:A) IN (s:A->bool) /\
                      (c':A) IN (s:A->bool) /\
                      ~((a:A) = (b:A)) /\
                      ~((b:A) = (c':A)) /\
                      ~((a:A) = (c':A))
                      ==> (three_cycle:A->A->A->A->A) (a:A) (b:A)
                          (c':A) IN
                          (c:num->(A->A)->bool) (i:num)))
            ==> (c:num->(A->A)->bool) ((SUC:num->num) (i:num)) subgroup_of
                (symmetric_group:(A->bool)->(A->A)group) (s:A->bool) /\
                (!(a:A) (b:A) (c':A).
                     (a:A) IN (s:A->bool) /\
                     (b:A) IN (s:A->bool) /\
                     (c':A) IN (s:A->bool) /\
                     ~((a:A) = (b:A)) /\
                     ~((b:A) = (c':A)) /\
                     ~((a:A) = (c':A))
                     ==> (three_cycle:A->A->A->A->A) (a:A) (b:A) (c':A) IN
                         (c:num->(A->A)->bool) ((SUC:num->num) (i:num))) [48]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,9,8,7,17,20,47;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (check ((o) is_imp concl)))),5,4,9,8,7,15,17,20,48;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "i <= (k:num)") ASSUME_TAC),5,4,9,8,7,15,17,18,19;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),5,4,9,8,7,15,16;
      !(i:num).
          (i:num) <= (k:num)
          ==> (c:num->(A->A)->bool) (i:num) subgroup_of
              (symmetric_group:(A->bool)->(A->A)group) (s:A->bool) /\
              (!(a:A) (b:A) (c':A).
                   (a:A) IN (s:A->bool) /\
                   (b:A) IN (s:A->bool) /\
                   (c':A) IN (s:A->bool) /\
                   ~((a:A) = (b:A)) /\
                   ~((b:A) = (c':A)) /\
                   ~((a:A) = (c':A))
                   ==> (three_cycle:A->A->A->A->A) (a:A) (b:A) (c':A) IN
                       (c:num->(A->A)->bool) (i:num)) [49]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (INDUCT_TAC),5,4,9,8,7,10,14;
      (!(a:A) (b:A) (c':A).
           (a:A) IN (s:A->bool) /\
           (b:A) IN (s:A->bool) /\
           (c':A) IN (s:A->bool) /\
           ~((a:A) = (b:A)) /\
           ~((b:A) = (c':A)) /\
           ~((a:A) = (c':A))
           ==> (three_cycle:A->A->A->A->A) (a:A) (b:A) (c':A) IN
               (c:num->(A->A)->bool) (k:num))
      ==> (c:num->(A->A)->bool) (k:num) subgroup_of
          (symmetric_group:(A->bool)->(A->A)group) (s:A->bool)
      ==> (F:bool) [50]
      proof
        assume !(a:A) (b:A) (c':A).
                   (a:A) IN (s:A->bool) /\
                   (b:A) IN (s:A->bool) /\
                   (c':A) IN (s:A->bool) /\
                   ~((a:A) = (b:A)) /\
                   ~((b:A) = (c':A)) /\
                   ~((a:A) = (c':A))
                   ==> (three_cycle:A->A->A->A->A) (a:A) (b:A) (c':A) IN
                       (c:num->(A->A)->bool) (k:num) [51];
        assume (c:num->(A->A)->bool) (k:num) subgroup_of
               (symmetric_group:(A->bool)->(A->A)group) (s:A->bool) [52];
        (!(a:A) (b:A) (c':A).
             (a:A) IN {} /\
             (b:A) IN {} /\
             (c':A) IN {} /\
             ~((a:A) = (b:A)) /\
             ~((b:A) = (c':A)) /\
             ~((a:A) = (c':A))
             ==> (three_cycle:A->A->A->A->A) (a:A) (b:A) (c':A) IN
                 (c:num->(A->A)->bool) (k:num))
        ==> (c:num->(A->A)->bool) (k:num) subgroup_of
            (symmetric_group:(A->bool)->(A->A)group) {}
        ==> (!(i:num).
                 (i:num) < (k:num)
                 ==> (c:num->(A->A)->bool) ((SUC:num->num) (i:num)) normal_subgroup_of
                     (subgroup_generated:(A->A)group->((A->A)->bool)->(A->A)group)
                     ((symmetric_group:(A->bool)->(A->A)group) {})
                     ((c:num->(A->A)->bool) (i:num)) /\
                     (abelian_group:((A->A)->bool)group->bool)
                     ((quotient_group:(A->A)group->((A->A)->bool)->((A->A)->bool)group)
                      ((subgroup_generated:(A->A)group->((A->A)->bool)->(A->A)group)
                       ((symmetric_group:(A->bool)->(A->A)group) {})
                      ((c:num->(A->A)->bool) (i:num)))
                     ((c:num->(A->A)->bool) ((SUC:num->num) (i:num)))))
        ==> (c:num->(A->A)->bool) (k:num) = {(I:A->A)}
        ==> (c:num->(A->A)->bool) 0 =
            (group_carrier:(A->A)group->(A->A)->bool)
            ((symmetric_group:(A->bool)->(A->A)group) {})
        ==> 5 <= (CARD:(A->bool)->num) {}
        ==> (FINITE:(A->bool)->bool) {}
        ==> (F:bool) [53]
        proof
          assume !(a:A) (b:A) (c':A).
                     (a:A) IN {} /\
                     (b:A) IN {} /\
                     (c':A) IN {} /\
                     ~((a:A) = (b:A)) /\
                     ~((b:A) = (c':A)) /\
                     ~((a:A) = (c':A))
                     ==> (three_cycle:A->A->A->A->A) (a:A) (b:A) (c':A) IN
                         (c:num->(A->A)->bool) (k:num) [54];
          assume (c:num->(A->A)->bool) (k:num) subgroup_of
                 (symmetric_group:(A->bool)->(A->A)group) {} [55];
          assume !(i:num).
                     (i:num) < (k:num)
                     ==> (c:num->(A->A)->bool) ((SUC:num->num) (i:num)) normal_subgroup_of
                         (subgroup_generated:(A->A)group->((A->A)->bool)->(A->A)group)
                         ((symmetric_group:(A->bool)->(A->A)group) {})
                         ((c:num->(A->A)->bool) (i:num)) /\
                         (abelian_group:((A->A)->bool)group->bool)
                         ((quotient_group:(A->A)group->((A->A)->bool)->((A->A)->bool)group)
                          ((subgroup_generated:(A->A)group->((A->A)->bool)->(A->A)group)
                           ((symmetric_group:(A->bool)->(A->A)group)
                           {})
                          ((c:num->(A->A)->bool) (i:num)))
                         ((c:num->(A->A)->bool)
                         ((SUC:num->num) (i:num)))) [56];
          assume (c:num->(A->A)->bool) (k:num) = {(I:A->A)} [57];
          assume (c:num->(A->A)->bool) 0 =
                 (group_carrier:(A->A)group->(A->A)->bool)
                 ((symmetric_group:(A->bool)->(A->A)group) {}) [58];
          assume 5 <= (CARD:(A->bool)->num) {} [59];
          assume (FINITE:(A->bool)->bool) {} [60];
          (!(a:A) (b:A) (c':A).
               (a:A) IN {} /\
               (b:A) IN {} /\
               (c':A) IN {} /\
               ~((a:A) = (b:A)) /\
               ~((b:A) = (c':A)) /\
               ~((a:A) = (c':A))
               ==> (three_cycle:A->A->A->A->A) (a:A) (b:A) (c':A) IN
                   (c:num->(A->A)->bool) (k:num))
          ==> (c:num->(A->A)->bool) (k:num) subgroup_of
              (symmetric_group:(A->bool)->(A->A)group) {}
          ==> (!(i:num).
                   (i:num) < (k:num)
                   ==> (c:num->(A->A)->bool) ((SUC:num->num) (i:num)) normal_subgroup_of
                       (subgroup_generated:(A->A)group->((A->A)->bool)->(A->A)group)
                       ((symmetric_group:(A->bool)->(A->A)group) {})
                       ((c:num->(A->A)->bool) (i:num)) /\
                       (abelian_group:((A->A)->bool)group->bool)
                       ((quotient_group:(A->A)group->((A->A)->bool)->((A->A)->bool)group)
                        ((subgroup_generated:(A->A)group->((A->A)->bool)->(A->A)group)
                         ((symmetric_group:(A->bool)->(A->A)group) {})
                        ((c:num->(A->A)->bool) (i:num)))
                       ((c:num->(A->A)->bool) ((SUC:num->num) (i:num)))))
          ==> (c:num->(A->A)->bool) (k:num) = {(I:A->A)}
          ==> (c:num->(A->A)->bool) 0 =
              (group_carrier:(A->A)group->(A->A)->bool)
              ((symmetric_group:(A->bool)->(A->A)group) {})
          ==> 5 <= 0
          ==> (F:bool) [61]
          proof
            assume !(a:A) (b:A) (c':A).
                       (a:A) IN {} /\
                       (b:A) IN {} /\
                       (c':A) IN {} /\
                       ~((a:A) = (b:A)) /\
                       ~((b:A) = (c':A)) /\
                       ~((a:A) = (c':A))
                       ==> (three_cycle:A->A->A->A->A) (a:A) (b:A)
                           (c':A) IN
                           (c:num->(A->A)->bool) (k:num) [62];
            assume (c:num->(A->A)->bool) (k:num) subgroup_of
                   (symmetric_group:(A->bool)->(A->A)group) {} [63];
            assume !(i:num).
                       (i:num) < (k:num)
                       ==> (c:num->(A->A)->bool)
                           ((SUC:num->num) (i:num)) normal_subgroup_of
                           (subgroup_generated:(A->A)group->((A->A)->bool)->(A->A)group)
                           ((symmetric_group:(A->bool)->(A->A)group)
                           {})
                           ((c:num->(A->A)->bool) (i:num)) /\
                           (abelian_group:((A->A)->bool)group->bool)
                           ((quotient_group:(A->A)group->((A->A)->bool)->((A->A)->bool)group)
                            ((subgroup_generated:(A->A)group->((A->A)->bool)->(A->A)group)
                             ((symmetric_group:(A->bool)->(A->A)group)
                             {})
                            ((c:num->(A->A)->bool) (i:num)))
                           ((c:num->(A->A)->bool)
                           ((SUC:num->num) (i:num)))) [64];
            assume (c:num->(A->A)->bool) (k:num) = {(I:A->A)} [65];
            assume (c:num->(A->A)->bool) 0 =
                   (group_carrier:(A->A)group->(A->A)->bool)
                   ((symmetric_group:(A->bool)->(A->A)group) {}) [66];
            assume 5 <= 0 [67];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),60,67,66,65,64,63,62;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [CARD_CLAUSES])),60,59,58,57,56,55,54,61;
        ~((s:A->bool) = {}) [68]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),5,4,9,8,7,52,51,53;
        ?(x:A). (x:A) IN (s:A->bool) [69]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [MEMBER_NOT_EMPTY]),5,4,9,8,7,52,51,68;
        !(x:A). (x:A) IN (s:A->bool) ==> (F:bool) [70]
        proof
          let x be A;
          assume (x:A) IN (s:A->bool) [71];
          (CARD:(A->bool)->num) {(x:A)} = 1
          ==> ~((CARD:(A->bool)->num) (s:A->bool) <=
                (CARD:(A->bool)->num) {(x:A)}) [72]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),5,4,9,8,7,52,51,71;
          ~((CARD:(A->bool)->num) (s:A->bool) <=
            (CARD:(A->bool)->num) {(x:A)}) [73]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (ISPEC (parse_term "x:A") CARD_SING)),5,4,9,8,7,52,51,71,72;
          ((FINITE:(A->bool)->bool) {(x:A)}
           ==> (CARD:(A->bool)->num) (s:A->bool) <=
               (CARD:(A->bool)->num) {(x:A)})
          ==> (F:bool) [74]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FINITE_INSERT; FINITE_EMPTY]),5,4,9,8,7,52,51,71,73;
          ~((s:A->bool) SUBSET {(x:A)}) [75]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP (REWRITE_RULE [IMP_CONJ] CARD_SUBSET)))),5,4,9,8,7,52,51,71,74;
          ?(y:A). (y:A) IN (s:A->bool) /\ ~((y:A) = (x:A)) [76]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (SET_RULE (parse_term "~(s SUBSET {x:A}) ==> ?y. y IN s /\\ ~(y = x)"))),5,4,9,8,7,52,51,71,75;
          !(y:A).
              ~((y:A) = (x:A)) ==> (y:A) IN (s:A->bool) ==> (F:bool) [77]
          proof
            let y be A;
            assume ~((y:A) = (x:A)) [78];
            assume (y:A) IN (s:A->bool) [79];
            (CARD:(A->bool)->num) {(x:A), (y:A)} <= 2
            ==> ~((CARD:(A->bool)->num) (s:A->bool) <=
                  (CARD:(A->bool)->num) {(x:A), (y:A)}) [80]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),5,4,9,8,7,52,51,71,79,78;
            ~((CARD:(A->bool)->num) (s:A->bool) <=
              (CARD:(A->bool)->num) {(x:A), (y:A)}) [81]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (ISPECL [parse_term "x:A"; parse_term "y:A"] CARD_LE_2)),5,4,9,8,7,52,51,71,79,78,80;
            ((FINITE:(A->bool)->bool) {(x:A), (y:A)}
             ==> (CARD:(A->bool)->num) (s:A->bool) <=
                 (CARD:(A->bool)->num) {(x:A), (y:A)})
            ==> (F:bool) [82]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FINITE_INSERT; FINITE_EMPTY]),5,4,9,8,7,52,51,71,79,78,81;
            ~((s:A->bool) SUBSET {(x:A), (y:A)}) [83]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP (REWRITE_RULE [IMP_CONJ] CARD_SUBSET)))),5,4,9,8,7,52,51,71,79,78,82;
            ?(z:A).
                (z:A) IN (s:A->bool) /\
                ~((z:A) = (x:A)) /\
                ~((z:A) = (y:A)) [84]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (SET_RULE
     (parse_term
        "~(s SUBSET {x:A, y}) ==> ?z. z IN s /\\ ~(z = x) /\\ ~(z = y)"))),5,4,9,8,7,52,51,71,79,78,83;
            !(z:A).
                ~((z:A) = (y:A))
                ==> ~((z:A) = (x:A))
                ==> (z:A) IN (s:A->bool)
                ==> (F:bool) [85]
            proof
              let z be A;
              assume ~((z:A) = (y:A)) [86];
              assume ~((z:A) = (x:A)) [87];
              assume (z:A) IN (s:A->bool) [88];
              (three_cycle:A->A->A->A->A) (x:A) (y:A) (z:A) = (I:A->A)
              ==> (F:bool) [89]
              proof
                assume (three_cycle:A->A->A->A->A) (x:A) (y:A) (z:A) =
                       (I:A->A) [90];
                (~((x:A) = (y:A)) /\
                 ~((y:A) = (z:A)) /\
                 ~((x:A) = (z:A))
                 ==> ~((three_cycle:A->A->A->A->A) (x:A) (y:A) (z:A) =
                       (I:A->A)))
                ==> (F:bool) [91]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [THREE_CYCLE_NOT_I]),5,4,9,8,7,52,71,79,78,88,87,86,90;
              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL [parse_term "x:A"; parse_term "y:A"; parse_term "z:A"]
     THREE_CYCLE_NOT_I)),5,4,9,8,7,52,71,79,78,88,87,86,90,91;
              ~((three_cycle:A->A->A->A->A) (x:A) (y:A) (z:A) =
                (I:A->A)) [92]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),5,4,9,8,7,52,71,79,78,88,87,86,89;
              ((x:A) IN (s:A->bool) /\
               (y:A) IN (s:A->bool) /\
               (z:A) IN (s:A->bool) /\
               ~((x:A) = (y:A)) /\
               ~((y:A) = (z:A)) /\
               ~((x:A) = (z:A))
               ==> (three_cycle:A->A->A->A->A) (x:A) (y:A) (z:A) IN
                   (c:num->(A->A)->bool) (k:num))
              ==> (F:bool) [93]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_SING]),5,4,9,8,7,52,71,79,78,88,87,86,92;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC (SPECL [parse_term "x:A"; parse_term "y:A"; parse_term "z:A"]))),5,4,9,8,7,52,51,71,79,78,88,87,86,93;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?z:A. z IN s /\\ ~(z = x) /\\ ~(z = y)")
  STRIP_ASSUME_TAC),5,4,9,8,7,52,51,71,79,78,84,85;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?y:A. y IN s /\\ ~(y = x)") STRIP_ASSUME_TAC),5,4,9,8,7,52,51,71,76,77;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?x:A. x IN s") STRIP_ASSUME_TAC),5,4,9,8,7,52,51,69,70;
      ~((c:num->(A->A)->bool) (k:num) subgroup_of
        (symmetric_group:(A->bool)->(A->A)group) (s:A->bool) /\
        (!(a:A) (b:A) (c':A).
             (a:A) IN (s:A->bool) /\
             (b:A) IN (s:A->bool) /\
             (c':A) IN (s:A->bool) /\
             ~((a:A) = (b:A)) /\
             ~((b:A) = (c':A)) /\
             ~((a:A) = (c':A))
             ==> (three_cycle:A->A->A->A->A) (a:A) (b:A) (c':A) IN
                 (c:num->(A->A)->bool) (k:num))) [94]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),5,4,9,8,7,50;
      ((k:num) <= (k:num)
       ==> (c:num->(A->A)->bool) (k:num) subgroup_of
           (symmetric_group:(A->bool)->(A->A)group) (s:A->bool) /\
           (!(a:A) (b:A) (c':A).
                (a:A) IN (s:A->bool) /\
                (b:A) IN (s:A->bool) /\
                (c':A) IN (s:A->bool) /\
                ~((a:A) = (b:A)) /\
                ~((b:A) = (c':A)) /\
                ~((a:A) = (c':A))
                ==> (three_cycle:A->A->A->A->A) (a:A) (b:A) (c':A) IN
                    (c:num->(A->A)->bool) (k:num)))
      ==> (F:bool) [95]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [LE_REFL]),5,4,9,8,7,94;
      (!(i:num).
           (i:num) <= (k:num)
           ==> (c:num->(A->A)->bool) (i:num) subgroup_of
               (symmetric_group:(A->bool)->(A->A)group) (s:A->bool) /\
               (!(a:A) (b:A) (c':A).
                    (a:A) IN (s:A->bool) /\
                    (b:A) IN (s:A->bool) /\
                    (c':A) IN (s:A->bool) /\
                    ~((a:A) = (b:A)) /\
                    ~((b:A) = (c':A)) /\
                    ~((a:A) = (c':A))
                    ==> (three_cycle:A->A->A->A->A) (a:A) (b:A) (c':A) IN
                        (c:num->(A->A)->bool) (i:num)))
      ==> (F:bool) [96]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "k:num")))),5,4,9,8,7,95;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!i. i <= k\n         ==> (c:num->(A->A)->bool) i subgroup_of symmetric_group (s:A->bool) /\\\n             (!a b c'. a IN s /\\ b IN s /\\ c' IN s /\\\n                       ~(a = b) /\\ ~(b = c') /\\ ~(a = c')\n                       ==> three_cycle a b c' IN c i)")
  MP_TAC),5,4,9,8,7,49,96;
    ~(?(k:num) (c:num->(A->A)->bool).
    (c:num->(A->A)->bool) 0 =
    (group_carrier:(A->A)group->(A->A)->bool)
    ((symmetric_group:(A->bool)->(A->A)group) (s:A->bool)) /\
    (c:num->(A->A)->bool) (k:num) = {(I:A->A)} /\
    (!(i:num).
     (i:num) < (k:num)
     ==> (c:num->(A->A)->bool) ((SUC:num->num) (i:num)) normal_subgroup_of
         (subgroup_generated:(A->A)group->((A->A)->bool)->(A->A)group)
         ((symmetric_group:(A->bool)->(A->A)group) (s:A->bool))
         ((c:num->(A->A)->bool) (i:num)) /\
         (abelian_group:((A->A)->bool)group->bool)
         ((quotient_group:(A->A)group->((A->A)->bool)->((A->A)->bool)group)
          ((subgroup_generated:(A->A)group->((A->A)->bool)->(A->A)group)
           ((symmetric_group:(A->bool)->(A->A)group) (s:A->bool))
          ((c:num->(A->A)->bool) (i:num)))
         ((c:num->(A->A)->bool) ((SUC:num->num) (i:num)))))) [97]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "k:num")
     (X_CHOOSE_THEN (parse_term "c:num->(A->A)->bool") STRIP_ASSUME_TAC))),5,4,6;
    (?(k:num) (c:num->(A->A)->bool).
    (c:num->(A->A)->bool) 0 =
    (group_carrier:(A->A)group->(A->A)->bool)
    ((symmetric_group:(A->bool)->(A->A)group) (s:A->bool)) /\
    (c:num->(A->A)->bool) (k:num) =
    {(group_id:(A->A)group->A->A)
    ((symmetric_group:(A->bool)->(A->A)group) (s:A->bool))} /\
    (!(i:num).
    (i:num) < (k:num)
    ==> (c:num->(A->A)->bool) ((SUC:num->num) (i:num)) normal_subgroup_of
        (subgroup_generated:(A->A)group->((A->A)->bool)->(A->A)group)
        ((symmetric_group:(A->bool)->(A->A)group) (s:A->bool))
        ((c:num->(A->A)->bool) (i:num)) /\
        (abelian_group:((A->A)->bool)group->bool)
        ((quotient_group:(A->A)group->((A->A)->bool)->((A->A)->bool)group)
         ((subgroup_generated:(A->A)group->((A->A)->bool)->(A->A)group)
          ((symmetric_group:(A->bool)->(A->A)group) (s:A->bool))
         ((c:num->(A->A)->bool) (i:num)))
        ((c:num->(A->A)->bool) ((SUC:num->num) (i:num))))))
    ==> (F:bool) [98]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [SYMMETRIC_GROUP_ID]),5,4,97;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [solvable_group]))),5,4,3,98;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Transpositions and generators of the symmetric group                      *)
(* ------------------------------------------------------------------------- *)

(* Transpositions from a fixed point a generate all transpositions.  *)
(* If a subgroup h of S_s contains swap(a,x) for every x in s \ {a}, *)
(* then it contains swap(x,y) for all distinct x,y in s.             *)

let POINT_TRANSPOSITIONS_GENERATE_ALL = Miz3_inline.prove_block
 (`!s (a:A) h.
    a IN s /\
    h subgroup_of (symmetric_group s) /\
    (!x. x IN s /\ ~(x = a) ==> swap(a,x) IN h)
    ==> (!x y. x IN s /\ y IN s /\ ~(x = y) ==> swap(x,y) IN h)`,
  ("@binding:Library/symmetric_group.ml:278:4:POINT_TRANSPOSITIONS_GENERATE_ALL:0", {miz|proof
  forall s (a :A) h.
      (a :A) IN s /\
      (h SUBSET {p | p permutes s} /\
       I IN h /\
       (forall x. x IN h ==> inverse x IN h) /\
       (forall x y. x IN h /\ y IN h ==> x o y IN h)) /\
      (forall x. x IN s /\ ~(x = (a :A)) ==> swap ((a :A),x) IN h)
      ==> (forall x y. x IN s /\ y IN s /\ ~(x = y) ==> swap (x,y) IN h) [sufficient]
  proof
    let s be A->bool;
    let a be A;
    let h be (A->A)->bool;
    assume a IN s /\
    (h SUBSET {p | p permutes s} /\
     I IN h /\
     (forall x. x IN h ==> inverse x IN h) /\
     (forall x y. x IN h /\ y IN h ==> x o y IN h)) /\
    (forall x. x IN s /\ ~(x = a) ==> swap (a,x) IN h) [hyp];
    let x y be A;
    assume x IN s /\ y IN s /\ ~(x = y) [hyp2];
    cases;
    suppose x = a [case_hyp];
    qed by ASM_MESON_TAC [], hyp, hyp2, case_hyp;
    suppose ~(x = a) [case_hyp2];
      cases;
      suppose y = a [case_hyp3];
      qed by ASM_MESON_TAC [SWAP_SYM], hyp, hyp2, case_hyp2, case_hyp3;
      suppose ~(y = a) [case_hyp4];
        now [first]
          assume x = y [hyp3];
          thus swap (x,y) IN h by ASM_MESON_TAC [SWAP_REFL], hyp, hyp2, case_hyp2, case_hyp4, hyp3;
        end;
        swap (x,y) IN h [second]
        proof
          swap (x,y) = swap (a,x) o swap (a,y) o swap (a,x) [first2] by ASM_MESON_TAC [SWAP_TRIPLE_ALT], hyp, hyp2, case_hyp2, case_hyp4;
          swap (a,x) o swap (a,y) o swap (a,x) IN h [second2] by ASM_MESON_TAC [SWAP_TRIPLE_ALT], hyp, hyp2, case_hyp2, case_hyp4;
        qed by SUBGOAL_THEN `swap(x:A,y) = swap(a,x) o swap(a,y) o swap(a,x)`
          SUBST1_TAC, hyp, hyp2, case_hyp2, case_hyp4, first2, second2;
      qed by ASM_CASES_TAC `x:A = y`, hyp, hyp2, case_hyp2, case_hyp4, first, second;
    end;
  end;
qed by REWRITE_TAC [subgroup_of; SYMMETRIC_GROUP], sufficient;
|miz}));;

(* The restriction map is a group homomorphism from any subgroup of *)
(* symmetric_group s that preserves t, to symmetric_group t         *)

let RESTRICT_SYMMETRIC_GROUP_HOMOMORPHISM = Miz3_inline.prove_block
 (`!s t (h:(A->A)->bool).
    FINITE t /\ t SUBSET s /\
    h subgroup_of symmetric_group s /\
    (!f. f IN h ==> IMAGE f t = t)
    ==> group_homomorphism
         (subgroup_generated (symmetric_group s) h,
          symmetric_group t)
         (\f:A->A. \x:A. if x IN t then f x else x)`,
  ("@binding:Library/symmetric_group.ml:294:4:RESTRICT_SYMMETRIC_GROUP_HOMOMORPHISM:0", {miz|proof
  let s t be A->bool;
  let h be (A->A)->bool;
  assume FINITE t /\
  t SUBSET s /\
  h subgroup_of symmetric_group s /\
  (forall f. f IN h ==> IMAGE f t = t) [hyp];
  FINITE t [part] by MESON_TAC, hyp;
  t SUBSET s [part2] by MESON_TAC, hyp;
  h subgroup_of symmetric_group s [part3] by MESON_TAC, hyp;
  forall f. f IN h ==> IMAGE f t = t [part4] by MESON_TAC, hyp;
  group_carrier (subgroup_generated (symmetric_group s) h) = h [fact] by ASM_SIMP_TAC [CARRIER_SUBGROUP_GENERATED_SUBGROUP], part3;
  forall f. f IN h ==> f permutes s [fact2]
  proof
    let f be A->A;
    assume f IN h [hyp5];
    now [sufficient10]
      assume forall x. x IN t ==> x IN s [hyp6];
      assume (forall x. x IN h ==> x permutes s) /\
      I IN h /\
      (forall x. x IN h ==> inverse x IN h) /\
      (forall x y. x IN h /\ y IN h ==> x o y IN h) [hyp7];
      thus f permutes s by ASM_MESON_TAC [], part, hyp6, hyp7, part4, fact, hyp5;
    end;
  qed by RULE_ASSUM_TAC
    (REWRITE_RULE [subgroup_of; SYMMETRIC_GROUP; SUBSET; IN_ELIM_THM]), part, part2, part3, part4, fact, hyp5, sufficient10;
  IMAGE (\f x. if x IN t then f x else x) h SUBSET {p | p permutes t} [branch]
  proof
    now [sufficient5]
      let f be A->A;
      thus f IN h ==> (\x. if x IN t then f x else x) permutes t
      proof
        assume f IN h [hyp2];
        (FINITE t /\ t SUBSET s /\ f permutes s /\ IMAGE f t = t
         ==> (\x. if x IN t then f x else x) permutes t)
        ==> (\x. if x IN t then f x else x) permutes t [sufficient6] by ASM_SIMP_TAC [], part, part2, part3, part4, fact, fact2, hyp2;
      qed by MP_TAC
        (ISPECL
           [`s:A->bool`; `t:A->bool`; `f:A->A`]
           RESTRICT_PERMUTES_SUBSET), part, part2, part3, part4, fact, fact2, hyp2, sufficient6;
    end;
    forall x. x IN h ==> (\x'. if x' IN t then x x' else x') permutes t [sufficient4] by X_GEN_TAC `f:A->A`, part, part2, part3, part4, fact, fact2, sufficient5;
  qed by REWRITE_TAC [SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM], sufficient4;
  (\x. if x IN t then I x else x) = I [branch2] by REWRITE_TAC [RESTRICT_I];
  forall x.
      x IN h
      ==> (\x'. if x' IN t then inverse x x' else x') =
          inverse (\x'. if x' IN t then x x' else x') [branch3]
  proof
    now [sufficient7]
      let f be A->A;
      thus f IN h
      ==> (\x. if x IN t then inverse f x else x) =
          inverse (\x. if x IN t then f x else x)
      proof
        assume f IN h [hyp3];
      qed by (MP_TAC
        (ISPECL
           [`s:A->bool`; `t:A->bool`; `f:A->A`]
           RESTRICT_INVERSE) THEN ASM_SIMP_TAC []), part, part2, part3, part4, fact, fact2, hyp3;
    end;
  qed by X_GEN_TAC `f:A->A`, part, part2, part3, part4, fact, fact2, sufficient7;
  forall x y.
      x IN h /\ y IN h
      ==> (\x'. if x' IN t then (x o y) x' else x') =
          (\x'. if x' IN t then x x' else x') o
          (\x. if x IN t then y x else x) [branch4]
  proof
    now [sufficient8]
      let f g be A->A;
      thus f IN h /\ g IN h
      ==> (\x. if x IN t then (f o g) x else x) =
          (\x. if x IN t then f x else x) o (\x. if x IN t then g x else x)
      proof
        assume f IN h /\ g IN h [hyp4];
        f IN h [part5] by MESON_TAC, hyp4;
        g IN h [part6] by MESON_TAC, hyp4;
        (t SUBSET s /\
         f permutes s /\
         g permutes s /\
         IMAGE f t = t /\
         IMAGE g t = t
         ==> (\x. if x IN t then (f o g) x else x) =
             (\x. if x IN t then f x else x) o (\x. if x IN t then g x else x))
        ==> (\x. if x IN t then (f o g) x else x) =
            (\x. if x IN t then f x else x) o (\x. if x IN t then g x else x) [sufficient9] by ASM_SIMP_TAC [], part, part2, part3, part4, fact, fact2, part5, part6;
      qed by MP_TAC
        (ISPECL
           [`s:A->bool`;
           `t:A->bool`;
           `f:A->A`;
           `g:A->A`] RESTRICT_COMPOSE), part, part2, part3, part4, fact, fact2, part5, part6, sufficient9;
    end;
  qed by MAP_EVERY X_GEN_TAC [`f:A->A`; `g:A->A`], part, part2, part3, part4, fact, fact2, sufficient8;
  IMAGE (\f x. if x IN t then f x else x) h SUBSET {p | p permutes t} /\
  (\x. if x IN t then I x else x) = I /\
  (forall x.
       x IN h
       ==> (\x'. if x' IN t then inverse x x' else x') =
           inverse (\x'. if x' IN t then x x' else x')) /\
  (forall x y.
       x IN h /\ y IN h
       ==> (\x'. if x' IN t then (x o y) x' else x') =
           (\x'. if x' IN t then x x' else x') o
           (\x. if x IN t then y x else x)) [sufficient3] by REPEAT CONJ_TAC, part, part2, part3, part4, fact, fact2, branch, branch2, branch3, branch4;
  IMAGE (\f x. if x IN t then f x else x) h SUBSET
  group_carrier (symmetric_group t) /\
  (\x.
       if x IN t
       then group_id (subgroup_generated (symmetric_group s) h) x
       else x) =
  group_id (symmetric_group t) /\
  (forall x.
       x IN h
       ==> (\x'.
                if x' IN t
                then group_inv (subgroup_generated (symmetric_group s) h)
                     x
                     x'
                else x') =
           group_inv (symmetric_group t)
           (\x'. if x' IN t then x x' else x')) /\
  (forall x y.
       x IN h /\ y IN h
       ==> (\x'.
                if x' IN t
                then group_mul (subgroup_generated (symmetric_group s) h)
                     x
                     y
                     x'
                else x') =
           group_mul (symmetric_group t)
           (\x'. if x' IN t then x x' else x')
           (\x. if x IN t then y x else x)) [sufficient2] by REWRITE_TAC [SUBGROUP_GENERATED; SYMMETRIC_GROUP], sufficient3;
  IMAGE (\f x. if x IN t then f x else x)
  (group_carrier (subgroup_generated (symmetric_group s) h)) SUBSET
  group_carrier (symmetric_group t) /\
  (\x.
       if x IN t
       then group_id (subgroup_generated (symmetric_group s) h) x
       else x) =
  group_id (symmetric_group t) /\
  (forall x.
       x IN group_carrier (subgroup_generated (symmetric_group s) h)
       ==> (\x'.
                if x' IN t
                then group_inv (subgroup_generated (symmetric_group s) h)
                     x
                     x'
                else x') =
           group_inv (symmetric_group t)
           (\x'. if x' IN t then x x' else x')) /\
  (forall x y.
       x IN group_carrier (subgroup_generated (symmetric_group s) h) /\
       y IN group_carrier (subgroup_generated (symmetric_group s) h)
       ==> (\x'.
                if x' IN t
                then group_mul (subgroup_generated (symmetric_group s) h)
                     x
                     y
                     x'
                else x') =
           group_mul (symmetric_group t)
           (\x'. if x' IN t then x x' else x')
           (\x. if x IN t then y x else x)) [sufficient] by ASM_REWRITE_TAC [], part, part2, part3, part4, fact, fact2, sufficient2;
qed by REWRITE_TAC [group_homomorphism], sufficient;
|miz}));;

(* Helper: restricting a subgroup of symmetric_group(s) to permutations of *)
(* a subset t gives a subgroup of symmetric_group(t).                      *)

let SUBGROUP_RESTRICT_PERMUTES = Miz3_inline.prove_block
 (`!s t (h:(A->A)->bool).
    t SUBSET s /\
    h subgroup_of (symmetric_group s)
    ==> (h INTER group_carrier(symmetric_group t)) subgroup_of
        (symmetric_group t)`,
  ("@binding:Library/symmetric_group.ml:341:4:SUBGROUP_RESTRICT_PERMUTES:0", {miz|proof
  let s t be A->bool;
  let h be (A->A)->bool;
  assume t SUBSET s /\ h subgroup_of symmetric_group s [hyp];
  I IN h [branch] by ASM_MESON_TAC [subgroup_of; SYMMETRIC_GROUP], hyp;
  I permutes t [branch2] by REWRITE_TAC [PERMUTES_I];
  forall x.
      x IN h /\ x permutes t ==> inverse x IN h /\ inverse x permutes t [branch3]
  proof
    now [sufficient3]
      let p be A->A;
      thus p IN h /\ p permutes t ==> inverse p IN h /\ inverse p permutes t
      proof
        assume p IN h /\ p permutes t [hyp2];
        thus inverse p IN h
        proof
          p IN group_carrier (symmetric_group s) [fact]
          proof
            exists s'. p permutes s' /\ s' SUBSET s [sufficient5]
            proof
              take t;
            qed by ASM_REWRITE_TAC [], hyp, hyp2;
            p permutes s [sufficient4] by MATCH_MP_TAC PERMUTES_SUBSET, sufficient5;
          qed by REWRITE_TAC [SYMMETRIC_GROUP; IN_ELIM_THM], sufficient4;
          inverse p = group_inv (symmetric_group s) p [first] by REWRITE_TAC [SYMMETRIC_GROUP];
          group_inv (symmetric_group s) p IN h [second] by ASM_MESON_TAC [IN_SUBGROUP_INV], hyp, hyp2, fact;
        qed by SUBGOAL_THEN
          `inverse (p:A->A) =
                 group_inv (symmetric_group (s:A->bool)) p`
          SUBST1_TAC, hyp, hyp2, fact, first, second;
        thus inverse p permutes t by MATCH_MP_TAC PERMUTES_INVERSE, hyp2;
      end;
    end;
  qed by X_GEN_TAC `p:A->A`, hyp, sufficient3;
  forall x y.
      (x IN h /\ x permutes t) /\ y IN h /\ y permutes t
      ==> x o y IN h /\ x o y permutes t [branch4]
  proof
    now [sufficient6]
      let p q be A->A;
      thus (p IN h /\ p permutes t) /\ q IN h /\ q permutes t
      ==> p o q IN h /\ p o q permutes t
      proof
        assume (p IN h /\ p permutes t) /\ q IN h /\ q permutes t [hyp3];
        thus p o q IN h
        proof
          p IN group_carrier (symmetric_group s) /\
          q IN group_carrier (symmetric_group s) [first2]
          proof
            p permutes s /\ q permutes s [sufficient8]
            proof
              thus p permutes s
              proof
                exists s'. p permutes s' /\ s' SUBSET s [sufficient10]
                proof
                  take t;
                qed by ASM_REWRITE_TAC [], hyp, hyp3;
              qed by MATCH_MP_TAC PERMUTES_SUBSET, sufficient10;
              thus q permutes s
              proof
                exists s'. q permutes s' /\ s' SUBSET s [sufficient9]
                proof
                  take t;
                qed by ASM_REWRITE_TAC [], hyp, hyp3;
              qed by MATCH_MP_TAC PERMUTES_SUBSET, sufficient9;
            end;
          qed by REWRITE_TAC [SYMMETRIC_GROUP; IN_ELIM_THM], sufficient8;
          now [second2]
            assume p IN group_carrier (symmetric_group s) [hyp4];
            assume q IN group_carrier (symmetric_group s) [hyp5];
            thus p o q IN h
            proof
              p o q = group_mul (symmetric_group s) p q [first3] by REWRITE_TAC [SYMMETRIC_GROUP];
              group_mul (symmetric_group s) p q IN h [second3]
              proof
                h subgroup_of symmetric_group s /\ p IN h /\ q IN h [sufficient11] by ASM_REWRITE_TAC [], hyp, hyp3, hyp4, hyp5;
              qed by MATCH_MP_TAC IN_SUBGROUP_MUL, sufficient11;
            qed by SUBGOAL_THEN
              `(p:A->A) o (q:A->A) =
                     group_mul (symmetric_group (s:A->bool)) p q`
              SUBST1_TAC, hyp, hyp3, hyp4, hyp5, first3, second3;
          end;
        qed by SUBGOAL_THEN
          `(p:A->A) IN group_carrier(symmetric_group (s:A->bool)) /\
                             (q:A->A) IN group_carrier(symmetric_group (s:A->bool))`
          STRIP_ASSUME_TAC, hyp, hyp3, first2, second2;
        thus p o q permutes t
        proof
          q permutes t /\ p permutes t [sufficient7] by ASM_REWRITE_TAC [], hyp, hyp3;
        qed by MATCH_MP_TAC PERMUTES_COMPOSE, sufficient7;
      end;
    end;
  qed by MAP_EVERY X_GEN_TAC [`p:A->A`; `q:A->A`], hyp, sufficient6;
  (I IN h /\ I permutes t) /\
  (forall x.
       x IN h /\ x permutes t ==> inverse x IN h /\ inverse x permutes t) /\
  (forall x y.
       (x IN h /\ x permutes t) /\ y IN h /\ y permutes t
       ==> x o y IN h /\ x o y permutes t) [sufficient2] by REPEAT CONJ_TAC, hyp, branch, branch2, branch3, branch4;
  I IN h INTER {p | p permutes t} /\
  (forall x.
       x IN h INTER {p | p permutes t}
       ==> inverse x IN h INTER {p | p permutes t}) /\
  (forall x y.
       x IN h INTER {p | p permutes t} /\ y IN h INTER {p | p permutes t}
       ==> x o y IN h INTER {p | p permutes t}) [sufficient] by REWRITE_TAC [IN_INTER; IN_ELIM_THM], sufficient2;
qed by REWRITE_TAC [subgroup_of; SYMMETRIC_GROUP; INTER_SUBSET], sufficient;
|miz}));;

(* Every permutation of a finite set is generated by transpositions.         *)
(* If a subgroup of S_s contains all transpositions, it contains all of S_s. *)

let ALL_TRANSPOSITIONS_GENERATE_SYMMETRIC = Miz3_inline.prove_block
 (`!s (h:(A->A)->bool).
    FINITE s /\
    h subgroup_of (symmetric_group s) /\
    (!a b. a IN s /\ b IN s /\ ~(a = b) ==> swap(a,b) IN h)
    ==> group_carrier(symmetric_group s) SUBSET h`,
  ("@binding:Library/symmetric_group.ml:387:4:ALL_TRANSPOSITIONS_GENERATE_SYMMETRIC:0", {miz|proof
  let s be A->bool;
  let h be (A->A)->bool;
  assume FINITE s /\
  h subgroup_of symmetric_group s /\
  (forall a b. a IN s /\ b IN s /\ ~(a = b) ==> swap (a,b) IN h) [hyp];
  FINITE s [part] by MESON_TAC, hyp;
  h subgroup_of symmetric_group s [part2] by MESON_TAC, hyp;
  forall a b. a IN s /\ b IN s /\ ~(a = b) ==> swap (a,b) IN h [part3] by MESON_TAC, hyp;
  h SUBSET group_carrier (symmetric_group s) /\
  group_id (symmetric_group s) IN h /\
  (forall x. x IN h ==> group_inv (symmetric_group s) x IN h) /\
  (forall x y.
       x IN h /\ y IN h ==> group_mul (symmetric_group s) x y IN h)
  ==> FINITE s /\
      I IN h /\
      (forall a b x.
           a IN s /\ b IN s /\ ~(a = b) /\ x IN h /\ x permutes s
           ==> swap (a,b) o x IN h) [sufficient3] by (REWRITE_TAC [SYMMETRIC_GROUP] THEN ASM SET_TAC []), part, part3;
  FINITE s /\
  I IN h /\
  (forall a b x.
       a IN s /\ b IN s /\ ~(a = b) /\ x IN h /\ x permutes s
       ==> swap (a,b) o x IN h) [sufficient2] by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [subgroup_of])), part, part2, part3, sufficient3;
  forall x. x permutes s ==> x IN h [sufficient] by MATCH_MP_TAC PERMUTES_INDUCT_STRONG, sufficient2;
qed by REWRITE_TAC [SYMMETRIC_GROUP; SUBSET; IN_ELIM_THM], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Machinery for: transposition + p-cycle generates S_p                      *)
(* ------------------------------------------------------------------------- *)

(* group_pow in symmetric_group is independent of the underlying set *)

let SYMMETRIC_GROUP_POW = Miz3_inline.prove_block
 (`!s t (sigma:A->A) n.
     group_pow (symmetric_group s) sigma n =
     group_pow (symmetric_group t) sigma n`,
  ("@binding:Library/symmetric_group.ml:405:4:SYMMETRIC_GROUP_POW:0", {miz|proof
  let s be A->bool;
  let t be A->bool;
  let sigma be A->A;
  group_pow (symmetric_group s) sigma 0 =
  group_pow (symmetric_group t) sigma 0 [base] by ASM_REWRITE_TAC [group_pow; SYMMETRIC_GROUP];
  now [step]
    let n be num;
    assume group_pow (symmetric_group s) sigma n =
    group_pow (symmetric_group t) sigma n [hyp];
    thus group_pow (symmetric_group s) sigma (SUC n) =
    group_pow (symmetric_group t) sigma (SUC n) by ASM_REWRITE_TAC [group_pow; SYMMETRIC_GROUP], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

(* group_pow in symmetric_group preserves membership *)

let SYMMETRIC_GROUP_POW_IN = Miz3_inline.prove_block
 (`!s (sigma:A->A) n a.
     sigma permutes s /\ a IN s
     ==> group_pow (symmetric_group s) sigma n a IN s`,
  ("@binding:Library/symmetric_group.ml:414:4:SYMMETRIC_GROUP_POW_IN:0", {miz|proof
  let s be A->bool;
  let sigma be A->A;
  forall a.
      sigma permutes s /\ a IN s
      ==> group_pow (symmetric_group s) sigma 0 a IN s [base] by (REWRITE_TAC [group_pow; SYMMETRIC_GROUP; I_THM; o_THM] THEN MESON_TAC []);
  now [step]
    let n be num;
    assume forall a.
        sigma permutes s /\ a IN s
        ==> group_pow (symmetric_group s) sigma n a IN s [hyp];
    thus forall a.
        sigma permutes s /\ a IN s
        ==> group_pow (symmetric_group s) sigma (SUC n) a IN s by (REWRITE_TAC [group_pow; SYMMETRIC_GROUP; I_THM; o_THM] THEN ASM_MESON_TAC [PERMUTES_IN_IMAGE]), hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

(* Element of prime order p in S_p has no fixed points *)

let PRIME_ORDER_PERM_NO_FIXPOINT = Miz3_inline.prove_block
 (`!s (sigma:A->A) a.
     FINITE s /\ prime(CARD s) /\
     sigma permutes s /\
     group_element_order (symmetric_group s) sigma = CARD s /\
     a IN s
     ==> ~(sigma a = a)`,
  ("@binding:Library/symmetric_group.ml:425:4:PRIME_ORDER_PERM_NO_FIXPOINT:0", {miz|proof
  now [sufficient]
    let a be A;
    let sigma be A->A;
    let s be A->bool;
    assume FINITE s [hyp];
    assume prime (CARD s) [hyp2];
    assume sigma permutes s [hyp3];
    assume group_element_order (symmetric_group s) sigma = CARD s [hyp4];
    assume a IN s [hyp5];
    assume sigma a = a [hyp6];
    thus false
    proof
      sigma permutes s DELETE a [fact]
      proof
        exists s'.
            sigma permutes s' /\
            (forall x. x IN s' DIFF s DELETE a ==> sigma x = x) [sufficient9]
        proof
          take s;
          forall x. x IN s DIFF s DELETE a ==> sigma x = x [sufficient10] by (REWRITE_TAC [IN_DIFF; IN_DELETE] THEN ASM_MESON_TAC []), hyp, hyp2, hyp3, hyp4, hyp5, hyp6;
        qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient10;
      qed by MATCH_MP_TAC PERMUTES_SUPERSET, sufficient9;
      sigma IN group_carrier (symmetric_group (s DELETE a)) [fact2] by ASM_REWRITE_TAC [SYMMETRIC_GROUP; IN_ELIM_THM], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, fact;
      group_pow (symmetric_group s) sigma (CARD s) =
      group_id (symmetric_group s) [fact3] by ASM_SIMP_TAC [GROUP_POW_EQ_ID; SYMMETRIC_GROUP; IN_ELIM_THM; DIVIDES_REFL], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, fact, fact2;
      group_pow (symmetric_group (s DELETE a)) sigma (CARD s) =
      group_id (symmetric_group (s DELETE a)) [fact4]
      proof
        group_pow (symmetric_group (s DELETE a)) sigma (CARD s) =
        group_pow (symmetric_group s) sigma (CARD s)
        ==> group_pow (symmetric_group (s DELETE a)) sigma (CARD s) =
            group_id (symmetric_group (s DELETE a)) [sufficient8] by ASM_REWRITE_TAC [SYMMETRIC_GROUP], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, fact, fact2, fact3;
      qed by MP_TAC
        (ISPECL
           [`s DELETE (a:A)`;
           `s:A->bool`;
           `sigma:A->A`;
           `CARD(s:A->bool)`] SYMMETRIC_GROUP_POW), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, fact, fact2, fact3, sufficient8;
      group_element_order (symmetric_group (s DELETE a)) sigma divides CARD s [fact5] by ASM_SIMP_TAC [GSYM GROUP_POW_EQ_ID], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, fact, fact2, fact3, fact4;
      group_element_order (symmetric_group (s DELETE a)) sigma = 1 \/
      group_element_order (symmetric_group (s DELETE a)) sigma = CARD s [first] by ASM_MESON_TAC [prime], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, fact, fact2, fact3, fact4, fact5;
      group_element_order (symmetric_group (s DELETE a)) sigma = 1 \/
      group_element_order (symmetric_group (s DELETE a)) sigma = CARD s
      ==> false [second]
      proof
        now [first2]
          assume group_element_order (symmetric_group (s DELETE a)) sigma = 1 [hyp7];
          thus false
          proof
            now [sufficient4]
              assume sigma = I [hyp8];
              thus false
              proof
                group_element_order (symmetric_group s) (group_id (symmetric_group s)) =
                1
                ==> false [sufficient5] by (REWRITE_TAC [SYMMETRIC_GROUP] THEN ASM_MESON_TAC [PRIME_1]), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, fact, fact2, fact3, fact4, fact5, hyp7, hyp8;
              qed by MP_TAC
                (ISPEC `symmetric_group(s:A->bool)` GROUP_ELEMENT_ORDER_ID), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, fact, fact2, fact3, fact4, fact5, hyp7, hyp8, sufficient5;
            end;
            ~(sigma = I) [sufficient3] by DISCH_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, fact, fact2, fact3, fact4, fact5, hyp7, sufficient4;
            (sigma IN group_carrier (symmetric_group (s DELETE a))
             ==> (group_element_order (symmetric_group (s DELETE a)) sigma = 1 <=>
                  sigma = group_id (symmetric_group (s DELETE a))))
            ==> false [sufficient2] by ASM_REWRITE_TAC [SYMMETRIC_GROUP], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, fact, fact2, fact3, fact4, fact5, hyp7, sufficient3;
          qed by MP_TAC
            (ISPECL
               [`symmetric_group(s DELETE (a:A))`; `sigma:A->A`]
               GROUP_ELEMENT_ORDER_EQ_1), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, fact, fact2, fact3, fact4, fact5, hyp7, sufficient2;
        end;
        now [second2]
          assume group_element_order (symmetric_group (s DELETE a)) sigma = CARD s [hyp9];
          thus false
          proof
            CARD s divides FACT (CARD s - 1) [first3]
            proof
              FINITE (group_carrier (symmetric_group (s DELETE a))) [fact6] by ASM_SIMP_TAC [FINITE_SYMMETRIC_GROUP; FINITE_DELETE], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, fact, fact2, fact3, fact4, fact5, hyp9;
              (sigma IN group_carrier (symmetric_group (s DELETE a)) /\
               FINITE (group_carrier (symmetric_group (s DELETE a)))
               ==> group_element_order (symmetric_group (s DELETE a)) sigma divides
                   CARD (group_carrier (symmetric_group (s DELETE a))))
              ==> CARD s divides FACT (CARD s - 1) [sufficient6] by (ASM_REWRITE_TAC [] THEN ASM_SIMP_TAC [CARD_SYMMETRIC_GROUP; FINITE_DELETE; CARD_DELETE]), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, fact, fact2, fact3, fact4, fact5, hyp9, fact6;
            qed by MP_TAC
              (ISPECL
                 [`symmetric_group(s DELETE (a:A))`; `sigma:A->A`]
                 GROUP_ELEMENT_ORDER_DIVIDES_GROUP_ORDER), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, fact, fact2, fact3, fact4, fact5, hyp9, fact6, sufficient6;
            CARD s divides FACT (CARD s - 1) ==> false [second3]
            proof
              ~(CARD s <= CARD s - 1) [sufficient7] by ASM_MESON_TAC
                [PRIME_0;
                PRIME_1;
                ARITH_RULE `~(p = 0) /\ ~(p = 1) ==> ~(p <= p - 1)`], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, fact, fact2, fact3, fact4, fact5, hyp9;
            qed by ASM_SIMP_TAC [DIVIDES_FACT_PRIME], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, fact, fact2, fact3, fact4, fact5, hyp9, sufficient7;
          qed by SUBGOAL_THEN `(CARD(s:A->bool)) divides FACT(CARD s - 1)` MP_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, fact, fact2, fact3, fact4, fact5, hyp9, first3, second3;
        end;
      qed by DISCH_THEN DISJ_CASES_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, fact, fact2, fact3, fact4, fact5, first2, second2;
    qed by SUBGOAL_THEN
      `group_element_order (symmetric_group(s DELETE (a:A)))
          (sigma:A->A) = 1 \/
         group_element_order (symmetric_group(s DELETE (a:A)))
          (sigma:A->A) = CARD(s:A->bool)`
      MP_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, fact, fact2, fact3, fact4, fact5, first, second;
  end;
qed by REPEAT STRIP_TAC, sufficient;
|miz}));;

(* Helper: order of sigma^d is still CARD s when 0 < d < CARD s *)

let PRIME_ORDER_POW_PERM = Miz3_inline.prove_block
 (`!s (sigma:A->A) d.
     FINITE s /\ prime(CARD s) /\
     sigma permutes s /\
     group_element_order (symmetric_group s) sigma = CARD s /\
     0 < d /\ d < CARD s
     ==> group_element_order (symmetric_group s)
           (group_pow (symmetric_group s) sigma d) = CARD s`,
  ("@binding:Library/symmetric_group.ml:492:4:PRIME_ORDER_POW_PERM:0", {miz|proof
  let s be A->bool;
  let sigma be A->A;
  let d be num;
  assume FINITE s /\
  prime (CARD s) /\
  sigma permutes s /\
  group_element_order (symmetric_group s) sigma = CARD s /\
  0 < d /\
  d < CARD s [hyp];
  gcd (CARD s,d) = 1 [first]
  proof
    now [sufficient6]
      assume CARD s divides d [hyp2];
      thus false
      proof
        (CARD s divides d ==> CARD s <= d \/ d = 0) ==> false [sufficient7] by (ASM_REWRITE_TAC [] THEN ASM_ARITH_TAC), hyp, hyp2;
      qed by MP_TAC (ISPECL [`CARD(s:A->bool)`; `d:num`] DIVIDES_LE), hyp, hyp2, sufficient7;
    end;
    ~(CARD s divides d) [sufficient5] by DISCH_TAC, hyp, sufficient6;
    coprime (CARD s,d) [sufficient4] by ASM_SIMP_TAC [PRIME_COPRIME_EQ], hyp, sufficient5;
  qed by REWRITE_TAC [GSYM COPRIME_GCD], sufficient4;
  group_element_order (symmetric_group s)
  (group_pow (symmetric_group s) sigma d) =
  CARD s DIV 1
  ==> CARD s DIV 1 = CARD s [second] by REWRITE_TAC [DIV_1];
  group_element_order (symmetric_group s)
  (group_pow (symmetric_group s) sigma d) =
  CARD s DIV gcd (CARD s,d)
  ==> CARD s DIV gcd (CARD s,d) = CARD s [sufficient3] by SUBGOAL_THEN `gcd(CARD(s:A->bool), d) = 1` SUBST1_TAC, hyp, first, second;
  group_element_order (symmetric_group s)
  (group_pow (symmetric_group s) sigma d) =
  (if d = 0 then 1 else CARD s DIV gcd (CARD s,d))
  ==> group_element_order (symmetric_group s)
      (group_pow (symmetric_group s) sigma d) =
      CARD s [sufficient2] by ASM_SIMP_TAC [ARITH_RULE `0 < d ==> ~(d = 0)`], hyp, sufficient3;
  (sigma IN group_carrier (symmetric_group s)
   ==> group_element_order (symmetric_group s)
       (group_pow (symmetric_group s) sigma d) =
       (if d = 0
        then 1
        else group_element_order (symmetric_group s) sigma DIV
             gcd (group_element_order (symmetric_group s) sigma,d)))
  ==> group_element_order (symmetric_group s)
      (group_pow (symmetric_group s) sigma d) =
      CARD s [sufficient] by ASM_REWRITE_TAC [SYMMETRIC_GROUP; IN_ELIM_THM], hyp, sufficient2;
qed by MP_TAC
  (ISPECL
     [`symmetric_group(s:A->bool)`;
     `sigma:A->A`;
     `d:num`] GROUP_ELEMENT_ORDER_POW_GEN), hyp, sufficient;
|miz}));;

(* Orbit of a prime-order permutation covers the whole set *)

let PRIME_ORDER_PERM_ORBIT = Miz3_inline.prove_block
 (`!s (sigma:A->A) a x.
     FINITE s /\ prime(CARD s) /\
     sigma permutes s /\
     group_element_order (symmetric_group s) sigma = CARD s /\
     a IN s /\ x IN s
     ==> ?k. k < CARD s /\
             group_pow (symmetric_group s) sigma k a = x`,
  ("@binding:Library/symmetric_group.ml:515:4:PRIME_ORDER_PERM_ORBIT:0", {miz|proof
  let s be A->bool;
  let sigma be A->A;
  let a x be A;
  assume FINITE s /\
  prime (CARD s) /\
  sigma permutes s /\
  group_element_order (symmetric_group s) sigma = CARD s /\
  a IN s /\
  x IN s [hyp];
  IMAGE (\k. group_pow (symmetric_group s) sigma k a) {k | k < CARD s} =
  s [first]
  proof
    IMAGE (\k. group_pow (symmetric_group s) sigma k a) {k | k < CARD s} SUBSET
    s /\
    CARD
    (IMAGE (\k. group_pow (symmetric_group s) sigma k a) {k | k < CARD s}) =
    CARD s [sufficient2]
    proof
      thus IMAGE (\k. group_pow (symmetric_group s) sigma k a) {k | k < CARD s} SUBSET
      s
      proof
        now [sufficient27]
          let x'' be num;
          let x' be A;
          assume x' = group_pow (symmetric_group s) sigma x'' a [hyp8];
          assume x'' < CARD s [hyp9];
          thus x' IN s
          proof
            sigma permutes s /\ a IN s [sufficient29] by ASM_REWRITE_TAC [], hyp, hyp8, hyp9;
            group_pow (symmetric_group s) sigma x'' a IN s [sufficient28] by MATCH_MP_TAC SYMMETRIC_GROUP_POW_IN, sufficient29;
          qed by ASM_REWRITE_TAC [], hyp, hyp8, hyp9, sufficient28;
        end;
        forall x.
            (exists x'.
                 x = group_pow (symmetric_group s) sigma x' a /\ x' < CARD s)
            ==> x IN s [sufficient26] by REPEAT STRIP_TAC, hyp, sufficient27;
      qed by REWRITE_TAC [SUBSET; IN_IMAGE; IN_ELIM_THM], sufficient26;
      thus CARD
      (IMAGE (\k. group_pow (symmetric_group s) sigma k a) {k | k < CARD s}) =
      CARD s
      proof
        exists y.
            CARD
            (IMAGE (\k. group_pow (symmetric_group s) sigma k a)
            {k | k < CARD s}) =
            y /\
            y = CARD s [sufficient3]
        proof
          take CARD {k | k < CARD s};
          thus CARD
          (IMAGE (\k. group_pow (symmetric_group s) sigma k a) {k | k < CARD s}) =
          CARD {k | k < CARD s}
          proof
            now [sufficient6]
              let i j be num;
              thus i < CARD s /\
              j < CARD s /\
              group_pow (symmetric_group s) sigma i a =
              group_pow (symmetric_group s) sigma j a
              ==> i = j
              proof
                assume i < CARD s /\
                j < CARD s /\
                group_pow (symmetric_group s) sigma i a =
                group_pow (symmetric_group s) sigma j a [hyp2];
                cases;
                suppose i = j [case_hyp];
                qed by ASM_REWRITE_TAC [], hyp, hyp2, case_hyp;
                suppose ~(i = j) [case_hyp2];
                  exists d.
                      0 < d /\ d < CARD s /\ group_pow (symmetric_group s) sigma d a = a [first2]
                  proof
                    cases;
                    suppose i < j [case_hyp3];
                      take j - i;
                      thus 0 < j - i by ASM_ARITH_TAC, hyp, hyp2, case_hyp2, case_hyp3;
                      thus j - i < CARD s /\ group_pow (symmetric_group s) sigma (j - i) a = a
                      proof
                        thus j - i < CARD s by ASM_ARITH_TAC, hyp, hyp2, case_hyp2, case_hyp3;
                        thus group_pow (symmetric_group s) sigma (j - i) a = a
                        proof
                          group_pow (symmetric_group s) sigma j =
                          group_pow (symmetric_group s) sigma i o
                          group_pow (symmetric_group s) sigma (j - i)
                          ==> group_pow (symmetric_group s) sigma (j - i) a = a [sufficient10]
                          proof
                            assume group_pow (symmetric_group s) sigma j =
                            group_pow (symmetric_group s) sigma i o
                            group_pow (symmetric_group s) sigma (j - i) [hyp3];
                            group_pow (symmetric_group s) sigma i permutes s [first3]
                            proof
                              (sigma IN group_carrier (symmetric_group s)
                               ==> group_pow (symmetric_group s) sigma i IN
                                   group_carrier (symmetric_group s))
                              ==> group_pow (symmetric_group s) sigma i permutes s [sufficient12] by ASM_REWRITE_TAC [SYMMETRIC_GROUP; IN_ELIM_THM], hyp, hyp2, case_hyp2, case_hyp3, hyp3;
                            qed by MP_TAC
                              (ISPECL
                                 [`symmetric_group(s:A->bool)`;
                                 `sigma:A->A`;
                                 `i:num`] GROUP_POW), hyp, hyp2, case_hyp2, case_hyp3, hyp3, sufficient12;
                            (forall x y.
                                 group_pow (symmetric_group s) sigma i x =
                                 group_pow (symmetric_group s) sigma i y <=>
                                 x = y)
                            ==> group_pow (symmetric_group s) sigma (j - i) a = a [second]
                            proof
                              group_pow (symmetric_group s) sigma i
                              (group_pow (symmetric_group s) sigma (j - i) a) =
                              group_pow (symmetric_group s) sigma i a [first4]
                              proof
                                group_pow (symmetric_group s) sigma j =
                                group_pow (symmetric_group s) sigma i o
                                group_pow (symmetric_group s) sigma (j - i)
                                ==> group_pow (symmetric_group s) sigma i
                                    (group_pow (symmetric_group s) sigma (j - i) a) =
                                    group_pow (symmetric_group s) sigma i a [sufficient14] by (DISCH_THEN
                                  (fun th ->
                                     REWRITE_TAC [GSYM (REWRITE_RULE [o_THM] (AP_THM th `a:A`))]) THEN ASM_REWRITE_TAC []), hyp, hyp2, case_hyp2, case_hyp3;
                              qed by MATCH_MP_TAC, sufficient14, hyp3;
                              group_pow (symmetric_group s) sigma (j - i) a = a
                              ==> group_pow (symmetric_group s) sigma (j - i) a = a [second2] by REWRITE_TAC [];
                              (group_pow (symmetric_group s) sigma i
                               (group_pow (symmetric_group s) sigma (j - i) a) =
                               group_pow (symmetric_group s) sigma i a
                               ==> group_pow (symmetric_group s) sigma (j - i) a = a)
                              ==> group_pow (symmetric_group s) sigma (j - i) a = a [sufficient13] by ANTS_TAC, hyp, hyp2, case_hyp2, case_hyp3, hyp3, first4, second2;
                            qed by DISCH_THEN
                              (fun th ->
                                 MP_TAC
                                   (fst
                                      (EQ_IMP_RULE
                                         (SPECL
                                            [`group_pow (symmetric_group (s:A->bool)) (sigma:A->A) (j - i) (a:A)`;
                                            `a:A`] th)))), hyp, hyp2, case_hyp2, case_hyp3, hyp3, sufficient13;
                            (group_pow (symmetric_group s) sigma i permutes s
                             ==> (forall x y.
                                      group_pow (symmetric_group s) sigma i x =
                                      group_pow (symmetric_group s) sigma i y <=>
                                      x = y))
                            ==> group_pow (symmetric_group s) sigma (j - i) a = a [sufficient11] by ANTS_TAC, hyp, hyp2, case_hyp2, case_hyp3, hyp3, first3, second;
                          qed by MP_TAC
                            (ISPECL
                               [`group_pow (symmetric_group (s:A->bool)) (sigma:A->A) i`;
                               `s:A->bool`] PERMUTES_INJECTIVE), hyp, hyp2, case_hyp2, case_hyp3, hyp3, sufficient11;
                          group_pow (symmetric_group s) sigma (i + j - i) =
                          group_pow (symmetric_group s) sigma i o
                          group_pow (symmetric_group s) sigma (j - i)
                          ==> group_pow (symmetric_group s) sigma (j - i) a = a [sufficient9] by ASM_SIMP_TAC [ARITH_RULE `i < j ==> i + (j - i) = j:num`], hyp, hyp2, case_hyp2, case_hyp3, sufficient10;
                          (sigma IN group_carrier (symmetric_group s)
                           ==> group_pow (symmetric_group s) sigma (i + j - i) =
                               group_mul (symmetric_group s)
                               (group_pow (symmetric_group s) sigma i)
                               (group_pow (symmetric_group s) sigma (j - i)))
                          ==> group_pow (symmetric_group s) sigma (j - i) a = a [sufficient8] by ASM_REWRITE_TAC [SYMMETRIC_GROUP; IN_ELIM_THM], hyp, hyp2, case_hyp2, case_hyp3, sufficient9;
                        qed by MP_TAC
                          (ISPECL
                             [`symmetric_group(s:A->bool)`;
                             `sigma:A->A`;
                             `i:num`;
                             `j - i:num`] GROUP_POW_ADD), hyp, hyp2, case_hyp2, case_hyp3, sufficient8;
                      end;
                    end;
                    suppose ~(i < j) [case_hyp4];
                      take i - j;
                      thus 0 < i - j by ASM_ARITH_TAC, hyp, hyp2, case_hyp2, case_hyp4;
                      thus i - j < CARD s /\ group_pow (symmetric_group s) sigma (i - j) a = a
                      proof
                        thus i - j < CARD s by ASM_ARITH_TAC, hyp, hyp2, case_hyp2, case_hyp4;
                        thus group_pow (symmetric_group s) sigma (i - j) a = a
                        proof
                          group_pow (symmetric_group s) sigma i =
                          group_pow (symmetric_group s) sigma j o
                          group_pow (symmetric_group s) sigma (i - j)
                          ==> group_pow (symmetric_group s) sigma (i - j) a = a [sufficient17]
                          proof
                            assume group_pow (symmetric_group s) sigma i =
                            group_pow (symmetric_group s) sigma j o
                            group_pow (symmetric_group s) sigma (i - j) [hyp4];
                            group_pow (symmetric_group s) sigma j permutes s [first5]
                            proof
                              (sigma IN group_carrier (symmetric_group s)
                               ==> group_pow (symmetric_group s) sigma j IN
                                   group_carrier (symmetric_group s))
                              ==> group_pow (symmetric_group s) sigma j permutes s [sufficient19] by ASM_REWRITE_TAC [SYMMETRIC_GROUP; IN_ELIM_THM], hyp, hyp2, case_hyp2, case_hyp4, hyp4;
                            qed by MP_TAC
                              (ISPECL
                                 [`symmetric_group(s:A->bool)`;
                                 `sigma:A->A`;
                                 `j:num`] GROUP_POW), hyp, hyp2, case_hyp2, case_hyp4, hyp4, sufficient19;
                            (forall x y.
                                 group_pow (symmetric_group s) sigma j x =
                                 group_pow (symmetric_group s) sigma j y <=>
                                 x = y)
                            ==> group_pow (symmetric_group s) sigma (i - j) a = a [second3]
                            proof
                              group_pow (symmetric_group s) sigma j
                              (group_pow (symmetric_group s) sigma (i - j) a) =
                              group_pow (symmetric_group s) sigma j a [first6]
                              proof
                                group_pow (symmetric_group s) sigma i =
                                group_pow (symmetric_group s) sigma j o
                                group_pow (symmetric_group s) sigma (i - j)
                                ==> group_pow (symmetric_group s) sigma j
                                    (group_pow (symmetric_group s) sigma (i - j) a) =
                                    group_pow (symmetric_group s) sigma j a [sufficient21] by DISCH_THEN
                                  (fun th ->
                                     REWRITE_TAC [GSYM (REWRITE_RULE [o_THM] (AP_THM th `a:A`))]), hyp, hyp2, case_hyp2, case_hyp4;
                              qed by MATCH_MP_TAC, sufficient21, hyp4;
                              group_pow (symmetric_group s) sigma (i - j) a = a
                              ==> group_pow (symmetric_group s) sigma (i - j) a = a [second4] by REWRITE_TAC [];
                              (group_pow (symmetric_group s) sigma j
                               (group_pow (symmetric_group s) sigma (i - j) a) =
                               group_pow (symmetric_group s) sigma j a
                               ==> group_pow (symmetric_group s) sigma (i - j) a = a)
                              ==> group_pow (symmetric_group s) sigma (i - j) a = a [sufficient20] by ANTS_TAC, hyp, hyp2, case_hyp2, case_hyp4, hyp4, first6, second4;
                            qed by DISCH_THEN
                              (fun th ->
                                 MP_TAC
                                   (fst
                                      (EQ_IMP_RULE
                                         (SPECL
                                            [`group_pow (symmetric_group (s:A->bool)) (sigma:A->A) (i - j) (a:A)`;
                                            `a:A`] th)))), hyp, hyp2, case_hyp2, case_hyp4, hyp4, sufficient20;
                            (group_pow (symmetric_group s) sigma j permutes s
                             ==> (forall x y.
                                      group_pow (symmetric_group s) sigma j x =
                                      group_pow (symmetric_group s) sigma j y <=>
                                      x = y))
                            ==> group_pow (symmetric_group s) sigma (i - j) a = a [sufficient18] by ANTS_TAC, hyp, hyp2, case_hyp2, case_hyp4, hyp4, first5, second3;
                          qed by MP_TAC
                            (ISPECL
                               [`group_pow (symmetric_group (s:A->bool)) (sigma:A->A) j`;
                               `s:A->bool`] PERMUTES_INJECTIVE), hyp, hyp2, case_hyp2, case_hyp4, hyp4, sufficient18;
                          group_pow (symmetric_group s) sigma (j + i - j) =
                          group_pow (symmetric_group s) sigma j o
                          group_pow (symmetric_group s) sigma (i - j)
                          ==> group_pow (symmetric_group s) sigma (i - j) a = a [sufficient16] by ASM_SIMP_TAC
                            [ARITH_RULE `~(i < j) /\ ~(i:num = j) ==> j + (i - j) = i`], hyp, hyp2, case_hyp2, case_hyp4, sufficient17;
                          (sigma IN group_carrier (symmetric_group s)
                           ==> group_pow (symmetric_group s) sigma (j + i - j) =
                               group_mul (symmetric_group s)
                               (group_pow (symmetric_group s) sigma j)
                               (group_pow (symmetric_group s) sigma (i - j)))
                          ==> group_pow (symmetric_group s) sigma (i - j) a = a [sufficient15] by ASM_REWRITE_TAC [SYMMETRIC_GROUP; IN_ELIM_THM], hyp, hyp2, case_hyp2, case_hyp4, sufficient16;
                        qed by MP_TAC
                          (ISPECL
                             [`symmetric_group(s:A->bool)`;
                             `sigma:A->A`;
                             `j:num`;
                             `i - j:num`] GROUP_POW_ADD), hyp, hyp2, case_hyp2, case_hyp4, sufficient15;
                      end;
                    end;
                  end;
                  (exists d.
                       0 < d /\ d < CARD s /\ group_pow (symmetric_group s) sigma d a = a)
                  ==> false [second5]
                  proof
                    now [sufficient22]
                      let d be num;
                      assume 0 < d [hyp5];
                      assume d < CARD s [hyp6];
                      assume group_pow (symmetric_group s) sigma d a = a [hyp7];
                      thus false
                      proof
                        group_pow (symmetric_group s) sigma d permutes s [fact]
                        proof
                          (sigma IN group_carrier (symmetric_group s)
                           ==> group_pow (symmetric_group s) sigma d IN
                               group_carrier (symmetric_group s))
                          ==> group_pow (symmetric_group s) sigma d permutes s [sufficient25] by ASM_REWRITE_TAC [SYMMETRIC_GROUP; IN_ELIM_THM], hyp, hyp2, case_hyp2, hyp5, hyp6, hyp7;
                        qed by MP_TAC
                          (ISPECL
                             [`symmetric_group(s:A->bool)`;
                             `sigma:A->A`;
                             `d:num`] GROUP_POW), hyp, hyp2, case_hyp2, hyp5, hyp6, hyp7, sufficient25;
                        group_element_order (symmetric_group s)
                        (group_pow (symmetric_group s) sigma d) =
                        CARD s [fact2]
                        proof
                          FINITE s /\
                          prime (CARD s) /\
                          sigma permutes s /\
                          group_element_order (symmetric_group s) sigma = CARD s /\
                          0 < d /\
                          d < CARD s [sufficient24] by ASM_REWRITE_TAC [], hyp, hyp2, case_hyp2, hyp5, hyp6, hyp7, fact;
                        qed by MATCH_MP_TAC PRIME_ORDER_POW_PERM, sufficient24;
                        (FINITE s /\
                         prime (CARD s) /\
                         group_pow (symmetric_group s) sigma d permutes s /\
                         group_element_order (symmetric_group s)
                         (group_pow (symmetric_group s) sigma d) =
                         CARD s /\
                         a IN s
                         ==> ~(group_pow (symmetric_group s) sigma d a = a))
                        ==> false [sufficient23] by ASM_REWRITE_TAC [], hyp, hyp2, case_hyp2, hyp5, hyp6, hyp7, fact, fact2;
                      qed by MP_TAC
                        (ISPECL
                           [`s:A->bool`;
                           `group_pow (symmetric_group (s:A->bool)) (sigma:A->A) d`;
                           `a:A`] PRIME_ORDER_PERM_NO_FIXPOINT), hyp, hyp2, case_hyp2, hyp5, hyp6, hyp7, fact, fact2, sufficient23;
                    end;
                  qed by STRIP_TAC, hyp, hyp2, case_hyp2, sufficient22;
                  false [sufficient7] by SUBGOAL_THEN
                    `?d. 0 < d /\ d < CARD(s:A->bool) /\
                        group_pow (symmetric_group s) (sigma:A->A) d a = a`
                    MP_TAC, hyp, hyp2, case_hyp2, first2, second5;
                qed by ASM_REWRITE_TAC [], hyp, hyp2, case_hyp2, sufficient7;
              end;
            end;
            forall x y.
                x < CARD s /\
                y < CARD s /\
                group_pow (symmetric_group s) sigma x a =
                group_pow (symmetric_group s) sigma y a
                ==> x = y [sufficient5] by MAP_EVERY X_GEN_TAC [`i:num`; `j:num`], hyp, sufficient6;
            (forall x y.
                 x IN {k | k < CARD s} /\
                 y IN {k | k < CARD s} /\
                 (\k. group_pow (symmetric_group s) sigma k a) x =
                 (\k. group_pow (symmetric_group s) sigma k a) y
                 ==> x = y) /\
            FINITE {k | k < CARD s} [sufficient4] by REWRITE_TAC [FINITE_NUMSEG_LT; IN_ELIM_THM], sufficient5;
          qed by MATCH_MP_TAC CARD_IMAGE_INJ, sufficient4;
          thus CARD {k | k < CARD s} = CARD s by REWRITE_TAC [CARD_NUMSEG_LT];
        end;
      qed by MATCH_MP_TAC EQ_TRANS, sufficient3;
    end;
    FINITE s /\
    IMAGE (\k. group_pow (symmetric_group s) sigma k a) {k | k < CARD s} SUBSET
    s /\
    CARD
    (IMAGE (\k. group_pow (symmetric_group s) sigma k a) {k | k < CARD s}) =
    CARD s [sufficient] by ASM_REWRITE_TAC [], hyp, sufficient2;
  qed by MATCH_MP_TAC CARD_SUBSET_EQ, sufficient;
  IMAGE (\k. group_pow (symmetric_group s) sigma k a) {k | k < CARD s} =
  s
  ==> (exists k.
           k < CARD s /\ group_pow (symmetric_group s) sigma k a = x) [second6]
  proof
    ((exists x'.
          x = group_pow (symmetric_group s) sigma x' a /\ x' < CARD s) <=>
     x IN s)
    ==> (exists k.
             k < CARD s /\ group_pow (symmetric_group s) sigma k a = x) [sufficient31] by (ASM_REWRITE_TAC [] THEN MESON_TAC []), hyp;
    (forall x.
         (exists x'.
              x = group_pow (symmetric_group s) sigma x' a /\ x' < CARD s) <=>
         x IN s)
    ==> (exists k.
             k < CARD s /\ group_pow (symmetric_group s) sigma k a = x) [sufficient30] by DISCH_THEN ((o) MP_TAC (SPEC `x:A`)), hyp, sufficient31;
  qed by REWRITE_TAC [EXTENSION; IN_IMAGE; IN_ELIM_THM], sufficient30;
qed by SUBGOAL_THEN
  `IMAGE (\k. group_pow (symmetric_group (s:A->bool)) (sigma:A->A) k a)
           {k | k < CARD s} = s`
  MP_TAC, hyp, first, second6;
|miz}));;

(* Helper: conjugate of swap(a,b) by sigma^k is swap(sigma^k a, sigma^k b) *)

let SWAP_CONJUGATE_IN_SUBGROUP = Miz3_inline.prove_block
 (`!s (sigma:A->A) a b h k.
     FINITE s /\
     h subgroup_of symmetric_group s /\
     sigma permutes s /\
     sigma IN h /\
     swap(a,b) IN h /\
     a IN s /\ b IN s
     ==> swap(group_pow (symmetric_group s) sigma k a,
              group_pow (symmetric_group s) sigma k b) IN h`,
  ("@binding:Library/symmetric_group.ml:636:4:SWAP_CONJUGATE_IN_SUBGROUP:0", {miz|proof
  let s be A->bool;
  let sigma be A->A;
  let a b be A;
  let h be (A->A)->bool;
  let k be num;
  assume FINITE s /\
  h subgroup_of symmetric_group s /\
  sigma permutes s /\
  sigma IN h /\
  swap (a,b) IN h /\
  a IN s /\
  b IN s [hyp];
  group_pow (symmetric_group s) sigma k permutes s [fact]
  proof
    (sigma IN group_carrier (symmetric_group s)
     ==> group_pow (symmetric_group s) sigma k IN
         group_carrier (symmetric_group s))
    ==> group_pow (symmetric_group s) sigma k permutes s [sufficient7] by ASM_REWRITE_TAC [SYMMETRIC_GROUP; IN_ELIM_THM], hyp;
  qed by MP_TAC
    (ISPECL
       [`symmetric_group(s:A->bool)`;
       `sigma:A->A`;
       `k:num`] GROUP_POW), hyp, sufficient7;
  swap
  (group_pow (symmetric_group s) sigma k a,
   group_pow (symmetric_group s) sigma k b) =
  group_conjugation (symmetric_group s)
  (group_pow (symmetric_group s) sigma k)
  (swap (a,b)) [first]
  proof
    group_pow (symmetric_group s) sigma k o
    swap (a,b) o
    inverse (group_pow (symmetric_group s) sigma k) =
    swap
    (group_pow (symmetric_group s) sigma k a,
     group_pow (symmetric_group s) sigma k b)
    ==> swap
        (group_pow (symmetric_group s) sigma k a,
         group_pow (symmetric_group s) sigma k b) =
        (group_pow (symmetric_group s) sigma k o swap (a,b)) o
        inverse (group_pow (symmetric_group s) sigma k) [sufficient3] by (DISCH_THEN (fun th -> REWRITE_TAC [SYM th]) THEN REWRITE_TAC [o_ASSOC]), hyp, fact;
    (group_pow (symmetric_group s) sigma k permutes s
     ==> group_pow (symmetric_group s) sigma k o
         swap (a,b) o
         inverse (group_pow (symmetric_group s) sigma k) =
         swap
         (group_pow (symmetric_group s) sigma k a,
          group_pow (symmetric_group s) sigma k b))
    ==> swap
        (group_pow (symmetric_group s) sigma k a,
         group_pow (symmetric_group s) sigma k b) =
        (group_pow (symmetric_group s) sigma k o swap (a,b)) o
        inverse (group_pow (symmetric_group s) sigma k) [sufficient2] by ASM_REWRITE_TAC [], hyp, fact, sufficient3;
    swap
    (group_pow (symmetric_group s) sigma k a,
     group_pow (symmetric_group s) sigma k b) =
    (group_pow (symmetric_group s) sigma k o swap (a,b)) o
    inverse (group_pow (symmetric_group s) sigma k) [sufficient] by MP_TAC
      (ISPECL
         [`group_pow (symmetric_group (s:A->bool)) (sigma:A->A) k`;
         `s:A->bool`;
         `a:A`;
         `b:A`] SWAP_CONJUGATE), hyp, fact, sufficient2;
  qed by REWRITE_TAC [group_conjugation; SYMMETRIC_GROUP; o_ASSOC], sufficient;
  group_conjugation (symmetric_group s)
  (group_pow (symmetric_group s) sigma k)
  (swap (a,b)) IN
  h [second]
  proof
    h subgroup_of symmetric_group s /\ sigma IN h [sufficient6] by ASM_REWRITE_TAC [], hyp, fact;
    group_pow (symmetric_group s) sigma k IN h [sufficient5] by MATCH_MP_TAC IN_SUBGROUP_POW, sufficient6;
    h subgroup_of symmetric_group s /\
    group_pow (symmetric_group s) sigma k IN h /\
    swap (a,b) IN h [sufficient4] by ASM_REWRITE_TAC [], hyp, fact, sufficient5;
  qed by MATCH_MP_TAC IN_SUBGROUP_CONJUGATION, sufficient4;
qed by SUBGOAL_THEN
  `swap(group_pow (symmetric_group (s:A->bool)) (sigma:A->A) k a,
          group_pow (symmetric_group s) sigma k b) =
     group_conjugation (symmetric_group s)
       (group_pow (symmetric_group s) sigma k) (swap(a:A,b))`
  SUBST1_TAC, hyp, fact, first, second;
|miz}));;

(* A transposition and a p-cycle generate S_p. The key step is showing that *)
(* swap(a,x) IN h for all x in s, by setting tau = sigma^m where b = tau(a) *)
(* and inducting on k to get swap(a, tau^k(a)) IN h using SWAP_TRIPLE.      *)

let TRANSPOSITION_PCYCLE_GENERATES = Miz3_inline.prove_block
 (`!s (sigma:A->A) a b h.
     FINITE s /\ prime(CARD s) /\
     h subgroup_of symmetric_group s /\
     sigma IN h /\
     group_element_order (symmetric_group s) sigma = CARD s /\
     swap(a,b) IN h /\
     a IN s /\ b IN s /\ ~(a = b)
     ==> group_carrier(symmetric_group s) SUBSET h`,
  ("@binding:Library/symmetric_group.ml:675:4:TRANSPOSITION_PCYCLE_GENERATES:0", {miz|proof
  let s be A->bool;
  let sigma be A->A;
  let a b be A;
  let h be (A->A)->bool;
  assume FINITE s /\
  prime (CARD s) /\
  h subgroup_of symmetric_group s /\
  sigma IN h /\
  group_element_order (symmetric_group s) sigma = CARD s /\
  swap (a,b) IN h /\
  a IN s /\
  b IN s /\
  ~(a = b) [hyp];
  sigma permutes s [fact]
  proof
    (forall x. x IN h ==> x permutes s) ==> sigma permutes s [sufficient66] by (DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC []), hyp;
    (h subgroup_of symmetric_group s
     ==> h SUBSET group_carrier (symmetric_group s))
    ==> sigma permutes s [sufficient65] by ASM_REWRITE_TAC [SYMMETRIC_GROUP; IN_ELIM_THM; SUBSET], hyp, sufficient66;
    (forall s'.
         s' subgroup_of symmetric_group s
         ==> s' SUBSET group_carrier (symmetric_group s))
    ==> sigma permutes s [sufficient64] by DISCH_THEN ((o) MP_TAC (SPEC `h:(A->A)->bool`)), hyp, sufficient65;
  qed by MP_TAC
    (ISPEC `symmetric_group(s:A->bool)` SUBGROUP_OF_IMP_SUBSET), hyp, sufficient64;
  forall x. x IN s /\ ~(x = a) ==> swap (a,x) IN h [fact2]
  proof
    now [sufficient18]
      let c be A;
      thus c IN s /\ ~(c = a) ==> swap (a,c) IN h
      proof
        assume c IN s /\ ~(c = a) [hyp3];
        now [sufficient21]
          let m be num;
          assume m < CARD s [hyp4];
          assume group_pow (symmetric_group s) sigma m a = b [hyp5];
          thus swap (a,c) IN h
          proof
            0 < m [fact3]
            proof
              cases;
              suppose m = 0 [case_hyp9];
                group_pow (symmetric_group s) sigma m a = b ==> false [sufficient63] by ASM_REWRITE_TAC [group_pow; SYMMETRIC_GROUP; I_THM], hyp, fact, hyp3, hyp4, case_hyp9;
                false [sufficient62] by MATCH_MP_TAC, sufficient63, hyp5;
              qed by ASM_REWRITE_TAC [LT_NZ], hyp, fact, hyp3, hyp4, hyp5, case_hyp9, sufficient62;
              suppose ~(m = 0) [case_hyp10];
              qed by ASM_REWRITE_TAC [LT_NZ], hyp, fact, hyp3, hyp4, hyp5, case_hyp10;
            end;
            set tau = group_pow (symmetric_group s) sigma m [definition];
            group_pow (symmetric_group s) sigma m = tau [fold] by SYM, definition;
            tau a = b [given2] by SUBS, fold, hyp5;
            tau permutes s [fact4]
            proof
              (sigma IN group_carrier (symmetric_group s)
               ==> group_pow (symmetric_group s) sigma m IN
                   group_carrier (symmetric_group s))
              ==> group_pow (symmetric_group s) sigma m permutes s [sufficient61] by ASM_REWRITE_TAC [SYMMETRIC_GROUP; IN_ELIM_THM], hyp, fact, hyp3, hyp4, given2, fact3, fold;
              group_pow (symmetric_group s) sigma m permutes s [sufficient60] by MP_TAC
                (ISPECL
                   [`symmetric_group(s:A->bool)`;
                   `sigma:A->A`;
                   `m:num`] GROUP_POW), hyp, fact, hyp3, hyp4, given2, fact3, fold, sufficient61;
            qed by EXPAND_TAC "tau", hyp, fact, hyp3, hyp4, given2, fact3, fold, sufficient60;
            group_element_order (symmetric_group s) tau = CARD s [fact5]
            proof
              (FINITE s /\
               prime (CARD s) /\
               sigma permutes s /\
               group_element_order (symmetric_group s) sigma = CARD s /\
               0 < m /\
               m < CARD s
               ==> group_element_order (symmetric_group s)
                   (group_pow (symmetric_group s) sigma m) =
                   CARD s)
              ==> group_element_order (symmetric_group s)
                  (group_pow (symmetric_group s) sigma m) =
                  CARD s [sufficient59] by ASM_REWRITE_TAC [], hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4;
              group_element_order (symmetric_group s)
              (group_pow (symmetric_group s) sigma m) =
              CARD s [sufficient58] by MP_TAC
                (ISPECL
                   [`s:A->bool`; `sigma:A->A`; `m:num`]
                   PRIME_ORDER_POW_PERM), hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, sufficient59;
            qed by EXPAND_TAC "tau", hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, sufficient58;
            swap (a,c) IN h [second2]
            proof
              tau IN h [fact6]
              proof
                h subgroup_of symmetric_group s /\ sigma IN h [sufficient57] by ASM_REWRITE_TAC [], hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5;
                group_pow (symmetric_group s) sigma m IN h [sufficient56] by MATCH_MP_TAC IN_SUBGROUP_POW, sufficient57;
              qed by EXPAND_TAC "tau", hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5, sufficient56;
              swap (a,c) IN h [second3]
              proof
                now [sufficient24]
                  let n be num;
                  assume n < CARD s [hyp6];
                  assume group_pow (symmetric_group s) tau n a = c [hyp7];
                  thus swap (a,c) IN h
                  proof
                    0 < n [fact7]
                    proof
                      cases;
                      suppose n = 0 [case_hyp7];
                        group_pow (symmetric_group s) tau n a = c ==> false [sufficient55] by ASM_REWRITE_TAC [group_pow; SYMMETRIC_GROUP; I_THM], hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5, fact6, hyp6, case_hyp7;
                        false [sufficient54] by MATCH_MP_TAC, sufficient55, hyp7;
                      qed by ASM_REWRITE_TAC [LT_NZ], hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5, fact6, hyp6, hyp7, case_hyp7, sufficient54;
                      suppose ~(n = 0) [case_hyp8];
                      qed by ASM_REWRITE_TAC [LT_NZ], hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5, fact6, hyp6, hyp7, case_hyp8;
                    end;
                    0 < 0 /\ 0 < CARD s
                    ==> swap (a,group_pow (symmetric_group s) tau 0 a) IN h [base] by ARITH_TAC, hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5, fact6, hyp6, fact7;
                    now [step]
                      let k be num;
                      assume 0 < k /\ k < CARD s
                      ==> swap (a,group_pow (symmetric_group s) tau k a) IN h [hyp8];
                      thus 0 < SUC k /\ SUC k < CARD s
                      ==> swap (a,group_pow (symmetric_group s) tau (SUC k) a) IN h
                      proof
                        assume 0 < SUC k /\ SUC k < CARD s [hyp9];
                        cases;
                        suppose k = 0 [case_hyp5];
                        qed by ASM_REWRITE_TAC [ONE; group_pow; SYMMETRIC_GROUP; o_THM; I_THM], hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5, fact6, hyp6, fact7, hyp8, hyp9, case_hyp5;
                        suppose ~(k = 0) [case_hyp6];
                          swap (a,group_pow (symmetric_group s) tau k a) IN h [fact8]
                          proof
                            0 < k /\ k < CARD s [sufficient53] by ASM_ARITH_TAC, hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5, fact6, hyp6, fact7, hyp9, case_hyp6;
                          qed by FIRST_X_ASSUM MATCH_MP_TAC, hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5, fact6, hyp6, fact7, hyp8, hyp9, case_hyp6, sufficient53;
                          group_pow (symmetric_group s) tau (SUC k) a =
                          tau (group_pow (symmetric_group s) tau k a) [first2] by REWRITE_TAC [group_pow; SYMMETRIC_GROUP; o_THM];
                          swap (a,tau (group_pow (symmetric_group s) tau k a)) IN h [second4]
                          proof
                            set x0 = group_pow (symmetric_group s) tau k a [definition2];
                            group_pow (symmetric_group s) tau k a = x0 [fold2] by SYM, definition2;
                            0 < k /\ k < CARD s ==> swap (a,x0) IN h [given4] by SUBS, fold2, hyp8;
                            swap (a,x0) IN h [given5] by SUBS, fold2, fact8;
                            x0 IN s [fact9]
                            proof
                              tau permutes s /\ a IN s [sufficient52] by ASM_REWRITE_TAC [], hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5, fact6, hyp6, fact7, given4, hyp9, case_hyp6, given5, fold2;
                              group_pow (symmetric_group s) tau k a IN s [sufficient51] by MATCH_MP_TAC SYMMETRIC_GROUP_POW_IN, sufficient52;
                            qed by EXPAND_TAC "x0", hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5, fact6, hyp6, fact7, given4, hyp9, case_hyp6, given5, fold2, sufficient51;
                            ~(x0 = a) [fact10]
                            proof
                              group_pow (symmetric_group s) tau k permutes s /\
                              group_element_order (symmetric_group s)
                              (group_pow (symmetric_group s) tau k) =
                              CARD s [first11]
                              proof
                                thus group_pow (symmetric_group s) tau k permutes s
                                proof
                                  (tau IN group_carrier (symmetric_group s)
                                   ==> group_pow (symmetric_group s) tau k IN
                                       group_carrier (symmetric_group s))
                                  ==> group_pow (symmetric_group s) tau k permutes s [sufficient50] by ASM_REWRITE_TAC [SYMMETRIC_GROUP; IN_ELIM_THM], hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5, fact6, hyp6, fact7, given4, hyp9, case_hyp6, given5, fold2, fact9;
                                qed by MP_TAC
                                  (ISPECL
                                     [`symmetric_group(s:A->bool)`;
                                     `tau:A->A`;
                                     `k:num`] GROUP_POW), hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5, fact6, hyp6, fact7, given4, hyp9, case_hyp6, given5, fold2, fact9, sufficient50;
                                thus group_element_order (symmetric_group s)
                                (group_pow (symmetric_group s) tau k) =
                                CARD s
                                proof
                                  (FINITE s /\
                                   prime (CARD s) /\
                                   tau permutes s /\
                                   group_element_order (symmetric_group s) tau = CARD s /\
                                   0 < k /\
                                   k < CARD s
                                   ==> group_element_order (symmetric_group s)
                                       (group_pow (symmetric_group s) tau k) =
                                       CARD s)
                                  ==> group_element_order (symmetric_group s)
                                      (group_pow (symmetric_group s) tau k) =
                                      CARD s [sufficient49] by (ASM_REWRITE_TAC [] THEN ASM_ARITH_TAC), hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5, fact6, hyp6, fact7, given4, hyp9, case_hyp6, given5, fold2, fact9;
                                qed by MP_TAC
                                  (ISPECL [`s:A->bool`; `tau:A->A`; `k:num`]
                                     PRIME_ORDER_POW_PERM), hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5, fact6, hyp6, fact7, given4, hyp9, case_hyp6, given5, fold2, fact9, sufficient49;
                              end;
                              ~(x0 = a) ==> ~(x0 = a) [second13] by REWRITE_TAC [];
                              (group_pow (symmetric_group s) tau k permutes s /\
                               group_element_order (symmetric_group s)
                               (group_pow (symmetric_group s) tau k) =
                               CARD s
                               ==> ~(x0 = a))
                              ==> ~(x0 = a) [sufficient48] by ANTS_TAC, hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5, fact6, hyp6, fact7, given4, hyp9, case_hyp6, given5, fold2, fact9, first11, second13;
                              (FINITE s /\
                               prime (CARD s) /\
                               group_pow (symmetric_group s) tau k permutes s /\
                               group_element_order (symmetric_group s)
                               (group_pow (symmetric_group s) tau k) =
                               CARD s /\
                               a IN s
                               ==> ~(group_pow (symmetric_group s) tau k a = a))
                              ==> ~(group_pow (symmetric_group s) tau k a = a) [sufficient47] by ASM_REWRITE_TAC [], hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5, fact6, hyp6, fact7, given4, hyp9, case_hyp6, given5, fold2, fact9, sufficient48;
                              ~(group_pow (symmetric_group s) tau k a = a) [sufficient46] by MP_TAC
                                (ISPECL
                                   [`s:A->bool`;
                                   `group_pow (symmetric_group (s:A->bool)) (tau:A->A) k`;
                                   `a:A`] PRIME_ORDER_PERM_NO_FIXPOINT), hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5, fact6, hyp6, fact7, given4, hyp9, case_hyp6, given5, fold2, fact9, sufficient47;
                            qed by EXPAND_TAC "x0", hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5, fact6, hyp6, fact7, given4, hyp9, case_hyp6, given5, fold2, fact9, sufficient46;
                            ~(tau x0 = a) [fact11]
                            proof
                              tau (group_pow (symmetric_group s) tau k a) =
                              group_pow (symmetric_group s) tau (SUC k) a [first9] by REWRITE_TAC [group_pow; SYMMETRIC_GROUP; o_THM];
                              ~(group_pow (symmetric_group s) tau (SUC k) a = a) [second11]
                              proof
                                group_pow (symmetric_group s) tau (SUC k) permutes s /\
                                group_element_order (symmetric_group s)
                                (group_pow (symmetric_group s) tau (SUC k)) =
                                CARD s [first10]
                                proof
                                  thus group_pow (symmetric_group s) tau (SUC k) permutes s
                                  proof
                                    (tau IN group_carrier (symmetric_group s)
                                     ==> group_pow (symmetric_group s) tau (SUC k) IN
                                         group_carrier (symmetric_group s))
                                    ==> group_pow (symmetric_group s) tau (SUC k) permutes s [sufficient45] by ASM_REWRITE_TAC [SYMMETRIC_GROUP; IN_ELIM_THM], hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5, fact6, hyp6, fact7, given4, hyp9, case_hyp6, given5, fold2, fact9, fact10;
                                  qed by MP_TAC
                                    (ISPECL
                                       [`symmetric_group(s:A->bool)`;
                                       `tau:A->A`;
                                       `SUC k`] GROUP_POW), hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5, fact6, hyp6, fact7, given4, hyp9, case_hyp6, given5, fold2, fact9, fact10, sufficient45;
                                  thus group_element_order (symmetric_group s)
                                  (group_pow (symmetric_group s) tau (SUC k)) =
                                  CARD s by (MP_TAC
                                    (ISPECL [`s:A->bool`; `tau:A->A`; `SUC k`]
                                       PRIME_ORDER_POW_PERM) THEN ASM_REWRITE_TAC []), hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5, fact6, hyp6, fact7, given4, hyp9, case_hyp6, given5, fold2, fact9, fact10;
                                end;
                                ~(group_pow (symmetric_group s) tau (SUC k) a = a)
                                ==> ~(group_pow (symmetric_group s) tau (SUC k) a = a) [second12] by REWRITE_TAC [];
                                (group_pow (symmetric_group s) tau (SUC k) permutes s /\
                                 group_element_order (symmetric_group s)
                                 (group_pow (symmetric_group s) tau (SUC k)) =
                                 CARD s
                                 ==> ~(group_pow (symmetric_group s) tau (SUC k) a = a))
                                ==> ~(group_pow (symmetric_group s) tau (SUC k) a = a) [sufficient44] by ANTS_TAC, hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5, fact6, hyp6, fact7, given4, hyp9, case_hyp6, given5, fold2, fact9, fact10, first10, second12;
                                (FINITE s /\
                                 prime (CARD s) /\
                                 group_pow (symmetric_group s) tau (SUC k) permutes s /\
                                 group_element_order (symmetric_group s)
                                 (group_pow (symmetric_group s) tau (SUC k)) =
                                 CARD s /\
                                 a IN s
                                 ==> ~(group_pow (symmetric_group s) tau (SUC k) a = a))
                                ==> ~(group_pow (symmetric_group s) tau (SUC k) a = a) [sufficient43] by ASM_REWRITE_TAC [], hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5, fact6, hyp6, fact7, given4, hyp9, case_hyp6, given5, fold2, fact9, fact10, sufficient44;
                              qed by MP_TAC
                                (ISPECL
                                   [`s:A->bool`;
                                   `group_pow (symmetric_group (s:A->bool)) (tau:A->A) (SUC k)`;
                                   `a:A`] PRIME_ORDER_PERM_NO_FIXPOINT), hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5, fact6, hyp6, fact7, given4, hyp9, case_hyp6, given5, fold2, fact9, fact10, sufficient43;
                              ~(tau (group_pow (symmetric_group s) tau k a) = a) [sufficient42] by SUBGOAL_THEN
                                `(tau:A->A) (group_pow (symmetric_group (s:A->bool)) tau k a) =
                                     group_pow (symmetric_group s) tau (SUC k) a`
                                SUBST1_TAC, hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5, fact6, hyp6, fact7, given4, hyp9, case_hyp6, given5, fold2, fact9, fact10, first9, second11;
                            qed by EXPAND_TAC "x0", hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5, fact6, hyp6, fact7, given4, hyp9, case_hyp6, given5, fold2, fact9, fact10, sufficient42;
                            ~(tau x0 = x0) [fact12]
                            proof
                              (FINITE s /\
                               prime (CARD s) /\
                               tau permutes s /\
                               group_element_order (symmetric_group s) tau = CARD s /\
                               x0 IN s
                               ==> ~(tau x0 = x0))
                              ==> ~(tau x0 = x0) [sufficient41] by ASM_REWRITE_TAC [], hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5, fact6, hyp6, fact7, given4, hyp9, case_hyp6, given5, fold2, fact9, fact10, fact11;
                            qed by MP_TAC
                              (ISPECL [`s:A->bool`; `tau:A->A`; `x0:A`]
                                 PRIME_ORDER_PERM_NO_FIXPOINT), hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5, fact6, hyp6, fact7, given4, hyp9, case_hyp6, given5, fold2, fact9, fact10, fact11, sufficient41;
                            swap (x0,tau x0) IN h [fact13]
                            proof
                              tau (group_pow (symmetric_group s) tau k a) =
                              group_pow (symmetric_group s) tau k b [first4]
                              proof
                                tau (group_pow (symmetric_group s) tau k a) =
                                group_pow (symmetric_group s) tau k (tau a) [first5]
                                proof
                                  tau (group_pow (symmetric_group s) tau k a) =
                                  group_pow (symmetric_group s) tau (SUC k) a [first6] by REWRITE_TAC [group_pow; SYMMETRIC_GROUP; o_THM];
                                  group_pow (symmetric_group s) tau (SUC k) a =
                                  group_pow (symmetric_group s) tau k (tau a) [second6]
                                  proof
                                    tau IN group_carrier (symmetric_group s) [first7] by ASM_REWRITE_TAC [SYMMETRIC_GROUP; IN_ELIM_THM], hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5, fact6, hyp6, fact7, given4, hyp9, case_hyp6, given5, fold2, fact9, fact10, fact11, fact12;
                                    group_pow (symmetric_group s) tau (k + 1) =
                                    group_mul (symmetric_group s) (group_pow (symmetric_group s) tau k)
                                    (group_pow (symmetric_group s) tau 1)
                                    ==> group_pow (symmetric_group s) tau (k + 1) a =
                                        group_pow (symmetric_group s) tau k (tau a) [second7]
                                    proof
                                      tau IN group_carrier (symmetric_group s) [first8] by ASM_REWRITE_TAC [SYMMETRIC_GROUP; IN_ELIM_THM], hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5, fact6, hyp6, fact7, given4, hyp9, case_hyp6, given5, fold2, fact9, fact10, fact11, fact12;
                                      group_pow (symmetric_group s) tau 1 = tau
                                      ==> group_pow (symmetric_group s) tau k
                                          (group_pow (symmetric_group s) tau 1 a) =
                                          group_pow (symmetric_group s) tau k (tau a) [second8] by DISCH_THEN (fun th -> REWRITE_TAC [th]), hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5, fact6, hyp6, fact7, given4, hyp9, case_hyp6, given5, fold2, fact9, fact10, fact11, fact12;
                                      (tau IN group_carrier (symmetric_group s)
                                       ==> group_pow (symmetric_group s) tau 1 = tau)
                                      ==> group_pow (symmetric_group s) tau k
                                          (group_pow (symmetric_group s) tau 1 a) =
                                          group_pow (symmetric_group s) tau k (tau a) [sufficient39] by ANTS_TAC, hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5, fact6, hyp6, fact7, given4, hyp9, case_hyp6, given5, fold2, fact9, fact10, fact11, fact12, first8, second8;
                                      group_pow (symmetric_group s) tau k
                                      (group_pow (symmetric_group s) tau 1 a) =
                                      group_pow (symmetric_group s) tau k (tau a) [sufficient38] by MP_TAC
                                        (ISPECL [`symmetric_group(s:A->bool)`; `tau:A->A`]
                                           GROUP_POW_1), hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5, fact6, hyp6, fact7, given4, hyp9, case_hyp6, given5, fold2, fact9, fact10, fact11, fact12, sufficient39;
                                      group_mul (symmetric_group s) (group_pow (symmetric_group s) tau k)
                                      (group_pow (symmetric_group s) tau 1)
                                      a =
                                      group_pow (symmetric_group s) tau k (tau a) [sufficient37] by REWRITE_TAC [SYMMETRIC_GROUP; o_THM], sufficient38;
                                    qed by DISCH_THEN (fun th -> REWRITE_TAC [th]), hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5, fact6, hyp6, fact7, given4, hyp9, case_hyp6, given5, fold2, fact9, fact10, fact11, fact12, sufficient37;
                                    (tau IN group_carrier (symmetric_group s)
                                     ==> group_pow (symmetric_group s) tau (k + 1) =
                                         group_mul (symmetric_group s)
                                         (group_pow (symmetric_group s) tau k)
                                         (group_pow (symmetric_group s) tau 1))
                                    ==> group_pow (symmetric_group s) tau (k + 1) a =
                                        group_pow (symmetric_group s) tau k (tau a) [sufficient36] by ANTS_TAC, hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5, fact6, hyp6, fact7, given4, hyp9, case_hyp6, given5, fold2, fact9, fact10, fact11, fact12, first7, second7;
                                    group_pow (symmetric_group s) tau (k + 1) a =
                                    group_pow (symmetric_group s) tau k (tau a) [sufficient35] by MP_TAC
                                      (ISPECL
                                         [`symmetric_group(s:A->bool)`;
                                         `tau:A->A`;
                                         `k:num`;
                                         `1`] GROUP_POW_ADD), hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5, fact6, hyp6, fact7, given4, hyp9, case_hyp6, given5, fold2, fact9, fact10, fact11, fact12, sufficient36;
                                  qed by REWRITE_TAC [ADD1], sufficient35;
                                qed by SUBGOAL_THEN
                                  `(tau:A->A)(group_pow (symmetric_group (s:A->bool)) tau k a) =
                                           group_pow (symmetric_group s) tau (SUC k) a`
                                  SUBST1_TAC, hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5, fact6, hyp6, fact7, given4, hyp9, case_hyp6, given5, fold2, fact9, fact10, fact11, fact12, first6, second6;
                                group_pow (symmetric_group s) tau k (tau a) =
                                group_pow (symmetric_group s) tau k b [second9] by ASM_REWRITE_TAC [], hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5, fact6, hyp6, fact7, given4, hyp9, case_hyp6, given5, fold2, fact9, fact10, fact11, fact12;
                              qed by SUBGOAL_THEN
                                `(tau:A->A)(group_pow (symmetric_group (s:A->bool)) tau k a) =
                                       group_pow (symmetric_group s) tau k ((tau:A->A) a)`
                                SUBST1_TAC, hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5, fact6, hyp6, fact7, given4, hyp9, case_hyp6, given5, fold2, fact9, fact10, fact11, fact12, first5, second9;
                              swap
                              (group_pow (symmetric_group s) tau k a,
                               group_pow (symmetric_group s) tau k b) IN
                              h [second10]
                              proof
                                FINITE s /\
                                h subgroup_of symmetric_group s /\
                                tau permutes s /\
                                tau IN h /\
                                swap (a,b) IN h /\
                                a IN s /\
                                b IN s [sufficient40] by ASM_REWRITE_TAC [], hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5, fact6, hyp6, fact7, given4, hyp9, case_hyp6, given5, fold2, fact9, fact10, fact11, fact12;
                              qed by MATCH_MP_TAC SWAP_CONJUGATE_IN_SUBGROUP, sufficient40;
                              swap
                              (group_pow (symmetric_group s) tau k a,
                               tau (group_pow (symmetric_group s) tau k a)) IN
                              h [sufficient34] by SUBGOAL_THEN
                                `(tau:A->A)(group_pow (symmetric_group (s:A->bool)) tau k a) =
                                     group_pow (symmetric_group s) tau k b`
                                SUBST1_TAC, hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5, fact6, hyp6, fact7, given4, hyp9, case_hyp6, given5, fold2, fact9, fact10, fact11, fact12, first4, second10;
                            qed by EXPAND_TAC "x0", hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5, fact6, hyp6, fact7, given4, hyp9, case_hyp6, given5, fold2, fact9, fact10, fact11, fact12, sufficient34;
                            swap (a,tau x0) =
                            group_mul (symmetric_group s) (swap (a,x0))
                            (group_mul (symmetric_group s) (swap (x0,tau x0)) (swap (a,x0))) [first3]
                            proof
                              ~(a = x0) /\ ~(x0 = tau x0) /\ ~(a = tau x0) [sufficient30] by ASM_MESON_TAC [], hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5, fact6, hyp6, fact7, given4, hyp9, case_hyp6, given5, fold2, fact9, fact10, fact11, fact12, fact13;
                              swap (a,x0) o swap (x0,tau x0) o swap (a,x0) = swap (a,tau x0) [sufficient29] by MATCH_MP_TAC SWAP_TRIPLE, sufficient30;
                              swap (a,tau x0) = swap (a,x0) o swap (x0,tau x0) o swap (a,x0) [sufficient28] by CONV_TAC SYM_CONV, hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5, fact6, hyp6, fact7, given4, hyp9, case_hyp6, given5, fold2, fact9, fact10, fact11, fact12, fact13, sufficient29;
                            qed by REWRITE_TAC [SYMMETRIC_GROUP], sufficient28;
                            group_mul (symmetric_group s) (swap (a,x0))
                            (group_mul (symmetric_group s) (swap (x0,tau x0)) (swap (a,x0))) IN
                            h [second5]
                            proof
                              h subgroup_of symmetric_group s /\
                              swap (x0,tau x0) IN h /\
                              swap (a,x0) IN h [sufficient33] by ASM_REWRITE_TAC [], hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5, fact6, hyp6, fact7, given4, hyp9, case_hyp6, given5, fold2, fact9, fact10, fact11, fact12, fact13;
                              group_mul (symmetric_group s) (swap (x0,tau x0)) (swap (a,x0)) IN h [sufficient32] by MATCH_MP_TAC IN_SUBGROUP_MUL, sufficient33;
                              h subgroup_of symmetric_group s /\
                              swap (a,x0) IN h /\
                              group_mul (symmetric_group s) (swap (x0,tau x0)) (swap (a,x0)) IN h [sufficient31] by ASM_REWRITE_TAC [], hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5, fact6, hyp6, fact7, given4, hyp9, case_hyp6, given5, fold2, fact9, fact10, fact11, fact12, fact13, sufficient32;
                            qed by MATCH_MP_TAC IN_SUBGROUP_MUL, sufficient31;
                            swap (a,tau x0) IN h [result] by SUBGOAL_THEN
                              `swap(a:A, (tau:A->A) x0) =
                                group_mul (symmetric_group (s:A->bool))
                                  (swap(a,x0))
                                  (group_mul (symmetric_group s) (swap(x0, tau x0)) (swap(a:A,x0)))`
                              SUBST1_TAC, hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5, fact6, hyp6, fact7, given4, hyp9, case_hyp6, given5, fold2, fact9, fact10, fact11, fact12, fact13, first3, second5;
                          qed by SUBS, definition2, result;
                        qed by SUBGOAL_THEN
                          `group_pow (symmetric_group (s:A->bool)) (tau:A->A) (SUC k) a =
                             tau(group_pow (symmetric_group s) tau k a)`
                          SUBST1_TAC, hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5, fact6, hyp6, fact7, hyp8, hyp9, case_hyp6, fact8, first2, second4;
                      end;
                    end;
                    forall k.
                        0 < k /\ k < CARD s
                        ==> swap (a,group_pow (symmetric_group s) tau k a) IN h [sufficient27] by INDUCT_TAC, base, step;
                    swap (a,group_pow (symmetric_group s) tau n a) IN h [sufficient26] by SUBGOAL_THEN
                      `!k. 0 < k /\ k < CARD(s:A->bool)
                             ==> swap(a:A, group_pow (symmetric_group s) (tau:A->A) k a) IN h`
                      (fun th -> then_ (MATCH_MP_TAC th) (ASM_REWRITE_TAC [])), hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5, fact6, hyp6, fact7, sufficient27;
                    group_pow (symmetric_group s) tau n a = c ==> swap (a,c) IN h [sufficient25] by DISCH_THEN (fun th -> REWRITE_TAC [SYM th]), hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5, fact6, hyp6, fact7, sufficient26;
                  qed by MATCH_MP_TAC, sufficient25, hyp7;
                end;
                (exists k. k < CARD s /\ group_pow (symmetric_group s) tau k a = c)
                ==> swap (a,c) IN h [sufficient23] by DISCH_THEN (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC), hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5, fact6, sufficient24;
                (FINITE s /\
                 prime (CARD s) /\
                 tau permutes s /\
                 group_element_order (symmetric_group s) tau = CARD s /\
                 a IN s /\
                 c IN s
                 ==> (exists k.
                          k < CARD s /\ group_pow (symmetric_group s) tau k a = c))
                ==> swap (a,c) IN h [sufficient22] by ASM_REWRITE_TAC [], hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5, fact6, sufficient23;
              qed by MP_TAC
                (ISPECL
                   [`s:A->bool`;
                   `tau:A->A`;
                   `a:A`;
                   `c:A`] PRIME_ORDER_PERM_ORBIT), hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5, fact6, sufficient22;
            qed by SUBGOAL_THEN `swap(a:A,b) IN h` ASSUME_TAC, hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5, fact6, second3;
          qed by SUBGOAL_THEN `(tau:A->A) a = b` ASSUME_TAC, hyp, fact, hyp3, hyp4, given2, fact3, fold, fact4, fact5, second2;
        end;
        (exists k. k < CARD s /\ group_pow (symmetric_group s) sigma k a = b)
        ==> swap (a,c) IN h [sufficient20] by DISCH_THEN (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC), hyp, fact, hyp3, sufficient21;
        (FINITE s /\
         prime (CARD s) /\
         sigma permutes s /\
         group_element_order (symmetric_group s) sigma = CARD s /\
         a IN s /\
         b IN s
         ==> (exists k.
                  k < CARD s /\ group_pow (symmetric_group s) sigma k a = b))
        ==> swap (a,c) IN h [sufficient19] by ASM_REWRITE_TAC [], hyp, fact, hyp3, sufficient20;
      qed by MP_TAC
        (ISPECL
           [`s:A->bool`;
           `sigma:A->A`;
           `a:A`;
           `b:A`] PRIME_ORDER_PERM_ORBIT), hyp, fact, hyp3, sufficient19;
    end;
  qed by X_GEN_TAC `c:A`, hyp, fact, sufficient18;
  now [sufficient3]
    let x' y' be A;
    thus x' IN s /\ y' IN s /\ ~(x' = y') ==> swap (x',y') IN h
    proof
      assume x' IN s /\ y' IN s /\ ~(x' = y') [hyp2];
      cases;
      suppose x' = a [case_hyp];
        y' IN s /\ ~(y' = a) [sufficient5] by ASM_MESON_TAC [], hyp, fact, hyp2, case_hyp;
        swap (a,y') IN h [sufficient4] by FIRST_X_ASSUM MATCH_MP_TAC, hyp, fact, fact2, hyp2, case_hyp, sufficient5;
      qed by ASM_REWRITE_TAC [], hyp, fact, fact2, hyp2, case_hyp, sufficient4;
      suppose ~(x' = a) [case_hyp2];
        cases;
        suppose y' = a [case_hyp3];
          x' IN s /\ ~(x' = a) [sufficient7] by ASM_MESON_TAC [], hyp, fact, hyp2, case_hyp2, case_hyp3;
          swap (a,x') IN h [sufficient6] by FIRST_X_ASSUM MATCH_MP_TAC, hyp, fact, fact2, hyp2, case_hyp2, case_hyp3, sufficient7;
        qed by ASM_REWRITE_TAC [SWAP_SYM], hyp, fact, fact2, hyp2, case_hyp2, case_hyp3, sufficient6;
        suppose ~(y' = a) [case_hyp4];
          swap (x',y') =
          group_mul (symmetric_group s) (swap (a,x'))
          (group_mul (symmetric_group s) (swap (a,y')) (swap (a,x'))) [first]
          proof
            ~(a = x') /\ ~(a = y') /\ ~(x' = y') [sufficient10] by ASM_MESON_TAC [], hyp, fact, fact2, hyp2, case_hyp2, case_hyp4;
            swap (a,x') o swap (a,y') o swap (a,x') = swap (x',y') [sufficient9] by MATCH_MP_TAC SWAP_TRIPLE_ALT, sufficient10;
            swap (x',y') = swap (a,x') o swap (a,y') o swap (a,x') [sufficient8] by CONV_TAC SYM_CONV, hyp, fact, fact2, hyp2, case_hyp2, case_hyp4, sufficient9;
          qed by REWRITE_TAC [SYMMETRIC_GROUP], sufficient8;
          group_mul (symmetric_group s) (swap (a,x'))
          (group_mul (symmetric_group s) (swap (a,y')) (swap (a,x'))) IN
          h [second]
          proof
            swap (a,x') IN h /\
            group_mul (symmetric_group s) (swap (a,y')) (swap (a,x')) IN h [sufficient12]
            proof
              thus swap (a,x') IN h
              proof
                x' IN s /\ ~(x' = a) [sufficient17] by ASM_MESON_TAC [], hyp, fact, hyp2, case_hyp2, case_hyp4;
              qed by FIRST_X_ASSUM MATCH_MP_TAC, hyp, fact, fact2, hyp2, case_hyp2, case_hyp4, sufficient17;
              thus group_mul (symmetric_group s) (swap (a,y')) (swap (a,x')) IN h
              proof
                swap (a,y') IN h /\ swap (a,x') IN h [sufficient14]
                proof
                  thus swap (a,y') IN h
                  proof
                    y' IN s /\ ~(y' = a) [sufficient16] by ASM_MESON_TAC [], hyp, fact, hyp2, case_hyp2, case_hyp4;
                  qed by FIRST_X_ASSUM MATCH_MP_TAC, hyp, fact, fact2, hyp2, case_hyp2, case_hyp4, sufficient16;
                  thus swap (a,x') IN h
                  proof
                    x' IN s /\ ~(x' = a) [sufficient15] by ASM_MESON_TAC [], hyp, fact, hyp2, case_hyp2, case_hyp4;
                  qed by FIRST_X_ASSUM MATCH_MP_TAC, hyp, fact, fact2, hyp2, case_hyp2, case_hyp4, sufficient15;
                end;
                h subgroup_of symmetric_group s /\ swap (a,y') IN h /\ swap (a,x') IN h [sufficient13] by ASM_REWRITE_TAC [], hyp, fact, fact2, hyp2, case_hyp2, case_hyp4, sufficient14;
              qed by MATCH_MP_TAC IN_SUBGROUP_MUL, sufficient13;
            end;
            h subgroup_of symmetric_group s /\
            swap (a,x') IN h /\
            group_mul (symmetric_group s) (swap (a,y')) (swap (a,x')) IN h [sufficient11] by ASM_REWRITE_TAC [], hyp, fact, fact2, hyp2, case_hyp2, case_hyp4, sufficient12;
          qed by MATCH_MP_TAC IN_SUBGROUP_MUL, sufficient11;
        qed by SUBGOAL_THEN
          `swap(x':A,y') =
              group_mul (symmetric_group (s:A->bool))
                (swap(a,x'))
                (group_mul (symmetric_group s) (swap(a,y')) (swap(a:A,x')))`
          SUBST1_TAC, hyp, fact, fact2, hyp2, case_hyp2, case_hyp4, first, second;
      end;
    end;
  end;
  forall a b. a IN s /\ b IN s /\ ~(a = b) ==> swap (a,b) IN h [sufficient2] by MAP_EVERY X_GEN_TAC [`x':A`; `y':A`], hyp, fact, fact2, sufficient3;
  FINITE s /\
  h subgroup_of symmetric_group s /\
  (forall a b. a IN s /\ b IN s /\ ~(a = b) ==> swap (a,b) IN h) [sufficient] by ASM_REWRITE_TAC [], hyp, fact, sufficient2;
qed by MATCH_MP_TAC ALL_TRANSPOSITIONS_GENERATE_SYMMETRIC, sufficient;
|miz}));;

(* Main theorem: transitive subgroup with transposition generates S_p *)

let TRANSITIVE_TRANSPOSITION_GENERATES_SYMMETRIC = Miz3_inline.prove_block
 (`!s (a:A) b h.
     FINITE s /\ prime(CARD s) /\
     h subgroup_of symmetric_group s /\
     (!x y. x IN s /\ y IN s ==> ?sigma. sigma IN h /\ sigma x = y) /\
     swap(a,b) IN h /\
     a IN s /\ b IN s /\ ~(a = b)
     ==> group_carrier(symmetric_group s) SUBSET h`,
  ("@binding:Library/symmetric_group.ml:892:4:TRANSITIVE_TRANSPOSITION_GENERATES_SYMMETRIC:0", {miz|proof
  let s be A->bool;
  let a b be A;
  let h be (A->A)->bool;
  assume FINITE s /\
  prime (CARD s) /\
  h subgroup_of symmetric_group s /\
  (forall x y.
       x IN s /\ y IN s ==> (exists sigma. sigma IN h /\ sigma x = y)) /\
  swap (a,b) IN h /\
  a IN s /\
  b IN s /\
  ~(a = b) [hyp];
  FINITE s [part] by MESON_TAC, hyp;
  prime (CARD s) [part2] by MESON_TAC, hyp;
  h subgroup_of symmetric_group s [part3] by MESON_TAC, hyp;
  forall x y.
      x IN s /\ y IN s ==> (exists sigma. sigma IN h /\ sigma x = y) [part4] by MESON_TAC, hyp;
  swap (a,b) IN h [part5] by MESON_TAC, hyp;
  a IN s [part6] by MESON_TAC, hyp;
  b IN s [part7] by MESON_TAC, hyp;
  ~(a = b) [part8] by MESON_TAC, hyp;
  FINITE h [fact]
  proof
    exists t. FINITE t /\ h SUBSET t [sufficient17]
    proof
      take group_carrier (symmetric_group s);
    qed by (ASM_SIMP_TAC [FINITE_SYMMETRIC_GROUP] THEN ASM_MESON_TAC [SUBGROUP_OF_IMP_SUBSET]), part, part2, part3, part4, part5, part6, part7, part8;
  qed by MATCH_MP_TAC FINITE_SUBSET, sufficient17;
  set H = subgroup_generated (symmetric_group s) h [definition];
  subgroup_generated (symmetric_group s) h = H [fold] by SYM, definition;
  group_carrier H = h [fact2]
  proof
    group_carrier (subgroup_generated (symmetric_group s) h) = h [sufficient16] by MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP, part3;
  qed by EXPAND_TAC "H", part, part2, part3, part4, part5, part6, part7, part8, fact, fold, sufficient16;
  FINITE (group_carrier H) [fact3] by ASM_REWRITE_TAC [], part, part2, part3, part4, part5, part6, part7, part8, fact, fold, fact2;
  group_action H s (\f x. f x) [fact4]
  proof
    group_action (symmetric_group s) s (\f x. f x) [sufficient15] by REWRITE_TAC [SYMMETRIC_GROUP_ACTION];
    group_action (subgroup_generated (symmetric_group s) h) s (\f x. f x) [sufficient14] by MATCH_MP_TAC GROUP_ACTION_FROM_SUBGROUP, sufficient15;
  qed by EXPAND_TAC "H", part, part2, part3, part4, part5, part6, part7, part8, fact, fold, fact2, fact3, sufficient14;
  group_orbit H s (\f x. f x) a = s [fact5]
  proof
    group_orbit H s (\f x. f x) a SUBSET s /\
    s SUBSET group_orbit H s (\f x. f x) a [sufficient9]
    proof
      thus group_orbit H s (\f x. f x) a SUBSET s by REWRITE_TAC [GROUP_ORBIT_SUBSET];
      thus s SUBSET group_orbit H s (\f x. f x) a
      proof
        now [sufficient11]
          let y be A;
          thus y IN s
          ==> a IN s /\ y IN s /\ (exists g. g IN group_carrier H /\ g a = y)
          proof
            assume y IN s [hyp5];
            a IN s /\ y IN s ==> (exists sigma. sigma IN h /\ sigma a = y) [fact8] by SPECL [`a:A`; `y:A`], part4;
            (a IN s /\ y IN s ==> (exists sigma. sigma IN h /\ sigma a = y))
            ==> (exists g. g IN h /\ g a = y) [sufficient13] by part, part2, part3, part5, part6, part7, part8, fact, fold, fact2, fact3, fact4, hyp5 from ASM_REWRITE_TAC [];
            exists g. g IN h /\ g a = y [sufficient12] by MATCH_MP_TAC, sufficient13, fact8;
          qed by ASM_REWRITE_TAC [], part, part2, part3, part4, part5, part6, part7, part8, fact, fold, fact2, fact3, fact4, hyp5, sufficient12;
        end;
        forall x.
            x IN s
            ==> a IN s /\ x IN s /\ (exists g. g IN group_carrier H /\ g a = x) [sufficient10] by X_GEN_TAC `y:A`, part, part2, part3, part4, part5, part6, part7, part8, fact, fold, fact2, fact3, fact4, sufficient11;
      qed by REWRITE_TAC [SUBSET; IN_GROUP_ORBIT], sufficient10;
    end;
  qed by REWRITE_TAC [GSYM SUBSET_ANTISYM_EQ], sufficient9;
  CARD s divides CARD h [fact6]
  proof
    CARD s * CARD (group_stabilizer H (\f x. f x) a) = CARD h
    ==> CARD s divides CARD h [sufficient7]
    proof
      assume CARD s * CARD (group_stabilizer H (\f x. f x) a) = CARD h [hyp4];
      exists x. CARD h = CARD s * x [sufficient8]
      proof
        take CARD (group_stabilizer H (\f x. f x) a);
      qed by ASM_MESON_TAC [MULT_SYM], part, part2, part3, part4, part5, part6, part7, part8, fact, fold, fact2, fact3, fact4, fact5, hyp4;
    qed by REWRITE_TAC [divides], sufficient8;
    (FINITE (group_carrier H) /\ group_action H s (\f x. f x) /\ a IN s
     ==> CARD (group_orbit H s (\f x. f x) a) *
         CARD (group_stabilizer H (\f x. f x) a) =
         CARD (group_carrier H))
    ==> CARD s divides CARD h [sufficient6] by ASM_REWRITE_TAC [], part, part2, part3, part4, part5, part6, part7, part8, fact, fold, fact2, fact3, fact4, fact5, sufficient7;
  qed by MP_TAC
    (ISPECL
       [`H:(A->A)group`;
       `s:A->bool`;
       `\(f:A->A) (x:A). f x`;
       `a:A`] ORBIT_STABILIZER_MUL), part, part2, part3, part4, part5, part6, part7, part8, fact, fold, fact2, fact3, fact4, fact5, sufficient6;
  FINITE (group_carrier H) /\
  prime (CARD s) /\
  CARD s divides CARD (group_carrier H) [first] by ASM_REWRITE_TAC [], part, part2, part3, part4, part5, part6, part7, part8, fact, fold, fact2, fact3, fact4, fact5, fact6;
  (exists x. x IN group_carrier H /\ group_element_order H x = CARD s)
  ==> group_carrier (symmetric_group s) SUBSET h [second]
  proof
    now [sufficient3]
      let sigma be A->A;
      assume sigma IN h [hyp2];
      assume group_element_order H sigma = CARD s [hyp3];
      thus group_carrier (symmetric_group s) SUBSET h
      proof
        group_element_order (symmetric_group s) sigma = CARD s [fact7]
        proof
          group_element_order H sigma = CARD s
          ==> group_element_order (symmetric_group s) sigma = CARD s [sufficient5] by (EXPAND_TAC "H" THEN REWRITE_TAC [GROUP_ELEMENT_ORDER_SUBGROUP_GENERATED]), part, part2, part3, part4, part5, part6, part7, part8, fact, fold, fact2, fact3, fact4, fact5, fact6, hyp2;
        qed by MATCH_MP_TAC, sufficient5, hyp3;
        group_carrier (symmetric_group s) SUBSET h [second2]
        proof
          exists sigma a b.
              FINITE s /\
              prime (CARD s) /\
              h subgroup_of symmetric_group s /\
              sigma IN h /\
              group_element_order (symmetric_group s) sigma = CARD s /\
              swap (a,b) IN h /\
              a IN s /\
              b IN s /\
              ~(a = b) [sufficient4] by (MAP_EVERY EXISTS_TAC
            [`sigma:A->A`; `a:A`; `b:A`] THEN ASM_REWRITE_TAC []), part, part2, part3, part4, part5, part6, part7, part8, fact, fold, fact2, fact3, fact4, fact5, fact6, hyp2, hyp3, fact7, hyp2;
        qed by MATCH_MP_TAC TRANSPOSITION_PCYCLE_GENERATES, sufficient4;
      qed by SUBGOAL_THEN `(sigma:A->A) IN h` ASSUME_TAC, part, part2, part3, part4, part5, part6, part7, part8, fact, fold, fact2, fact3, fact4, fact5, fact6, hyp2, hyp3, fact7, hyp2, second2;
    end;
    (exists x. x IN h /\ group_element_order H x = CARD s)
    ==> group_carrier (symmetric_group s) SUBSET h [sufficient2] by DISCH_THEN (X_CHOOSE_THEN `sigma:A->A` STRIP_ASSUME_TAC), part, part2, part3, part4, part5, part6, part7, part8, fact, fold, fact2, fact3, fact4, fact5, fact6, sufficient3;
  qed by ASM_REWRITE_TAC [], part, part2, part3, part4, part5, part6, part7, part8, fact, fold, fact2, fact3, fact4, fact5, fact6, sufficient2;
  (FINITE (group_carrier H) /\
   prime (CARD s) /\
   CARD s divides CARD (group_carrier H)
   ==> (exists x.
            x IN group_carrier H /\ group_element_order H x = CARD s))
  ==> group_carrier (symmetric_group s) SUBSET h [sufficient] by ANTS_TAC, part, part2, part3, part4, part5, part6, part7, part8, fact, fold, fact2, fact3, fact4, fact5, fact6, first, second;
qed by MP_TAC
  (ISPECL [`H:(A->A)group`; `CARD(s:A->bool)`]
     CAUCHY_GROUP_THEOREM), part, part2, part3, part4, part5, part6, part7, part8, fact, fold, fact2, fact3, fact4, fact5, fact6, sufficient;
|miz}));;

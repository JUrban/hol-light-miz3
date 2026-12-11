(* ========================================================================= *)
(* A few extras to support proofs around elliptic curves.                    *)
(* ========================================================================= *)

needs "Library/pocklington.ml";;
needs "Library/primitive.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ringtheory.ml";;

(* ------------------------------------------------------------------------- *)
(* Bounds on size of any curve of the form y^2 = f(x) over finite field.     *)
(* ------------------------------------------------------------------------- *)

let FINITE_QUADRATIC_CURVE = Miz3_inline.prove
 (`!(r:A ring) h.
        integral_domain r /\ FINITE(ring_carrier r)
        ==> FINITE {x,y | x IN ring_carrier r /\ y IN ring_carrier r /\
                          ring_pow r y 2 = h x} /\
            CARD {x,y | x IN ring_carrier r /\ y IN ring_carrier r /\
                        ring_pow r y 2 = h x}
            <= 2 * CARD(ring_carrier r)`,
  ("@binding:EC/misc.ml:14:4:FINITE_QUADRATIC_CURVE:0", {miz|!(r:(A)ring) h. (integral_domain r /\ FINITE (ring_carrier r)
==> FINITE
    {x,y | x IN ring_carrier r /\
           y IN ring_carrier r /\
           ring_pow r y 2 = h x} /\
    CARD
    {x,y | x IN ring_carrier r /\
           y IN ring_carrier r /\
           ring_pow r y 2 = h x} <=
    2 * CARD (ring_carrier r))
proof
  let r be (A)ring;
  let h be A->A;
  assume integral_domain r /\ FINITE (ring_carrier r) [hyp];
  exists t.
      {x,y | x IN ring_carrier r /\
             y IN ring_carrier r /\
             ring_pow r y 2 = h x} SUBSET
      t /\
      FINITE t /\
      CARD t <= CARD (ring_carrier r) * 2 [sufficient2]
  proof
    take UNIONS
    {{x,y | y | y IN ring_carrier r /\ ring_pow r y 2 = h x} | x | x IN
                                                                   ring_carrier
                                                                   r};
    thus {x,y | x IN ring_carrier r /\
           y IN ring_carrier r /\
           ring_pow r y 2 = h x} SUBSET
    UNIONS
    {{x,y | y | y IN ring_carrier r /\ ring_pow r y 2 = h x} | x | x IN
                                                                   ring_carrier
                                                                   r} by (REWRITE_TAC [UNIONS_GSPEC; SUBSET; FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN SET_TAC []), hyp;
    thus FINITE
    (UNIONS
    {{x,y | y | y IN ring_carrier r /\ ring_pow r y 2 = h x} | x | x IN
                                                                   ring_carrier
                                                                   r}) /\
    CARD
    (UNIONS
    {{x,y | y | y IN ring_carrier r /\ ring_pow r y 2 = h x} | x | x IN
                                                                   ring_carrier
                                                                   r}) <=
    CARD (ring_carrier r) * 2
    proof
      forall x.
          x IN ring_carrier r
          ==> FINITE {x,y | y | y IN ring_carrier r /\ ring_pow r y 2 = h x} /\
              CARD {x,y | y | y IN ring_carrier r /\ ring_pow r y 2 = h x} <=
              2 [sufficient4]
      proof
        let x be A;
        assume x IN ring_carrier r [hyp2];
        now [sufficient11]
          let a a' a'' be A;
          let t be A->bool;
          assume ~(a' = a'') [hyp3];
          assume ~(a = a') [hyp4];
          assume ~(a = a'') [hyp5];
          assume t = {a, a', a''} [hyp6];
          thus t SUBSET {y | y IN ring_carrier r /\ ring_pow r y 2 = h x} ==> false
          proof
            (forall x y.
                 x IN ring_carrier r /\ y IN ring_carrier r
                 ==> integral_domain r
                 ==> (ring_pow r x 2 = ring_pow r y 2 <=>
                      x = y \/ x = ring_neg r y))
            ==> ~(a IN {y | y IN ring_carrier r /\ ring_pow r y 2 = h x} /\
                  a' IN {y | y IN ring_carrier r /\ ring_pow r y 2 = h x} /\
                  a'' IN {y | y IN ring_carrier r /\ ring_pow r y 2 = h x}) [sufficient14] by (ASM_REWRITE_TAC [IN_ELIM_THM] THEN ASM METIS_TAC []), hyp, hyp2, hyp3, hyp4, hyp5;
            ~(a IN {y | y IN ring_carrier r /\ ring_pow r y 2 = h x} /\
              a' IN {y | y IN ring_carrier r /\ ring_pow r y 2 = h x} /\
              a'' IN {y | y IN ring_carrier r /\ ring_pow r y 2 = h x}) [sufficient13] by MP_TAC
              (INTEGRAL_DOMAIN_RULE
                 `!x y:A. integral_domain r
                ==> (ring_pow r x 2 = ring_pow r y 2 <=> x = y \/ x = ring_neg r y)`), hyp, hyp2, hyp3, hyp4, hyp5, sufficient14;
            {a, a', a''} SUBSET {y | y IN ring_carrier r /\ ring_pow r y 2 = h x}
            ==> false [sufficient12] by REWRITE_TAC [INSERT_SUBSET; EMPTY_SUBSET], sufficient13;
          qed by FIRST_X_ASSUM SUBST1_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient12;
        end;
        ~(exists t.
              t SUBSET {y | y IN ring_carrier r /\ ring_pow r y 2 = h x} /\
              (exists a a' a''.
                   ~(a' = a'') /\ ~(a = a') /\ ~(a = a'') /\ t = {a, a', a''})) [sufficient10] by DISCH_THEN (CHOOSE_THEN (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)), hyp, hyp2, sufficient11;
        ~(exists t.
              t SUBSET {y | y IN ring_carrier r /\ ring_pow r y 2 = h x} /\
              t HAS_SIZE 3) [sufficient9] by CONV_TAC (ONCE_DEPTH_CONV HAS_SIZE_CONV), hyp, hyp2, sufficient10;
        FINITE {y | y IN ring_carrier r /\ ring_pow r y 2 = h x} /\
        ~(exists t.
              t SUBSET {y | y IN ring_carrier r /\ ring_pow r y 2 = h x} /\
              t HAS_SIZE 3) [sufficient8] by ASM_SIMP_TAC [FINITE_RESTRICT], hyp, hyp2, sufficient9;
        FINITE {y | y IN ring_carrier r /\ ring_pow r y 2 = h x} /\
        ~(FINITE {y | y IN ring_carrier r /\ ring_pow r y 2 = h x}
          ==> ~(CARD {y | y IN ring_carrier r /\ ring_pow r y 2 = h x} <= 2)) [sufficient7] by REWRITE_TAC
          [ARITH_RULE `~(n <= 2) <=> 3 <= n`; CHOOSE_SUBSET_EQ], sufficient8;
        FINITE {y | y IN ring_carrier r /\ ring_pow r y 2 = h x} /\
        CARD {y | y IN ring_carrier r /\ ring_pow r y 2 = h x} <= 2 [sufficient6] by ONCE_REWRITE_TAC [TAUT `p /\ q <=> p /\ ~(p ==> ~q)`], sufficient7;
        FINITE
        (IMAGE (\y. x,y) {y | y IN ring_carrier r /\ ring_pow r y 2 = h x}) /\
        CARD
        (IMAGE (\y. x,y) {y | y IN ring_carrier r /\ ring_pow r y 2 = h x}) <=
        2 [sufficient5] by MATCH_MP_TAC FINITE_CARD_LE_IMAGE, sufficient6;
      qed by ONCE_REWRITE_TAC [SIMPLE_IMAGE_GEN], sufficient5;
      (forall x.
           x IN ring_carrier r
           ==> FINITE {x,y | y | y IN ring_carrier r /\ ring_pow r y 2 = h x} /\
               CARD {x,y | y | y IN ring_carrier r /\ ring_pow r y 2 = h x} <=
               2) /\
      FINITE (ring_carrier r) /\
      CARD (ring_carrier r) <= CARD (ring_carrier r) [sufficient3] by ASM_REWRITE_TAC [LE_REFL], hyp, sufficient4;
    qed by MATCH_MP_TAC FINITE_CARD_LE_UNIONS, sufficient3;
  end;
  FINITE
  {x,y | x IN ring_carrier r /\
         y IN ring_carrier r /\
         ring_pow r y 2 = h x} /\
  CARD
  {x,y | x IN ring_carrier r /\
         y IN ring_carrier r /\
         ring_pow r y 2 = h x} <=
  CARD (ring_carrier r) * 2 [sufficient] by MATCH_MP_TAC FINITE_CARD_LE_SUBSET, sufficient2;
qed by ONCE_REWRITE_TAC [MULT_SYM], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Try to dispose of ring characteristic side-conditions. This in general    *)
(* requires external factorization tools for "multifactor" on large numbers. *)
(* ------------------------------------------------------------------------- *)

let NOT_RING_CHAR_DIVIDES_TAC =
  let bops = list_mk_binop `( * ):num->num->num`
  and patcheck = can (term_match [] `~(ring_char r divides NUMERAL n)`) in
  W(fun (asl,w) ->
        if not (patcheck w) then failwith "NOT_RING_CHAR_DIVIDES_TAC" else
        let n = dest_numeral(rand(rand w)) in
        let ns = multifactor n in
        let ntm = bops(map mk_numeral ns) in
        SUBST1_TAC(SYM(NUM_REDUCE_CONV ntm))) THEN
  ASM_SIMP_TAC[RING_CHAR_DIVIDES_MUL];;

(* ------------------------------------------------------------------------- *)
(* Ad-hoc rewrites for equality versus divisibility of characteristic.       *)
(* ------------------------------------------------------------------------- *)

let FIELD_CHAR_NOT2 = Miz3_inline.prove
 (`!(f:A ring) P.
        field f /\ ~(ring_char f = 2) /\ P <=>
        field f /\ ~(ring_char f divides 2) /\ P`,
  ("@binding:EC/misc.ml:64:4:FIELD_CHAR_NOT2:0", {miz|!(f:(A)ring) P. (field f /\ ~(ring_char f = 2) /\ P <=>
field f /\ ~(ring_char f divides 2) /\ P) by MESON_TAC [RING_CHAR_DIVIDES_PRIME; PRIME_2];
|miz}));;

let FIELD_CHAR_NOT3 = Miz3_inline.prove
 (`!(f:A ring) P.
        field f /\ ~(ring_char f = 3) /\ P <=>
        field f /\ ~(ring_char f divides 3) /\ P`,
  ("@binding:EC/misc.ml:70:4:FIELD_CHAR_NOT3:0", {miz|!(f:(A)ring) P. (field f /\ ~(ring_char f = 3) /\ P <=>
field f /\ ~(ring_char f divides 3) /\ P) by MESON_TAC [RING_CHAR_DIVIDES_PRIME; PRIME_CONV `prime 3`];
|miz}));;

let FIELD_CHAR_NOT23 = Miz3_inline.prove
 (`!(f:A ring) P.
        field f /\ ~(ring_char f = 2) /\ ~(ring_char f = 3) /\ P <=>
        field f /\ ~(ring_char f divides 2) /\ ~(ring_char f divides 3) /\ P`,
  ("@binding:EC/misc.ml:76:4:FIELD_CHAR_NOT23:0", {miz|!(f:(A)ring) P. (field f /\ ~(ring_char f = 2) /\ ~(ring_char f = 3) /\ P <=>
field f /\ ~(ring_char f divides 2) /\ ~(ring_char f divides 3) /\ P) by MESON_TAC
  [RING_CHAR_DIVIDES_PRIME; PRIME_2; PRIME_CONV `prime 3`];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* An ad-hoc way of confirming the size of a group to be n when there is a   *)
(* crude bound of < 3 * n and we also know there are no points of order 2.   *)
(* ------------------------------------------------------------------------- *)

let CAUCHY_GROUP_THEOREM_2 = Miz3_inline.prove
 (`!G:A group.
        FINITE(group_carrier G) /\ EVEN(CARD(group_carrier G))
        ==> ?x. x IN group_carrier G /\ group_element_order G x = 2`,
  ("@binding:EC/misc.ml:87:4:CAUCHY_GROUP_THEOREM_2:0", {miz|!(G:(A)group). (FINITE (group_carrier G) /\ EVEN (CARD (group_carrier G))
==> (exists x. x IN group_carrier G /\ group_element_order G x = 2))
proof
  let G be (A)group;
  assume FINITE (group_carrier G) /\ EVEN (CARD (group_carrier G)) [hyp];
  FINITE (group_carrier G) /\ prime 2 /\ 2 divides CARD (group_carrier G) [sufficient] by ASM_REWRITE_TAC [PRIME_2; DIVIDES_2], hyp;
qed by MATCH_MP_TAC CAUCHY_GROUP_THEOREM, sufficient;
|miz}));;

let GROUP_ADHOC_ORDER_UNIQUE_LEMMA = Miz3_inline.prove
 (`!G (a:A) p.
      FINITE(group_carrier G) /\ CARD(group_carrier G) < 3 * p /\
      (!x. x IN group_carrier G /\ group_inv G x = x ==> x = group_id G) /\
      a IN group_carrier G /\ group_element_order G a = p
      ==> (group_carrier G) HAS_SIZE p`,
  ("@binding:EC/misc.ml:94:4:GROUP_ADHOC_ORDER_UNIQUE_LEMMA:0", {miz|!(G:(A)group) a p. (FINITE (group_carrier G) /\
CARD (group_carrier G) < 3 * p /\
(forall x.
     x IN group_carrier G /\ group_inv G x = x ==> x = group_id G) /\
a IN group_carrier G /\
group_element_order G a = p
==> group_carrier G HAS_SIZE p)
proof
  forall (G :(A)group) a p.
      FINITE (group_carrier (G :(A)group)) /\
      CARD (group_carrier (G :(A)group)) < 3 * p /\
      (forall x.
           x IN group_carrier (G :(A)group) /\
           group_inv (G :(A)group) x = x
           ==> x = group_id (G :(A)group)) /\
      a IN group_carrier (G :(A)group) /\
      group_element_order (G :(A)group) a = p
      ==> CARD (group_carrier (G :(A)group)) = p [sufficient]
  proof
    let G be (A)group;
    let a be A;
    let p be num;
    assume FINITE (group_carrier G) /\
    CARD (group_carrier G) < 3 * p /\
    (forall x.
         x IN group_carrier G /\ group_inv G x = x ==> x = group_id G) /\
    a IN group_carrier G /\
    group_element_order G a = p [hyp];
    now [sufficient4]
      let d be num;
      thus CARD (group_carrier G) = p * d ==> CARD (group_carrier G) = p
      proof
        cases;
        suppose d = 0 [case_hyp];
        qed by ASM_SIMP_TAC [CARD_EQ_0; MULT_CLAUSES; GROUP_CARRIER_NONEMPTY], hyp, case_hyp;
        suppose ~(d = 0) [case_hyp2];
          CARD (group_carrier G) = p * d ==> p * d = p [sufficient5]
          proof
            cases;
            suppose d = 1 [case_hyp3];
            qed by ASM_REWRITE_TAC [MULT_CLAUSES], hyp, case_hyp2, case_hyp3;
            suppose ~(d = 1) [case_hyp4];
              cases;
              suppose d = 2 [case_hyp5];
                CARD (group_carrier G) = p * 2 ==> p * 2 = p [sufficient6]
                proof
                  assume CARD (group_carrier G) = p * 2 [hyp2];
                  forall x.
                      x IN group_carrier G /\ group_element_order G x = 2 ==> p * 2 = p [sufficient8]
                  proof
                    let x be A;
                    now [sufficient9]
                      assume x IN group_carrier G [hyp3];
                      thus group_element_order G x = 2 ==> p * 2 = p by (ASM_SIMP_TAC [GROUP_ELEMENT_ORDER_EQ_2_ALT] THEN ASM_MESON_TAC []), hyp, case_hyp2, case_hyp4, case_hyp5, hyp2, hyp3;
                    end;
                  qed by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), hyp, case_hyp2, case_hyp4, case_hyp5, hyp2, sufficient9;
                  (FINITE (group_carrier G) /\ EVEN (CARD (group_carrier G))
                   ==> (exists x. x IN group_carrier G /\ group_element_order G x = 2))
                  ==> p * 2 = p [sufficient7] by ASM_REWRITE_TAC [EVEN_MULT; ARITH; LEFT_IMP_EXISTS_THM], hyp, case_hyp2, case_hyp4, case_hyp5, hyp2, sufficient8;
                qed by MP_TAC (ISPEC `G:A group` CAUCHY_GROUP_THEOREM_2), hyp, case_hyp2, case_hyp4, case_hyp5, hyp2, sufficient7;
              qed by ASM_REWRITE_TAC [], hyp, case_hyp2, case_hyp4, case_hyp5, sufficient6;
              suppose ~(d = 2) [case_hyp6];
                assume CARD (group_carrier G) = p * d [hyp4];
                3 * p <= d * p [sufficient13] by (ASM_REWRITE_TAC [LE_MULT_RCANCEL] THEN ASM_ARITH_TAC), hyp, case_hyp2, case_hyp4, case_hyp6, hyp4;
                3 * p <= p * d [sufficient12] by GEN_REWRITE_TAC RAND_CONV [MULT_SYM], hyp, case_hyp2, case_hyp4, case_hyp6, hyp4, sufficient13;
                ~(CARD (group_carrier G) < 3 * p) [sufficient11] by ASM_REWRITE_TAC [NOT_LT], hyp, case_hyp2, case_hyp4, case_hyp6, hyp4, sufficient12;
                CARD (group_carrier G) < 3 * p ==> p * d = p [sufficient10] by MATCH_MP_TAC (TAUT `~p ==> p ==> q`), sufficient11;
              qed by MATCH_MP_TAC, sufficient10, hyp;
            end;
          end;
        qed by ASM_SIMP_TAC [CARD_EQ_0; MULT_CLAUSES; GROUP_CARRIER_NONEMPTY], hyp, case_hyp2, sufficient5;
      end;
    end;
    forall x. CARD (group_carrier G) = p * x ==> CARD (group_carrier G) = p [sufficient3] by X_GEN_TAC `d:num`, hyp, sufficient4;
    (a IN group_carrier G /\ FINITE (group_carrier G)
     ==> group_element_order G a divides CARD (group_carrier G))
    ==> CARD (group_carrier G) = p [sufficient2] by ASM_REWRITE_TAC [divides; LEFT_IMP_EXISTS_THM], hyp, sufficient3;
  qed by MP_TAC
    (SPECL [`G:A group`; `a:A`]
       GROUP_ELEMENT_ORDER_DIVIDES_GROUP_ORDER), hyp, sufficient2;
qed by SIMP_TAC [HAS_SIZE], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Use some symmetry to ease algebraic reduction of associativity            *)
(* ------------------------------------------------------------------------- *)

let SYMMETRY_LEMMA = Miz3_inline.prove
 (`!P eq add.
     (!x y. P x /\ P y /\ eq x y ==> eq y x) /\
     (!x y. P x /\ P y ==> P(add x y)) /\
     (!x y. P x /\ P y ==> add x y = add y x) /\
     (!x y z. P x /\ P y /\ P z /\ (eq x y \/ eq (add x y) z)
              ==> add x (add y z) = add (add x y) z) /\
     (!x y z. P x /\ P y /\ P z /\
              ~(eq x y) /\ ~(eq y z) /\ ~(eq x z) /\
              ~(eq (add x y) z) /\ ~(eq (add y z) x)
              ==> add x (add y z) = add (add x y) z)
     ==> !x y z:A. P x /\ P y /\ P z ==> add x (add y z) = add (add x y) z`,
  ("@binding:EC/misc.ml:120:4:SYMMETRY_LEMMA:0", {miz|!(P:A->bool) eq add. ((forall x y. P x /\ P y /\ eq x y ==> eq y x) /\
(forall x y. P x /\ P y ==> P (add x y)) /\
(forall x y. P x /\ P y ==> add x y = add y x) /\
(forall x y z.
     P x /\ P y /\ P z /\ (eq x y \/ eq (add x y) z)
     ==> add x (add y z) = add (add x y) z) /\
(forall x y z.
     P x /\
     P y /\
     P z /\
     ~eq x y /\
     ~eq y z /\
     ~eq x z /\
     ~eq (add x y) z /\
     ~eq (add y z) x
     ==> add x (add y z) = add (add x y) z)
==> (forall x y z.
         P x /\ P y /\ P z ==> add x (add y z) = add (add x y) z))
proof
  let P be A->bool;
  let eq be A->A->bool;
  let add be A->A->A;
  assume (forall x y. P x /\ P y /\ eq x y ==> eq y x) /\
  (forall x y. P x /\ P y ==> P (add x y)) /\
  (forall x y. P x /\ P y ==> add x y = add y x) /\
  (forall x y z.
       P x /\ P y /\ P z /\ (eq x y \/ eq (add x y) z)
       ==> add x (add y z) = add (add x y) z) /\
  (forall x y z.
       P x /\
       P y /\
       P z /\
       ~eq x y /\
       ~eq y z /\
       ~eq x z /\
       ~eq (add x y) z /\
       ~eq (add y z) x
       ==> add x (add y z) = add (add x y) z) [hyp];
  let x y z be A;
  assume P x /\ P y /\ P z [hyp2];
  cases;
  suppose eq x y [case_hyp];
  qed by ASM_SIMP_TAC [], hyp, hyp2, case_hyp;
  suppose ~eq x y [case_hyp2];
    add x (add y z) = add z (add x y) [sufficient]
    proof
      cases;
      suppose eq y z [case_hyp3];
      qed by ASM_MESON_TAC [], hyp, hyp2, case_hyp2, case_hyp3;
      suppose ~eq y z [case_hyp4];
        cases;
        suppose eq x z [case_hyp5];
        qed by ASM_MESON_TAC [], hyp, hyp2, case_hyp2, case_hyp4, case_hyp5;
        suppose ~eq x z [case_hyp6];
          cases;
          suppose eq (add x y) z [case_hyp7];
          qed by ASM_MESON_TAC [], hyp, hyp2, case_hyp2, case_hyp4, case_hyp6, case_hyp7;
          suppose ~eq (add x y) z [case_hyp8];
            cases;
            suppose eq (add y z) x [case_hyp9];
            qed by ASM_MESON_TAC [], hyp, hyp2, case_hyp2, case_hyp4, case_hyp6, case_hyp8, case_hyp9;
            suppose ~eq (add y z) x [case_hyp10];
            qed by ASM_MESON_TAC [], hyp, hyp2, case_hyp2, case_hyp4, case_hyp6, case_hyp8, case_hyp10;
          end;
        end;
      end;
    end;
  qed by ASM_SIMP_TAC [], hyp, hyp2, case_hyp2, sufficient;
end;
|miz}));;

let ASSOCIATIVITY_LEMMA = Miz3_inline.prove
(`!P add neg (id:A).
        P id /\
        (!x. P x ==> P(neg x)) /\
        (!x y. P x /\ P y ==> P(add x y)) /\
        (!x. P x ==> add id x = x) /\
        (!x. P x ==> add (neg x) x = id) /\
        (!x y. P x /\ P y ==> add x y = add y x) /\
        (!x. P x ==> neg(neg x) = x) /\
        (!x y. P x /\ P y ==> neg(add x y) = add (neg x) (neg y)) /\
        (!x y. P x /\ P y ==> add x (add x y) = add (add x x) y) /\
        (!x y. P x /\ P y ==> add (neg x) (add x y) = y) /\
        (!x y z u v.
            P x /\ P y /\ P z /\ P u /\ P v
            ==> ~(x = id) /\ ~(y = id) /\ ~(z = id) /\
                ~(u = id) /\ ~(v = id) /\
                ~(y = x \/ y = neg x) /\
                ~(z = y \/ z = neg y) /\
                ~(z = x \/ z = neg x) /\
                ~(z = u \/ z = neg u) /\
                ~(x = v \/ x = neg v)
                ==> add x y = u /\ add y z = v
                    ==> add x v = add u z)
     ==> !x y z. P x /\ P y /\ P z ==> add x (add y z) = add (add x y) z`,
  ("@binding:EC/misc.ml:143:4:ASSOCIATIVITY_LEMMA:0", {miz|!(P:A->bool) (add:A->A->A) (neg:A->A) (id:A).
    (P:A->bool) (id:A) /\
    (!(x:A). (P:A->bool) (x:A) ==> (P:A->bool) ((neg:A->A) (x:A))) /\
    (!(x:A) (y:A).
         (P:A->bool) (x:A) /\ (P:A->bool) (y:A)
         ==> (P:A->bool) ((add:A->A->A) (x:A) (y:A))) /\
    (!(x:A). (P:A->bool) (x:A) ==> (add:A->A->A) (id:A) (x:A) = (x:A)) /\
    (!(x:A).
         (P:A->bool) (x:A)
         ==> (add:A->A->A) ((neg:A->A) (x:A)) (x:A) = (id:A)) /\
    (!(x:A) (y:A).
         (P:A->bool) (x:A) /\ (P:A->bool) (y:A)
         ==> (add:A->A->A) (x:A) (y:A) = (add:A->A->A) (y:A) (x:A)) /\
    (!(x:A).
         (P:A->bool) (x:A) ==> (neg:A->A) ((neg:A->A) (x:A)) = (x:A)) /\
    (!(x:A) (y:A).
         (P:A->bool) (x:A) /\ (P:A->bool) (y:A)
         ==> (neg:A->A) ((add:A->A->A) (x:A) (y:A)) =
             (add:A->A->A) ((neg:A->A) (x:A)) ((neg:A->A) (y:A))) /\
    (!(x:A) (y:A).
         (P:A->bool) (x:A) /\ (P:A->bool) (y:A)
         ==> (add:A->A->A) (x:A) ((add:A->A->A) (x:A) (y:A)) =
             (add:A->A->A) ((add:A->A->A) (x:A) (x:A)) (y:A)) /\
    (!(x:A) (y:A).
         (P:A->bool) (x:A) /\ (P:A->bool) (y:A)
         ==> (add:A->A->A) ((neg:A->A) (x:A))
             ((add:A->A->A) (x:A) (y:A)) =
             (y:A)) /\
    (!(x:A) (y:A) (z:A) (u:A) (v:A).
         (P:A->bool) (x:A) /\
         (P:A->bool) (y:A) /\
         (P:A->bool) (z:A) /\
         (P:A->bool) (u:A) /\
         (P:A->bool) (v:A)
         ==> ~((x:A) = (id:A)) /\
             ~((y:A) = (id:A)) /\
             ~((z:A) = (id:A)) /\
             ~((u:A) = (id:A)) /\
             ~((v:A) = (id:A)) /\
             ~((y:A) = (x:A) \/ (y:A) = (neg:A->A) (x:A)) /\
             ~((z:A) = (y:A) \/ (z:A) = (neg:A->A) (y:A)) /\
             ~((z:A) = (x:A) \/ (z:A) = (neg:A->A) (x:A)) /\
             ~((z:A) = (u:A) \/ (z:A) = (neg:A->A) (u:A)) /\
             ~((x:A) = (v:A) \/ (x:A) = (neg:A->A) (v:A))
         ==> (add:A->A->A) (x:A) (y:A) = (u:A) /\
             (add:A->A->A) (y:A) (z:A) = (v:A)
         ==> (add:A->A->A) (x:A) (v:A) = (add:A->A->A) (u:A) (z:A))
    ==> (!(x:A) (y:A) (z:A).
             (P:A->bool) (x:A) /\
             (P:A->bool) (y:A) /\
             (P:A->bool) (z:A)
             ==> (add:A->A->A) (x:A) ((add:A->A->A) (y:A) (z:A)) =
                 (add:A->A->A) ((add:A->A->A) (x:A) (y:A)) (z:A)) [1]
proof
  !(id:A) (neg:A->A) (P:A->bool) (add:A->A->A).
      (P:A->bool) (id:A) /\
      (!(x:A). (P:A->bool) (x:A) ==> (P:A->bool) ((neg:A->A) (x:A))) /\
      (!(x:A) (y:A).
           (P:A->bool) (x:A) /\ (P:A->bool) (y:A)
           ==> (P:A->bool) ((add:A->A->A) (x:A) (y:A))) /\
      (!(x:A).
           (P:A->bool) (x:A) ==> (add:A->A->A) (id:A) (x:A) = (x:A)) /\
      (!(x:A).
           (P:A->bool) (x:A)
           ==> (add:A->A->A) ((neg:A->A) (x:A)) (x:A) = (id:A)) /\
      (!(x:A) (y:A).
           (P:A->bool) (x:A) /\ (P:A->bool) (y:A)
           ==> (add:A->A->A) (x:A) (y:A) = (add:A->A->A) (y:A) (x:A)) /\
      (!(x:A).
           (P:A->bool) (x:A) ==> (neg:A->A) ((neg:A->A) (x:A)) = (x:A)) /\
      (!(x:A) (y:A).
           (P:A->bool) (x:A) /\ (P:A->bool) (y:A)
           ==> (neg:A->A) ((add:A->A->A) (x:A) (y:A)) =
               (add:A->A->A) ((neg:A->A) (x:A)) ((neg:A->A) (y:A))) /\
      (!(x:A) (y:A).
           (P:A->bool) (x:A) /\ (P:A->bool) (y:A)
           ==> (add:A->A->A) (x:A) ((add:A->A->A) (x:A) (y:A)) =
               (add:A->A->A) ((add:A->A->A) (x:A) (x:A)) (y:A)) /\
      (!(x:A) (y:A).
           (P:A->bool) (x:A) /\ (P:A->bool) (y:A)
           ==> (add:A->A->A) ((neg:A->A) (x:A))
               ((add:A->A->A) (x:A) (y:A)) =
               (y:A)) /\
      (!(x:A) (y:A) (z:A).
           ((P:A->bool) (x:A) /\
            (P:A->bool) (y:A) /\
            (P:A->bool) (z:A) /\
            (P:A->bool) ((add:A->A->A) (x:A) (y:A)) /\
            (P:A->bool) ((add:A->A->A) (y:A) (z:A))) /\
           ~((x:A) = (id:A)) /\
           ~((y:A) = (id:A)) /\
           ~((z:A) = (id:A)) /\
           ~((add:A->A->A) (x:A) (y:A) = (id:A)) /\
           ~((add:A->A->A) (y:A) (z:A) = (id:A)) /\
           ~((y:A) = (x:A) \/ (y:A) = (neg:A->A) (x:A)) /\
           ~((z:A) = (y:A) \/ (z:A) = (neg:A->A) (y:A)) /\
           ~((z:A) = (x:A) \/ (z:A) = (neg:A->A) (x:A)) /\
           ~((z:A) = (add:A->A->A) (x:A) (y:A) \/
             (z:A) = (neg:A->A) ((add:A->A->A) (x:A) (y:A))) /\
           ~((x:A) = (add:A->A->A) (y:A) (z:A) \/
             (x:A) = (neg:A->A) ((add:A->A->A) (y:A) (z:A)))
           ==> (add:A->A->A) (x:A) ((add:A->A->A) (y:A) (z:A)) =
               (add:A->A->A) ((add:A->A->A) (x:A) (y:A)) (z:A))
      ==> (!(x:A) (y:A) (z:A).
               (P:A->bool) (x:A) /\
               (P:A->bool) (y:A) /\
               (P:A->bool) (z:A)
               ==> (add:A->A->A) (x:A) ((add:A->A->A) (y:A) (z:A)) =
                   (add:A->A->A) ((add:A->A->A) (x:A) (y:A)) (z:A)) [2]
  proof
    let id be A;
    let neg be A->A;
    let P be A->bool;
    let add be A->A->A;
    (!(x:A) (y:A) (z:A).
    ((P:A->bool) (x:A) /\
    (P:A->bool) (y:A) /\
    (P:A->bool) (z:A) /\
    (P:A->bool) ((add:A->A->A) (x:A) (y:A)) /\
    (P:A->bool) ((add:A->A->A) (y:A) (z:A))) /\
    ~((x:A) = (id:A)) /\
    ~((y:A) = (id:A)) /\
    ~((z:A) = (id:A)) /\
    ~((add:A->A->A) (x:A) (y:A) = (id:A)) /\
    ~((add:A->A->A) (y:A) (z:A) = (id:A)) /\
    ~((y:A) = (x:A) \/ (y:A) = (neg:A->A) (x:A)) /\
    ~((z:A) = (y:A) \/ (z:A) = (neg:A->A) (y:A)) /\
    ~((z:A) = (x:A) \/ (z:A) = (neg:A->A) (x:A)) /\
    ~((z:A) = (add:A->A->A) (x:A) (y:A) \/
    (z:A) = (neg:A->A) ((add:A->A->A) (x:A) (y:A))) /\
    ~((x:A) = (add:A->A->A) (y:A) (z:A) \/
    (x:A) = (neg:A->A) ((add:A->A->A) (y:A) (z:A)))
    ==> (add:A->A->A) (x:A) ((add:A->A->A) (y:A) (z:A)) =
    (add:A->A->A) ((add:A->A->A) (x:A) (y:A)) (z:A))
    ==> (!(x:A) (y:A).
    (P:A->bool) (x:A) /\ (P:A->bool) (y:A)
    ==> (add:A->A->A) ((neg:A->A) (x:A)) ((add:A->A->A) (x:A) (y:A)) =
       (y:A))
    ==> (!(x:A) (y:A).
    (P:A->bool) (x:A) /\ (P:A->bool) (y:A)
    ==> (add:A->A->A) (x:A) ((add:A->A->A) (x:A) (y:A)) =
       (add:A->A->A) ((add:A->A->A) (x:A) (x:A)) (y:A))
    ==> (!(x:A) (y:A).
    (P:A->bool) (x:A) /\ (P:A->bool) (y:A)
    ==> (neg:A->A) ((add:A->A->A) (x:A) (y:A)) =
       (add:A->A->A) ((neg:A->A) (x:A)) ((neg:A->A) (y:A)))
    ==> (!(x:A). (P:A->bool) (x:A) ==> (neg:A->A) ((neg:A->A) (x:A)) = (x:A))
    ==> (!(x:A) (y:A).
    (P:A->bool) (x:A) /\ (P:A->bool) (y:A)
    ==> (add:A->A->A) (x:A) (y:A) = (add:A->A->A) (y:A) (x:A))
    ==> (!(x:A).
    (P:A->bool) (x:A)
    ==> (add:A->A->A) ((neg:A->A) (x:A)) (x:A) = (id:A))
    ==> (!(x:A). (P:A->bool) (x:A) ==> (add:A->A->A) (id:A) (x:A) = (x:A))
    ==> (!(x:A) (y:A).
    (P:A->bool) (x:A) /\ (P:A->bool) (y:A)
    ==> (P:A->bool) ((add:A->A->A) (x:A) (y:A)))
    ==> (!(x:A). (P:A->bool) (x:A) ==> (P:A->bool) ((neg:A->A) (x:A)))
    ==> (P:A->bool) (id:A)
    ==> (!(x:A) (y:A) (z:A).
    (P:A->bool) (x:A) /\ (P:A->bool) (y:A) /\ (P:A->bool) (z:A)
    ==> (add:A->A->A) (x:A) ((add:A->A->A) (y:A) (z:A)) =
       (add:A->A->A) ((add:A->A->A) (x:A) (y:A)) (z:A)) [3]
    proof
      assume !(x:A) (y:A) (z:A).
                 ((P:A->bool) (x:A) /\
                  (P:A->bool) (y:A) /\
                  (P:A->bool) (z:A) /\
                  (P:A->bool) ((add:A->A->A) (x:A) (y:A)) /\
                  (P:A->bool) ((add:A->A->A) (y:A) (z:A))) /\
                 ~((x:A) = (id:A)) /\
                 ~((y:A) = (id:A)) /\
                 ~((z:A) = (id:A)) /\
                 ~((add:A->A->A) (x:A) (y:A) = (id:A)) /\
                 ~((add:A->A->A) (y:A) (z:A) = (id:A)) /\
                 ~((y:A) = (x:A) \/ (y:A) = (neg:A->A) (x:A)) /\
                 ~((z:A) = (y:A) \/ (z:A) = (neg:A->A) (y:A)) /\
                 ~((z:A) = (x:A) \/ (z:A) = (neg:A->A) (x:A)) /\
                 ~((z:A) = (add:A->A->A) (x:A) (y:A) \/
                   (z:A) = (neg:A->A) ((add:A->A->A) (x:A) (y:A))) /\
                 ~((x:A) = (add:A->A->A) (y:A) (z:A) \/
                   (x:A) = (neg:A->A) ((add:A->A->A) (y:A) (z:A)))
                 ==> (add:A->A->A) (x:A) ((add:A->A->A) (y:A) (z:A)) =
                     (add:A->A->A) ((add:A->A->A) (x:A) (y:A)) (z:A) [4];
      assume !(x:A) (y:A).
                 (P:A->bool) (x:A) /\ (P:A->bool) (y:A)
                 ==> (add:A->A->A) ((neg:A->A) (x:A))
                     ((add:A->A->A) (x:A) (y:A)) =
                     (y:A) [5];
      assume !(x:A) (y:A).
                 (P:A->bool) (x:A) /\ (P:A->bool) (y:A)
                 ==> (add:A->A->A) (x:A) ((add:A->A->A) (x:A) (y:A)) =
                     (add:A->A->A) ((add:A->A->A) (x:A) (x:A)) (y:A) [6];
      assume !(x:A) (y:A).
                 (P:A->bool) (x:A) /\ (P:A->bool) (y:A)
                 ==> (neg:A->A) ((add:A->A->A) (x:A) (y:A)) =
                     (add:A->A->A) ((neg:A->A) (x:A))
                     ((neg:A->A) (y:A)) [7];
      assume !(x:A).
                 (P:A->bool) (x:A)
                 ==> (neg:A->A) ((neg:A->A) (x:A)) = (x:A) [8];
      assume !(x:A) (y:A).
                 (P:A->bool) (x:A) /\ (P:A->bool) (y:A)
                 ==> (add:A->A->A) (x:A) (y:A) =
                     (add:A->A->A) (y:A) (x:A) [9];
      assume !(x:A).
                 (P:A->bool) (x:A)
                 ==> (add:A->A->A) ((neg:A->A) (x:A)) (x:A) = (id:A) [10];
      assume !(x:A).
                 (P:A->bool) (x:A)
                 ==> (add:A->A->A) (id:A) (x:A) = (x:A) [11];
      assume !(x:A) (y:A).
                 (P:A->bool) (x:A) /\ (P:A->bool) (y:A)
                 ==> (P:A->bool) ((add:A->A->A) (x:A) (y:A)) [12];
      assume !(x:A).
                 (P:A->bool) (x:A) ==> (P:A->bool) ((neg:A->A) (x:A)) [13];
      assume (P:A->bool) (id:A) [14];
      !(x:A) (y:A).
          (P:A->bool) (x:A) /\
          (P:A->bool) (y:A) /\
          ((y:A) = (x:A) \/ (y:A) = (neg:A->A) (x:A))
          ==> (x:A) = (y:A) \/ (x:A) = (neg:A->A) (y:A) [15]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),14,13,12,11,10,9,8,7,6,5,4;
      !(x:A) (y:A) (z:A).
          (y:A) = (x:A)
          ==> (P:A->bool) (z:A)
          ==> (P:A->bool) (y:A)
          ==> (P:A->bool) (x:A)
          ==> (add:A->A->A) (x:A) ((add:A->A->A) (y:A) (z:A)) =
              (add:A->A->A) ((add:A->A->A) (x:A) (y:A)) (z:A) [16]
      proof
        let x y z be A;
        assume (y:A) = (x:A) [17];
        assume (P:A->bool) (z:A) [18];
        assume (P:A->bool) (y:A) [19];
        assume (P:A->bool) (x:A) [20];
        (add:A->A->A) (x:A) ((add:A->A->A) (x:A) (z:A)) =
        (add:A->A->A) ((add:A->A->A) (x:A) (x:A)) (z:A) [21]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),14,13,12,11,10,9,8,7,6,5,4,20,20,18;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM SUBST_ALL_TAC),14,13,12,11,10,9,8,7,6,5,4,20,19,18,17,21;
      !(x:A) (y:A) (z:A).
          (y:A) = (neg:A->A) (x:A)
          ==> (P:A->bool) (z:A)
          ==> (P:A->bool) (y:A)
          ==> (P:A->bool) (x:A)
          ==> (add:A->A->A) (x:A) ((add:A->A->A) (y:A) (z:A)) =
              (add:A->A->A) ((add:A->A->A) (x:A) (y:A)) (z:A) [22]
      proof
        let x y z be A;
        assume (y:A) = (neg:A->A) (x:A) [23];
        assume (P:A->bool) (z:A) [24];
        assume (P:A->bool) (y:A) [25];
        assume (P:A->bool) (x:A) [26];
        (P:A->bool) (z:A)
        ==> (P:A->bool) ((neg:A->A) (x:A))
        ==> (add:A->A->A) (x:A)
            ((add:A->A->A) ((neg:A->A) (x:A)) (z:A)) =
            (add:A->A->A) ((add:A->A->A) (x:A) ((neg:A->A) (x:A)))
            (z:A) [27]
        proof
          assume (P:A->bool) (z:A) [28];
          assume (P:A->bool) ((neg:A->A) (x:A)) [29];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),14,13,12,11,10,9,8,7,6,5,4,26,29,28;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM SUBST_ALL_TAC),14,13,12,11,10,9,8,7,6,5,4,26,25,24,23,27;
      !(x:A) (y:A) (z:A).
          (z:A) = (add:A->A->A) (x:A) (y:A)
          ==> (P:A->bool) (z:A)
          ==> (P:A->bool) (y:A)
          ==> (P:A->bool) (x:A)
          ==> (add:A->A->A) (x:A) ((add:A->A->A) (y:A) (z:A)) =
              (add:A->A->A) ((add:A->A->A) (x:A) (y:A)) (z:A) [30]
      proof
        let x y z be A;
        assume (z:A) = (add:A->A->A) (x:A) (y:A) [31];
        assume (P:A->bool) (z:A) [32];
        assume (P:A->bool) (y:A) [33];
        assume (P:A->bool) (x:A) [34];
        (P:A->bool) ((add:A->A->A) (x:A) (y:A))
        ==> (add:A->A->A) (x:A)
            ((add:A->A->A) (y:A) ((add:A->A->A) (x:A) (y:A))) =
            (add:A->A->A) ((add:A->A->A) (x:A) (y:A))
            ((add:A->A->A) (x:A) (y:A)) [35]
        proof
          assume (P:A->bool) ((add:A->A->A) (x:A) (y:A)) [36];
          (add:A->A->A) (y:A) ((add:A->A->A) (x:A) (y:A)) =
          (add:A->A->A)
          ((add:A->A->A) ((neg:A->A) (x:A))
          ((add:A->A->A) (x:A) (y:A)))
          ((add:A->A->A) (x:A) (y:A)) [37]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC []),14,13,12,11,10,9,8,7,6,5,4,34,33,36;
          !(x:A) (y:A).
              (P:A->bool) (x:A) /\ (P:A->bool) (y:A)
              ==> (add:A->A->A) (y:A) ((add:A->A->A) (x:A) (x:A)) =
                  (add:A->A->A) ((add:A->A->A) (y:A) (x:A)) (x:A) [38]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),14,13,12,11,10,9,8,7,6,5,4,34,33,36;
          (add:A->A->A)
          ((add:A->A->A) ((neg:A->A) (x:A))
          ((add:A->A->A) (x:A) (y:A)))
          ((add:A->A->A) (x:A) (y:A)) =
          (add:A->A->A) ((neg:A->A) (x:A))
          ((add:A->A->A) ((add:A->A->A) (x:A) (y:A))
          ((add:A->A->A) (x:A) (y:A))) [39] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN
  (parse_term "!x y:A. P x /\\ P y ==> add y (add x x) = add (add y x) x")
  (fun th -> ASM_SIMP_TAC [th])),14,13,12,11,10,9,8,7,6,5,4,34,33,36,38;
          (add:A->A->A) (y:A) ((add:A->A->A) (x:A) (y:A)) =
          (add:A->A->A)
          ((add:A->A->A) ((neg:A->A) (x:A))
          ((add:A->A->A) (x:A) (y:A)))
          ((add:A->A->A) (x:A) (y:A)) /\
          (add:A->A->A)
          ((add:A->A->A) ((neg:A->A) (x:A))
          ((add:A->A->A) (x:A) (y:A)))
          ((add:A->A->A) (x:A) (y:A)) =
          (add:A->A->A) ((neg:A->A) (x:A))
          ((add:A->A->A) ((add:A->A->A) (x:A) (y:A))
          ((add:A->A->A) (x:A) (y:A))) [40]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),14,13,12,11,10,9,8,7,6,5,4,34,33,36,37,39;
          (add:A->A->A) (y:A) ((add:A->A->A) (x:A) (y:A)) =
          (add:A->A->A) ((neg:A->A) (x:A))
          ((add:A->A->A) ((add:A->A->A) (x:A) (y:A))
          ((add:A->A->A) (x:A) (y:A))) [41]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC EQ_TRANS (parse_term "add (add (neg x) (add x y)) (add x y):A")),14,13,12,11,10,9,8,7,6,5,4,34,33,36,40;
          (add:A->A->A) (x:A)
          ((add:A->A->A) (y:A) ((add:A->A->A) (x:A) (y:A))) =
          (add:A->A->A) (x:A)
          ((add:A->A->A) ((neg:A->A) (x:A))
          ((add:A->A->A) ((add:A->A->A) (x:A) (y:A))
          ((add:A->A->A) (x:A) (y:A)))) [42]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),14,13,12,11,10,9,8,7,6,5,4,34,33,36,41;
          (add:A->A->A) (x:A)
          ((add:A->A->A) ((neg:A->A) (x:A))
          ((add:A->A->A) ((add:A->A->A) (x:A) (y:A))
          ((add:A->A->A) (x:A) (y:A)))) =
          (add:A->A->A) ((add:A->A->A) (x:A) (y:A))
          ((add:A->A->A) (x:A) (y:A)) [43]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),14,13,12,11,10,9,8,7,6,5,4,34,33,36;
          (add:A->A->A) (x:A)
          ((add:A->A->A) (y:A) ((add:A->A->A) (x:A) (y:A))) =
          (add:A->A->A) (x:A)
          ((add:A->A->A) ((neg:A->A) (x:A))
          ((add:A->A->A) ((add:A->A->A) (x:A) (y:A))
          ((add:A->A->A) (x:A) (y:A)))) /\
          (add:A->A->A) (x:A)
          ((add:A->A->A) ((neg:A->A) (x:A))
          ((add:A->A->A) ((add:A->A->A) (x:A) (y:A))
          ((add:A->A->A) (x:A) (y:A)))) =
          (add:A->A->A) ((add:A->A->A) (x:A) (y:A))
          ((add:A->A->A) (x:A) (y:A)) [44]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),14,13,12,11,10,9,8,7,6,5,4,34,33,36,42,43;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC EQ_TRANS
  (parse_term "add (x:A) (add (neg x) (add (add x y) (add x y)))")),14,13,12,11,10,9,8,7,6,5,4,34,33,36,44;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM SUBST_ALL_TAC),14,13,12,11,10,9,8,7,6,5,4,34,33,32,31,35;
      !(x:A) (y:A) (z:A).
          (z:A) = (neg:A->A) ((add:A->A->A) (x:A) (y:A))
          ==> (P:A->bool) (z:A)
          ==> (P:A->bool) (y:A)
          ==> (P:A->bool) (x:A)
          ==> (add:A->A->A) (x:A) ((add:A->A->A) (y:A) (z:A)) =
              (add:A->A->A) ((add:A->A->A) (x:A) (y:A)) (z:A) [45]
      proof
        let x y z be A;
        assume (z:A) = (neg:A->A) ((add:A->A->A) (x:A) (y:A)) [46];
        assume (P:A->bool) (z:A) [47];
        assume (P:A->bool) (y:A) [48];
        assume (P:A->bool) (x:A) [49];
        (P:A->bool) ((neg:A->A) ((add:A->A->A) (x:A) (y:A)))
        ==> (add:A->A->A) (x:A)
            ((add:A->A->A) (y:A)
            ((neg:A->A) ((add:A->A->A) (x:A) (y:A)))) =
            (add:A->A->A) ((add:A->A->A) (x:A) (y:A))
            ((neg:A->A) ((add:A->A->A) (x:A) (y:A))) [50]
        proof
          assume (P:A->bool) ((neg:A->A) ((add:A->A->A) (x:A) (y:A))) [51];
          (add:A->A->A) (y:A)
          ((add:A->A->A) ((neg:A->A) (x:A)) ((neg:A->A) (y:A))) =
          (neg:A->A) (x:A) [52]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),14,13,12,11,10,9,8,7,6,5,4,49,48,51;
          (add:A->A->A) (y:A) ((neg:A->A) ((add:A->A->A) (x:A) (y:A))) =
          (neg:A->A) (x:A) [53]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),14,13,12,11,10,9,8,7,6,5,4,49,48,51,52;
          (add:A->A->A) (x:A)
          ((add:A->A->A) (y:A)
          ((neg:A->A) ((add:A->A->A) (x:A) (y:A)))) =
          (add:A->A->A) (x:A) ((neg:A->A) (x:A)) [54]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),14,13,12,11,10,9,8,7,6,5,4,49,48,51,53;
          (add:A->A->A) (x:A) ((neg:A->A) (x:A)) = (id:A) [55]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),14,13,12,11,10,9,8,7,6,5,4,49,48,51;
          (add:A->A->A) (x:A)
          ((add:A->A->A) (y:A)
          ((neg:A->A) ((add:A->A->A) (x:A) (y:A)))) =
          (add:A->A->A) (x:A) ((neg:A->A) (x:A)) /\
          (add:A->A->A) (x:A) ((neg:A->A) (x:A)) = (id:A) [56]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),14,13,12,11,10,9,8,7,6,5,4,49,48,51,54,55;
          (add:A->A->A) (x:A)
          ((add:A->A->A) (y:A)
          ((neg:A->A) ((add:A->A->A) (x:A) (y:A)))) =
          (id:A) [57]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC EQ_TRANS (parse_term "(add:A->A->A) x (neg x)")),14,13,12,11,10,9,8,7,6,5,4,49,48,51,56;
          (id:A) =
          (add:A->A->A) ((add:A->A->A) (x:A) (y:A))
          ((neg:A->A) ((add:A->A->A) (x:A) (y:A))) [58]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),14,13,12,11,10,9,8,7,6,5,4,49,48,51;
          (add:A->A->A) (x:A)
          ((add:A->A->A) (y:A)
          ((neg:A->A) ((add:A->A->A) (x:A) (y:A)))) =
          (id:A) /\
          (id:A) =
          (add:A->A->A) ((add:A->A->A) (x:A) (y:A))
          ((neg:A->A) ((add:A->A->A) (x:A) (y:A))) [59]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),14,13,12,11,10,9,8,7,6,5,4,49,48,51,57,58;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC EQ_TRANS (parse_term "id:A")),14,13,12,11,10,9,8,7,6,5,4,49,48,51,59;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM SUBST_ALL_TAC),14,13,12,11,10,9,8,7,6,5,4,49,48,47,46,50;
      !(x:A) (y:A) (z:A).
          (P:A->bool) (x:A) /\
          (P:A->bool) (y:A) /\
          (P:A->bool) (z:A) /\
          (((y:A) = (x:A) \/ (y:A) = (neg:A->A) (x:A)) \/
           (z:A) = (add:A->A->A) (x:A) (y:A) \/
           (z:A) = (neg:A->A) ((add:A->A->A) (x:A) (y:A)))
          ==> (add:A->A->A) (x:A) ((add:A->A->A) (y:A) (z:A)) =
              (add:A->A->A) ((add:A->A->A) (x:A) (y:A)) (z:A) [60]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 4 (REPEAT STRIP_TAC),14,13,12,11,10,9,8,7,6,5,4,16,22,30,45;
      !(x:A) (y:A) (z:A).
          (P:A->bool) (x:A) /\
          (P:A->bool) (y:A) /\
          (P:A->bool) (z:A) /\
          ~((y:A) = (x:A) \/ (y:A) = (neg:A->A) (x:A)) /\
          ~((z:A) = (y:A) \/ (z:A) = (neg:A->A) (y:A)) /\
          ~((z:A) = (x:A) \/ (z:A) = (neg:A->A) (x:A)) /\
          ~((z:A) = (add:A->A->A) (x:A) (y:A) \/
            (z:A) = (neg:A->A) ((add:A->A->A) (x:A) (y:A))) /\
          ~((x:A) = (add:A->A->A) (y:A) (z:A) \/
            (x:A) = (neg:A->A) ((add:A->A->A) (y:A) (z:A)))
          ==> (add:A->A->A) (x:A) ((add:A->A->A) (y:A) (z:A)) =
              (add:A->A->A) ((add:A->A->A) (x:A) (y:A)) (z:A) [61]
      proof
        let x y z be A;
        ~((x:A) = (add:A->A->A) (y:A) (z:A) \/
          (x:A) = (neg:A->A) ((add:A->A->A) (y:A) (z:A)))
        ==> ~((z:A) = (add:A->A->A) (x:A) (y:A) \/
              (z:A) = (neg:A->A) ((add:A->A->A) (x:A) (y:A)))
        ==> ~((z:A) = (x:A) \/ (z:A) = (neg:A->A) (x:A))
        ==> ~((z:A) = (y:A) \/ (z:A) = (neg:A->A) (y:A))
        ==> ~((y:A) = (x:A) \/ (y:A) = (neg:A->A) (x:A))
        ==> (P:A->bool) (z:A)
        ==> (P:A->bool) (y:A)
        ==> (P:A->bool) (x:A)
        ==> (add:A->A->A) (x:A) ((add:A->A->A) (y:A) (z:A)) =
            (add:A->A->A) ((add:A->A->A) (x:A) (y:A)) (z:A) [62]
        proof
          assume ~((x:A) = (add:A->A->A) (y:A) (z:A) \/
                   (x:A) = (neg:A->A) ((add:A->A->A) (y:A) (z:A))) [63];
          assume ~((z:A) = (add:A->A->A) (x:A) (y:A) \/
                   (z:A) = (neg:A->A) ((add:A->A->A) (x:A) (y:A))) [64];
          assume ~((z:A) = (x:A) \/ (z:A) = (neg:A->A) (x:A)) [65];
          assume ~((z:A) = (y:A) \/ (z:A) = (neg:A->A) (y:A)) [66];
          assume ~((y:A) = (x:A) \/ (y:A) = (neg:A->A) (x:A)) [67];
          assume (P:A->bool) (z:A) [68];
          assume (P:A->bool) (y:A) [69];
          assume (P:A->bool) (x:A) [70];
          (x:A) = (id:A)
          ==> (add:A->A->A) (x:A) ((add:A->A->A) (y:A) (z:A)) =
              (add:A->A->A) ((add:A->A->A) (x:A) (y:A)) (z:A) [71]
          proof
            assume (x:A) = (id:A) [72];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC []),14,13,12,11,10,9,8,7,6,5,4,70,69,68,67,66,65,64,63,72;
          ~((x:A) = (id:A))
          ==> (add:A->A->A) (x:A) ((add:A->A->A) (y:A) (z:A)) =
              (add:A->A->A) ((add:A->A->A) (x:A) (y:A)) (z:A) [73]
          proof
            assume ~((x:A) = (id:A)) [74];
            (y:A) = (id:A)
            ==> (add:A->A->A) (x:A) ((add:A->A->A) (y:A) (z:A)) =
                (add:A->A->A) ((add:A->A->A) (x:A) (y:A)) (z:A) [75]
            proof
              assume (y:A) = (id:A) [76];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC []),14,13,12,11,10,9,8,7,6,5,4,70,69,68,67,66,65,64,63,74,76;
            ~((y:A) = (id:A))
            ==> (add:A->A->A) (x:A) ((add:A->A->A) (y:A) (z:A)) =
                (add:A->A->A) ((add:A->A->A) (x:A) (y:A)) (z:A) [77]
            proof
              assume ~((y:A) = (id:A)) [78];
              (z:A) = (id:A)
              ==> (add:A->A->A) (x:A) ((add:A->A->A) (y:A) (z:A)) =
                  (add:A->A->A) ((add:A->A->A) (x:A) (y:A)) (z:A) [79]
              proof
                assume (z:A) = (id:A) [80];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC []),14,13,12,11,10,9,8,7,6,5,4,70,69,68,67,66,65,64,63,74,78,80;
              ~((z:A) = (id:A))
              ==> (add:A->A->A) (x:A) ((add:A->A->A) (y:A) (z:A)) =
                  (add:A->A->A) ((add:A->A->A) (x:A) (y:A)) (z:A) [81]
              proof
                assume ~((z:A) = (id:A)) [82];
                ((P:A->bool) (x:A) /\
                 (P:A->bool) (y:A) /\
                 (P:A->bool) (z:A) /\
                 (P:A->bool) ((add:A->A->A) (x:A) (y:A)) /\
                 (P:A->bool) ((add:A->A->A) (y:A) (z:A))) /\
                ~((x:A) = (id:A)) /\
                ~((y:A) = (id:A)) /\
                ~((z:A) = (id:A)) /\
                ~((add:A->A->A) (x:A) (y:A) = (id:A)) /\
                ~((add:A->A->A) (y:A) (z:A) = (id:A)) /\
                ~((y:A) = (x:A) \/ (y:A) = (neg:A->A) (x:A)) /\
                ~((z:A) = (y:A) \/ (z:A) = (neg:A->A) (y:A)) /\
                ~((z:A) = (x:A) \/ (z:A) = (neg:A->A) (x:A)) /\
                ~((z:A) = (add:A->A->A) (x:A) (y:A) \/
                  (z:A) = (neg:A->A) ((add:A->A->A) (x:A) (y:A))) /\
                ~((x:A) = (add:A->A->A) (y:A) (z:A) \/
                  (x:A) = (neg:A->A) ((add:A->A->A) (y:A) (z:A))) [83]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),14,13,12,11,10,9,8,7,6,5,70,69,68,67,66,65,64,63,74,78,82;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),14,13,12,11,10,9,8,7,6,5,4,70,69,68,67,66,65,64,63,74,78,82,83;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "z:A = id")),14,13,12,11,10,9,8,7,6,5,4,70,69,68,67,66,65,64,63,74,78,79,81;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "y:A = id")),14,13,12,11,10,9,8,7,6,5,4,70,69,68,67,66,65,64,63,74,75,77;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "x:A = id")),14,13,12,11,10,9,8,7,6,5,4,70,69,68,67,66,65,64,63,71,73;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),14,13,12,11,10,9,8,7,6,5,4,62;
      (!(x:A) (y:A).
           (P:A->bool) (x:A) /\
           (P:A->bool) (y:A) /\
           ((y:A) = (x:A) \/ (y:A) = (neg:A->A) (x:A))
           ==> (x:A) = (y:A) \/ (x:A) = (neg:A->A) (y:A)) /\
      (!(x:A) (y:A).
           (P:A->bool) (x:A) /\ (P:A->bool) (y:A)
           ==> (P:A->bool) ((add:A->A->A) (x:A) (y:A))) /\
      (!(x:A) (y:A).
           (P:A->bool) (x:A) /\ (P:A->bool) (y:A)
           ==> (add:A->A->A) (x:A) (y:A) = (add:A->A->A) (y:A) (x:A)) /\
      (!(x:A) (y:A) (z:A).
           (P:A->bool) (x:A) /\
           (P:A->bool) (y:A) /\
           (P:A->bool) (z:A) /\
           (((y:A) = (x:A) \/ (y:A) = (neg:A->A) (x:A)) \/
            (z:A) = (add:A->A->A) (x:A) (y:A) \/
            (z:A) = (neg:A->A) ((add:A->A->A) (x:A) (y:A)))
           ==> (add:A->A->A) (x:A) ((add:A->A->A) (y:A) (z:A)) =
               (add:A->A->A) ((add:A->A->A) (x:A) (y:A)) (z:A)) /\
      (!(x:A) (y:A) (z:A).
           (P:A->bool) (x:A) /\
           (P:A->bool) (y:A) /\
           (P:A->bool) (z:A) /\
           ~((y:A) = (x:A) \/ (y:A) = (neg:A->A) (x:A)) /\
           ~((z:A) = (y:A) \/ (z:A) = (neg:A->A) (y:A)) /\
           ~((z:A) = (x:A) \/ (z:A) = (neg:A->A) (x:A)) /\
           ~((z:A) = (add:A->A->A) (x:A) (y:A) \/
             (z:A) = (neg:A->A) ((add:A->A->A) (x:A) (y:A))) /\
           ~((x:A) = (add:A->A->A) (y:A) (z:A) \/
             (x:A) = (neg:A->A) ((add:A->A->A) (y:A) (z:A)))
           ==> (add:A->A->A) (x:A) ((add:A->A->A) (y:A) (z:A)) =
               (add:A->A->A) ((add:A->A->A) (x:A) (y:A)) (z:A)) [84]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 5 (REPEAT CONJ_TAC),14,13,12,11,10,9,8,7,6,5,4,15,12,9,60,61;
      (!(x:A) (y:A).
           (P:A->bool) (x:A) /\
           (P:A->bool) (y:A) /\
           (\(x:A) (y:A). (y:A) = (x:A) \/ (y:A) = (neg:A->A) (x:A))
           (x:A)
           (y:A)
           ==> (\(x:A) (y:A).
                    (y:A) = (x:A) \/ (y:A) = (neg:A->A) (x:A))
               (y:A)
               (x:A)) /\
      (!(x:A) (y:A).
           (P:A->bool) (x:A) /\ (P:A->bool) (y:A)
           ==> (P:A->bool) ((add:A->A->A) (x:A) (y:A))) /\
      (!(x:A) (y:A).
           (P:A->bool) (x:A) /\ (P:A->bool) (y:A)
           ==> (add:A->A->A) (x:A) (y:A) = (add:A->A->A) (y:A) (x:A)) /\
      (!(x:A) (y:A) (z:A).
           (P:A->bool) (x:A) /\
           (P:A->bool) (y:A) /\
           (P:A->bool) (z:A) /\
           ((\(x:A) (y:A). (y:A) = (x:A) \/ (y:A) = (neg:A->A) (x:A))
            (x:A)
            (y:A) \/
            (\(x:A) (y:A). (y:A) = (x:A) \/ (y:A) = (neg:A->A) (x:A))
            ((add:A->A->A) (x:A) (y:A))
            (z:A))
           ==> (add:A->A->A) (x:A) ((add:A->A->A) (y:A) (z:A)) =
               (add:A->A->A) ((add:A->A->A) (x:A) (y:A)) (z:A)) /\
      (!(x:A) (y:A) (z:A).
           (P:A->bool) (x:A) /\
           (P:A->bool) (y:A) /\
           (P:A->bool) (z:A) /\
           ~(\(x:A) (y:A). (y:A) = (x:A) \/ (y:A) = (neg:A->A) (x:A))
            (x:A)
            (y:A) /\
           ~(\(x:A) (y:A). (y:A) = (x:A) \/ (y:A) = (neg:A->A) (x:A))
            (y:A)
            (z:A) /\
           ~(\(x:A) (y:A). (y:A) = (x:A) \/ (y:A) = (neg:A->A) (x:A))
            (x:A)
            (z:A) /\
           ~(\(x:A) (y:A). (y:A) = (x:A) \/ (y:A) = (neg:A->A) (x:A))
            ((add:A->A->A) (x:A) (y:A))
            (z:A) /\
           ~(\(x:A) (y:A). (y:A) = (x:A) \/ (y:A) = (neg:A->A) (x:A))
            ((add:A->A->A) (y:A) (z:A))
            (x:A)
           ==> (add:A->A->A) (x:A) ((add:A->A->A) (y:A) (z:A)) =
               (add:A->A->A) ((add:A->A->A) (x:A) (y:A)) (z:A)) [85]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),14,13,12,11,10,9,8,7,6,5,4,84;
      ?(eq:A->A->bool).
          (!(x:A) (y:A).
               (P:A->bool) (x:A) /\
               (P:A->bool) (y:A) /\
               (eq:A->A->bool) (x:A) (y:A)
               ==> (eq:A->A->bool) (y:A) (x:A)) /\
          (!(x:A) (y:A).
               (P:A->bool) (x:A) /\ (P:A->bool) (y:A)
               ==> (P:A->bool) ((add:A->A->A) (x:A) (y:A))) /\
          (!(x:A) (y:A).
               (P:A->bool) (x:A) /\ (P:A->bool) (y:A)
               ==> (add:A->A->A) (x:A) (y:A) =
                   (add:A->A->A) (y:A) (x:A)) /\
          (!(x:A) (y:A) (z:A).
               (P:A->bool) (x:A) /\
               (P:A->bool) (y:A) /\
               (P:A->bool) (z:A) /\
               ((eq:A->A->bool) (x:A) (y:A) \/
                (eq:A->A->bool) ((add:A->A->A) (x:A) (y:A)) (z:A))
               ==> (add:A->A->A) (x:A) ((add:A->A->A) (y:A) (z:A)) =
                   (add:A->A->A) ((add:A->A->A) (x:A) (y:A)) (z:A)) /\
          (!(x:A) (y:A) (z:A).
               (P:A->bool) (x:A) /\
               (P:A->bool) (y:A) /\
               (P:A->bool) (z:A) /\
               ~(eq:A->A->bool) (x:A) (y:A) /\
               ~(eq:A->A->bool) (y:A) (z:A) /\
               ~(eq:A->A->bool) (x:A) (z:A) /\
               ~(eq:A->A->bool) ((add:A->A->A) (x:A) (y:A)) (z:A) /\
               ~(eq:A->A->bool) ((add:A->A->A) (y:A) (z:A)) (x:A)
               ==> (add:A->A->A) (x:A) ((add:A->A->A) (y:A) (z:A)) =
                   (add:A->A->A) ((add:A->A->A) (x:A) (y:A)) (z:A)) [86]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\x y. y:A = x \\/ y = neg x")),14,13,12,11,10,9,8,7,6,5,4,85;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SYMMETRY_LEMMA),14,13,12,11,10,9,8,7,6,5,4,86;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
  !(P:A->bool) (add:A->A->A) (neg:A->A) (id:A).
      (P:A->bool) (id:A) /\
      (!(x:A). (P:A->bool) (x:A) ==> (P:A->bool) ((neg:A->A) (x:A))) /\
      (!(x:A) (y:A).
           (P:A->bool) (x:A) /\ (P:A->bool) (y:A)
           ==> (P:A->bool) ((add:A->A->A) (x:A) (y:A))) /\
      (!(x:A).
           (P:A->bool) (x:A) ==> (add:A->A->A) (id:A) (x:A) = (x:A)) /\
      (!(x:A).
           (P:A->bool) (x:A)
           ==> (add:A->A->A) ((neg:A->A) (x:A)) (x:A) = (id:A)) /\
      (!(x:A) (y:A).
           (P:A->bool) (x:A) /\ (P:A->bool) (y:A)
           ==> (add:A->A->A) (x:A) (y:A) = (add:A->A->A) (y:A) (x:A)) /\
      (!(x:A).
           (P:A->bool) (x:A) ==> (neg:A->A) ((neg:A->A) (x:A)) = (x:A)) /\
      (!(x:A) (y:A).
           (P:A->bool) (x:A) /\ (P:A->bool) (y:A)
           ==> (neg:A->A) ((add:A->A->A) (x:A) (y:A)) =
               (add:A->A->A) ((neg:A->A) (x:A)) ((neg:A->A) (y:A))) /\
      (!(x:A) (y:A).
           (P:A->bool) (x:A) /\ (P:A->bool) (y:A)
           ==> (add:A->A->A) (x:A) ((add:A->A->A) (x:A) (y:A)) =
               (add:A->A->A) ((add:A->A->A) (x:A) (x:A)) (y:A)) /\
      (!(x:A) (y:A).
           (P:A->bool) (x:A) /\ (P:A->bool) (y:A)
           ==> (add:A->A->A) ((neg:A->A) (x:A))
               ((add:A->A->A) (x:A) (y:A)) =
               (y:A)) /\
      (!(x:A) (y:A) (z:A).
           ((P:A->bool) (x:A) /\
            (P:A->bool) (y:A) /\
            (P:A->bool) (z:A) /\
            (P:A->bool) ((add:A->A->A) (x:A) (y:A)) /\
            (P:A->bool) ((add:A->A->A) (y:A) (z:A))) /\
           ~((x:A) = (id:A)) /\
           ~((y:A) = (id:A)) /\
           ~((z:A) = (id:A)) /\
           ~((add:A->A->A) (x:A) (y:A) = (id:A)) /\
           ~((add:A->A->A) (y:A) (z:A) = (id:A)) /\
           ~((y:A) = (x:A) \/ (y:A) = (neg:A->A) (x:A)) /\
           ~((z:A) = (y:A) \/ (z:A) = (neg:A->A) (y:A)) /\
           ~((z:A) = (x:A) \/ (z:A) = (neg:A->A) (x:A)) /\
           ~((z:A) = (add:A->A->A) (x:A) (y:A) \/
             (z:A) = (neg:A->A) ((add:A->A->A) (x:A) (y:A))) /\
           ~((x:A) = (add:A->A->A) (y:A) (z:A) \/
             (x:A) = (neg:A->A) ((add:A->A->A) (y:A) (z:A)))
           ==> (add:A->A->A) (x:A) ((add:A->A->A) (y:A) (z:A)) =
               (add:A->A->A) ((add:A->A->A) (x:A) (y:A)) (z:A))
      ==> (!(x:A) (y:A) (z:A).
               (P:A->bool) (x:A) /\
               (P:A->bool) (y:A) /\
               (P:A->bool) (z:A)
               ==> (add:A->A->A) (x:A) ((add:A->A->A) (y:A) (z:A)) =
                   (add:A->A->A) ((add:A->A->A) (x:A) (y:A)) (z:A)) [87]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
  !(P:A->bool) (add:A->A->A) (neg:A->A) (id:A).
      (P:A->bool) (id:A) /\
      (!(x:A). (P:A->bool) (x:A) ==> (P:A->bool) ((neg:A->A) (x:A))) /\
      (!(x:A) (y:A).
           (P:A->bool) (x:A) /\ (P:A->bool) (y:A)
           ==> (P:A->bool) ((add:A->A->A) (x:A) (y:A))) /\
      (!(x:A).
           (P:A->bool) (x:A) ==> (add:A->A->A) (id:A) (x:A) = (x:A)) /\
      (!(x:A).
           (P:A->bool) (x:A)
           ==> (add:A->A->A) ((neg:A->A) (x:A)) (x:A) = (id:A)) /\
      (!(x:A) (y:A).
           (P:A->bool) (x:A) /\ (P:A->bool) (y:A)
           ==> (add:A->A->A) (x:A) (y:A) = (add:A->A->A) (y:A) (x:A)) /\
      (!(x:A).
           (P:A->bool) (x:A) ==> (neg:A->A) ((neg:A->A) (x:A)) = (x:A)) /\
      (!(x:A) (y:A).
           (P:A->bool) (x:A) /\ (P:A->bool) (y:A)
           ==> (neg:A->A) ((add:A->A->A) (x:A) (y:A)) =
               (add:A->A->A) ((neg:A->A) (x:A)) ((neg:A->A) (y:A))) /\
      (!(x:A) (y:A).
           (P:A->bool) (x:A) /\ (P:A->bool) (y:A)
           ==> (add:A->A->A) (x:A) ((add:A->A->A) (x:A) (y:A)) =
               (add:A->A->A) ((add:A->A->A) (x:A) (x:A)) (y:A)) /\
      (!(x:A) (y:A).
           (P:A->bool) (x:A) /\ (P:A->bool) (y:A)
           ==> (add:A->A->A) ((neg:A->A) (x:A))
               ((add:A->A->A) (x:A) (y:A)) =
               (y:A)) /\
      (!(x:A) (y:A) (z:A) (u:A) (v:A).
           (add:A->A->A) (x:A) (y:A) = (u:A)
           ==> (add:A->A->A) (y:A) (z:A) = (v:A)
           ==> ((P:A->bool) (x:A) /\
                (P:A->bool) (y:A) /\
                (P:A->bool) (z:A) /\
                (P:A->bool) (u:A) /\
                (P:A->bool) (v:A)) /\
               ~((x:A) = (id:A)) /\
               ~((y:A) = (id:A)) /\
               ~((z:A) = (id:A)) /\
               ~((u:A) = (id:A)) /\
               ~((v:A) = (id:A)) /\
               ~((y:A) = (x:A) \/ (y:A) = (neg:A->A) (x:A)) /\
               ~((z:A) = (y:A) \/ (z:A) = (neg:A->A) (y:A)) /\
               ~((z:A) = (x:A) \/ (z:A) = (neg:A->A) (x:A)) /\
               ~((z:A) = (u:A) \/ (z:A) = (neg:A->A) (u:A)) /\
               ~((x:A) = (v:A) \/ (x:A) = (neg:A->A) (v:A))
           ==> (add:A->A->A) (x:A) (v:A) = (add:A->A->A) (u:A) (z:A))
      ==> (!(x:A) (y:A) (z:A).
               (P:A->bool) (x:A) /\
               (P:A->bool) (y:A) /\
               (P:A->bool) (z:A)
               ==> (add:A->A->A) (x:A) ((add:A->A->A) (y:A) (z:A)) =
                   (add:A->A->A) ((add:A->A->A) (x:A) (y:A)) (z:A)) [88]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM; FORALL_UNWIND_THM1]),87;
qed
  by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC
  [TAUT
     (parse_term "p ==> q ==> r /\\ s ==> t <=> r ==> s ==> p /\\ q ==> t")]),88;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Formulate existence of roots in finite field as power residue over N.     *)
(* This is intuitively completely trivial but fiddly in the fine details,    *)
(* especially since we don't actually assume n is prime and so it's a field. *)
(* ------------------------------------------------------------------------- *)

let INTEGER_MOD_RING_ROOT_EXISTS = Miz3_inline.prove
 (`!n a k. (?b. b IN ring_carrier (integer_mod_ring n) /\
                ring_pow (integer_mod_ring n) b k = &a) <=>
           (n = 0 \/ a < n) /\
           (?b. (b EXP k == a) (mod n))`,
  ("@binding:EC/misc.ml:211:4:INTEGER_MOD_RING_ROOT_EXISTS:0", {miz|!(n:num) (a:num) (k:num).
    (?(b:int).
         (b:int) IN
         (ring_carrier:(int)ring->int->bool)
         ((integer_mod_ring:num->(int)ring) (n:num)) /\
         (ring_pow:(int)ring->int->num->int)
         ((integer_mod_ring:num->(int)ring) (n:num))
         (b:int)
         (k:num) =
         (int_of_num:num->int)(a:num)) =
    (((n:num) = 0 \/ (a:num) < (n:num)) /\
     (?(b:num).
          ((b:num) EXP (k:num) == (a:num))
          ((num_mod:num->num->num->bool) (n:num)))) [1]
proof
  !(k:num) (a:num) (n:num).
      (?(b:int).
           (b:int) IN
           (ring_carrier:(int)ring->int->bool)
           ((integer_mod_ring:num->(int)ring) (n:num)) /\
           (ring_pow:(int)ring->int->num->int)
           ((integer_mod_ring:num->(int)ring) (n:num))
           (b:int)
           (k:num) =
           (int_of_num:num->int)(a:num)) =
      (((n:num) = 0 \/ (a:num) < (n:num)) /\
       (?(i:int).
            (int_le:int->int->bool) ((int_of_num:num->int)0) (i:int) /\
            ((int_pow:int->num->int) (i:int) (k:num) ==
             (int_of_num:num->int)(a:num))
            ((int_mod:int->int->int->bool)
            ((int_of_num:num->int)(n:num))))) [2]
  proof
    let k a n be num;
    (n:num) = 0
    ==> (?(b:int).
    (b:int) IN
    (ring_carrier:(int)ring->int->bool)
    ((integer_mod_ring:num->(int)ring) (n:num)) /\
    (ring_pow:(int)ring->int->num->int)
    ((integer_mod_ring:num->(int)ring) (n:num))
    (b:int)
    (k:num) =
    (int_of_num:num->int)(a:num)) =
    (((n:num) = 0 \/ (a:num) < (n:num)) /\
    (?(i:int).
    (int_le:int->int->bool) ((int_of_num:num->int)0) (i:int) /\
    ((int_pow:int->num->int) (i:int) (k:num) ==
     (int_of_num:num->int)(a:num))
    ((int_mod:int->int->int->bool) ((int_of_num:num->int)(n:num))))) [3]
    proof
      assume (n:num) = 0 [4];
      !(b:int).
          (int_pow:int->num->int) (b:int) (k:num) =
          (int_of_num:num->int)(a:num)
          ==> (?(i:int).
                   (int_le:int->int->bool) ((int_of_num:num->int)0)
                   (i:int) /\
                   (int_pow:int->num->int) (i:int) (k:num) =
                   (int_of_num:num->int)(a:num)) [5]
      proof
        let b be int;
        assume (int_pow:int->num->int) (b:int) (k:num) =
               (int_of_num:num->int)(a:num) [6];
        (int_le:int->int->bool) ((int_of_num:num->int)0)
        ((int_abs:int->int) (b:int)) /\
        (int_pow:int->num->int) ((int_abs:int->int) (b:int)) (k:num) =
        (int_of_num:num->int)(a:num) [7]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [INT_ABS_POS; GSYM INT_ABS_POW; INT_ABS_NUM]),4,6;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "abs b:int")),4,6,7;
      (?(b:int).
           (int_pow:int->num->int) (b:int) (k:num) =
           (int_of_num:num->int)(a:num))
      ==> (?(i:int).
               (int_le:int->int->bool) ((int_of_num:num->int)0) (i:int) /\
               (int_pow:int->num->int) (i:int) (k:num) =
               (int_of_num:num->int)(a:num)) [8]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "b:int"))),4,5;
      (?(i:int).
           (int_le:int->int->bool) ((int_of_num:num->int)0) (i:int) /\
           (int_pow:int->num->int) (i:int) (k:num) =
           (int_of_num:num->int)(a:num))
      ==> (?(b:int).
               (int_pow:int->num->int) (b:int) (k:num) =
               (int_of_num:num->int)(a:num)) [9]
        by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),4;
      (?(b:int).
           (int_pow:int->num->int) (b:int) (k:num) =
           (int_of_num:num->int)(a:num)) =
      (?(i:int).
           (int_le:int->int->bool) ((int_of_num:num->int)0) (i:int) /\
           (int_pow:int->num->int) (i:int) (k:num) =
           (int_of_num:num->int)(a:num)) [10]
        by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),4,8,9;
      (?(b:int).
           (b:int) IN (:int) /\
           (int_pow:int->num->int) (b:int) (k:num) rem
           (int_of_num:num->int)0 =
           (int_of_num:num->int)(a:num)) =
      (?(i:int).
           (int_le:int->int->bool) ((int_of_num:num->int)0) (i:int) /\
           ((int_pow:int->num->int) (i:int) (k:num) ==
            (int_of_num:num->int)(a:num))
           ((int_mod:int->int->int->bool) ((int_of_num:num->int)0))) [11]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IN_UNIV; INT_REM_0; INT_CONG_MOD_0]),4,10;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [INTEGER_MOD_RING_CLAUSES; LE_1]),4,11;
    ~((n:num) = 0)
    ==> (?(b:int).
    (b:int) IN
    (ring_carrier:(int)ring->int->bool)
    ((integer_mod_ring:num->(int)ring) (n:num)) /\
    (ring_pow:(int)ring->int->num->int)
    ((integer_mod_ring:num->(int)ring) (n:num))
    (b:int)
    (k:num) =
    (int_of_num:num->int)(a:num)) =
    (((n:num) = 0 \/ (a:num) < (n:num)) /\
    (?(i:int).
    (int_le:int->int->bool) ((int_of_num:num->int)0) (i:int) /\
    ((int_pow:int->num->int) (i:int) (k:num) ==
     (int_of_num:num->int)(a:num))
    ((int_mod:int->int->int->bool) ((int_of_num:num->int)(n:num))))) [12]
    proof
      assume ~((n:num) = 0) [13];
      (?(n':num).
           (n':num) < (n:num) /\
           (n':num) EXP (k:num) MOD (n:num) = (a:num)) =
      ((a:num) < (n:num) /\
       (?(n':num).
            (n':num) EXP (k:num) MOD (n:num) = (a:num) MOD (n:num))) [14]
        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [MOD_LT; MOD_EXP_MOD; MOD_LT_EQ]),13;
      (?(n':num).
           (n':num) < (n:num) /\
           (n':num) EXP (k:num) MOD (n:num) = (a:num)) =
      ((a:num) < (n:num) /\
       (?(n':num).
            ((int_of_num:num->int)((n':num) EXP (k:num)) ==
             (int_of_num:num->int)(a:num))
            ((int_mod:int->int->int->bool)
            ((int_of_num:num->int)(n:num))))) [15]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM num_congruent; CONG]),13,14;
      (?(b:int).
           (int_le:int->int->bool) ((int_of_num:num->int)0) (b:int) /\
           (int_lt:int->int->bool) (b:int)
           ((int_of_num:num->int)(n:num)) /\
           (int_pow:int->num->int) (b:int) (k:num) rem
           (int_of_num:num->int)(n:num) =
           (int_of_num:num->int)(a:num)) =
      ((a:num) < (n:num) /\
       (?(i:int).
            (int_le:int->int->bool) ((int_of_num:num->int)0) (i:int) /\
            ((int_pow:int->num->int) (i:int) (k:num) ==
             (int_of_num:num->int)(a:num))
            ((int_mod:int->int->int->bool)
            ((int_of_num:num->int)(n:num))))) [16]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM INT_EXISTS_POS; INT_OF_NUM_CLAUSES; INT_OF_NUM_REM]),13,15;
      (?(b:int).
           (b:int) IN
           {(m:int) | (int_le:int->int->bool) ((int_of_num:num->int)0)
                      (m:int) /\
                      (int_lt:int->int->bool) (m:int)
                      ((int_of_num:num->int)(n:num))} /\
           (int_pow:int->num->int) (b:int) (k:num) rem
           (int_of_num:num->int)(n:num) =
           (int_of_num:num->int)(a:num)) =
      ((a:num) < (n:num) /\
       (?(i:int).
            (int_le:int->int->bool) ((int_of_num:num->int)0) (i:int) /\
            ((int_pow:int->num->int) (i:int) (k:num) ==
             (int_of_num:num->int)(a:num))
            ((int_mod:int->int->int->bool)
            ((int_of_num:num->int)(n:num))))) [17]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IN_ELIM_THM; GSYM CONJ_ASSOC]),13,16;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [INTEGER_MOD_RING_CLAUSES; LE_1]),13,17;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),3,12;
  !(n:num) (a:num) (k:num).
      (?(b:int).
           (b:int) IN
           (ring_carrier:(int)ring->int->bool)
           ((integer_mod_ring:num->(int)ring) (n:num)) /\
           (ring_pow:(int)ring->int->num->int)
           ((integer_mod_ring:num->(int)ring) (n:num))
           (b:int)
           (k:num) =
           (int_of_num:num->int)(a:num)) =
      (((n:num) = 0 \/ (a:num) < (n:num)) /\
       (?(i:int).
            (int_le:int->int->bool) ((int_of_num:num->int)0) (i:int) /\
            ((int_pow:int->num->int) (i:int) (k:num) ==
             (int_of_num:num->int)(a:num))
            ((int_mod:int->int->int->bool)
            ((int_of_num:num->int)(n:num))))) [18]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
  !(n:num) (a:num) (k:num).
      (?(b:int).
           (b:int) IN
           (ring_carrier:(int)ring->int->bool)
           ((integer_mod_ring:num->(int)ring) (n:num)) /\
           (ring_pow:(int)ring->int->num->int)
           ((integer_mod_ring:num->(int)ring) (n:num))
           (b:int)
           (k:num) =
           (int_of_num:num->int)(a:num)) =
      (((n:num) = 0 \/ (a:num) < (n:num)) /\
       (?(b:num).
            ((int_pow:int->num->int) ((int_of_num:num->int)(b:num))
             (k:num) ==
             (int_of_num:num->int)(a:num))
            ((int_mod:int->int->int->bool)
            ((int_of_num:num->int)(n:num))))) [19]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_EXISTS_POS]),18;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [num_congruent; GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_POW]),19;
|miz}));;

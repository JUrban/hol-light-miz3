// HOL Light @binding:sets.ml:3858:4:LIST_OF_SET_SING:0
Theorem LIST_OF_SET_SING : forall A:set, forall a :e A, choose_in (finseq A) (fun l:set => seq_set l = {a} /\ seq_len l = finite_cardinality {a}) = seq_cons a seq_nil.
let A.
let a.
assume Ha: a :e A.
set P := fun y:set => seq_set y = {a} /\ seq_len y = finite_cardinality {a} <-> y = seq_cons a seq_nil.
claim Hempty: P seq_nil.
{
  // Miz3 uses SIMP_TAC, CARD_CLAUSES, FINITE_EMPTY, LENGTH, NOT_CONS_NIL, NOT_IN_EMPTY, NOT_SUC
  admit.
}
claim Hsingleton: forall h :e A, P (seq_cons h seq_nil).
{
  // Miz3 uses (SIMP_TAC [CARD_CLAUSES; CONS_11; FINITE_EMPTY; LENGTH; set_of_list] THEN SET_TAC [])
  admit.
}
claim Hlonger: forall h k :e A, forall t :e finseq A, P (seq_cons h (seq_cons k t)).
{
  // Miz3 uses SIMP_TAC, CARD_CLAUSES, CONS_11, FINITE_EMPTY, LENGTH, NOT_CONS_NIL, NOT_IN_EMPTY, NOT_SUC, SUC_INJ
  admit.
}
claim Hcons: forall h :e A, forall t :e finseq A, P (seq_cons h t).
{
  // Miz3 uses GEN_TAC THEN LIST_INDUCT_TAC, singleton, longer
  admit.
}
claim Hunique: forall y :e finseq A, P y.
{
  // Miz3 uses LIST_INDUCT_TAC, empty, cons
  admit.
}
// Miz3 uses REWRITE_TAC [list_of_set] THEN MATCH_MP_TAC SELECT_UNIQUE THEN BETA_TAC, unique
Admitted.

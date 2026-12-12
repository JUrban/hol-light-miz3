// Manual target for @binding:sets.ml:3858:4:LIST_OF_SET_SING:0
// The statement comes from hol2mg core. This proof is an admitted sketch.
Theorem LIST_OF_SET_SING : forall A:set, forall a :e A, choose_in (finseq A) (fun l:set => seq_set l = {a} /\ seq_len l = finite_cardinality {a}) = seq_cons a seq_nil.
let A a. assume Ha: a :e A.
set P := fun y:set => (seq_set y = {a} /\ seq_len y = finite_cardinality {a} <-> y = seq_cons a seq_nil).
claim Hempty: P seq_nil.
{ admit. }
claim Hsingleton: forall h :e A, P (seq_cons h seq_nil).
{ admit. }
claim Hlonger: forall h k :e A, forall t :e finseq A, P (seq_cons h (seq_cons k t)).
{ admit. }
// Miz3 dependencies for Hcons are Hsingleton and Hlonger.
claim Hcons: forall h :e A, forall t :e finseq A, P (seq_cons h t).
{ admit. }
// Miz3 dependencies for Hunique are Hempty and Hcons.
claim Hunique: forall y :e finseq A, P y.
{ admit. }
// Final selection step uses Hunique.
Admitted.

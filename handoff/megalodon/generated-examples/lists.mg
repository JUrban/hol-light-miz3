// HOL Light @binding:lists.ml:170:4:REVERSE_REVERSE:0
Theorem REVERSE_REVERSE : forall A:set, A <> Empty -> forall l :e finseq A, seq_rev (seq_rev l) = l.
let A.
assume Hnonempty: A <> Empty.
set P := fun l:set => seq_rev (seq_rev l) = l.
claim Hempty: P seq_nil.
{
  // Miz3 uses SIMP_TAC, REVERSE
  admit.
}
claim Hstep: forall h :e A, forall t :e finseq A, P t -> P (seq_cons h t).
{
  let h.
  assume Hh: h :e A.
  let t.
  assume Ht: t :e finseq A.
  assume Hih: P t.
  prove P (seq_cons h t).
  // Miz3 uses SIMP_TAC, APPEND, REVERSE, REVERSE_APPEND, ih
  admit.
}
// Miz3 uses MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step
Admitted.

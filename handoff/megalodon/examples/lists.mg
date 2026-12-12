// Manual target for @binding:lists.ml:170:4:REVERSE_REVERSE:0
// The statement comes from hol2mg core. This proof is an admitted sketch.
Theorem REVERSE_REVERSE : forall A:set, A <> Empty -> forall l :e finseq A, seq_rev (seq_rev l) = l.
let A. assume Hnonempty: A <> Empty.
set P := fun l:set => seq_rev (seq_rev l) = l.
claim Hempty: P seq_nil.
{ admit. }
claim Hstep: forall h :e A, forall t :e finseq A, P t -> P (seq_cons h t).
{ let h. assume Hh: h :e A.
  let t. assume Ht: t :e finseq A.
  assume IH: P t.
  prove P (seq_cons h t).
  admit. }
// The final induction uses Hempty and Hstep.
Admitted.

// HOL Light @binding:arith.ml:542:4:LE_ADD2:0
Theorem LE_ADD2 : forall m n p q :e omega, m <= p /\ n <= q -> m + n <= p + q.
let m.
assume Hm: m :e omega.
let n.
assume Hn: n :e omega.
let p.
assume Hp: p :e omega.
let q.
assume Hq: q :e omega.
claim Hsufficient: (exists d :e omega, p = m + d) /\ (exists d :e omega, q = n + d) -> exists d :e omega, p + q = (m + n) + d.
{
  assume Hgiven: (exists d :e omega, p = m + d) /\ exists d :e omega, q = n + d.
  claim Hex: exists a :e omega, p = m + a.
  {
    // Miz3 uses MESON_TAC, given
    admit.
  }
  apply (exandE_i (fun a:set => a :e omega) (fun a:set => p = m + a) Hex).
  let a.
  assume Ha: a :e omega.
  assume Hgiven_fact: p = m + a.
  claim Hex0: exists b :e omega, q = n + b.
  {
    // Miz3 uses MESON_TAC, given
    admit.
  }
  apply (exandE_i (fun b:set => b :e omega) (fun b:set => q = n + b) Hex0).
  let b.
  assume Hb: b :e omega.
  assume Hgiven_fact2: q = n + b.
  witness (a + b).
  // Miz3 uses ASM_REWRITE_TAC [ADD_AC], given_fact, given_fact2
  admit.
}
// Miz3 uses REWRITE_TAC [LE_EXISTS], sufficient
Admitted.

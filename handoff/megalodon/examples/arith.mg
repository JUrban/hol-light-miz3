// Manual target for @binding:arith.ml:542:4:LE_ADD2:0
// The statement comes from hol2mg core. This proof is an admitted sketch.
Theorem LE_ADD2 : forall m n p q :e omega, m <= p /\ n <= q -> m + n <= p + q.
let m. assume Hm: m :e omega.
let n. assume Hn: n :e omega.
let p. assume Hp: p :e omega.
let q. assume Hq: q :e omega.
claim Hsufficient:
  (exists d :e omega, p = m + d) /\ (exists d :e omega, q = n + d) ->
  exists d :e omega, p + q = (m + n) + d.
{ assume Hgiven: (exists d :e omega, p = m + d) /\ (exists d :e omega, q = n + d).
  claim Hleft: exists a :e omega, p = m + a.
  { admit. }
  apply (exandE_i (fun a => a :e omega) (fun a => p = m + a) Hleft).
  let a. assume Ha: a :e omega. assume Hfact: p = m + a.
  claim Hright: exists b :e omega, q = n + b.
  { admit. }
  apply (exandE_i (fun b => b :e omega) (fun b => q = n + b) Hright).
  let b. assume Hb: b :e omega. assume Hfact2: q = n + b.
  witness (a + b).
  prove a + b :e omega /\ p + q = (m + n) + (a + b).
  admit. }
// The last Miz3 rewrite uses LE_EXISTS and Hsufficient.
Admitted.

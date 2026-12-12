// HOL Light @binding:arith.ml:1351:4:DIV_MONO:0
Theorem DIV_MONO : forall m n p :e omega, m <= n -> div_nat m p <= div_nat n p.
let m.
assume Hm: m :e omega.
let n.
assume Hn: n :e omega.
let p.
assume Hp: p :e omega.
assume Hhyp: m <= n.
claim Hcases: p = 0 \/ (~ p = 0 \/ False).
{
  admit.
}
claim Hcase: p = 0 -> div_nat m p <= div_nat n p.
{
  assume Hcase_hyp: p = 0.
  prove div_nat m p <= div_nat n p.
  // Miz3 uses ASM_REWRITE_TAC [DIV_ZERO; LE_REFL], case_hyp
  admit.
}
claim Hcase0: ~ p = 0 -> div_nat m p <= div_nat n p.
{
  assume Hcase_hyp2: ~ p = 0.
  claim Hsufficient: forall k :e omega, k <= div_nat m p -> k <= div_nat n p.
  {
    // Miz3 uses (ASM_SIMP_TAC [LE_RDIV_EQ] THEN ASM_MESON_TAC [LE_TRANS]), hyp, case_hyp2
    admit.
  }
  prove div_nat m p <= div_nat n p.
  // Miz3 uses MATCH_MP_TAC     (MESON [LE_REFL] (parse_term "(!k:num. k <= a ==> k <= b) ==> a <= b")), sufficient
  admit.
}
Admitted.

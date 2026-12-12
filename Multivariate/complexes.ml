(* ========================================================================= *)
(* The type "real^2" regarded as the complex numbers.                        *)
(*                                                                           *)
(*              (c) Copyright, John Harrison 1998-2008                       *)
(*              (c) Copyright, Valentina Bruno 2010                          *)
(* ========================================================================= *)

needs "Multivariate/convex.ml";;

new_type_abbrev("complex",`:real^2`);;

let prioritize_complex() =
  overload_interface("--",`vector_neg:complex->complex`);
  overload_interface("+",`vector_add:complex->complex->complex`);
  overload_interface("-",`vector_sub:complex->complex->complex`);
  overload_interface("*",`complex_mul:complex->complex->complex`);
  overload_interface("/",`complex_div:complex->complex->complex`);
  overload_interface("pow",`complex_pow:complex->num->complex`);
  overload_interface("inv",`complex_inv:complex->complex`);;

prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Real and imaginary parts of a number.                                     *)
(* ------------------------------------------------------------------------- *)

let RE_DEF = new_definition
  `Re(z:complex) = z$1`;;

let IM_DEF = new_definition
  `Im(z:complex) = z$2`;;

(* ------------------------------------------------------------------------- *)
(* Real injection and imaginary unit.                                        *)
(* ------------------------------------------------------------------------- *)

let complex = new_definition
 `complex(x,y) = vector[x;y]:complex`;;

let CX_DEF = new_definition
 `Cx(a) = complex(a,&0)`;;

let ii = new_definition
  `ii = complex(&0,&1)`;;

(* ------------------------------------------------------------------------- *)
(* Complex multiplication.                                                   *)
(* ------------------------------------------------------------------------- *)

let complex_mul = new_definition
  `w * z = complex(Re(w) * Re(z) - Im(w) * Im(z),
                   Re(w) * Im(z) + Im(w) * Re(z))`;;

let complex_inv = new_definition
  `inv(z) = complex(Re(z) / (Re(z) pow 2 + Im(z) pow 2),
                    --(Im(z)) / (Re(z) pow 2 + Im(z) pow 2))`;;

let complex_div = new_definition
  `w / z = w * inv(z)`;;

let complex_pow = define
  `(x pow 0 = Cx(&1)) /\
   (!n. x pow (SUC n) = x * x pow n)`;;

(* ------------------------------------------------------------------------- *)
(* Various handy rewrites.                                                   *)
(* ------------------------------------------------------------------------- *)

let RE = Miz3_inline.prove
 (`(Re(complex(x,y)) = x)`,
  ("@binding:Multivariate/complexes.ml:69:4:RE:0", {miz|parameter y x be real;
Re (complex (x,y)) = x by REWRITE_TAC [RE_DEF; complex; VECTOR_2];
|miz}));;

let IM = Miz3_inline.prove
 (`Im(complex(x,y)) = y`,
  ("@binding:Multivariate/complexes.ml:73:4:IM:0", {miz|parameter x y be real;
Im (complex (x,y)) = y by REWRITE_TAC [IM_DEF; complex; VECTOR_2];
|miz}));;

let COMPLEX_EQ = Miz3_inline.prove
 (`!w z. (w = z) <=> (Re(w) = Re(z)) /\ (Im(w) = Im(z))`,
  ("@binding:Multivariate/complexes.ml:77:4:COMPLEX_EQ:0", {miz|forall w z. w = z <=> Re w = Re z /\ Im w = Im z by SIMP_TAC [CART_EQ; FORALL_2; DIMINDEX_2; RE_DEF; IM_DEF];
|miz}));;

let COMPLEX = Miz3_inline.prove
 (`!z. complex(Re(z),Im(z)) = z`,
  ("@binding:Multivariate/complexes.ml:81:4:COMPLEX:0", {miz|forall z. complex (Re z,Im z) = z by REWRITE_TAC [COMPLEX_EQ; RE; IM];
|miz}));;

let COMPLEX_EQ_0 = Miz3_inline.prove
 (`z = Cx(&0) <=> Re(z) pow 2 + Im(z) pow 2 = &0`,
  ("@binding:Multivariate/complexes.ml:85:4:COMPLEX_EQ_0:0", {miz|parameter z be real^2;
z = Cx (&0) <=> Re z pow 2 + Im z pow 2 = &0
proof
  Re z = &0 /\ Im z = &0 ==> Re z pow 2 + Im z pow 2 = &0 [forward] by (SIMP_TAC [] THEN CONV_TAC REAL_RAT_REDUCE_CONV);
  Re z pow 2 + Im z pow 2 = &0 ==> Re z = &0 /\ Im z = &0 [backward]
  proof
    (&0 <= Re z pow 2 /\ &0 <= Im z pow 2
     ==> Re z pow 2 = &0 /\ Im z pow 2 = &0)
    ==> Re z = &0 /\ Im z = &0 [sufficient2] by REWRITE_TAC [REAL_POW_2; REAL_LE_SQUARE; REAL_ENTIRE];
  qed by DISCH_THEN
    ((o) MP_TAC
       (MATCH_MP
          (REAL_ARITH
             `!x y:real. x + y = &0 ==> &0 <= x /\ &0 <= y ==> x = &0 /\ y = &0`))), sufficient2;
  Re z = &0 /\ Im z = &0 <=> Re z pow 2 + Im z pow 2 = &0 [sufficient] by EQ_TAC, forward, backward;
qed by REWRITE_TAC [COMPLEX_EQ; CX_DEF; RE; IM], sufficient;
|miz}));;

let FORALL_COMPLEX = Miz3_inline.prove
 (`(!z. P z) <=> (!x y. P(complex(x,y)))`,
  ("@binding:Multivariate/complexes.ml:93:4:FORALL_COMPLEX:0", {miz|parameter P be real^2->bool;
(forall z. P z) <=> (forall x y. P (complex (x,y))) by MESON_TAC [COMPLEX];
|miz}));;

let EXISTS_COMPLEX = Miz3_inline.prove
 (`(?z. P z) <=> (?x y. P(complex(x,y)))`,
  ("@binding:Multivariate/complexes.ml:97:4:EXISTS_COMPLEX:0", {miz|parameter P be real^2->bool;
(exists z. P z) <=> (exists x y. P (complex (x,y))) by MESON_TAC [COMPLEX];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Pseudo-definitions of other general vector concepts over R^2.             *)
(* ------------------------------------------------------------------------- *)

let complex_neg = Miz3_inline.prove
 (`--z = complex(--(Re(z)),--(Im(z)))`,
  ("@binding:Multivariate/complexes.ml:105:4:complex_neg:0", {miz|parameter z be real^2;
--z = complex (--Re z,--Im z)
proof
  Re (--z) = --Re z /\ Im (--z) = --Im z [sufficient] by (REWRITE_TAC [RE_DEF; IM_DEF] THEN SIMP_TAC [VECTOR_NEG_COMPONENT; DIMINDEX_2; ARITH]);
qed by REWRITE_TAC [COMPLEX_EQ; RE; IM], sufficient;
|miz}));;

let complex_add = Miz3_inline.prove
 (`w + z = complex(Re(w) + Re(z),Im(w) + Im(z))`,
  ("@binding:Multivariate/complexes.ml:110:4:complex_add:0", {miz|parameter w z be real^2;
w + z = complex (Re w + Re z,Im w + Im z)
proof
  Re (w + z) = Re w + Re z /\ Im (w + z) = Im w + Im z [sufficient] by (REWRITE_TAC [RE_DEF; IM_DEF] THEN SIMP_TAC [VECTOR_ADD_COMPONENT; DIMINDEX_2; ARITH]);
qed by REWRITE_TAC [COMPLEX_EQ; RE; IM], sufficient;
|miz}));;

let complex_sub = (Miz3_inline.theorem "@binding:Multivariate/complexes.ml:115:4:complex_sub:0" {miz|parameter w z be real^2;
w - z = w + --z by VECTOR_ARITH;
|miz});;

let complex_norm = Miz3_inline.prove
 (`norm(z) = sqrt(Re(z) pow 2 + Im(z) pow 2)`,
  ("@binding:Multivariate/complexes.ml:117:4:complex_norm:0", {miz|parameter z be real^2;
norm z = sqrt (Re z pow 2 + Im z pow 2)
proof
  sqrt (z$1 * z$1 + z$2 * z$2) = sqrt (z$1 pow 2 + z$2 pow 2) [sufficient] by (AP_TERM_TAC THEN REAL_ARITH_TAC);
qed by REWRITE_TAC [vector_norm; dot; RE_DEF; IM_DEF; SUM_2; DIMINDEX_2], sufficient;
|miz}));;

let COMPLEX_SQNORM = Miz3_inline.prove
 (`norm(z) pow 2 = Re(z) pow 2 + Im(z) pow 2`,
  ("@binding:Multivariate/complexes.ml:122:4:COMPLEX_SQNORM:0", {miz|parameter z be real^2;
norm z pow 2 = Re z pow 2 + Im z pow 2 by (REWRITE_TAC [NORM_POW_2; dot; RE_DEF; IM_DEF; SUM_2; DIMINDEX_2] THEN REAL_ARITH_TAC);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Crude tactic to automate very simple algebraic equivalences.              *)
(* ------------------------------------------------------------------------- *)

let SIMPLE_COMPLEX_ARITH_TAC =
  REWRITE_TAC[COMPLEX_EQ; RE; IM; CX_DEF;
              complex_add; complex_neg; complex_sub; complex_mul;
              complex_inv; complex_div] THEN
  CONV_TAC REAL_FIELD;;

let SIMPLE_COMPLEX_ARITH tm = prove(tm,SIMPLE_COMPLEX_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Basic algebraic properties that can be proved automatically by this.      *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_ADD_SYM = Miz3_inline.prove
 (`!x y. x + y = y + x`,
  ("@binding:Multivariate/complexes.ml:143:4:COMPLEX_ADD_SYM:0", {miz|forall x y. x + y = y + x by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_ADD_ASSOC = Miz3_inline.prove
 (`!x y z. x + y + z = (x + y) + z`,
  ("@binding:Multivariate/complexes.ml:147:4:COMPLEX_ADD_ASSOC:0", {miz|forall x y z. x + y + z = (x + y) + z by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_ADD_LID = Miz3_inline.prove
 (`!x. Cx(&0) + x = x`,
  ("@binding:Multivariate/complexes.ml:151:4:COMPLEX_ADD_LID:0", {miz|forall x. Cx (&0) + x = x by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_ADD_LINV = Miz3_inline.prove
 (`!x. --x + x = Cx(&0)`,
  ("@binding:Multivariate/complexes.ml:155:4:COMPLEX_ADD_LINV:0", {miz|forall x. --x + x = Cx (&0) by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_MUL_SYM = Miz3_inline.prove
 (`!x y. x * y = y * x`,
  ("@binding:Multivariate/complexes.ml:159:4:COMPLEX_MUL_SYM:0", {miz|forall x y. x * y = y * x by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_MUL_ASSOC = Miz3_inline.prove
 (`!x y z. x * y * z = (x * y) * z`,
  ("@binding:Multivariate/complexes.ml:163:4:COMPLEX_MUL_ASSOC:0", {miz|forall x y z. x * y * z = (x * y) * z by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_MUL_LID = Miz3_inline.prove
 (`!x. Cx(&1) * x = x`,
  ("@binding:Multivariate/complexes.ml:167:4:COMPLEX_MUL_LID:0", {miz|forall x. Cx (&1) * x = x by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_ADD_LDISTRIB = Miz3_inline.prove
 (`!x y z. x * (y + z) = x * y + x * z`,
  ("@binding:Multivariate/complexes.ml:171:4:COMPLEX_ADD_LDISTRIB:0", {miz|forall x y z. x * (y + z) = x * y + x * z by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_ADD_AC = Miz3_inline.prove
 (`(m + n = n + m) /\ ((m + n) + p = m + n + p) /\ (m + n + p = n + m + p)`,
  ("@binding:Multivariate/complexes.ml:175:4:COMPLEX_ADD_AC:0", {miz|parameter n m p be real^2;
m + n = n + m /\ (m + n) + p = m + n + p /\ m + n + p = n + m + p by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_MUL_AC = Miz3_inline.prove
 (`(m * n = n * m) /\ ((m * n) * p = m * n * p) /\ (m * n * p = n * m * p)`,
  ("@binding:Multivariate/complexes.ml:179:4:COMPLEX_MUL_AC:0", {miz|parameter n m p be real^2;
m * n = n * m /\ (m * n) * p = m * n * p /\ m * n * p = n * m * p by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_ADD_RID = Miz3_inline.prove
 (`!x. x + Cx(&0) = x`,
  ("@binding:Multivariate/complexes.ml:183:4:COMPLEX_ADD_RID:0", {miz|forall x. x + Cx (&0) = x by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_MUL_RID = Miz3_inline.prove
 (`!x. x * Cx(&1) = x`,
  ("@binding:Multivariate/complexes.ml:187:4:COMPLEX_MUL_RID:0", {miz|forall x. x * Cx (&1) = x by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_ADD_RINV = Miz3_inline.prove
 (`!x. x + --x = Cx(&0)`,
  ("@binding:Multivariate/complexes.ml:191:4:COMPLEX_ADD_RINV:0", {miz|forall x. x + --x = Cx (&0) by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_ADD_RDISTRIB = Miz3_inline.prove
 (`!x y z. (x + y) * z = x * z + y * z`,
  ("@binding:Multivariate/complexes.ml:195:4:COMPLEX_ADD_RDISTRIB:0", {miz|forall x y z. (x + y) * z = x * z + y * z by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_EQ_ADD_LCANCEL = Miz3_inline.prove
 (`!x y z. (x + y = x + z) <=> (y = z)`,
  ("@binding:Multivariate/complexes.ml:199:4:COMPLEX_EQ_ADD_LCANCEL:0", {miz|forall x y z. x + y = x + z <=> y = z by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_EQ_ADD_RCANCEL = Miz3_inline.prove
 (`!x y z. (x + z = y + z) <=> (x = y)`,
  ("@binding:Multivariate/complexes.ml:203:4:COMPLEX_EQ_ADD_RCANCEL:0", {miz|forall x y z. x + z = y + z <=> x = y by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_MUL_RZERO = Miz3_inline.prove
 (`!x. x * Cx(&0) = Cx(&0)`,
  ("@binding:Multivariate/complexes.ml:207:4:COMPLEX_MUL_RZERO:0", {miz|forall x. x * Cx (&0) = Cx (&0) by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_MUL_LZERO = Miz3_inline.prove
 (`!x. Cx(&0) * x = Cx(&0)`,
  ("@binding:Multivariate/complexes.ml:211:4:COMPLEX_MUL_LZERO:0", {miz|forall x. Cx (&0) * x = Cx (&0) by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_NEG_NEG = Miz3_inline.prove
 (`!x. --(--x) = x`,
  ("@binding:Multivariate/complexes.ml:215:4:COMPLEX_NEG_NEG:0", {miz|forall x. -- --x = x by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_MUL_RNEG = Miz3_inline.prove
 (`!x y. x * --y = --(x * y)`,
  ("@binding:Multivariate/complexes.ml:219:4:COMPLEX_MUL_RNEG:0", {miz|forall x y. x * --y = --(x * y) by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_MUL_LNEG = Miz3_inline.prove
 (`!x y. --x * y = --(x * y)`,
  ("@binding:Multivariate/complexes.ml:223:4:COMPLEX_MUL_LNEG:0", {miz|forall x y. --x * y = --(x * y) by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_NEG_ADD = Miz3_inline.prove
 (`!x y. --(x + y) = --x + --y`,
  ("@binding:Multivariate/complexes.ml:227:4:COMPLEX_NEG_ADD:0", {miz|forall x y. --(x + y) = --x + --y by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_NEG_0 = Miz3_inline.prove
 (`--Cx(&0) = Cx(&0)`,
  ("@binding:Multivariate/complexes.ml:231:4:COMPLEX_NEG_0:0", {miz|--Cx (&0) = Cx (&0) by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_EQ_ADD_LCANCEL_0 = Miz3_inline.prove
 (`!x y. (x + y = x) <=> (y = Cx(&0))`,
  ("@binding:Multivariate/complexes.ml:235:4:COMPLEX_EQ_ADD_LCANCEL_0:0", {miz|forall x y. x + y = x <=> y = Cx (&0) by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_EQ_ADD_RCANCEL_0 = Miz3_inline.prove
 (`!x y. (x + y = y) <=> (x = Cx(&0))`,
  ("@binding:Multivariate/complexes.ml:239:4:COMPLEX_EQ_ADD_RCANCEL_0:0", {miz|forall x y. x + y = y <=> x = Cx (&0) by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_LNEG_UNIQ = Miz3_inline.prove
 (`!x y. (x + y = Cx(&0)) <=> (x = --y)`,
  ("@binding:Multivariate/complexes.ml:243:4:COMPLEX_LNEG_UNIQ:0", {miz|forall x y. x + y = Cx (&0) <=> x = --y by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_RNEG_UNIQ = Miz3_inline.prove
 (`!x y. (x + y = Cx(&0)) <=> (y = --x)`,
  ("@binding:Multivariate/complexes.ml:247:4:COMPLEX_RNEG_UNIQ:0", {miz|forall x y. x + y = Cx (&0) <=> y = --x by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_NEG_LMUL = Miz3_inline.prove
 (`!x y. --(x * y) = --x * y`,
  ("@binding:Multivariate/complexes.ml:251:4:COMPLEX_NEG_LMUL:0", {miz|forall x y. --(x * y) = --x * y by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_NEG_RMUL = Miz3_inline.prove
 (`!x y. --(x * y) = x * --y`,
  ("@binding:Multivariate/complexes.ml:255:4:COMPLEX_NEG_RMUL:0", {miz|forall x y. --(x * y) = x * --y by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_NEG_MUL2 = Miz3_inline.prove
 (`!x y. --x * --y = x * y`,
  ("@binding:Multivariate/complexes.ml:259:4:COMPLEX_NEG_MUL2:0", {miz|forall x y. --x * --y = x * y by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_SUB_ADD = Miz3_inline.prove
 (`!x y. x - y + y = x`,
  ("@binding:Multivariate/complexes.ml:263:4:COMPLEX_SUB_ADD:0", {miz|forall x y. x - y + y = x by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_SUB_ADD2 = Miz3_inline.prove
 (`!x y. y + x - y = x`,
  ("@binding:Multivariate/complexes.ml:267:4:COMPLEX_SUB_ADD2:0", {miz|forall x y. y + x - y = x by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_SUB_REFL = Miz3_inline.prove
 (`!x. x - x = Cx(&0)`,
  ("@binding:Multivariate/complexes.ml:271:4:COMPLEX_SUB_REFL:0", {miz|forall x. x - x = Cx (&0) by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_SUB_0 = Miz3_inline.prove
 (`!x y. (x - y = Cx(&0)) <=> (x = y)`,
  ("@binding:Multivariate/complexes.ml:275:4:COMPLEX_SUB_0:0", {miz|forall x y. x - y = Cx (&0) <=> x = y by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_NEG_EQ_0 = Miz3_inline.prove
 (`!x. (--x = Cx(&0)) <=> (x = Cx(&0))`,
  ("@binding:Multivariate/complexes.ml:279:4:COMPLEX_NEG_EQ_0:0", {miz|forall x. --x = Cx (&0) <=> x = Cx (&0) by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_NEG_SUB = Miz3_inline.prove
 (`!x y. --(x - y) = y - x`,
  ("@binding:Multivariate/complexes.ml:283:4:COMPLEX_NEG_SUB:0", {miz|forall x y. --(x - y) = y - x by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_ADD_SUB = Miz3_inline.prove
 (`!x y. (x + y) - x = y`,
  ("@binding:Multivariate/complexes.ml:287:4:COMPLEX_ADD_SUB:0", {miz|forall x y. (x + y) - x = y by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_NEG_EQ = Miz3_inline.prove
 (`!x y. (--x = y) <=> (x = --y)`,
  ("@binding:Multivariate/complexes.ml:291:4:COMPLEX_NEG_EQ:0", {miz|forall x y. --x = y <=> x = --y by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_NEG_MINUS1 = Miz3_inline.prove
 (`!x. --x = --Cx(&1) * x`,
  ("@binding:Multivariate/complexes.ml:295:4:COMPLEX_NEG_MINUS1:0", {miz|forall x. --x = --Cx (&1) * x by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_SUB_SUB = Miz3_inline.prove
 (`!x y. x - y - x = --y`,
  ("@binding:Multivariate/complexes.ml:299:4:COMPLEX_SUB_SUB:0", {miz|forall x y. x - y - x = --y by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_ADD2_SUB2 = Miz3_inline.prove
 (`!a b c d. (a + b) - (c + d) = a - c + b - d`,
  ("@binding:Multivariate/complexes.ml:303:4:COMPLEX_ADD2_SUB2:0", {miz|forall a b c d. (a + b) - (c + d) = a - c + b - d by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_SUB_LZERO = Miz3_inline.prove
 (`!x. Cx(&0) - x = --x`,
  ("@binding:Multivariate/complexes.ml:307:4:COMPLEX_SUB_LZERO:0", {miz|forall x. Cx (&0) - x = --x by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_SUB_RZERO = Miz3_inline.prove
 (`!x. x - Cx(&0) = x`,
  ("@binding:Multivariate/complexes.ml:311:4:COMPLEX_SUB_RZERO:0", {miz|forall x. x - Cx (&0) = x by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_SUB_LNEG = Miz3_inline.prove
 (`!x y. --x - y = --(x + y)`,
  ("@binding:Multivariate/complexes.ml:315:4:COMPLEX_SUB_LNEG:0", {miz|forall x y. --x - y = --(x + y) by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_SUB_RNEG = Miz3_inline.prove
 (`!x y. x - --y = x + y`,
  ("@binding:Multivariate/complexes.ml:319:4:COMPLEX_SUB_RNEG:0", {miz|forall x y. x - --y = x + y by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_SUB_NEG2 = Miz3_inline.prove
 (`!x y. --x - --y = y - x`,
  ("@binding:Multivariate/complexes.ml:323:4:COMPLEX_SUB_NEG2:0", {miz|forall x y. --x - --y = y - x by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_SUB_TRIANGLE = Miz3_inline.prove
 (`!a b c. a - b + b - c = a - c`,
  ("@binding:Multivariate/complexes.ml:327:4:COMPLEX_SUB_TRIANGLE:0", {miz|forall a b c. a - b + b - c = a - c by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_EQ_SUB_LADD = Miz3_inline.prove
 (`!x y z. (x = y - z) <=> (x + z = y)`,
  ("@binding:Multivariate/complexes.ml:331:4:COMPLEX_EQ_SUB_LADD:0", {miz|forall x y z. x = y - z <=> x + z = y by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_EQ_SUB_RADD = Miz3_inline.prove
 (`!x y z. (x - y = z) <=> (x = z + y)`,
  ("@binding:Multivariate/complexes.ml:335:4:COMPLEX_EQ_SUB_RADD:0", {miz|forall x y z. x - y = z <=> x = z + y by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_SUB_SUB2 = Miz3_inline.prove
 (`!x y. x - (x - y) = y`,
  ("@binding:Multivariate/complexes.ml:339:4:COMPLEX_SUB_SUB2:0", {miz|forall x y. x - (x - y) = y by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_ADD_SUB2 = Miz3_inline.prove
 (`!x y. x - (x + y) = --y`,
  ("@binding:Multivariate/complexes.ml:343:4:COMPLEX_ADD_SUB2:0", {miz|forall x y. x - (x + y) = --y by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_DIFFSQ = Miz3_inline.prove
 (`!x y. (x + y) * (x - y) = x * x - y * y`,
  ("@binding:Multivariate/complexes.ml:347:4:COMPLEX_DIFFSQ:0", {miz|forall x y. (x + y) * (x - y) = x * x - y * y by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_EQ_NEG2 = Miz3_inline.prove
 (`!x y. (--x = --y) <=> (x = y)`,
  ("@binding:Multivariate/complexes.ml:351:4:COMPLEX_EQ_NEG2:0", {miz|forall x y. --x = --y <=> x = y by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_SUB_LDISTRIB = Miz3_inline.prove
 (`!x y z. x * (y - z) = x * y - x * z`,
  ("@binding:Multivariate/complexes.ml:355:4:COMPLEX_SUB_LDISTRIB:0", {miz|forall x y z. x * (y - z) = x * y - x * z by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_SUB_RDISTRIB = Miz3_inline.prove
 (`!x y z. (x - y) * z = x * z - y * z`,
  ("@binding:Multivariate/complexes.ml:359:4:COMPLEX_SUB_RDISTRIB:0", {miz|forall x y z. (x - y) * z = x * z - y * z by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_MUL_2 = Miz3_inline.prove
 (`!x. Cx(&2) * x = x + x`,
  ("@binding:Multivariate/complexes.ml:363:4:COMPLEX_MUL_2:0", {miz|forall x. Cx (&2) * x = x + x by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Sometimes here we need to tweak non-zeroness assertions.                  *)
(* ------------------------------------------------------------------------- *)

let II_NZ = Miz3_inline.prove
 (`~(ii = Cx(&0))`,
  ("@binding:Multivariate/complexes.ml:371:4:II_NZ:0", {miz|~(ii = Cx (&0)) by (REWRITE_TAC [ii] THEN SIMPLE_COMPLEX_ARITH_TAC);
|miz}));;

let COMPLEX_MUL_LINV = Miz3_inline.prove
 (`!z. ~(z = Cx(&0)) ==> (inv(z) * z = Cx(&1))`,
  ("@binding:Multivariate/complexes.ml:375:4:COMPLEX_MUL_LINV:0", {miz|forall z. ~(z = Cx (&0)) ==> inv z * z = Cx (&1) by (REWRITE_TAC [COMPLEX_EQ_0] THEN SIMPLE_COMPLEX_ARITH_TAC);
|miz}));;

let COMPLEX_ENTIRE = Miz3_inline.prove
 (`!x y. (x * y = Cx(&0)) <=> (x = Cx(&0)) \/ (y = Cx(&0))`,
  ("@binding:Multivariate/complexes.ml:379:4:COMPLEX_ENTIRE:0", {miz|forall x y. x * y = Cx (&0) <=> x = Cx (&0) \/ y = Cx (&0) by (REWRITE_TAC [COMPLEX_EQ_0] THEN SIMPLE_COMPLEX_ARITH_TAC);
|miz}));;

let COMPLEX_MUL_RINV = Miz3_inline.prove
 (`!z. ~(z = Cx(&0)) ==> (z * inv(z) = Cx(&1))`,
  ("@binding:Multivariate/complexes.ml:383:4:COMPLEX_MUL_RINV:0", {miz|forall z. ~(z = Cx (&0)) ==> z * inv z = Cx (&1) by (REWRITE_TAC [COMPLEX_EQ_0] THEN SIMPLE_COMPLEX_ARITH_TAC);
|miz}));;

let COMPLEX_DIV_REFL = Miz3_inline.prove
 (`!x. ~(x = Cx(&0)) ==> (x / x = Cx(&1))`,
  ("@binding:Multivariate/complexes.ml:387:4:COMPLEX_DIV_REFL:0", {miz|forall x. ~(x = Cx (&0)) ==> x / x = Cx (&1) by (REWRITE_TAC [COMPLEX_EQ_0] THEN SIMPLE_COMPLEX_ARITH_TAC);
|miz}));;

let COMPLEX_VEC_0 = Miz3_inline.prove
 (`vec 0 = Cx(&0)`,
  ("@binding:Multivariate/complexes.ml:391:4:COMPLEX_VEC_0:0", {miz|vec 0 = Cx (&0) by SIMP_TAC
  [CART_EQ; VEC_COMPONENT; CX_DEF; complex; DIMINDEX_2; FORALL_2; VECTOR_2];
|miz}));;

let COMPLEX_CMUL = Miz3_inline.prove
 (`!c x. c % x = Cx(c) * x`,
  ("@binding:Multivariate/complexes.ml:396:4:COMPLEX_CMUL:0", {miz|forall c x. c % x = Cx c * x
proof
  (((!) :(real->bool)->bool)
   (\(c :real).
    (((!) :(real^2->bool)->bool)
     (\(x :real^2).
      ((((/\) :bool->bool->bool)
        ((((=) :real->real->bool)
          (((real_mul :real->real->real) (c :real))
           (((($) :real^2->num->real) (x :real^2))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
         (((real_sub :real->real->real)
           (((real_mul :real->real->real) (c :real))
            (((($) :real^2->num->real) (x :real^2))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
          (((real_mul :real->real->real)
            ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
           (((($) :real^2->num->real) (x :real^2))
            ((NUMERAL :num->num)
             ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
       ((((=) :real->real->bool)
         (((real_mul :real->real->real) (c :real))
          (((($) :real^2->num->real) (x :real^2))
           ((NUMERAL :num->num)
            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
        (((real_add :real->real->real)
          (((real_mul :real->real->real) (c :real))
           (((($) :real^2->num->real) (x :real^2))
            ((NUMERAL :num->num)
             ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
         (((real_mul :real->real->real)
           ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
          (((($) :real^2->num->real) (x :real^2))
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))))) [sufficient] by REAL_ARITH_TAC;
qed by SIMP_TAC
  [CART_EQ;
  VECTOR_MUL_COMPONENT;
  CX_DEF;
  complex;
  complex_mul;
  DIMINDEX_2;
  FORALL_2;
  IM_DEF;
  RE_DEF;
  VECTOR_2], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* More about powers.                                                        *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_POW_ADD = Miz3_inline.prove
 (`!x m n. x pow (m + n) = x pow m * x pow n`,
  ("@binding:Multivariate/complexes.ml:406:4:COMPLEX_POW_ADD:0", {miz|forall x m n. x pow (m + n) = x pow m * x pow n
proof
  let x be real^2;
  forall n. x pow (0 + n) = x pow 0 * x pow n [base] by ASM_REWRITE_TAC
    [ADD_CLAUSES; complex_pow; COMPLEX_MUL_LID; COMPLEX_MUL_ASSOC];
  now [step]
    let m be num;
    assume forall n. x pow (m + n) = x pow m * x pow n [hyp];
    thus forall n. x pow (SUC m + n) = x pow SUC m * x pow n by ASM_REWRITE_TAC
      [ADD_CLAUSES; complex_pow; COMPLEX_MUL_LID; COMPLEX_MUL_ASSOC], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let COMPLEX_POW_POW = Miz3_inline.prove
 (`!x m n. (x pow m) pow n = x pow (m * n)`,
  ("@binding:Multivariate/complexes.ml:412:4:COMPLEX_POW_POW:0", {miz|forall x m n. x pow m pow n = x pow (m * n)
proof
  let x be real^2;
  let m be num;
  x pow m pow 0 = x pow (m * 0) [base] by ASM_REWRITE_TAC [complex_pow; MULT_CLAUSES; COMPLEX_POW_ADD];
  now [step]
    let n be num;
    assume x pow m pow n = x pow (m * n) [hyp];
    thus x pow m pow SUC n = x pow (m * SUC n) by ASM_REWRITE_TAC [complex_pow; MULT_CLAUSES; COMPLEX_POW_ADD], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let COMPLEX_POW_1 = Miz3_inline.prove
 (`!x. x pow 1 = x`,
  ("@binding:Multivariate/complexes.ml:417:4:COMPLEX_POW_1:0", {miz|forall x. x pow 1 = x by (REWRITE_TAC [num_CONV `1`] THEN REWRITE_TAC [complex_pow; COMPLEX_MUL_RID]);
|miz}));;

let COMPLEX_POW_2 = Miz3_inline.prove
 (`!x. x pow 2 = x * x`,
  ("@binding:Multivariate/complexes.ml:421:4:COMPLEX_POW_2:0", {miz|forall x. x pow 2 = x * x by REWRITE_TAC [num_CONV `2`; complex_pow; COMPLEX_POW_1];
|miz}));;

let COMPLEX_POW_NEG = Miz3_inline.prove
 (`!x n. (--x) pow n = if EVEN n then x pow n else --(x pow n)`,
  ("@binding:Multivariate/complexes.ml:425:4:COMPLEX_POW_NEG:0", {miz|forall x n. --x pow n = (if EVEN n then x pow n else --(x pow n))
proof
  let x be real^2;
  --x pow 0 = (if EVEN 0 then x pow 0 else --(x pow 0)) [base] by ASM_REWRITE_TAC [complex_pow; EVEN];
  now [step]
    let n be num;
    assume --x pow n = (if EVEN n then x pow n else --(x pow n)) [hyp];
    thus --x pow SUC n = (if EVEN (SUC n) then x pow SUC n else --(x pow SUC n))
    proof
      --x * (if EVEN n then x pow n else --(x pow n)) =
      (if ~EVEN n then x * x pow n else --(x * x pow n)) [sufficient]
      proof
        cases;
        suppose EVEN n [case_hyp];
        qed by ASM_REWRITE_TAC [COMPLEX_MUL_RNEG; COMPLEX_MUL_LNEG; COMPLEX_NEG_NEG], case_hyp;
        suppose ~EVEN n [case_hyp2];
        qed by ASM_REWRITE_TAC [COMPLEX_MUL_RNEG; COMPLEX_MUL_LNEG; COMPLEX_NEG_NEG], case_hyp2;
      end;
    qed by ASM_REWRITE_TAC [complex_pow; EVEN], hyp, sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let COMPLEX_POW_ONE = Miz3_inline.prove
 (`!n. Cx(&1) pow n = Cx(&1)`,
  ("@binding:Multivariate/complexes.ml:432:4:COMPLEX_POW_ONE:0", {miz|forall n. Cx (&1) pow n = Cx (&1)
proof
  Cx (&1) pow 0 = Cx (&1) [base] by ASM_REWRITE_TAC [complex_pow; COMPLEX_MUL_LID];
  now [step]
    let n be num;
    assume Cx (&1) pow n = Cx (&1) [hyp];
    thus Cx (&1) pow SUC n = Cx (&1) by ASM_REWRITE_TAC [complex_pow; COMPLEX_MUL_LID], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let COMPLEX_POW_MUL = Miz3_inline.prove
 (`!x y n. (x * y) pow n = (x pow n) * (y pow n)`,
  ("@binding:Multivariate/complexes.ml:436:4:COMPLEX_POW_MUL:0", {miz|forall x y n. (x * y) pow n = x pow n * y pow n
proof
  let x be real^2;
  let y be real^2;
  (x * y) pow 0 = x pow 0 * y pow 0 [base] by ASM_REWRITE_TAC [complex_pow; COMPLEX_MUL_LID; COMPLEX_MUL_AC];
  now [step]
    let n be num;
    assume (x * y) pow n = x pow n * y pow n [hyp];
    thus (x * y) pow SUC n = x pow SUC n * y pow SUC n by ASM_REWRITE_TAC [complex_pow; COMPLEX_MUL_LID; COMPLEX_MUL_AC], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let COMPLEX_POW_II_2 = Miz3_inline.prove
 (`ii pow 2 = --Cx(&1)`,
  ("@binding:Multivariate/complexes.ml:441:4:COMPLEX_POW_II_2:0", {miz|ii pow 2 = --Cx (&1) by (REWRITE_TAC [ii; COMPLEX_POW_2; complex_mul; CX_DEF; RE; IM; complex_neg] THEN CONV_TAC REAL_RAT_REDUCE_CONV);
|miz}));;

let COMPLEX_POW_EQ_0 = Miz3_inline.prove
 (`!x n. (x pow n = Cx(&0)) <=> (x = Cx(&0)) /\ ~(n = 0)`,
  ("@binding:Multivariate/complexes.ml:446:4:COMPLEX_POW_EQ_0:0", {miz|forall x n. x pow n = Cx (&0) <=> x = Cx (&0) /\ ~(n = 0)
proof
  let x be real^2;
  x pow 0 = Cx (&0) <=> x = Cx (&0) /\ ~(0 = 0) [base]
  proof
    ~(Cx (&1) = Cx (&0)) [sufficient] by SIMPLE_COMPLEX_ARITH_TAC;
  qed by ASM_REWRITE_TAC [NOT_SUC; complex_pow; COMPLEX_ENTIRE], sufficient;
  now [step]
    let n be num;
    assume x pow n = Cx (&0) <=> x = Cx (&0) /\ ~(n = 0) [hyp];
    thus x pow SUC n = Cx (&0) <=> x = Cx (&0) /\ ~(SUC n = 0) by (ASM_REWRITE_TAC [NOT_SUC; complex_pow; COMPLEX_ENTIRE] THEN CONV_TAC TAUT), hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let COMPLEX_POW_ZERO = Miz3_inline.prove
 (`!n. Cx(&0) pow n = if n = 0 then Cx(&1) else Cx(&0)`,
  ("@binding:Multivariate/complexes.ml:452:4:COMPLEX_POW_ZERO:0", {miz|forall n. Cx (&0) pow n = (if n = 0 then Cx (&1) else Cx (&0))
proof
  Cx (&0) pow 0 = (if 0 = 0 then Cx (&1) else Cx (&0)) [base] by REWRITE_TAC [complex_pow; COMPLEX_MUL_LZERO; NOT_SUC];
  now [step]
    let n be num;
    thus Cx (&0) pow SUC n = (if SUC n = 0 then Cx (&1) else Cx (&0)) by REWRITE_TAC [complex_pow; COMPLEX_MUL_LZERO; NOT_SUC];
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Homomorphic embedding properties for Cx mapping.                          *)
(* ------------------------------------------------------------------------- *)

let CX_INJ = Miz3_inline.prove
 (`!x y. (Cx(x) = Cx(y)) <=> (x = y)`,
  ("@binding:Multivariate/complexes.ml:460:4:CX_INJ:0", {miz|forall x y. Cx x = Cx y <=> x = y by REWRITE_TAC [CX_DEF; COMPLEX_EQ; RE; IM];
|miz}));;

let CX_NEG = Miz3_inline.prove
 (`!x. Cx(--x) = --(Cx(x))`,
  ("@binding:Multivariate/complexes.ml:464:4:CX_NEG:0", {miz|forall x. Cx (--x) = --Cx x by REWRITE_TAC [CX_DEF; complex_neg; RE; IM; REAL_NEG_0];
|miz}));;

let CX_ADD = Miz3_inline.prove
 (`!x y. Cx(x + y) = Cx(x) + Cx(y)`,
  ("@binding:Multivariate/complexes.ml:468:4:CX_ADD:0", {miz|forall x y. Cx (x + y) = Cx x + Cx y by REWRITE_TAC [CX_DEF; complex_add; RE; IM; REAL_ADD_LID];
|miz}));;

let CX_SUB = Miz3_inline.prove
 (`!x y. Cx(x - y) = Cx(x) - Cx(y)`,
  ("@binding:Multivariate/complexes.ml:472:4:CX_SUB:0", {miz|forall x y. Cx (x - y) = Cx x - Cx y by REWRITE_TAC [complex_sub; real_sub; CX_ADD; CX_NEG];
|miz}));;

let CX_INV = Miz3_inline.prove
 (`!x. Cx(inv x) = inv(Cx x)`,
  ("@binding:Multivariate/complexes.ml:476:4:CX_INV:0", {miz|forall x. Cx (inv x) = inv (Cx x)
proof
  let x be real;
  inv x = x / (x pow 2 + &0 pow 2) /\ &0 = -- &0 / (x pow 2 + &0 pow 2) [sufficient]
  proof
    cases;
    suppose x = &0 [case_hyp];
    qed by (ASM_REWRITE_TAC [] THEN CONV_TAC REAL_RAT_REDUCE_CONV), case_hyp;
    suppose ~(x = &0) [case_hyp2];
      ~(x = &0) ==> inv x = x / (x pow 2 + &0) /\ &0 = &0 / (x pow 2 + &0) [sufficient3] by CONV_TAC REAL_FIELD;
      inv x = x / (x pow 2 + &0) /\ &0 = &0 / (x pow 2 + &0) [sufficient2] by MATCH_MP_TAC, sufficient3, case_hyp2;
    qed by CONV_TAC REAL_RAT_REDUCE_CONV, case_hyp2, sufficient2;
  end;
qed by REWRITE_TAC [CX_DEF; complex_inv; RE; IM; COMPLEX_EQ], sufficient;
|miz}));;

let CX_MUL = Miz3_inline.prove
 (`!x y. Cx(x * y) = Cx(x) * Cx(y)`,
  ("@binding:Multivariate/complexes.ml:483:4:CX_MUL:0", {miz|forall x y. Cx (x * y) = Cx x * Cx y by REWRITE_TAC [CX_DEF; complex_mul; RE; IM; REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_SUB_RZERO; REAL_ADD_RID];
|miz}));;

let CX_POW = Miz3_inline.prove
 (`!x n. Cx(x pow n) = Cx(x) pow n`,
  ("@binding:Multivariate/complexes.ml:488:4:CX_POW:0", {miz|forall x n. Cx (x pow n) = Cx x pow n
proof
  let x be real;
  Cx (x pow 0) = Cx x pow 0 [base] by ASM_REWRITE_TAC [complex_pow; real_pow; CX_MUL];
  now [step]
    let n be num;
    assume Cx (x pow n) = Cx x pow n [hyp];
    thus Cx (x pow SUC n) = Cx x pow SUC n by ASM_REWRITE_TAC [complex_pow; real_pow; CX_MUL], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let CX_DIV = Miz3_inline.prove
 (`!x y. Cx(x / y) = Cx(x) / Cx(y)`,
  ("@binding:Multivariate/complexes.ml:493:4:CX_DIV:0", {miz|forall x y. Cx (x / y) = Cx x / Cx y by REWRITE_TAC [complex_div; real_div; CX_MUL; CX_INV];
|miz}));;

let CX_ABS = Miz3_inline.prove
 (`!x. Cx(abs x) = Cx(norm(Cx(x)))`,
  ("@binding:Multivariate/complexes.ml:497:4:CX_ABS:0", {miz|forall x. Cx (abs x) = Cx (norm (Cx x))
proof
  forall x. abs x = sqrt (x pow 2 + &0 pow 2) [sufficient] by (REWRITE_TAC [REAL_POW_2; REAL_MUL_LZERO; REAL_ADD_RID] THEN REWRITE_TAC [GSYM REAL_POW_2; POW_2_SQRT_ABS]);
qed by REWRITE_TAC [CX_DEF; complex_norm; COMPLEX_EQ; RE; IM], sufficient;
|miz}));;

let COMPLEX_NORM_CX = Miz3_inline.prove
 (`!x. norm(Cx(x)) = abs(x)`,
  ("@binding:Multivariate/complexes.ml:503:4:COMPLEX_NORM_CX:0", {miz|forall x. norm (Cx x) = abs x by REWRITE_TAC [GSYM CX_INJ; CX_ABS];
|miz}));;

let DIST_CX = Miz3_inline.prove
 (`!x y. dist(Cx x,Cx y) = abs(x - y)`,
  ("@binding:Multivariate/complexes.ml:507:4:DIST_CX:0", {miz|forall x y. dist (Cx x,Cx y) = abs (x - y) by REWRITE_TAC [dist; GSYM CX_SUB; COMPLEX_NORM_CX];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Some "linear" things hold for Re and Im too.                              *)
(* ------------------------------------------------------------------------- *)

let RE_CX = Miz3_inline.prove
 (`!x. Re(Cx x) = x`,
  ("@binding:Multivariate/complexes.ml:515:4:RE_CX:0", {miz|forall x. Re (Cx x) = x by REWRITE_TAC [RE; CX_DEF];
|miz}));;

let RE_NEG = Miz3_inline.prove
 (`!x. Re(--x) = --Re(x)`,
  ("@binding:Multivariate/complexes.ml:519:4:RE_NEG:0", {miz|forall x. Re (--x) = --Re x by REWRITE_TAC [complex_neg; RE];
|miz}));;

let RE_ADD = Miz3_inline.prove
 (`!x y. Re(x + y) = Re(x) + Re(y)`,
  ("@binding:Multivariate/complexes.ml:523:4:RE_ADD:0", {miz|forall x y. Re (x + y) = Re x + Re y by REWRITE_TAC [complex_add; RE];
|miz}));;

let RE_SUB = Miz3_inline.prove
 (`!x y. Re(x - y) = Re(x) - Re(y)`,
  ("@binding:Multivariate/complexes.ml:527:4:RE_SUB:0", {miz|forall x y. Re (x - y) = Re x - Re y by REWRITE_TAC [complex_sub; real_sub; RE_ADD; RE_NEG];
|miz}));;

let IM_CX = Miz3_inline.prove
 (`!x. Im(Cx x) = &0`,
  ("@binding:Multivariate/complexes.ml:531:4:IM_CX:0", {miz|forall x. Im (Cx x) = &0 by REWRITE_TAC [IM; CX_DEF];
|miz}));;

let IM_NEG = Miz3_inline.prove
 (`!x. Im(--x) = --Im(x)`,
  ("@binding:Multivariate/complexes.ml:535:4:IM_NEG:0", {miz|forall x. Im (--x) = --Im x by REWRITE_TAC [complex_neg; IM];
|miz}));;

let IM_ADD = Miz3_inline.prove
 (`!x y. Im(x + y) = Im(x) + Im(y)`,
  ("@binding:Multivariate/complexes.ml:539:4:IM_ADD:0", {miz|forall x y. Im (x + y) = Im x + Im y by REWRITE_TAC [complex_add; IM];
|miz}));;

let IM_SUB = Miz3_inline.prove
 (`!x y. Im(x - y) = Im(x) - Im(y)`,
  ("@binding:Multivariate/complexes.ml:543:4:IM_SUB:0", {miz|forall x y. Im (x - y) = Im x - Im y by REWRITE_TAC [complex_sub; real_sub; IM_ADD; IM_NEG];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* An "expansion" theorem into the traditional notation.                     *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_EXPAND = Miz3_inline.prove
 (`!z. z = Cx(Re z) + ii * Cx(Im z)`,
  ("@binding:Multivariate/complexes.ml:551:4:COMPLEX_EXPAND:0", {miz|forall z. z = Cx (Re z) + ii * Cx (Im z) by (REWRITE_TAC [ii] THEN SIMPLE_COMPLEX_ARITH_TAC);
|miz}));;

let COMPLEX_TRAD = Miz3_inline.prove
 (`!x y. complex(x,y) = Cx(x) + ii * Cx(y)`,
  ("@binding:Multivariate/complexes.ml:555:4:COMPLEX_TRAD:0", {miz|forall x y. complex (x,y) = Cx x + ii * Cx y by (REWRITE_TAC [ii] THEN SIMPLE_COMPLEX_ARITH_TAC);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Real and complex parts of ii and multiples.                               *)
(* ------------------------------------------------------------------------- *)

let RE_II = Miz3_inline.prove
 (`Re ii = &0`,
  ("@binding:Multivariate/complexes.ml:563:4:RE_II:0", {miz|Re ii = &0 by (REWRITE_TAC [ii] THEN SIMPLE_COMPLEX_ARITH_TAC);
|miz}));;

let IM_II = Miz3_inline.prove
 (`Im ii = &1`,
  ("@binding:Multivariate/complexes.ml:567:4:IM_II:0", {miz|Im ii = &1 by (REWRITE_TAC [ii] THEN SIMPLE_COMPLEX_ARITH_TAC);
|miz}));;

let RE_MUL_II = Miz3_inline.prove
 (`!z. Re(z * ii) = --(Im z) /\ Re(ii * z) = --(Im z)`,
  ("@binding:Multivariate/complexes.ml:571:4:RE_MUL_II:0", {miz|forall z. Re (z * ii) = --Im z /\ Re (ii * z) = --Im z by (REWRITE_TAC [ii] THEN SIMPLE_COMPLEX_ARITH_TAC);
|miz}));;

let IM_MUL_II = Miz3_inline.prove
 (`!z. Im(z * ii) = Re z /\ Im(ii * z) = Re z`,
  ("@binding:Multivariate/complexes.ml:575:4:IM_MUL_II:0", {miz|forall z. Im (z * ii) = Re z /\ Im (ii * z) = Re z by (REWRITE_TAC [ii] THEN SIMPLE_COMPLEX_ARITH_TAC);
|miz}));;

let COMPLEX_NORM_II = Miz3_inline.prove
 (`norm ii = &1`,
  ("@binding:Multivariate/complexes.ml:579:4:COMPLEX_NORM_II:0", {miz|norm ii = &1
proof
  sqrt (&0 pow 2 + &1 pow 2) = &1 [sufficient] by (CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC [SQRT_1]);
qed by REWRITE_TAC [complex_norm; RE_II; IM_II], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Limited "multiplicative" theorems for Re and Im.                          *)
(* ------------------------------------------------------------------------- *)

let RE_CMUL = Miz3_inline.prove
 (`!a z. Re(a % z) = a * Re z`,
  ("@binding:Multivariate/complexes.ml:588:4:RE_CMUL:0", {miz|forall a z. Re (a % z) = a * Re z by SIMP_TAC [RE_DEF; VECTOR_MUL_COMPONENT; DIMINDEX_2; ARITH];
|miz}));;

let IM_CMUL = Miz3_inline.prove
 (`!a z. Im(a % z) = a * Im z`,
  ("@binding:Multivariate/complexes.ml:592:4:IM_CMUL:0", {miz|forall a z. Im (a % z) = a * Im z by SIMP_TAC [IM_DEF; VECTOR_MUL_COMPONENT; DIMINDEX_2; ARITH];
|miz}));;

let RE_MUL_CX = Miz3_inline.prove
 (`!x z. Re(Cx(x) * z) = x * Re z /\
         Re(z * Cx(x)) = Re z * x`,
  ("@binding:Multivariate/complexes.ml:596:4:RE_MUL_CX:0", {miz|forall x z. Re (Cx x * z) = x * Re z /\ Re (z * Cx x) = Re z * x by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let IM_MUL_CX = Miz3_inline.prove
 (`!x z. Im(Cx(x) * z) = x * Im z /\
         Im(z * Cx(x)) = Im z * x`,
  ("@binding:Multivariate/complexes.ml:601:4:IM_MUL_CX:0", {miz|forall x z. Im (Cx x * z) = x * Im z /\ Im (z * Cx x) = Im z * x by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let RE_DIV_CX = Miz3_inline.prove
 (`!z x. Re(z / Cx(x)) = Re(z) / x`,
  ("@binding:Multivariate/complexes.ml:606:4:RE_DIV_CX:0", {miz|forall z x. Re (z / Cx x) = Re z / x by REWRITE_TAC [complex_div; real_div; GSYM CX_INV; RE_MUL_CX];
|miz}));;

let IM_DIV_CX = Miz3_inline.prove
 (`!z x. Im(z / Cx(x)) = Im(z) / x`,
  ("@binding:Multivariate/complexes.ml:610:4:IM_DIV_CX:0", {miz|forall z x. Im (z / Cx x) = Im z / x by REWRITE_TAC [complex_div; real_div; GSYM CX_INV; IM_MUL_CX];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Syntax constructors etc. for complex constants.                           *)
(* ------------------------------------------------------------------------- *)

let is_complex_const =
  let cx_tm = `Cx` in
  fun tm ->
    is_comb tm &&
    let l,r = dest_comb tm in l = cx_tm && is_ratconst r;;

let dest_complex_const =
  let cx_tm = `Cx` in
  fun tm ->
    let l,r = dest_comb tm in
    if l = cx_tm then rat_of_term r
    else failwith "dest_complex_const";;

let mk_complex_const =
  let cx_tm = `Cx` in
  fun r ->
    mk_comb(cx_tm,term_of_rat r);;

(* ------------------------------------------------------------------------- *)
(* Conversions for arithmetic on complex constants.                          *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_RAT_EQ_CONV =
  GEN_REWRITE_CONV I [CX_INJ] THENC REAL_RAT_EQ_CONV;;

let COMPLEX_RAT_MUL_CONV =
  GEN_REWRITE_CONV I [GSYM CX_MUL] THENC RAND_CONV REAL_RAT_MUL_CONV;;

let COMPLEX_RAT_ADD_CONV =
  GEN_REWRITE_CONV I [GSYM CX_ADD] THENC RAND_CONV REAL_RAT_ADD_CONV;;

let COMPLEX_RAT_POW_CONV =
  let x_tm = `x:real`
  and n_tm = `n:num` in
  let pth = SYM(SPECL [x_tm; n_tm] CX_POW) in
  fun tm ->
    let lop,r = dest_comb tm in
    let op,bod = dest_comb lop in
    let th1 = INST [rand bod,x_tm; r,n_tm] pth in
    let tm1,tm2 = dest_comb(concl th1) in
    if rand tm1 <> tm then failwith "COMPLEX_RAT_POW_CONV" else
    let tm3,tm4 = dest_comb tm2 in
    TRANS th1 (AP_TERM tm3 (REAL_RAT_REDUCE_CONV tm4));;

(* ------------------------------------------------------------------------- *)
(* Complex polynomial normalizer.                                            *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_POLY_CLAUSES = Miz3_inline.prove
 (`(!x y z. x + (y + z) = (x + y) + z) /\
   (!x y. x + y = y + x) /\
   (!x. Cx(&0) + x = x) /\
   (!x y z. x * (y * z) = (x * y) * z) /\
   (!x y. x * y = y * x) /\
   (!x. Cx(&1) * x = x) /\
   (!x. Cx(&0) * x = Cx(&0)) /\
   (!x y z. x * (y + z) = x * y + x * z) /\
   (!x. x pow 0 = Cx(&1)) /\
   (!x n. x pow (SUC n) = x * x pow n)`,
  ("@binding:Multivariate/complexes.ml:666:4:COMPLEX_POLY_CLAUSES:0", {miz|(forall x y z. x + y + z = (x + y) + z) /\
(forall x y. x + y = y + x) /\
(forall x. Cx (&0) + x = x) /\
(forall x y z. x * y * z = (x * y) * z) /\
(forall x y. x * y = y * x) /\
(forall x. Cx (&1) * x = x) /\
(forall x. Cx (&0) * x = Cx (&0)) /\
(forall x y z. x * (y + z) = x * y + x * z) /\
(forall x. x pow 0 = Cx (&1)) /\
(forall x n. x pow SUC n = x * x pow n) by (REWRITE_TAC [complex_pow] THEN SIMPLE_COMPLEX_ARITH_TAC);
|miz}))
and COMPLEX_POLY_NEG_CLAUSES = Miz3_inline.prove
 (`(!x. --x = Cx(-- &1) * x) /\
   (!x y. x - y = x + Cx(-- &1) * y)`,
  ("@binding:Multivariate/complexes.ml:678:4:COMPLEX_POLY_NEG_CLAUSES:0", {miz|(forall x. --x = Cx (-- &1) * x) /\
(forall x y. x - y = x + Cx (-- &1) * y) by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_POLY_NEG_CONV,COMPLEX_POLY_ADD_CONV,COMPLEX_POLY_SUB_CONV,
    COMPLEX_POLY_MUL_CONV,COMPLEX_POLY_POW_CONV,COMPLEX_POLY_CONV =
  SEMIRING_NORMALIZERS_CONV COMPLEX_POLY_CLAUSES COMPLEX_POLY_NEG_CLAUSES
   (is_complex_const,
    COMPLEX_RAT_ADD_CONV,COMPLEX_RAT_MUL_CONV,COMPLEX_RAT_POW_CONV)
   (<);;

(* ------------------------------------------------------------------------- *)
(* Extend it to handle "inv" and division, by constants after normalization. *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_RAT_INV_CONV =
  REWR_CONV(GSYM CX_INV) THENC RAND_CONV REAL_RAT_INV_CONV;;

let COMPLEX_POLY_CONV =
  let neg_tm = `(--):complex->complex`
  and inv_tm = `inv:complex->complex`
  and add_tm = `(+):complex->complex->complex`
  and sub_tm = `(-):complex->complex->complex`
  and mul_tm = `(*):complex->complex->complex`
  and div_tm = `(/):complex->complex->complex`
  and pow_tm = `(pow):complex->num->complex`
  and div_conv = REWR_CONV complex_div in
  let rec COMPLEX_POLY_CONV tm =
    if not(is_comb tm) || is_ratconst tm then REFL tm else
    let lop,r = dest_comb tm in
    if lop = neg_tm then
      let th1 = AP_TERM lop (COMPLEX_POLY_CONV r) in
      TRANS th1 (COMPLEX_POLY_NEG_CONV (rand(concl th1)))
    else if lop = inv_tm then
      let th1 = AP_TERM lop (COMPLEX_POLY_CONV r) in
      TRANS th1 (TRY_CONV COMPLEX_RAT_INV_CONV (rand(concl th1)))
    else if not(is_comb lop) then REFL tm else
    let op,l = dest_comb lop in
    if op = pow_tm then
      let th1 = AP_THM (AP_TERM op (COMPLEX_POLY_CONV l)) r in
      TRANS th1 (TRY_CONV COMPLEX_POLY_POW_CONV (rand(concl th1)))
    else if op = add_tm || op = mul_tm || op = sub_tm then
      let th1 = MK_COMB(AP_TERM op (COMPLEX_POLY_CONV l),
                        COMPLEX_POLY_CONV r) in
      let fn = if op = add_tm then COMPLEX_POLY_ADD_CONV
               else if op = mul_tm then COMPLEX_POLY_MUL_CONV
               else COMPLEX_POLY_SUB_CONV in
      TRANS th1 (fn (rand(concl th1)))
    else if op = div_tm then
      let th1 = div_conv tm in
      TRANS th1 (COMPLEX_POLY_CONV (rand(concl th1)))
    else REFL tm in
  COMPLEX_POLY_CONV;;

(* ------------------------------------------------------------------------- *)
(* Complex number version of usual ring procedure.                           *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_RING,complex_ideal_cofactors =
  let COMPLEX_INTEGRAL = Miz3_inline.prove
   (`(!x. Cx(&0) * x = Cx(&0)) /\
     (!x y z. (x + y = x + z) <=> (y = z)) /\
     (!w x y z. (w * y + x * z = w * z + x * y) <=> (w = x) \/ (y = z))`,
    ("@binding:Multivariate/complexes.ml:738:25:__miz3_local_24048:0", {miz|(forall x. Cx (&0) * x = Cx (&0)) /\
(forall x y z. x + y = x + z <=> y = z) /\
(forall w x y z. w * y + x * z = w * z + x * y <=> w = x \/ y = z)
proof
  (forall x y z. x + y = x + z <=> y = z) /\
  (forall w x y z. w - x = Cx (&0) \/ y - z = Cx (&0) <=> w = x \/ y = z) [sufficient] by SIMPLE_COMPLEX_ARITH_TAC;
qed by REWRITE_TAC
  [COMPLEX_ENTIRE;
  SIMPLE_COMPLEX_ARITH
    `(w * y + x * z = w * z + x * y) <=>
      (w - x) * (y - z) = Cx(&0)`], sufficient;
|miz}))
  and COMPLEX_RABINOWITSCH = Miz3_inline.prove
   (`!x y:complex. ~(x = y) <=> ?z. (x - y) * z = Cx(&1)`,
    ("@binding:Multivariate/complexes.ml:746:29:__miz3_local_24402:0", {miz|forall x y. ~(x = y) <=> (exists z. (x - y) * z = Cx (&1))
proof
  let x y be real^2;
  ~(x - y = Cx (&0)) <=> (exists z. (x - y) * z = Cx (&1)) [sufficient] by MESON_TAC
    [COMPLEX_MUL_RINV;
    COMPLEX_MUL_LZERO;
    SIMPLE_COMPLEX_ARITH `~(Cx(&1) = Cx(&0))`];
qed by GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV) [GSYM COMPLEX_SUB_0], sufficient;
|miz}))
  and COMPLEX_IIII = Miz3_inline.prove
   (`ii * ii + Cx(&1) = Cx(&0)`,
    ("@binding:Multivariate/complexes.ml:752:21:__miz3_local_24691:0", {miz|ii * ii + Cx (&1) = Cx (&0)
proof
  &0 * &0 - &1 * &1 + &1 = &0 [first] by REAL_ARITH_TAC;
  (&0 * &1 + &1 * &0) + &0 = &0 [second] by REAL_ARITH_TAC;
  &0 * &0 - &1 * &1 + &1,(&0 * &1 + &1 * &0) + &0 = &0,&0 [sufficient2] by BINOP_TAC, first, second;
  complex (&0 * &0 - &1 * &1 + &1,(&0 * &1 + &1 * &0) + &0) =
  complex (&0,&0) [sufficient] by AP_TERM_TAC, sufficient2;
qed by REWRITE_TAC [ii; CX_DEF; complex_mul; complex_add; RE; IM], sufficient;
|miz})) in
  let ring,ideal =
    RING_AND_IDEAL_CONV
        (dest_complex_const,mk_complex_const,COMPLEX_RAT_EQ_CONV,
         `(--):complex->complex`,`(+):complex->complex->complex`,
         `(-):complex->complex->complex`,`(inv):complex->complex`,
         `(*):complex->complex->complex`,`(/):complex->complex->complex`,
         `(pow):complex->num->complex`,
         COMPLEX_INTEGRAL,COMPLEX_RABINOWITSCH,COMPLEX_POLY_CONV)
  and ii_tm = `ii` and iiii_tm = concl COMPLEX_IIII in
  (fun tm -> if free_in ii_tm tm then
             MP (ring (mk_imp(iiii_tm,tm))) COMPLEX_IIII
             else ring tm),
  ideal;;

(* ------------------------------------------------------------------------- *)
(* Most basic properties of inverses.                                        *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_INV_0 = Miz3_inline.prove
 (`inv(Cx(&0)) = Cx(&0)`,
  ("@binding:Multivariate/complexes.ml:774:4:COMPLEX_INV_0:0", {miz|inv (Cx (&0)) = Cx (&0) by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_INV_1 = Miz3_inline.prove
 (`inv(Cx(&1)) = Cx(&1)`,
  ("@binding:Multivariate/complexes.ml:778:4:COMPLEX_INV_1:0", {miz|inv (Cx (&1)) = Cx (&1) by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_INV_MUL = Miz3_inline.prove
 (`!w z. inv(w * z) = inv(w) * inv(z)`,
  ("@binding:Multivariate/complexes.ml:782:4:COMPLEX_INV_MUL:0", {miz|!(w:real^2) (z:real^2).
    (complex_inv:real^2->real^2)
    ((complex_mul:real^2->real^2->real^2) (w:real^2) (z:real^2)) =
    (complex_mul:real^2->real^2->real^2)
    ((complex_inv:real^2->real^2) (w:real^2))
    ((complex_inv:real^2->real^2) (z:real^2)) [1]
proof
  let w z be real^2;
  (z:real^2) = (Cx:real->real^2) ((real_of_num:num->real)0)
  ==> (w:real^2) = (Cx:real->real^2) ((real_of_num:num->real)0)
  ==> (complex_inv:real^2->real^2)
      ((complex_mul:real^2->real^2->real^2) (w:real^2) (z:real^2)) =
      (complex_mul:real^2->real^2->real^2)
      ((complex_inv:real^2->real^2) (w:real^2))
      ((complex_inv:real^2->real^2) (z:real^2)) [2]
  proof
    assume (z:real^2) = (Cx:real->real^2) ((real_of_num:num->real)0) [3];
    assume (w:real^2) = (Cx:real->real^2) ((real_of_num:num->real)0) [4];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [COMPLEX_INV_0; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO]),4,3;
  ~((z:real^2) = (Cx:real->real^2) ((real_of_num:num->real)0))
  ==> (w:real^2) = (Cx:real->real^2) ((real_of_num:num->real)0)
  ==> (complex_inv:real^2->real^2)
      ((complex_mul:real^2->real^2->real^2) (w:real^2) (z:real^2)) =
      (complex_mul:real^2->real^2->real^2)
      ((complex_inv:real^2->real^2) (w:real^2))
      ((complex_inv:real^2->real^2) (z:real^2)) [5]
  proof
    assume ~((z:real^2) = (Cx:real->real^2) ((real_of_num:num->real)0)) [6];
    assume (w:real^2) = (Cx:real->real^2) ((real_of_num:num->real)0) [7];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [COMPLEX_INV_0; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO]),7,6;
  (z:real^2) = (Cx:real->real^2) ((real_of_num:num->real)0)
  ==> ~((w:real^2) = (Cx:real->real^2) ((real_of_num:num->real)0))
  ==> (complex_inv:real^2->real^2)
      ((complex_mul:real^2->real^2->real^2) (w:real^2) (z:real^2)) =
      (complex_mul:real^2->real^2->real^2)
      ((complex_inv:real^2->real^2) (w:real^2))
      ((complex_inv:real^2->real^2) (z:real^2)) [8]
  proof
    assume (z:real^2) = (Cx:real->real^2) ((real_of_num:num->real)0) [9];
    assume ~((w:real^2) = (Cx:real->real^2) ((real_of_num:num->real)0)) [10];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [COMPLEX_INV_0; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO]),10,9;
  ~((z:real^2) = (Cx:real->real^2) ((real_of_num:num->real)0))
  ==> ~((w:real^2) = (Cx:real->real^2) ((real_of_num:num->real)0))
  ==> (complex_inv:real^2->real^2)
      ((complex_mul:real^2->real^2->real^2) (w:real^2) (z:real^2)) =
      (complex_mul:real^2->real^2->real^2)
      ((complex_inv:real^2->real^2) (w:real^2))
      ((complex_inv:real^2->real^2) (z:real^2)) [11]
  proof
    assume ~((z:real^2) = (Cx:real->real^2) ((real_of_num:num->real)0)) [12];
    assume ~((w:real^2) = (Cx:real->real^2) ((real_of_num:num->real)0)) [13];
    ~((real_add:real->real->real)
    ((real_pow:real->num->real) ((Re:real^2->real) (w:real^2)) 2)
    ((real_pow:real->num->real) ((Im:real^2->real) (w:real^2)) 2) =
    (real_of_num:num->real)0)
    ==> ~((real_add:real->real->real)
    ((real_pow:real->num->real) ((Re:real^2->real) (z:real^2)) 2)
    ((real_pow:real->num->real) ((Im:real^2->real) (z:real^2)) 2) =
    (real_of_num:num->real)0)
    ==> (real_div:real->real->real)
    ((real_sub:real->real->real)
    ((real_mul:real->real->real) ((Re:real^2->real) (w:real^2))
    ((Re:real^2->real) (z:real^2)))
    ((real_mul:real->real->real) ((Im:real^2->real) (w:real^2))
    ((Im:real^2->real) (z:real^2))))
    ((real_add:real->real->real)
    ((real_pow:real->num->real)
    ((real_sub:real->real->real)
    ((real_mul:real->real->real) ((Re:real^2->real) (w:real^2))
    ((Re:real^2->real) (z:real^2)))
    ((real_mul:real->real->real) ((Im:real^2->real) (w:real^2))
    ((Im:real^2->real) (z:real^2))))
    2)
    ((real_pow:real->num->real)
    ((real_add:real->real->real)
    ((real_mul:real->real->real) ((Re:real^2->real) (w:real^2))
    ((Im:real^2->real) (z:real^2)))
    ((real_mul:real->real->real) ((Im:real^2->real) (w:real^2))
    ((Re:real^2->real) (z:real^2))))
    2)) =
    (real_sub:real->real->real)
    ((real_mul:real->real->real)
    ((real_div:real->real->real) ((Re:real^2->real) (w:real^2))
    ((real_add:real->real->real)
    ((real_pow:real->num->real) ((Re:real^2->real) (w:real^2)) 2)
    ((real_pow:real->num->real) ((Im:real^2->real) (w:real^2)) 2)))
    ((real_div:real->real->real) ((Re:real^2->real) (z:real^2))
    ((real_add:real->real->real)
    ((real_pow:real->num->real) ((Re:real^2->real) (z:real^2)) 2)
    ((real_pow:real->num->real) ((Im:real^2->real) (z:real^2)) 2))))
    ((real_mul:real->real->real)
    ((real_div:real->real->real)
    ((real_neg:real->real) ((Im:real^2->real) (w:real^2)))
    ((real_add:real->real->real)
    ((real_pow:real->num->real) ((Re:real^2->real) (w:real^2)) 2)
    ((real_pow:real->num->real) ((Im:real^2->real) (w:real^2)) 2)))
    ((real_div:real->real->real)
    ((real_neg:real->real) ((Im:real^2->real) (z:real^2)))
    ((real_add:real->real->real)
    ((real_pow:real->num->real) ((Re:real^2->real) (z:real^2)) 2)
    ((real_pow:real->num->real) ((Im:real^2->real) (z:real^2)) 2)))) /\
    (real_div:real->real->real)
    ((real_neg:real->real)
    ((real_add:real->real->real)
    ((real_mul:real->real->real) ((Re:real^2->real) (w:real^2))
    ((Im:real^2->real) (z:real^2)))
    ((real_mul:real->real->real) ((Im:real^2->real) (w:real^2))
    ((Re:real^2->real) (z:real^2)))))
    ((real_add:real->real->real)
    ((real_pow:real->num->real)
    ((real_sub:real->real->real)
    ((real_mul:real->real->real) ((Re:real^2->real) (w:real^2))
    ((Re:real^2->real) (z:real^2)))
    ((real_mul:real->real->real) ((Im:real^2->real) (w:real^2))
    ((Im:real^2->real) (z:real^2))))
    2)
    ((real_pow:real->num->real)
    ((real_add:real->real->real)
    ((real_mul:real->real->real) ((Re:real^2->real) (w:real^2))
    ((Im:real^2->real) (z:real^2)))
    ((real_mul:real->real->real) ((Im:real^2->real) (w:real^2))
    ((Re:real^2->real) (z:real^2))))
    2)) =
    (real_add:real->real->real)
    ((real_mul:real->real->real)
    ((real_div:real->real->real) ((Re:real^2->real) (w:real^2))
    ((real_add:real->real->real)
    ((real_pow:real->num->real) ((Re:real^2->real) (w:real^2)) 2)
    ((real_pow:real->num->real) ((Im:real^2->real) (w:real^2)) 2)))
    ((real_div:real->real->real)
    ((real_neg:real->real) ((Im:real^2->real) (z:real^2)))
    ((real_add:real->real->real)
    ((real_pow:real->num->real) ((Re:real^2->real) (z:real^2)) 2)
    ((real_pow:real->num->real) ((Im:real^2->real) (z:real^2)) 2))))
    ((real_mul:real->real->real)
    ((real_div:real->real->real)
    ((real_neg:real->real) ((Im:real^2->real) (w:real^2)))
    ((real_add:real->real->real)
    ((real_pow:real->num->real) ((Re:real^2->real) (w:real^2)) 2)
    ((real_pow:real->num->real) ((Im:real^2->real) (w:real^2)) 2)))
    ((real_div:real->real->real) ((Re:real^2->real) (z:real^2))
    ((real_add:real->real->real)
    ((real_pow:real->num->real) ((Re:real^2->real) (z:real^2)) 2)
    ((real_pow:real->num->real) ((Im:real^2->real) (z:real^2)) 2)))) [14]
      from CONV_TAC REAL_FIELD;
    ~((Re:real^2->real) (w:real^2) = (real_of_num:num->real)0 /\
    (Im:real^2->real) (w:real^2) = (real_of_num:num->real)0)
    ==> ~((Re:real^2->real) (z:real^2) = (real_of_num:num->real)0 /\
    (Im:real^2->real) (z:real^2) = (real_of_num:num->real)0)
    ==> (real_div:real->real->real)
    ((real_sub:real->real->real)
    ((real_mul:real->real->real) ((Re:real^2->real) (w:real^2))
    ((Re:real^2->real) (z:real^2)))
    ((real_mul:real->real->real) ((Im:real^2->real) (w:real^2))
    ((Im:real^2->real) (z:real^2))))
    ((real_add:real->real->real)
    ((real_pow:real->num->real)
    ((real_sub:real->real->real)
    ((real_mul:real->real->real) ((Re:real^2->real) (w:real^2))
    ((Re:real^2->real) (z:real^2)))
    ((real_mul:real->real->real) ((Im:real^2->real) (w:real^2))
    ((Im:real^2->real) (z:real^2))))
    2)
    ((real_pow:real->num->real)
    ((real_add:real->real->real)
    ((real_mul:real->real->real) ((Re:real^2->real) (w:real^2))
    ((Im:real^2->real) (z:real^2)))
    ((real_mul:real->real->real) ((Im:real^2->real) (w:real^2))
    ((Re:real^2->real) (z:real^2))))
    2)) =
    (real_sub:real->real->real)
    ((real_mul:real->real->real)
    ((real_div:real->real->real) ((Re:real^2->real) (w:real^2))
    ((real_add:real->real->real)
    ((real_pow:real->num->real) ((Re:real^2->real) (w:real^2)) 2)
    ((real_pow:real->num->real) ((Im:real^2->real) (w:real^2)) 2)))
    ((real_div:real->real->real) ((Re:real^2->real) (z:real^2))
    ((real_add:real->real->real)
    ((real_pow:real->num->real) ((Re:real^2->real) (z:real^2)) 2)
    ((real_pow:real->num->real) ((Im:real^2->real) (z:real^2)) 2))))
    ((real_mul:real->real->real)
    ((real_div:real->real->real)
    ((real_neg:real->real) ((Im:real^2->real) (w:real^2)))
    ((real_add:real->real->real)
    ((real_pow:real->num->real) ((Re:real^2->real) (w:real^2)) 2)
    ((real_pow:real->num->real) ((Im:real^2->real) (w:real^2)) 2)))
    ((real_div:real->real->real)
    ((real_neg:real->real) ((Im:real^2->real) (z:real^2)))
    ((real_add:real->real->real)
    ((real_pow:real->num->real) ((Re:real^2->real) (z:real^2)) 2)
    ((real_pow:real->num->real) ((Im:real^2->real) (z:real^2)) 2)))) /\
    (real_div:real->real->real)
    ((real_neg:real->real)
    ((real_add:real->real->real)
    ((real_mul:real->real->real) ((Re:real^2->real) (w:real^2))
    ((Im:real^2->real) (z:real^2)))
    ((real_mul:real->real->real) ((Im:real^2->real) (w:real^2))
    ((Re:real^2->real) (z:real^2)))))
    ((real_add:real->real->real)
    ((real_pow:real->num->real)
    ((real_sub:real->real->real)
    ((real_mul:real->real->real) ((Re:real^2->real) (w:real^2))
    ((Re:real^2->real) (z:real^2)))
    ((real_mul:real->real->real) ((Im:real^2->real) (w:real^2))
    ((Im:real^2->real) (z:real^2))))
    2)
    ((real_pow:real->num->real)
    ((real_add:real->real->real)
    ((real_mul:real->real->real) ((Re:real^2->real) (w:real^2))
    ((Im:real^2->real) (z:real^2)))
    ((real_mul:real->real->real) ((Im:real^2->real) (w:real^2))
    ((Re:real^2->real) (z:real^2))))
    2)) =
    (real_add:real->real->real)
    ((real_mul:real->real->real)
    ((real_div:real->real->real) ((Re:real^2->real) (w:real^2))
    ((real_add:real->real->real)
    ((real_pow:real->num->real) ((Re:real^2->real) (w:real^2)) 2)
    ((real_pow:real->num->real) ((Im:real^2->real) (w:real^2)) 2)))
    ((real_div:real->real->real)
    ((real_neg:real->real) ((Im:real^2->real) (z:real^2)))
    ((real_add:real->real->real)
    ((real_pow:real->num->real) ((Re:real^2->real) (z:real^2)) 2)
    ((real_pow:real->num->real) ((Im:real^2->real) (z:real^2)) 2))))
    ((real_mul:real->real->real)
    ((real_div:real->real->real)
    ((real_neg:real->real) ((Im:real^2->real) (w:real^2)))
    ((real_add:real->real->real)
    ((real_pow:real->num->real) ((Re:real^2->real) (w:real^2)) 2)
    ((real_pow:real->num->real) ((Im:real^2->real) (w:real^2)) 2)))
    ((real_div:real->real->real) ((Re:real^2->real) (z:real^2))
    ((real_add:real->real->real)
    ((real_pow:real->num->real) ((Re:real^2->real) (z:real^2)) 2)
    ((real_pow:real->num->real) ((Im:real^2->real) (z:real^2)) 2)))) [15]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM REAL_SOS_EQ_0]),14;
    ~((w:real^2) = (Cx:real->real^2) ((real_of_num:num->real)0))
    ==> ~((z:real^2) = (Cx:real->real^2) ((real_of_num:num->real)0))
    ==> (complex_inv:real^2->real^2)
    ((complex_mul:real^2->real^2->real^2) (w:real^2) (z:real^2)) =
    (complex_mul:real^2->real^2->real^2)
    ((complex_inv:real^2->real^2) (w:real^2))
    ((complex_inv:real^2->real^2) (z:real^2)) [16]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [complex_mul; complex_inv; RE; IM; COMPLEX_EQ; CX_DEF]),15;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),13,12,16;
qed
  by MIZ3_HOL_BRANCHES [] 4 (MAP_EVERY ASM_CASES_TAC [parse_term "w = Cx(&0)"; parse_term "z = Cx(&0)"]),2,5,8,11;
|miz}));;

let COMPLEX_POW_INV = Miz3_inline.prove
 (`!x n. (inv x) pow n = inv(x pow n)`,
  ("@binding:Multivariate/complexes.ml:791:4:COMPLEX_POW_INV:0", {miz|forall x n. inv x pow n = inv (x pow n)
proof
  let x be real^2;
  inv x pow 0 = inv (x pow 0) [base] by ASM_REWRITE_TAC [complex_pow; COMPLEX_INV_1; COMPLEX_INV_MUL];
  now [step]
    let n be num;
    assume inv x pow n = inv (x pow n) [hyp];
    thus inv x pow SUC n = inv (x pow SUC n) by ASM_REWRITE_TAC [complex_pow; COMPLEX_INV_1; COMPLEX_INV_MUL], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let COMPLEX_INV_INV = Miz3_inline.prove
 (`!x:complex. inv(inv x) = x`,
  ("@binding:Multivariate/complexes.ml:796:4:COMPLEX_INV_INV:0", {miz|forall x. inv (inv x) = x
proof
  let x be real^2;
  cases;
  suppose x = Cx (&0) [case_hyp];
  qed by ASM_REWRITE_TAC [COMPLEX_INV_0], case_hyp;
  suppose ~(x = Cx (&0)) [case_hyp2];
    (~(inv x = Cx (&0)) ==> inv x * inv (inv x) = Cx (&1))
    ==> (~(x = Cx (&0)) ==> x * inv x = Cx (&1))
    ==> ~(x = Cx (&0))
    ==> inv (inv x) = x [sufficient2] by CONV_TAC COMPLEX_RING;
    ~(x = Cx (&0)) ==> inv (inv x) = x [sufficient] by MAP_EVERY (fun t -> MP_TAC (SPEC t COMPLEX_MUL_RINV))
      [`x:complex`; `inv(x):complex`], sufficient2;
  qed by MATCH_MP_TAC, sufficient, case_hyp2;
end;
|miz}));;

let COMPLEX_INV_DIV = Miz3_inline.prove
 (`!w z:complex. inv(w / z) = z / w`,
  ("@binding:Multivariate/complexes.ml:805:4:COMPLEX_INV_DIV:0", {miz|forall w z. inv (w / z) = z / w by REWRITE_TAC [complex_div; COMPLEX_INV_MUL; COMPLEX_INV_INV; COMPLEX_MUL_AC];
|miz}));;

let COMPLEX_EQ_INV2 = Miz3_inline.prove
 (`!w z:complex. inv w = inv z <=> w = z`,
  ("@binding:Multivariate/complexes.ml:810:4:COMPLEX_EQ_INV2:0", {miz|forall w z. inv w = inv z <=> w = z by MESON_TAC [COMPLEX_INV_INV];
|miz}));;

let SGN_RE_COMPLEX_INV = Miz3_inline.prove
 (`!z. real_sgn(Re(inv z)) = real_sgn(Re z)`,
  ("@binding:Multivariate/complexes.ml:814:4:SGN_RE_COMPLEX_INV:0", {miz|forall z. real_sgn (Re (inv z)) = real_sgn (Re z)
proof
  let z be real^2;
  cases;
  suppose z = Cx (&0) [case_hyp];
  qed by ASM_REWRITE_TAC [COMPLEX_INV_0], case_hyp;
  suppose ~(z = Cx (&0)) [case_hyp2];
    real_sgn (Re z pow 2 + Im z pow 2) = &1 [sufficient2] by (REWRITE_TAC [REAL_SGN_EQ; real_gt; GSYM COMPLEX_SQNORM] THEN ASM_SIMP_TAC [REAL_POW_LT; NORM_POS_LT; COMPLEX_VEC_0]), case_hyp2;
    real_sgn (Re z) / real_sgn (Re z pow 2 + Im z pow 2) = real_sgn (Re z) [sufficient] by SUBGOAL_THEN `real_sgn (Re z pow 2 + Im z pow 2) = &1`
      (fun th -> REWRITE_TAC [REAL_DIV_1; th]), case_hyp2, sufficient2;
  qed by REWRITE_TAC [RE; complex_inv; REAL_SGN_DIV], sufficient;
end;
|miz}));;

let RE_COMPLEX_INV_GT_0 = Miz3_inline.prove
 (`!z. &0 < Re(inv z) <=> &0 < Re z`,
  ("@binding:Multivariate/complexes.ml:824:4:RE_COMPLEX_INV_GT_0:0", {miz|forall z. &0 < Re (inv z) <=> &0 < Re z by REWRITE_TAC [GSYM real_gt; GSYM REAL_SGN_EQ; SGN_RE_COMPLEX_INV];
|miz}));;

let RE_COMPLEX_INV_GE_0 = Miz3_inline.prove
 (`!z. &0 <= Re(inv z) <=> &0 <= Re z`,
  ("@binding:Multivariate/complexes.ml:828:4:RE_COMPLEX_INV_GE_0:0", {miz|forall z. &0 <= Re (inv z) <=> &0 <= Re z by REWRITE_TAC [GSYM REAL_NOT_LT; GSYM REAL_SGN_EQ; SGN_RE_COMPLEX_INV];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* And also field procedure.                                                 *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_EQ_MUL_LCANCEL = Miz3_inline.prove
 (`!x y z. (x * y = x * z) <=> (x = Cx(&0)) \/ (y = z)`,
  ("@binding:Multivariate/complexes.ml:837:4:COMPLEX_EQ_MUL_LCANCEL:0", {miz|forall x y z. x * y = x * z <=> x = Cx (&0) \/ y = z by CONV_TAC COMPLEX_RING;
|miz}));;

let COMPLEX_EQ_MUL_RCANCEL = Miz3_inline.prove
 (`!x y z. (x * z = y * z) <=> (x = y) \/ (z = Cx(&0))`,
  ("@binding:Multivariate/complexes.ml:841:4:COMPLEX_EQ_MUL_RCANCEL:0", {miz|forall x y z. x * z = y * z <=> x = y \/ z = Cx (&0) by CONV_TAC COMPLEX_RING;
|miz}));;

let COMPLEX_FIELD =
  let norm_net =
    itlist (net_of_thm false o SPEC_ALL)
     [FORALL_SIMP; EXISTS_SIMP; complex_div; COMPLEX_INV_INV; COMPLEX_INV_MUL;
      COMPLEX_POW_ADD]
    (net_of_conv
      `inv((x:complex) pow n)`
      (REWR_CONV(GSYM COMPLEX_POW_INV) o check (is_numeral o rand o rand))
      empty_net)
  and easy_nz_conv =
    LAND_CONV
     (GEN_REWRITE_CONV TRY_CONV[MESON[COMPLEX_POW_EQ_0; REAL_OF_NUM_EQ; CX_INJ]
       `~(x pow n = Cx(&0)) <=>
        ~((x:complex) = Cx(&0)) \/
        (Cx(&n) = Cx(&0)) \/
        ~(x pow n = Cx(&0))`] THENC
      TOP_DEPTH_CONV(REWR_CONV CX_INJ THENC REAL_RAT_EQ_CONV)) THENC
    GEN_REWRITE_CONV TRY_CONV [TAUT `(T ==> p) <=> p`] in
  let prenex_conv =
    TOP_DEPTH_CONV BETA_CONV THENC
    NUM_REDUCE_CONV THENC
    TOP_DEPTH_CONV(REWRITES_CONV norm_net) THENC
    NNFC_CONV THENC DEPTH_BINOP_CONV `(/\)` CONDS_CELIM_CONV THENC
    PRENEX_CONV
  and setup_conv = NNF_CONV THENC WEAK_CNF_CONV THENC CONJ_CANON_CONV
  and is_inv =
    let inv_tm = `inv:complex->complex`
    and is_div = is_binop `(/):complex->complex->complex` in
    fun tm -> (is_div tm || (is_comb tm && rator tm = inv_tm)) &&
              not(is_ratconst(rand tm)) in
  let BASIC_COMPLEX_FIELD tm =
    let is_freeinv t = is_inv t && free_in t tm in
    let itms = setify(map rand (find_terms is_freeinv tm)) in
    let hyps = map
     (fun t -> CONV_RULE easy_nz_conv (SPEC t COMPLEX_MUL_RINV)) itms in
    let tm' = itlist (fun th t -> mk_imp(concl th,t)) hyps tm in
    let th1 = setup_conv tm' in
    let cjs = conjuncts(rand(concl th1)) in
    let ths = map COMPLEX_RING cjs in
    let th2 = EQ_MP (SYM th1) (end_itlist CONJ ths) in
    rev_itlist (C MP) hyps th2 in
  fun tm ->
    let th0 = prenex_conv tm in
    let tm0 = rand(concl th0) in
    let avs,bod = strip_forall tm0 in
    let th1 = setup_conv bod in
    let ths = map BASIC_COMPLEX_FIELD (conjuncts(rand(concl th1))) in
    EQ_MP (SYM th0) (GENL avs (EQ_MP (SYM th1) (end_itlist CONJ ths)));;

(* ------------------------------------------------------------------------- *)
(* More trivial lemmas.                                                      *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_DIV_1 = Miz3_inline.prove
 (`!z. z / Cx(&1) = z`,
  ("@binding:Multivariate/complexes.ml:898:4:COMPLEX_DIV_1:0", {miz|forall z. z / Cx (&1) = z by CONV_TAC COMPLEX_FIELD;
|miz}));;

let COMPLEX_DIV_LMUL = Miz3_inline.prove
 (`!x y. ~(y = Cx(&0)) ==> y * x / y = x`,
  ("@binding:Multivariate/complexes.ml:902:4:COMPLEX_DIV_LMUL:0", {miz|forall x y. ~(y = Cx (&0)) ==> y * x / y = x by CONV_TAC COMPLEX_FIELD;
|miz}));;

let COMPLEX_DIV_RMUL = Miz3_inline.prove
 (`!x y. ~(y = Cx(&0)) ==> x / y * y = x`,
  ("@binding:Multivariate/complexes.ml:906:4:COMPLEX_DIV_RMUL:0", {miz|forall x y. ~(y = Cx (&0)) ==> x / y * y = x by CONV_TAC COMPLEX_FIELD;
|miz}));;

let COMPLEX_INV_II = Miz3_inline.prove
 (`inv ii = --ii`,
  ("@binding:Multivariate/complexes.ml:910:4:COMPLEX_INV_II:0", {miz|inv ii = --ii by CONV_TAC COMPLEX_FIELD;
|miz}));;

let COMPLEX_INV_EQ_0 = Miz3_inline.prove
 (`!x. inv x = Cx(&0) <=> x = Cx(&0)`,
  ("@binding:Multivariate/complexes.ml:914:4:COMPLEX_INV_EQ_0:0", {miz|forall x. inv x = Cx (&0) <=> x = Cx (&0)
proof
  let x be real^2;
  cases;
  suppose x = Cx (&0) [case_hyp];
  qed by ASM_REWRITE_TAC [COMPLEX_INV_0], case_hyp;
  suppose ~(x = Cx (&0)) [case_hyp2];
    ~(x = Cx (&0)) ==> ~(inv x = Cx (&0)) [sufficient2] by CONV_TAC COMPLEX_FIELD;
    ~(inv x = Cx (&0)) [sufficient] by MATCH_MP_TAC, sufficient2, case_hyp2;
  qed by ASM_REWRITE_TAC [COMPLEX_INV_0], case_hyp2, sufficient;
end;
|miz}));;

let COMPLEX_INV_NEG = Miz3_inline.prove
 (`!x:complex. inv(--x) = --(inv x)`,
  ("@binding:Multivariate/complexes.ml:920:4:COMPLEX_INV_NEG:0", {miz|forall x. inv (--x) = --inv x
proof
  let x be real^2;
  cases;
  suppose x = Cx (&0) [case_hyp];
  qed by ASM_REWRITE_TAC [COMPLEX_INV_0; COMPLEX_NEG_0], case_hyp;
  suppose ~(x = Cx (&0)) [case_hyp2];
    ~(x = Cx (&0)) ==> inv (--x) = --inv x [sufficient] by CONV_TAC COMPLEX_FIELD;
  qed by MATCH_MP_TAC, sufficient, case_hyp2;
end;
|miz}));;

let COMPLEX_NEG_INV = Miz3_inline.prove
 (`!x:complex. --(inv x) = inv(--x)`,
  ("@binding:Multivariate/complexes.ml:926:4:COMPLEX_NEG_INV:0", {miz|forall x. --inv x = inv (--x) by REWRITE_TAC [COMPLEX_INV_NEG];
|miz}));;

let COMPLEX_INV_EQ_1 = Miz3_inline.prove
 (`!x. inv x = Cx(&1) <=> x = Cx(&1)`,
  ("@binding:Multivariate/complexes.ml:930:4:COMPLEX_INV_EQ_1:0", {miz|forall x. inv x = Cx (&1) <=> x = Cx (&1)
proof
  let x be real^2;
  cases;
  suppose x = Cx (&0) [case_hyp];
  qed by ASM_REWRITE_TAC [COMPLEX_INV_0], case_hyp;
  suppose ~(x = Cx (&0)) [case_hyp2];
    ~(x = Cx (&0)) ==> (inv x = Cx (&1) <=> x = Cx (&1)) [sufficient] by CONV_TAC COMPLEX_FIELD;
  qed by MATCH_MP_TAC, sufficient, case_hyp2;
end;
|miz}));;

let COMPLEX_DIV_EQ_0 = Miz3_inline.prove
 (`!w z. w / z = Cx(&0) <=> w = Cx(&0) \/ z = Cx(&0)`,
  ("@binding:Multivariate/complexes.ml:936:4:COMPLEX_DIV_EQ_0:0", {miz|forall w z. w / z = Cx (&0) <=> w = Cx (&0) \/ z = Cx (&0) by REWRITE_TAC [complex_div; COMPLEX_INV_EQ_0; COMPLEX_ENTIRE];
|miz}));;

let COMPLEX_POW_DIV = Miz3_inline.prove
 (`!x y n. (x / y) pow n = (x pow n) / (y pow n)`,
  ("@binding:Multivariate/complexes.ml:940:4:COMPLEX_POW_DIV:0", {miz|forall x y n. (x / y) pow n = x pow n / y pow n by REWRITE_TAC [complex_div; COMPLEX_POW_MUL; COMPLEX_POW_INV];
|miz}));;

let COMPLEX_DIV_POW = Miz3_inline.prove
 (`!x:complex n k:num.
      ~(x= Cx(&0)) /\ k <= n /\ ~(k = 0)
      ==> x pow (n - k) = x pow n / x pow k`,
  ("@binding:Multivariate/complexes.ml:944:4:COMPLEX_DIV_POW:0", {miz|forall x n k.
    ~(x = Cx (&0)) /\ k <= n /\ ~(k = 0)
    ==> x pow (n - k) = x pow n / x pow k
proof
  let x be real^2;
  let n k be num;
  assume ~(x = Cx (&0)) /\ k <= n /\ ~(k = 0) [hyp];
  ~(x = Cx (&0)) [part] by MESON_TAC, hyp;
  k <= n [part2] by MESON_TAC, hyp;
  ~(k = 0) [part3] by MESON_TAC, hyp;
  ~(x pow k = Cx (&0)) ==> x pow n = x pow n / x pow k * x pow k [sufficient3] by ASM_SIMP_TAC [COMPLEX_DIV_RMUL];
  x pow n = x pow n / x pow k * x pow k [sufficient2] by MP_TAC
    (MESON
       [COMPLEX_POW_EQ_0;
       ASSUME `~(k = 0)`;
       ASSUME `~(x = Cx(&0))`] `~(x pow k = Cx(&0))`), part, part2, part3, sufficient3;
  x pow (n - k) * x pow k = x pow n / x pow k * x pow k [sufficient] by ASM_SIMP_TAC [GSYM COMPLEX_POW_ADD; SUB_ADD], part, part2, part3, sufficient2;
qed by SUBGOAL_THEN
  `x:complex pow (n - k) * x pow k =
  x pow n / x pow k * x pow k`
  (fun th -> ASM_MESON_TAC [th; COMPLEX_POW_EQ_0; COMPLEX_EQ_MUL_RCANCEL]), part, part2, part3, sufficient;
|miz}));;

let COMPLEX_DIV_POW2 = Miz3_inline.prove
 (`!z m n. ~(z = Cx(&0))
           ==> z pow m / z pow n =
               if n <= m then z pow (m - n) else inv(z pow (n - m))`,
  ("@binding:Multivariate/complexes.ml:955:4:COMPLEX_DIV_POW2:0", {miz|forall z m n.
    ~(z = Cx (&0))
    ==> z pow m / z pow n =
        (if n <= m then z pow (m - n) else inv (z pow (n - m)))
proof
  let z be real^2;
  let m n be num;
  assume ~(z = Cx (&0)) [hyp];
  cases;
  suppose n <= m [case_hyp];
    z pow (n + m - n) = z pow m [sufficient2] by (AP_TERM_TAC THEN ASM_ARITH_TAC), hyp, case_hyp;
    z pow n * z pow (m - n) = z pow m [sufficient] by REWRITE_TAC [GSYM COMPLEX_POW_ADD], sufficient2;
    z pow m / z pow n = z pow (m - n) [reduced] by ASM_SIMP_TAC
      [COMPLEX_POW_EQ_0;
      COMPLEX_FIELD `~(b = Cx(&0)) ==> (a / b = c <=> b * c = a)`], hyp, case_hyp, sufficient;
  qed by REWRITE_TAC, case_hyp, reduced;
  suppose ~(n <= m) [case_hyp2];
    z pow (m + n - m) = z pow n [sufficient4] by (AP_TERM_TAC THEN ASM_ARITH_TAC), hyp, case_hyp2;
    z pow m * z pow (n - m) = z pow n [sufficient3] by REWRITE_TAC [GSYM COMPLEX_POW_ADD], sufficient4;
    z pow m / z pow n = inv (z pow (n - m)) [reduced2] by ASM_SIMP_TAC
      [COMPLEX_POW_EQ_0;
      COMPLEX_FIELD
        `~(b = Cx(&0)) /\ ~(c = Cx(&0))
         ==> (a / b = inv c <=> a * c = b)`], hyp, case_hyp2, sufficient3;
  qed by REWRITE_TAC, case_hyp2, reduced2;
end;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Norms (aka "moduli").                                                     *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_NORM_ZERO = Miz3_inline.prove
 (`!z. (norm z = &0) <=> (z = Cx(&0))`,
  ("@binding:Multivariate/complexes.ml:971:4:COMPLEX_NORM_ZERO:0", {miz|forall z. norm z = &0 <=> z = Cx (&0) by REWRITE_TAC [NORM_EQ_0; COMPLEX_VEC_0];
|miz}));;

let COMPLEX_NORM_NUM = Miz3_inline.prove
 (`!n. norm(Cx(&n)) = &n`,
  ("@binding:Multivariate/complexes.ml:975:4:COMPLEX_NORM_NUM:0", {miz|forall n. norm (Cx (&n)) = &n by REWRITE_TAC [COMPLEX_NORM_CX; REAL_ABS_NUM];
|miz}));;

let COMPLEX_NORM_0 = Miz3_inline.prove
 (`norm(Cx(&0)) = &0`,
  ("@binding:Multivariate/complexes.ml:979:4:COMPLEX_NORM_0:0", {miz|norm (Cx (&0)) = &0 by MESON_TAC [COMPLEX_NORM_ZERO];
|miz}));;

let COMPLEX_NORM_NZ = Miz3_inline.prove
 (`!z. &0 < norm(z) <=> ~(z = Cx(&0))`,
  ("@binding:Multivariate/complexes.ml:983:4:COMPLEX_NORM_NZ:0", {miz|forall z. &0 < norm z <=> ~(z = Cx (&0)) by REWRITE_TAC [NORM_POS_LT; COMPLEX_VEC_0];
|miz}));;

let COMPLEX_NORM_MUL = Miz3_inline.prove
 (`!w z. norm(w * z) = norm(w) * norm(z)`,
  ("@binding:Multivariate/complexes.ml:987:4:COMPLEX_NORM_MUL:0", {miz|forall w z. norm (w * z) = norm w * norm z
proof
  let w z be real^2;
  sqrt
  ((Re w * Re z - Im w * Im z) * (Re w * Re z - Im w * Im z) +
   (Re w * Im z + Im w * Re z) * (Re w * Im z + Im w * Re z)) =
  sqrt ((Re w * Re w + Im w * Im w) * (Re z * Re z + Im z * Im z)) [sufficient2] by (AP_TERM_TAC THEN REAL_ARITH_TAC);
  sqrt
  ((Re w * Re z - Im w * Im z) pow 2 + (Re w * Im z + Im w * Re z) pow 2) =
  sqrt (Re w pow 2 + Im w pow 2) * sqrt (Re z pow 2 + Im z pow 2) [sufficient] by SIMP_TAC [GSYM SQRT_MUL; REAL_POW_2; REAL_LE_ADD; REAL_LE_SQUARE], sufficient2;
qed by REWRITE_TAC [complex_norm; complex_mul; RE; IM], sufficient;
|miz}));;

let COMPLEX_NORM_POW = Miz3_inline.prove
 (`!z n. norm(z pow n) = norm(z) pow n`,
  ("@binding:Multivariate/complexes.ml:993:4:COMPLEX_NORM_POW:0", {miz|forall z n. norm (z pow n) = norm z pow n
proof
  let z be real^2;
  norm (z pow 0) = norm z pow 0 [base] by ASM_REWRITE_TAC [complex_pow; real_pow; COMPLEX_NORM_NUM; COMPLEX_NORM_MUL];
  now [step]
    let n be num;
    assume norm (z pow n) = norm z pow n [hyp];
    thus norm (z pow SUC n) = norm z pow SUC n by ASM_REWRITE_TAC [complex_pow; real_pow; COMPLEX_NORM_NUM; COMPLEX_NORM_MUL], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let COMPLEX_NORM_INV = Miz3_inline.prove
 (`!z. norm(inv z) = inv(norm z)`,
  ("@binding:Multivariate/complexes.ml:998:4:COMPLEX_NORM_INV:0", {miz|forall z. norm (inv z) = inv (norm z)
proof
  let z be real^2;
  sqrt
  ((Re z * Re z + Im z * Im z) *
   inv (Re z * Re z + Im z * Im z) *
   inv (Re z * Re z + Im z * Im z)) =
  inv (sqrt (Re z * Re z + Im z * Im z)) [sufficient3]
  proof
    cases;
    suppose Re z * Re z + Im z * Im z = &0 [case_hyp];
    qed by ASM_REWRITE_TAC [REAL_INV_0; SQRT_0; REAL_MUL_LZERO], case_hyp;
    suppose ~(Re z * Re z + Im z * Im z = &0) [case_hyp2];
      sqrt
      (((Re z * Re z + Im z * Im z) * inv (Re z * Re z + Im z * Im z)) *
       (Re z * Re z + Im z * Im z) *
       inv (Re z * Re z + Im z * Im z)) =
      &1 [sufficient7] by ASM_SIMP_TAC [REAL_MUL_RINV; REAL_MUL_LID; SQRT_1], case_hyp2;
      sqrt
      ((Re z * Re z + Im z * Im z) *
       (Re z * Re z + Im z * Im z) *
       inv (Re z * Re z + Im z * Im z) *
       inv (Re z * Re z + Im z * Im z)) =
      &1 [sufficient6] by ONCE_REWRITE_TAC
        [AC REAL_MUL_AC `a * a * b * b:real = (a * b) * (a * b)`], sufficient7;
      sqrt (Re z * Re z + Im z * Im z) *
      sqrt
      ((Re z * Re z + Im z * Im z) *
       inv (Re z * Re z + Im z * Im z) *
       inv (Re z * Re z + Im z * Im z)) =
      &1 [sufficient5] by SIMP_TAC
        [GSYM SQRT_MUL; REAL_LE_MUL; REAL_LE_INV_EQ; REAL_LE_ADD; REAL_LE_SQUARE], case_hyp2, sufficient6;
      inv (sqrt (Re z * Re z + Im z * Im z)) =
      sqrt
      ((Re z * Re z + Im z * Im z) *
       inv (Re z * Re z + Im z * Im z) *
       inv (Re z * Re z + Im z * Im z)) [sufficient4] by MATCH_MP_TAC REAL_MUL_RINV_UNIQ, sufficient5;
    qed by CONV_TAC SYM_CONV, case_hyp2, sufficient4;
  end;
  sqrt
  ((Re z * inv (Re z * Re z + Im z * Im z)) *
   Re z *
   inv (Re z * Re z + Im z * Im z) +
   (--Im z * inv (Re z * Re z + Im z * Im z)) *
   --Im z *
   inv (Re z * Re z + Im z * Im z)) =
  inv (sqrt (Re z * Re z + Im z * Im z)) [sufficient2] by REWRITE_TAC
    [REAL_ARITH
       `(r * d) * r * d + (--i * d) * --i * d =
                            (r * r + i * i) * d * d:real`], sufficient3;
  sqrt
  ((Re z / (Re z pow 2 + Im z pow 2)) pow 2 +
   (--Im z / (Re z pow 2 + Im z pow 2)) pow 2) =
  inv (sqrt (Re z pow 2 + Im z pow 2)) [sufficient] by REWRITE_TAC [REAL_POW_2; real_div], sufficient2;
qed by REWRITE_TAC [complex_norm; complex_inv; RE; IM], sufficient;
|miz}));;

let COMPLEX_NORM_DIV = Miz3_inline.prove
 (`!w z. norm(w / z) = norm(w) / norm(z)`,
  ("@binding:Multivariate/complexes.ml:1013:4:COMPLEX_NORM_DIV:0", {miz|forall w z. norm (w / z) = norm w / norm z by REWRITE_TAC [complex_div; real_div; COMPLEX_NORM_INV; COMPLEX_NORM_MUL];
|miz}));;

let COMPLEX_NORM_TRIANGLE_SUB = Miz3_inline.prove
 (`!w z. norm(w) <= norm(w + z) + norm(z)`,
  ("@binding:Multivariate/complexes.ml:1017:4:COMPLEX_NORM_TRIANGLE_SUB:0", {miz|forall w z. norm w <= norm (w + z) + norm z by MESON_TAC
  [NORM_TRIANGLE;
  NORM_NEG;
  COMPLEX_ADD_ASSOC;
  COMPLEX_ADD_RINV;
  COMPLEX_ADD_RID];
|miz}));;

let COMPLEX_NORM_ABS_NORM = Miz3_inline.prove
 (`!w z. abs(norm w - norm z) <= norm(w - z)`,
  ("@binding:Multivariate/complexes.ml:1022:4:COMPLEX_NORM_ABS_NORM:0", {miz|forall w z. abs (norm w - norm z) <= norm (w - z)
proof
  let w z be real^2;
  norm w - norm z <= norm (w - z) /\ norm z - norm w <= norm (w - z) [sufficient] by MESON_TAC
    [COMPLEX_NEG_SUB;
    NORM_NEG;
    REAL_LE_SUB_RADD;
    complex_sub;
    COMPLEX_NORM_TRIANGLE_SUB];
qed by MATCH_MP_TAC
  (REAL_ARITH
     `a - b <= x /\ b - a <= x ==> abs(a - b) <= x:real`), sufficient;
|miz}));;

let COMPLEX_POW_EQ_1 = Miz3_inline.prove
 (`!z n. z pow n = Cx(&1) ==> norm(z) = &1 \/ n = 0`,
  ("@binding:Multivariate/complexes.ml:1030:4:COMPLEX_POW_EQ_1:0", {miz|forall z n. z pow n = Cx (&1) ==> norm z = &1 \/ n = 0
proof
  let z be real^2;
  let n be num;
  abs (norm z) = &1 /\ (norm z < &0 ==> EVEN n) \/ n = 0
  ==> norm z = &1 \/ n = 0 [sufficient2] by (SIMP_TAC [REAL_ABS_NORM] THEN CONV_TAC TAUT);
  norm (z pow n) = norm (Cx (&1)) ==> norm z = &1 \/ n = 0 [sufficient] by SIMP_TAC [COMPLEX_NORM_POW; COMPLEX_NORM_CX; REAL_POW_EQ_1; REAL_ABS_NUM], sufficient2;
qed by DISCH_THEN ((o) MP_TAC (AP_TERM `norm:complex->real`)), sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Complex conjugate.                                                        *)
(* ------------------------------------------------------------------------- *)

let cnj = new_definition
  `cnj(z) = complex(Re(z),--(Im(z)))`;;

(* ------------------------------------------------------------------------- *)
(* Conjugation is an automorphism.                                           *)
(* ------------------------------------------------------------------------- *)

let CNJ_INJ = Miz3_inline.prove
 (`!w z. (cnj(w) = cnj(z)) <=> (w = z)`,
  ("@binding:Multivariate/complexes.ml:1048:4:CNJ_INJ:0", {miz|forall w z. cnj w = cnj z <=> w = z by REWRITE_TAC [cnj; COMPLEX_EQ; RE; IM; REAL_EQ_NEG2];
|miz}));;

let CNJ_CNJ = Miz3_inline.prove
 (`!z. cnj(cnj z) = z`,
  ("@binding:Multivariate/complexes.ml:1052:4:CNJ_CNJ:0", {miz|forall z. cnj (cnj z) = z by REWRITE_TAC [cnj; COMPLEX_EQ; RE; IM; REAL_NEG_NEG];
|miz}));;

let CNJ_CX = Miz3_inline.prove
 (`!x. cnj(Cx x) = Cx x`,
  ("@binding:Multivariate/complexes.ml:1056:4:CNJ_CX:0", {miz|forall x. cnj (Cx x) = Cx x by REWRITE_TAC [cnj; COMPLEX_EQ; CX_DEF; REAL_NEG_0; RE; IM];
|miz}));;

let COMPLEX_NORM_CNJ = Miz3_inline.prove
 (`!z. norm(cnj z) = norm(z)`,
  ("@binding:Multivariate/complexes.ml:1060:4:COMPLEX_NORM_CNJ:0", {miz|forall z. norm (cnj z) = norm z by REWRITE_TAC [complex_norm; cnj; REAL_POW_2; REAL_MUL_LNEG; REAL_MUL_RNEG; RE; IM; REAL_NEG_NEG];
|miz}));;

let CNJ_NEG = Miz3_inline.prove
 (`!z. cnj(--z) = --(cnj z)`,
  ("@binding:Multivariate/complexes.ml:1065:4:CNJ_NEG:0", {miz|forall z. cnj (--z) = --cnj z by REWRITE_TAC [cnj; complex_neg; COMPLEX_EQ; RE; IM];
|miz}));;

let CNJ_INV = Miz3_inline.prove
 (`!z. cnj(inv z) = inv(cnj z)`,
  ("@binding:Multivariate/complexes.ml:1069:4:CNJ_INV:0", {miz|forall z. cnj (inv z) = inv (cnj z) by REWRITE_TAC [cnj; complex_inv; COMPLEX_EQ; RE; IM; real_div; REAL_NEG_NEG; REAL_POW_2; REAL_MUL_LNEG; REAL_MUL_RNEG];
|miz}));;

let CNJ_ADD = Miz3_inline.prove
 (`!w z. cnj(w + z) = cnj(w) + cnj(z)`,
  ("@binding:Multivariate/complexes.ml:1075:4:CNJ_ADD:0", {miz|forall w z. cnj (w + z) = cnj w + cnj z by REWRITE_TAC [cnj; complex_add; COMPLEX_EQ; RE; IM; REAL_NEG_ADD; REAL_MUL_LNEG; REAL_MUL_RNEG; REAL_NEG_NEG];
|miz}));;

let CNJ_SUB = Miz3_inline.prove
 (`!w z. cnj(w - z) = cnj(w) - cnj(z)`,
  ("@binding:Multivariate/complexes.ml:1080:4:CNJ_SUB:0", {miz|forall w z. cnj (w - z) = cnj w - cnj z by REWRITE_TAC [complex_sub; CNJ_ADD; CNJ_NEG];
|miz}));;

let CNJ_MUL = Miz3_inline.prove
 (`!w z. cnj(w * z) = cnj(w) * cnj(z)`,
  ("@binding:Multivariate/complexes.ml:1084:4:CNJ_MUL:0", {miz|forall w z. cnj (w * z) = cnj w * cnj z by REWRITE_TAC [cnj; complex_mul; COMPLEX_EQ; RE; IM; REAL_NEG_ADD; REAL_MUL_LNEG; REAL_MUL_RNEG; REAL_NEG_NEG];
|miz}));;

let CNJ_DIV = Miz3_inline.prove
 (`!w z. cnj(w / z) = cnj(w) / cnj(z)`,
  ("@binding:Multivariate/complexes.ml:1089:4:CNJ_DIV:0", {miz|forall w z. cnj (w / z) = cnj w / cnj z by REWRITE_TAC [complex_div; CNJ_MUL; CNJ_INV];
|miz}));;

let CNJ_POW = Miz3_inline.prove
 (`!z n. cnj(z pow n) = cnj(z) pow n`,
  ("@binding:Multivariate/complexes.ml:1093:4:CNJ_POW:0", {miz|forall z n. cnj (z pow n) = cnj z pow n
proof
  let z be real^2;
  cnj (z pow 0) = cnj z pow 0 [base] by ASM_REWRITE_TAC [complex_pow; CNJ_MUL; CNJ_CX];
  now [step]
    let n be num;
    assume cnj (z pow n) = cnj z pow n [hyp];
    thus cnj (z pow SUC n) = cnj z pow SUC n by ASM_REWRITE_TAC [complex_pow; CNJ_MUL; CNJ_CX], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let RE_CNJ = Miz3_inline.prove
 (`!z. Re(cnj z) = Re z`,
  ("@binding:Multivariate/complexes.ml:1098:4:RE_CNJ:0", {miz|forall z. Re (cnj z) = Re z by REWRITE_TAC [cnj; RE];
|miz}));;

let IM_CNJ = Miz3_inline.prove
 (`!z. Im(cnj z) = --Im z`,
  ("@binding:Multivariate/complexes.ml:1102:4:IM_CNJ:0", {miz|forall z. Im (cnj z) = --Im z by REWRITE_TAC [cnj; IM];
|miz}));;

let CNJ_EQ_CX = Miz3_inline.prove
 (`!x z. cnj z = Cx x <=> z = Cx x`,
  ("@binding:Multivariate/complexes.ml:1106:4:CNJ_EQ_CX:0", {miz|forall x z. cnj z = Cx x <=> z = Cx x by (REWRITE_TAC [COMPLEX_EQ; RE_CNJ; IM_CNJ; RE_CX; IM_CX] THEN CONV_TAC REAL_RING);
|miz}));;

let CNJ_EQ_0 = Miz3_inline.prove
 (`!z. cnj z = Cx(&0) <=> z = Cx(&0)`,
  ("@binding:Multivariate/complexes.ml:1111:4:CNJ_EQ_0:0", {miz|forall z. cnj z = Cx (&0) <=> z = Cx (&0) by REWRITE_TAC [CNJ_EQ_CX];
|miz}));;

let COMPLEX_ADD_CNJ = Miz3_inline.prove
 (`(!z. z + cnj z = Cx(&2 * Re z)) /\ (!z. cnj z + z = Cx(&2 * Re z))`,
  ("@binding:Multivariate/complexes.ml:1115:4:COMPLEX_ADD_CNJ:0", {miz|(forall z. z + cnj z = Cx (&2 * Re z)) /\
(forall z. cnj z + z = Cx (&2 * Re z)) by (REWRITE_TAC [COMPLEX_EQ; RE_CX; IM_CX; RE_ADD; IM_ADD; RE_CNJ; IM_CNJ] THEN REAL_ARITH_TAC);
|miz}));;

let CNJ_II = Miz3_inline.prove
 (`cnj ii = --ii`,
  ("@binding:Multivariate/complexes.ml:1120:4:CNJ_II:0", {miz|cnj ii = --ii by REWRITE_TAC [cnj; ii; RE; IM; complex_neg; REAL_NEG_0];
|miz}));;

let CX_RE_CNJ = Miz3_inline.prove
 (`!z. Cx(Re z) = (z + cnj z) / Cx(&2)`,
  ("@binding:Multivariate/complexes.ml:1124:4:CX_RE_CNJ:0", {miz|forall z. Cx (Re z) = (z + cnj z) / Cx (&2)
proof
  forall z. Re z = Re (z + cnj z) / &2 /\ &0 = Im (z + cnj z) / &2 [sufficient] by (REWRITE_TAC [RE_ADD; IM_ADD; RE_CNJ; IM_CNJ] THEN REAL_ARITH_TAC);
qed by REWRITE_TAC [COMPLEX_EQ; RE_DIV_CX; IM_DIV_CX; RE_CX; IM_CX], sufficient;
|miz}));;

let CX_IM_CNJ = Miz3_inline.prove
 (`!z. Cx(Im z) = --ii * (z - cnj z) / Cx(&2)`,
  ("@binding:Multivariate/complexes.ml:1129:4:CX_IM_CNJ:0", {miz|forall z. Cx (Im z) = --ii * (z - cnj z) / Cx (&2)
proof
  forall z.
      Im z = -- --(Im (z - cnj z) / &2) /\ &0 = --(Re (z - cnj z) / &2) [sufficient] by (REWRITE_TAC [RE_SUB; IM_SUB; RE_CNJ; IM_CNJ] THEN REAL_ARITH_TAC);
qed by REWRITE_TAC
  [COMPLEX_EQ;
  RE_DIV_CX;
  IM_DIV_CX;
  RE_CX;
  IM_CX;
  COMPLEX_MUL_LNEG;
  RE_NEG;
  IM_NEG;
  RE_MUL_II;
  IM_MUL_II], sufficient;
|miz}));;

let FORALL_CNJ = Miz3_inline.prove
 (`(!z. P(cnj z)) <=> (!z. P z)`,
  ("@binding:Multivariate/complexes.ml:1135:4:FORALL_CNJ:0", {miz|parameter P be real^2->bool;
(forall z. P (cnj z)) <=> (forall z. P z) by MESON_TAC [CNJ_CNJ];
|miz}));;

let EXISTS_CNJ = Miz3_inline.prove
 (`(?z. P(cnj z)) <=> (?z. P z)`,
  ("@binding:Multivariate/complexes.ml:1139:4:EXISTS_CNJ:0", {miz|parameter P be real^2->bool;
(exists z. P (cnj z)) <=> (exists z. P z) by MESON_TAC [CNJ_CNJ];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Slightly ad hoc theorems relating multiplication, inverse and conjugation *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_NORM_POW_2 = Miz3_inline.prove
 (`!z. Cx(norm z) pow 2 = z * cnj z`,
  ("@binding:Multivariate/complexes.ml:1147:4:COMPLEX_NORM_POW_2:0", {miz|forall z. Cx (norm z) pow 2 = z * cnj z
proof
  let z be real^2;
  Cx (Re z pow 2 + Im z pow 2) = z * cnj z [sufficient] by (REWRITE_TAC [cnj; complex_mul; CX_DEF; RE; IM; COMPLEX_EQ] THEN CONV_TAC REAL_RING);
qed by REWRITE_TAC [GSYM CX_POW; COMPLEX_SQNORM], sufficient;
|miz}));;

let COMPLEX_MUL_CNJ = Miz3_inline.prove
 (`!z. cnj z * z = Cx(norm(z)) pow 2 /\ z * cnj z = Cx(norm(z)) pow 2`,
  ("@binding:Multivariate/complexes.ml:1153:4:COMPLEX_MUL_CNJ:0", {miz|forall z.
    cnj z * z = Cx (norm z) pow 2 /\ z * cnj z = Cx (norm z) pow 2
proof
  let z be real^2;
  Re z * Re z - Im z * --Im z = Re z pow 2 + Im z pow 2 [first] by CONV_TAC REAL_RING;
  Re z * --Im z + Im z * Re z = &0 [second] by CONV_TAC REAL_RING;
  Re z * Re z - Im z * --Im z,Re z * --Im z + Im z * Re z =
  Re z pow 2 + Im z pow 2,&0 [sufficient4] by BINOP_TAC, first, second;
  complex (Re z * Re z - Im z * --Im z,Re z * --Im z + Im z * Re z) =
  complex (Re z pow 2 + Im z pow 2,&0) [sufficient3] by AP_TERM_TAC, sufficient4;
  complex (Re z * Re z - Im z * --Im z,Re z * --Im z + Im z * Re z) =
  Cx (Re z pow 2 + Im z pow 2) [sufficient2] by REWRITE_TAC [CX_DEF], sufficient3;
  z * cnj z = Cx (norm z) pow 2 [sufficient] by REWRITE_TAC [cnj; complex_mul; RE; IM; GSYM CX_POW; COMPLEX_SQNORM], sufficient2;
qed by REWRITE_TAC [COMPLEX_MUL_SYM], sufficient;
|miz}));;

let COMPLEX_INV_CNJ = Miz3_inline.prove
 (`!z. inv z = cnj z / Cx(norm z) pow 2`,
  ("@binding:Multivariate/complexes.ml:1160:4:COMPLEX_INV_CNJ:0", {miz|forall z. inv z = cnj z / Cx (norm z) pow 2
proof
  let z be real^2;
  cases;
  suppose z = Cx (&0) [case_hyp];
  qed by ASM_REWRITE_TAC [CNJ_CX; complex_div; COMPLEX_INV_0; COMPLEX_MUL_LZERO], case_hyp;
  suppose ~(z = Cx (&0)) [case_hyp2];
    z * cnj z = Cx (norm z) pow 2 /\
    ~(z = Cx (&0)) /\
    ~(Cx (norm z) pow 2 = Cx (&0)) [sufficient] by ASM_REWRITE_TAC [COMPLEX_MUL_CNJ; GSYM CX_POW; CX_INJ; REAL_POW_EQ_0; COMPLEX_NORM_ZERO; ARITH], case_hyp2;
  qed by MATCH_MP_TAC
    (COMPLEX_FIELD
       `x * y = z /\ ~(x = Cx(&0)) /\ ~(z = Cx(&0)) ==> inv x = y / z`), sufficient;
end;
|miz}));;

let COMPLEX_DIV_CNJ = Miz3_inline.prove
 (`!a b. a / b = (a * cnj b) / Cx(norm b) pow 2`,
  ("@binding:Multivariate/complexes.ml:1169:4:COMPLEX_DIV_CNJ:0", {miz|forall a b. a / b = (a * cnj b) / Cx (norm b) pow 2
proof
  let a b be real^2;
  inv b = cnj b * inv (Cx (norm b) pow 2) [sufficient2] by (GEN_REWRITE_TAC LAND_CONV [COMPLEX_INV_CNJ] THEN REWRITE_TAC [complex_div]);
  a * inv b = a * cnj b * inv (Cx (norm b) pow 2) [sufficient] by AP_TERM_TAC, sufficient2;
qed by REWRITE_TAC [complex_div; GSYM COMPLEX_MUL_ASSOC], sufficient;
|miz}));;

let RE_COMPLEX_DIV_EQ_0 = Miz3_inline.prove
 (`!a b. Re(a / b) = &0 <=> Re(a * cnj b) = &0`,
  ("@binding:Multivariate/complexes.ml:1175:4:RE_COMPLEX_DIV_EQ_0:0", {miz|forall a b. Re (a / b) = &0 <=> Re (a * cnj b) = &0
proof
  let a b be real^2;
  Re (a * cnj b) = &0 \/ b = Cx (&0) <=> Re (a * cnj b) = &0 [sufficient3]
  proof
    cases;
    suppose b = Cx (&0) [case_hyp];
    qed by (ASM_REWRITE_TAC [] THEN REWRITE_TAC [CNJ_CX; COMPLEX_MUL_RZERO; RE_CX]), case_hyp;
    suppose ~(b = Cx (&0)) [case_hyp2];
    qed by ASM_REWRITE_TAC [], case_hyp2;
  end;
  Re ((a * cnj b) * Cx (inv (norm b pow 2))) = &0 <=> Re (a * cnj b) = &0 [sufficient2] by REWRITE_TAC
    [RE_MUL_CX;
    REAL_INV_EQ_0;
    REAL_POW_EQ_0;
    ARITH;
    REAL_ENTIRE;
    COMPLEX_NORM_ZERO], sufficient3;
  Re ((a * cnj b) / Cx (norm b) pow 2) = &0 <=> Re (a * cnj b) = &0 [sufficient] by REWRITE_TAC [complex_div; GSYM CX_POW; GSYM CX_INV], sufficient2;
qed by ONCE_REWRITE_TAC [COMPLEX_DIV_CNJ], sufficient;
|miz}));;

let IM_COMPLEX_DIV_EQ_0 = Miz3_inline.prove
 (`!a b. Im(a / b) = &0 <=> Im(a * cnj b) = &0`,
  ("@binding:Multivariate/complexes.ml:1184:4:IM_COMPLEX_DIV_EQ_0:0", {miz|forall a b. Im (a / b) = &0 <=> Im (a * cnj b) = &0
proof
  let a b be real^2;
  Im (a * cnj b) = &0 \/ b = Cx (&0) <=> Im (a * cnj b) = &0 [sufficient3]
  proof
    cases;
    suppose b = Cx (&0) [case_hyp];
    qed by (ASM_REWRITE_TAC [] THEN REWRITE_TAC [CNJ_CX; COMPLEX_MUL_RZERO; IM_CX]), case_hyp;
    suppose ~(b = Cx (&0)) [case_hyp2];
    qed by ASM_REWRITE_TAC [], case_hyp2;
  end;
  Im ((a * cnj b) * Cx (inv (norm b pow 2))) = &0 <=> Im (a * cnj b) = &0 [sufficient2] by REWRITE_TAC
    [IM_MUL_CX;
    REAL_INV_EQ_0;
    REAL_POW_EQ_0;
    ARITH;
    REAL_ENTIRE;
    COMPLEX_NORM_ZERO], sufficient3;
  Im ((a * cnj b) / Cx (norm b) pow 2) = &0 <=> Im (a * cnj b) = &0 [sufficient] by REWRITE_TAC [complex_div; GSYM CX_POW; GSYM CX_INV], sufficient2;
qed by ONCE_REWRITE_TAC [COMPLEX_DIV_CNJ], sufficient;
|miz}));;

let RE_COMPLEX_DIV_GT_0 = Miz3_inline.prove
 (`!a b. &0 < Re(a / b) <=> &0 < Re(a * cnj b)`,
  ("@binding:Multivariate/complexes.ml:1193:4:RE_COMPLEX_DIV_GT_0:0", {miz|forall a b. &0 < Re (a / b) <=> &0 < Re (a * cnj b)
proof
  let a b be real^2;
  &0 < Re (a * cnj b) * inv (norm b pow 2) <=> &0 < Re (a * cnj b) [sufficient3]
  proof
    cases;
    suppose b = Cx (&0) [case_hyp];
    qed by ASM_REWRITE_TAC [CNJ_CX; COMPLEX_MUL_RZERO; RE_CX; REAL_MUL_LZERO], case_hyp;
    suppose ~(b = Cx (&0)) [case_hyp2];
      &0 * inv (norm b pow 2) < Re (a * cnj b) * inv (norm b pow 2) <=>
      &0 < Re (a * cnj b) [sufficient4] by ASM_SIMP_TAC
        [REAL_LT_RMUL_EQ; REAL_LT_INV_EQ; REAL_POW_LT; ARITH; COMPLEX_NORM_NZ], case_hyp2;
    qed by REWRITE_TAC [REAL_ARITH `&0 < a * x <=> &0 * x < a * x`], sufficient4;
  end;
  &0 < Re ((a * cnj b) * Cx (inv (norm b pow 2))) <=> &0 < Re (a * cnj b) [sufficient2] by REWRITE_TAC
    [RE_MUL_CX;
    REAL_INV_EQ_0;
    REAL_POW_EQ_0;
    ARITH;
    REAL_ENTIRE;
    COMPLEX_NORM_ZERO], sufficient3;
  &0 < Re ((a * cnj b) / Cx (norm b) pow 2) <=> &0 < Re (a * cnj b) [sufficient] by REWRITE_TAC [complex_div; GSYM CX_POW; GSYM CX_INV], sufficient2;
qed by ONCE_REWRITE_TAC [COMPLEX_DIV_CNJ], sufficient;
|miz}));;

let IM_COMPLEX_DIV_GT_0 = Miz3_inline.prove
 (`!a b. &0 < Im(a / b) <=> &0 < Im(a * cnj b)`,
  ("@binding:Multivariate/complexes.ml:1205:4:IM_COMPLEX_DIV_GT_0:0", {miz|forall a b. &0 < Im (a / b) <=> &0 < Im (a * cnj b)
proof
  let a b be real^2;
  &0 < Im (a * cnj b) * inv (norm b pow 2) <=> &0 < Im (a * cnj b) [sufficient3]
  proof
    cases;
    suppose b = Cx (&0) [case_hyp];
    qed by ASM_REWRITE_TAC [CNJ_CX; COMPLEX_MUL_RZERO; IM_CX; REAL_MUL_LZERO], case_hyp;
    suppose ~(b = Cx (&0)) [case_hyp2];
      &0 * inv (norm b pow 2) < Im (a * cnj b) * inv (norm b pow 2) <=>
      &0 < Im (a * cnj b) [sufficient4] by ASM_SIMP_TAC
        [REAL_LT_RMUL_EQ; REAL_LT_INV_EQ; REAL_POW_LT; ARITH; COMPLEX_NORM_NZ], case_hyp2;
    qed by REWRITE_TAC [REAL_ARITH `&0 < a * x <=> &0 * x < a * x`], sufficient4;
  end;
  &0 < Im ((a * cnj b) * Cx (inv (norm b pow 2))) <=> &0 < Im (a * cnj b) [sufficient2] by REWRITE_TAC
    [IM_MUL_CX;
    REAL_INV_EQ_0;
    REAL_POW_EQ_0;
    ARITH;
    REAL_ENTIRE;
    COMPLEX_NORM_ZERO], sufficient3;
  &0 < Im ((a * cnj b) / Cx (norm b) pow 2) <=> &0 < Im (a * cnj b) [sufficient] by REWRITE_TAC [complex_div; GSYM CX_POW; GSYM CX_INV], sufficient2;
qed by ONCE_REWRITE_TAC [COMPLEX_DIV_CNJ], sufficient;
|miz}));;

let RE_COMPLEX_DIV_GE_0 = Miz3_inline.prove
 (`!a b. &0 <= Re(a / b) <=> &0 <= Re(a * cnj b)`,
  ("@binding:Multivariate/complexes.ml:1217:4:RE_COMPLEX_DIV_GE_0:0", {miz|forall a b. &0 <= Re (a / b) <=> &0 <= Re (a * cnj b) by REWRITE_TAC [REAL_ARITH `&0 <= x <=> &0 < x \/ x = &0`; RE_COMPLEX_DIV_GT_0; RE_COMPLEX_DIV_EQ_0];
|miz}));;

let IM_COMPLEX_DIV_GE_0 = Miz3_inline.prove
 (`!a b. &0 <= Im(a / b) <=> &0 <= Im(a * cnj b)`,
  ("@binding:Multivariate/complexes.ml:1222:4:IM_COMPLEX_DIV_GE_0:0", {miz|forall a b. &0 <= Im (a / b) <=> &0 <= Im (a * cnj b) by REWRITE_TAC [REAL_ARITH `&0 <= x <=> &0 < x \/ x = &0`; IM_COMPLEX_DIV_GT_0; IM_COMPLEX_DIV_EQ_0];
|miz}));;

let RE_COMPLEX_DIV_LE_0 = Miz3_inline.prove
 (`!a b. Re(a / b) <= &0 <=> Re(a * cnj b) <= &0`,
  ("@binding:Multivariate/complexes.ml:1227:4:RE_COMPLEX_DIV_LE_0:0", {miz|forall a b. Re (a / b) <= &0 <=> Re (a * cnj b) <= &0 by REWRITE_TAC [GSYM REAL_NOT_LT; RE_COMPLEX_DIV_GT_0];
|miz}));;

let IM_COMPLEX_DIV_LE_0 = Miz3_inline.prove
 (`!a b. Im(a / b) <= &0 <=> Im(a * cnj b) <= &0`,
  ("@binding:Multivariate/complexes.ml:1231:4:IM_COMPLEX_DIV_LE_0:0", {miz|forall a b. Im (a / b) <= &0 <=> Im (a * cnj b) <= &0 by REWRITE_TAC [GSYM REAL_NOT_LT; IM_COMPLEX_DIV_GT_0];
|miz}));;

let RE_COMPLEX_DIV_LT_0 = Miz3_inline.prove
 (`!a b. Re(a / b) < &0 <=> Re(a * cnj b) < &0`,
  ("@binding:Multivariate/complexes.ml:1235:4:RE_COMPLEX_DIV_LT_0:0", {miz|forall a b. Re (a / b) < &0 <=> Re (a * cnj b) < &0 by REWRITE_TAC [GSYM REAL_NOT_LE; RE_COMPLEX_DIV_GE_0];
|miz}));;

let IM_COMPLEX_DIV_LT_0 = Miz3_inline.prove
 (`!a b. Im(a / b) < &0 <=> Im(a * cnj b) < &0`,
  ("@binding:Multivariate/complexes.ml:1239:4:IM_COMPLEX_DIV_LT_0:0", {miz|forall a b. Im (a / b) < &0 <=> Im (a * cnj b) < &0 by REWRITE_TAC [GSYM REAL_NOT_LE; IM_COMPLEX_DIV_GE_0];
|miz}));;

let IM_COMPLEX_INV_GE_0 = Miz3_inline.prove
 (`!z. &0 <= Im(inv z) <=> Im(z) <= &0`,
  ("@binding:Multivariate/complexes.ml:1243:4:IM_COMPLEX_INV_GE_0:0", {miz|forall z. &0 <= Im (inv z) <=> Im z <= &0
proof
  let z be real^2;
  (&0 <= Im (Cx (&1) / z) <=> &0 <= Im (Cx (&1) * cnj z))
  ==> (&0 <= Im (inv z) <=> Im z <= &0) [sufficient] by (REWRITE_TAC [complex_div; COMPLEX_MUL_LID; IM_CNJ] THEN REAL_ARITH_TAC);
qed by MP_TAC
  (ISPECL [`Cx(&1)`; `z:complex`] IM_COMPLEX_DIV_GE_0), sufficient;
|miz}));;

let IM_COMPLEX_INV_LE_0 = Miz3_inline.prove
 (`!z. Im(inv z) <= &0 <=> &0 <= Im(z)`,
  ("@binding:Multivariate/complexes.ml:1248:4:IM_COMPLEX_INV_LE_0:0", {miz|forall z. Im (inv z) <= &0 <=> &0 <= Im z by MESON_TAC [IM_COMPLEX_INV_GE_0; COMPLEX_INV_INV];
|miz}));;

let IM_COMPLEX_INV_GT_0 = Miz3_inline.prove
 (`!z. &0 < Im(inv z) <=> Im(z) < &0`,
  ("@binding:Multivariate/complexes.ml:1252:4:IM_COMPLEX_INV_GT_0:0", {miz|forall z. &0 < Im (inv z) <=> Im z < &0 by (REWRITE_TAC
  [REAL_ARITH `&0 < a <=> ~(a <= &0)`; IM_COMPLEX_INV_LE_0] THEN REAL_ARITH_TAC);
|miz}));;

let IM_COMPLEX_INV_LT_0 = Miz3_inline.prove
 (`!z. Im(inv z) < &0 <=> &0 < Im(z)`,
  ("@binding:Multivariate/complexes.ml:1257:4:IM_COMPLEX_INV_LT_0:0", {miz|forall z. Im (inv z) < &0 <=> &0 < Im z by (REWRITE_TAC
  [REAL_ARITH `a < &0 <=> ~(&0 <= a)`; IM_COMPLEX_INV_GE_0] THEN REAL_ARITH_TAC);
|miz}));;

let IM_COMPLEX_INV_EQ_0 = Miz3_inline.prove
 (`!z. Im(inv z) = &0 <=> Im(z) = &0`,
  ("@binding:Multivariate/complexes.ml:1262:4:IM_COMPLEX_INV_EQ_0:0", {miz|forall z. Im (inv z) = &0 <=> Im z = &0 by (SIMP_TAC [GSYM REAL_LE_ANTISYM; IM_COMPLEX_INV_LE_0; IM_COMPLEX_INV_GE_0] THEN REAL_ARITH_TAC);
|miz}));;

let REAL_SGN_RE_COMPLEX_DIV = Miz3_inline.prove
 (`!w z. real_sgn(Re(w / z)) = real_sgn(Re(w * cnj z))`,
  ("@binding:Multivariate/complexes.ml:1267:4:REAL_SGN_RE_COMPLEX_DIV:0", {miz|forall w z. real_sgn (Re (w / z)) = real_sgn (Re (w * cnj z)) by REWRITE_TAC
  [real_sgn;
  RE_COMPLEX_DIV_GT_0;
  RE_COMPLEX_DIV_GE_0;
  REAL_ARITH `x < &0 <=> ~(&0 <= x)`];
|miz}));;

let REAL_SGN_IM_COMPLEX_DIV = Miz3_inline.prove
 (`!w z. real_sgn(Im(w / z)) = real_sgn(Im(w * cnj z))`,
  ("@binding:Multivariate/complexes.ml:1272:4:REAL_SGN_IM_COMPLEX_DIV:0", {miz|forall w z. real_sgn (Im (w / z)) = real_sgn (Im (w * cnj z)) by REWRITE_TAC
  [real_sgn;
  IM_COMPLEX_DIV_GT_0;
  IM_COMPLEX_DIV_GE_0;
  REAL_ARITH `x < &0 <=> ~(&0 <= x)`];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Norm versus components for complex numbers.                               *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_NORM_GE_RE_IM = Miz3_inline.prove
 (`!z. abs(Re(z)) <= norm(z) /\ abs(Im(z)) <= norm(z)`,
  ("@binding:Multivariate/complexes.ml:1281:4:COMPLEX_NORM_GE_RE_IM:0", {miz|forall z. abs (Re z) <= norm z /\ abs (Im z) <= norm z
proof
  let z be real^2;
  sqrt (Re z pow 2) <= sqrt (Re z pow 2 + Im z pow 2) /\
  sqrt (Im z pow 2) <= sqrt (Re z pow 2 + Im z pow 2) [sufficient2]
  proof
    thus sqrt (Re z pow 2) <= sqrt (Re z pow 2 + Im z pow 2)
    proof
      Re z pow 2 <= Re z pow 2 + Im z pow 2 [sufficient4] by ASM_SIMP_TAC [REAL_LE_ADDR; REAL_LE_ADDL; REAL_POW_2; REAL_LE_SQUARE];
    qed by MATCH_MP_TAC SQRT_MONO_LE, sufficient4;
    thus sqrt (Im z pow 2) <= sqrt (Re z pow 2 + Im z pow 2)
    proof
      Im z pow 2 <= Re z pow 2 + Im z pow 2 [sufficient3] by ASM_SIMP_TAC [REAL_LE_ADDR; REAL_LE_ADDL; REAL_POW_2; REAL_LE_SQUARE];
    qed by MATCH_MP_TAC SQRT_MONO_LE, sufficient3;
  end;
  sqrt (Re z pow 2) <= norm z /\ sqrt (Im z pow 2) <= norm z [sufficient] by REWRITE_TAC [complex_norm], sufficient2;
qed by ONCE_REWRITE_TAC [GSYM POW_2_SQRT_ABS], sufficient;
|miz}));;

let COMPLEX_NORM_LE_RE_IM = Miz3_inline.prove
 (`!z. norm(z) <= abs(Re z) + abs(Im z)`,
  ("@binding:Multivariate/complexes.ml:1289:4:COMPLEX_NORM_LE_RE_IM:0", {miz|forall z. norm z <= abs (Re z) + abs (Im z)
proof
  let z be real^2;
qed by (MP_TAC (ISPEC `z:complex` NORM_LE_L1) THEN REWRITE_TAC [DIMINDEX_2; SUM_2; RE_DEF; IM_DEF]);
|miz}));;

let COMPLEX_L1_LE_NORM = Miz3_inline.prove
 (`!z. sqrt(&2) / &2 * (abs(Re z) + abs(Im z)) <= norm z`,
  ("@binding:Multivariate/complexes.ml:1294:4:COMPLEX_L1_LE_NORM:0", {miz|forall z. sqrt (&2) / &2 * (abs (Re z) + abs (Im z)) <= norm z
proof
  let z be real^2;
  exists x.
      &0 < x /\
      x * sqrt (&2) / &2 * (abs (Re z) + abs (Im z)) <= x * norm z [sufficient]
  proof
    take sqrt (&2);
    sum (1..dimindex (:2)) (\i. abs (z$i)) <=
    sqrt (&(dimindex (:2))) * norm z
    ==> &2 / &2 * (abs (Re z) + abs (Im z)) <= sqrt (&2) * norm z [sufficient3] by (REWRITE_TAC [DIMINDEX_2; SUM_2; RE_DEF; IM_DEF] THEN REAL_ARITH_TAC);
    &2 / &2 * (abs (Re z) + abs (Im z)) <= sqrt (&2) * norm z [sufficient2] by MP_TAC (ISPEC `z:complex` L1_LE_NORM), sufficient3;
  qed by SIMP_TAC
    [REAL_ARITH `x * x / &2 * y = (x pow 2) / &2 * y`;
    SQRT_POW_2;
    REAL_POS;
    SQRT_POS_LT;
    REAL_OF_NUM_LT;
    ARITH], sufficient2;
qed by MATCH_MP_TAC REAL_LE_LCANCEL_IMP, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Complex square roots.                                                     *)
(* ------------------------------------------------------------------------- *)

let csqrt = new_definition
  `csqrt(z) = if Im(z) = &0 then
                if &0 <= Re(z) then complex(sqrt(Re(z)),&0)
                else complex(&0,sqrt(--Re(z)))
              else complex(sqrt((norm(z) + Re(z)) / &2),
                           (Im(z) / abs(Im(z))) *
                           sqrt((norm(z) - Re(z)) / &2))`;;


let CSQRT = Miz3_inline.prove
 (`!z. csqrt(z) pow 2 = z`,
  ("@binding:Multivariate/complexes.ml:1315:4:CSQRT:0", {miz|forall z. csqrt z pow 2 = z
proof
  let z be real^2;
  (if Im z = &0
   then if &0 <= Re z
        then complex (sqrt (Re z),&0)
        else complex (&0,sqrt (--Re z))
   else complex
        (sqrt ((norm z + Re z) / &2),
         Im z / abs (Im z) * sqrt ((norm z - Re z) / &2))) *
  (if Im z = &0
   then if &0 <= Re z
        then complex (sqrt (Re z),&0)
        else complex (&0,sqrt (--Re z))
   else complex
        (sqrt ((norm z + Re z) / &2),
         Im z / abs (Im z) * sqrt ((norm z - Re z) / &2))) =
  z [sufficient]
  proof
    cases;
    suppose Im z = &0 [case_hyp];
      (if &0 <= Re z
       then complex (sqrt (Re z),&0)
       else complex (&0,sqrt (--Re z))) *
      (if &0 <= Re z
       then complex (sqrt (Re z),&0)
       else complex (&0,sqrt (--Re z))) =
      z [reduced]
      proof
        cases;
        suppose &0 <= Re z [case_hyp2];
          sqrt (Re z) * sqrt (Re z) = Re z [sufficient2] by (REWRITE_TAC [REAL_NEG_EQ; GSYM REAL_POW_2] THEN ASM_SIMP_TAC [SQRT_POW_2; REAL_ARITH `~(&0 <= x) ==> &0 <= --x`]), case_hyp, case_hyp2;
          complex (sqrt (Re z),&0) * complex (sqrt (Re z),&0) = z [reduced2] by ASM_REWRITE_TAC
            [CX_DEF;
            complex_mul;
            RE;
            IM;
            REAL_MUL_RZERO;
            REAL_MUL_LZERO;
            REAL_SUB_LZERO;
            REAL_SUB_RZERO;
            REAL_ADD_LID;
            COMPLEX_EQ], case_hyp, case_hyp2, sufficient2;
        qed by REWRITE_TAC, case_hyp2, reduced2;
        suppose ~(&0 <= Re z) [case_hyp3];
          --(sqrt (--Re z) * sqrt (--Re z)) = Re z [sufficient3] by (REWRITE_TAC [REAL_NEG_EQ; GSYM REAL_POW_2] THEN ASM_SIMP_TAC [SQRT_POW_2; REAL_ARITH `~(&0 <= x) ==> &0 <= --x`]), case_hyp, case_hyp3;
          complex (&0,sqrt (--Re z)) * complex (&0,sqrt (--Re z)) = z [reduced3] by ASM_REWRITE_TAC
            [CX_DEF;
            complex_mul;
            RE;
            IM;
            REAL_MUL_RZERO;
            REAL_MUL_LZERO;
            REAL_SUB_LZERO;
            REAL_SUB_RZERO;
            REAL_ADD_LID;
            COMPLEX_EQ], case_hyp, case_hyp3, sufficient3;
        qed by REWRITE_TAC, case_hyp3, reduced3;
      end;
    qed by REWRITE_TAC, case_hyp, reduced;
    suppose ~(Im z = &0) [case_hyp4];
      &0 <= norm z + Re z /\ &0 <= norm z - Re z [first] by (MP_TAC (SPEC `z:complex` COMPLEX_NORM_GE_RE_IM) THEN REAL_ARITH_TAC), case_hyp4;
      now [second]
        assume &0 <= norm z + Re z [hyp];
        assume &0 <= norm z - Re z [hyp2];
        thus complex
        (sqrt ((norm z + Re z) / &2) pow 2 -
         (Im z / abs (Im z)) pow 2 * sqrt ((norm z - Re z) / &2) pow 2,
         &2 *
         Im z / abs (Im z) *
         sqrt ((norm z + Re z) / &2) *
         sqrt ((norm z - Re z) / &2)) =
        z
        proof
          (norm z + Re z) / &2 - (Im z / abs (Im z)) pow 2 * (norm z - Re z) / &2 =
          Re z /\
          &2 *
          Im z / abs (Im z) *
          sqrt ((norm z + Re z) / &2 * (norm z - Re z) / &2) =
          Im z [sufficient8]
          proof
            thus (norm z + Re z) / &2 - (Im z / abs (Im z)) pow 2 * (norm z - Re z) / &2 =
            Re z
            proof
              Re z * &2 * inv (&2) = Re z [sufficient22] by (CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC [REAL_MUL_RID]), case_hyp4, hyp, hyp2;
              (Re z * &2) * inv (&2) = Re z [sufficient21] by REWRITE_TAC [GSYM REAL_MUL_ASSOC], sufficient22;
              ((norm z + Re z) - (norm z - Re z)) * inv (&2) = Re z [sufficient20] by REWRITE_TAC [REAL_ARITH `(m + r) - (m - r) = r * &2`], sufficient21;
              (norm z + Re z) / &2 - &1 * (norm z - Re z) / &2 = Re z [sufficient19] by REWRITE_TAC [real_div; REAL_MUL_LID; GSYM REAL_SUB_RDISTRIB], sufficient20;
            qed by ASM_SIMP_TAC [REAL_POW_DIV; REAL_POW2_ABS; REAL_POW_EQ_0; REAL_DIV_REFL], case_hyp4, hyp, hyp2, sufficient19;
            thus &2 *
            Im z / abs (Im z) *
            sqrt ((norm z + Re z) / &2 * (norm z - Re z) / &2) =
            Im z
            proof
              Im z * &1 * abs (Im z) * inv (abs (Im z)) = Im z [sufficient18] by (REWRITE_TAC [REAL_MUL_LID; GSYM real_div] THEN ASM_SIMP_TAC [REAL_DIV_REFL; REAL_ABS_ZERO; REAL_MUL_RID]), case_hyp4, hyp, hyp2;
              Im z * (&2 * inv (&2)) * abs (Im z) * inv (abs (Im z)) = Im z [sufficient17] by CONV_TAC REAL_RAT_REDUCE_CONV, case_hyp4, hyp, hyp2, sufficient18;
              &2 * (Im z * inv (abs (Im z))) * abs (Im z) * inv (&2) = Im z [sufficient16] by ONCE_REWRITE_TAC
                [AC REAL_MUL_AC
                   `&2 * (i * a') * a * h = i * (&2 * h) * a * a'`], sufficient17;
              &2 * (Im z * inv (abs (Im z))) * abs (Im z * inv (&2)) = Im z [sufficient15] by REWRITE_TAC [REAL_ABS_MUL; REAL_ABS_INV; REAL_ABS_NUM], sufficient16;
              &2 * (Im z * inv (abs (Im z))) * sqrt ((Im z * inv (&2)) pow 2) = Im z [sufficient14] by REWRITE_TAC [POW_2_SQRT_ABS], sufficient15;
              &2 *
              (Im z * inv (abs (Im z))) *
              sqrt (((Re z pow 2 + Im z pow 2) - Re z pow 2) * inv (&2) pow 2) =
              Im z [sufficient13] by REWRITE_TAC [REAL_ADD_SUB; GSYM REAL_POW_MUL], sufficient14;
              &2 *
              (Im z * inv (abs (Im z))) *
              sqrt
              ((sqrt (Re z pow 2 + Im z pow 2) pow 2 - Re z pow 2) * inv (&2) pow 2) =
              Im z [sufficient12] by SIMP_TAC
                [SQRT_POW_2; REAL_LE_ADD; REWRITE_RULE [GSYM REAL_POW_2] REAL_LE_SQUARE], case_hyp4, hyp, hyp2, sufficient13;
              &2 *
              (Im z * inv (abs (Im z))) *
              sqrt ((norm z * norm z - Re z * Re z) * inv (&2) * inv (&2)) =
              Im z [sufficient11] by REWRITE_TAC [complex_norm; GSYM REAL_POW_2], sufficient12;
              &2 *
              (Im z * inv (abs (Im z))) *
              sqrt (((norm z + Re z) * (norm z - Re z)) * inv (&2) * inv (&2)) =
              Im z [sufficient10] by REWRITE_TAC [REAL_DIFFSQ], sufficient11;
              &2 *
              (Im z * inv (abs (Im z))) *
              sqrt (((norm z + Re z) * inv (&2)) * (norm z - Re z) * inv (&2)) =
              Im z [sufficient9] by ONCE_REWRITE_TAC
                [AC REAL_MUL_AC `(a * b) * a' * b = (a * a') * (b * b:real)`], sufficient10;
            qed by REWRITE_TAC [real_div], sufficient9;
          end;
          complex
          ((norm z + Re z) / &2 -
           (Im z / abs (Im z)) pow 2 * (norm z - Re z) / &2,
           &2 *
           Im z / abs (Im z) *
           sqrt ((norm z + Re z) / &2 * (norm z - Re z) / &2)) =
          z [sufficient7] by REWRITE_TAC [COMPLEX_EQ; RE; IM], sufficient8;
        qed by ASM_SIMP_TAC [REAL_LE_DIV; REAL_POS; GSYM SQRT_MUL; SQRT_POW_2], case_hyp4, hyp, hyp2, sufficient7;
      end;
      complex
      (sqrt ((norm z + Re z) / &2) pow 2 -
       (Im z / abs (Im z)) pow 2 * sqrt ((norm z - Re z) / &2) pow 2,
       &2 *
       Im z / abs (Im z) *
       sqrt ((norm z + Re z) / &2) *
       sqrt ((norm z - Re z) / &2)) =
      z [sufficient6] by SUBGOAL_THEN `&0 <= norm(z) + Re(z) /\ &0 <= norm(z) - Re(z)`
        STRIP_ASSUME_TAC, case_hyp4, first, second;
      complex
      (sqrt ((norm z + Re z) / &2) * sqrt ((norm z + Re z) / &2) -
       (Im z / abs (Im z) * Im z / abs (Im z)) *
       sqrt ((norm z - Re z) / &2) *
       sqrt ((norm z - Re z) / &2),
       &2 *
       Im z / abs (Im z) *
       sqrt ((norm z + Re z) / &2) *
       sqrt ((norm z - Re z) / &2)) =
      z [sufficient5] by REWRITE_TAC [GSYM REAL_POW_2], sufficient6;
      complex
      (sqrt ((norm z + Re z) / &2) * sqrt ((norm z + Re z) / &2) -
       (Im z / abs (Im z) * sqrt ((norm z - Re z) / &2)) *
       Im z / abs (Im z) *
       sqrt ((norm z - Re z) / &2),
       sqrt ((norm z + Re z) / &2) *
       Im z / abs (Im z) *
       sqrt ((norm z - Re z) / &2) +
       (Im z / abs (Im z) * sqrt ((norm z - Re z) / &2)) *
       sqrt ((norm z + Re z) / &2)) =
      z [sufficient4] by ONCE_REWRITE_TAC
        [REAL_ARITH
           `(s * s - (i * s') * (i * s') = s * s - (i * i) * (s' * s')) /\
          (s * i * s' + (i * s')* s = &2 * i * s * s')`], sufficient5;
      complex
      (sqrt ((norm z + Re z) / &2),
       Im z / abs (Im z) * sqrt ((norm z - Re z) / &2)) *
      complex
      (sqrt ((norm z + Re z) / &2),
       Im z / abs (Im z) * sqrt ((norm z - Re z) / &2)) =
      z [reduced4] by REWRITE_TAC [complex_mul; RE; IM], sufficient4;
    qed by REWRITE_TAC, case_hyp4, reduced4;
  end;
qed by REWRITE_TAC [COMPLEX_POW_2; csqrt], sufficient;
|miz}));;

let CX_SQRT = Miz3_inline.prove
 (`!x. &0 <= x ==> Cx(sqrt x) = csqrt(Cx x)`,
  ("@binding:Multivariate/complexes.ml:1357:4:CX_SQRT:0", {miz|forall x. &0 <= x ==> Cx (sqrt x) = csqrt (Cx x) by SIMP_TAC [csqrt; IM_CX; RE_CX; COMPLEX_EQ; RE; IM];
|miz}));;

let CSQRT_CX = Miz3_inline.prove
 (`!x. &0 <= x ==> csqrt(Cx x) = Cx(sqrt x)`,
  ("@binding:Multivariate/complexes.ml:1361:4:CSQRT_CX:0", {miz|forall x. &0 <= x ==> csqrt (Cx x) = Cx (sqrt x) by SIMP_TAC [CX_SQRT];
|miz}));;

let CSQRT_0 = Miz3_inline.prove
 (`csqrt(Cx(&0)) = Cx(&0)`,
  ("@binding:Multivariate/complexes.ml:1365:4:CSQRT_0:0", {miz|csqrt (Cx (&0)) = Cx (&0) by SIMP_TAC [CSQRT_CX; REAL_POS; SQRT_0];
|miz}));;

let CSQRT_1 = Miz3_inline.prove
 (`csqrt(Cx(&1)) = Cx(&1)`,
  ("@binding:Multivariate/complexes.ml:1369:4:CSQRT_1:0", {miz|csqrt (Cx (&1)) = Cx (&1) by SIMP_TAC [CSQRT_CX; REAL_POS; SQRT_1];
|miz}));;

let CSQRT_PRINCIPAL = Miz3_inline.prove
 (`!z. &0 < Re(csqrt(z)) \/ Re(csqrt(z)) = &0 /\ &0 <= Im(csqrt(z))`,
  ("@binding:Multivariate/complexes.ml:1373:4:CSQRT_PRINCIPAL:0", {miz|forall z. &0 < Re (csqrt z) \/ Re (csqrt z) = &0 /\ &0 <= Im (csqrt z)
proof
  let z be real^2;
  now [branch]
    assume Im z = &0 [hyp];
    assume &0 <= Re z [hyp2];
    thus &0 < sqrt (Re z) \/ sqrt (Re z) = &0 /\ &0 <= &0
    proof
      &0 <= sqrt (Re z) [fact] by MATCH_MP SQRT_POS_LE, hyp2;
      &0 <= sqrt (Re z) ==> &0 < sqrt (Re z) \/ sqrt (Re z) = &0 /\ &0 <= &0 [sufficient2] by REAL_ARITH_TAC, hyp, hyp2;
    qed by MATCH_MP_TAC, sufficient2, fact;
  end;
  now [branch2]
    assume Im z = &0 [hyp3];
    assume ~(&0 <= Re z) [hyp4];
    thus &0 < &0 \/ &0 <= sqrt (--Re z)
    proof
      &0 <= --Re z [sufficient4] by ASM_REAL_ARITH_TAC, hyp4;
      &0 <= sqrt (--Re z) [sufficient3] by MATCH_MP_TAC SQRT_POS_LE, sufficient4;
    qed by DISJ2_TAC, hyp3, hyp4, sufficient3;
  end;
  now [branch3]
    assume ~(Im z = &0) [hyp5];
    thus &0 < sqrt ((norm z + Re z) / &2) \/
    sqrt ((norm z + Re z) / &2) = &0 /\
    &0 <= Im z / abs (Im z) * sqrt ((norm z - Re z) / &2)
    proof
      &0 < Im z * Im z [sufficient11] by (REWRITE_TAC [REAL_ARITH `&0 < x <=> &0 <= x /\ ~(x = &0)`] THEN ASM_REWRITE_TAC [REAL_LE_SQUARE; REAL_ENTIRE]), hyp5;
      Re z pow 2 < Re z pow 2 + Im z pow 2 [sufficient10] by REWRITE_TAC [REAL_POW_2; REAL_LE_SQUARE; REAL_LT_ADDR], sufficient11;
      sqrt (Re z pow 2) < sqrt (Re z pow 2 + Im z pow 2) [sufficient9] by MATCH_MP_TAC SQRT_MONO_LT, sufficient10;
      abs (Re z) < sqrt (Re z pow 2 + Im z pow 2) [sufficient8] by REWRITE_TAC [GSYM POW_2_SQRT_ABS], sufficient9;
      abs (Re z) < norm z [sufficient7] by REWRITE_TAC [complex_norm], sufficient8;
      &0 < (norm z + Re z) / &2 [sufficient6] by MATCH_MP_TAC (REAL_ARITH `abs(y) < x ==> &0 < (x + y) / &2`), sufficient7;
      &0 < sqrt ((norm z + Re z) / &2) [sufficient5] by MATCH_MP_TAC SQRT_POS_LT, sufficient6;
    qed by DISJ1_TAC, hyp5, sufficient5;
  end;
  &0 <
  Re
  (if Im z = &0
   then if &0 <= Re z
        then complex (sqrt (Re z),&0)
        else complex (&0,sqrt (--Re z))
   else complex
        (sqrt ((norm z + Re z) / &2),
         Im z / abs (Im z) * sqrt ((norm z - Re z) / &2))) \/
  Re
  (if Im z = &0
   then if &0 <= Re z
        then complex (sqrt (Re z),&0)
        else complex (&0,sqrt (--Re z))
   else complex
        (sqrt ((norm z + Re z) / &2),
         Im z / abs (Im z) * sqrt ((norm z - Re z) / &2))) =
  &0 /\
  &0 <=
  Im
  (if Im z = &0
   then if &0 <= Re z
        then complex (sqrt (Re z),&0)
        else complex (&0,sqrt (--Re z))
   else complex
        (sqrt ((norm z + Re z) / &2),
         Im z / abs (Im z) * sqrt ((norm z - Re z) / &2))) [sufficient] by REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC [RE; IM])), branch, branch2, branch3;
qed by REWRITE_TAC [csqrt], sufficient;
|miz}));;

let RE_CSQRT = Miz3_inline.prove
 (`!z. &0 <= Re(csqrt z)`,
  ("@binding:Multivariate/complexes.ml:1388:4:RE_CSQRT:0", {miz|forall z. &0 <= Re (csqrt z)
proof
  forall z.
      &0 < Re (csqrt z) \/ Re (csqrt z) = &0 /\ &0 <= Im (csqrt z)
      ==> &0 <= Re (csqrt z) [sufficient2] by REAL_ARITH_TAC;
  (forall z.
       &0 < Re (csqrt z) \/ Re (csqrt z) = &0 /\ &0 <= Im (csqrt z))
  ==> (forall z. &0 <= Re (csqrt z)) [sufficient] by MATCH_MP_TAC MONO_FORALL, sufficient2;
qed by MP_TAC CSQRT_PRINCIPAL, sufficient;
|miz}));;

let CSQRT_UNIQUE = Miz3_inline.prove
 (`!s z. s pow 2 = z /\ (&0 < Re s \/ Re s = &0 /\ &0 <= Im s)
         ==> csqrt z = s`,
  ("@binding:Multivariate/complexes.ml:1392:4:CSQRT_UNIQUE:0", {miz|!(s:real^2) (z:real^2).
    (complex_pow:real^2->num->real^2) (s:real^2) 2 = (z:real^2) /\
    ((real_lt:real->real->bool) ((real_of_num:num->real)0)
     ((Re:real^2->real) (s:real^2)) \/
     (Re:real^2->real) (s:real^2) = (real_of_num:num->real)0 /\
     (real_le:real->real->bool) ((real_of_num:num->real)0)
     ((Im:real^2->real) (s:real^2)))
    ==> (csqrt:real^2->real^2) (z:real^2) = (s:real^2) [1]
proof
  !(z:real^2) (s:real^2).
      (complex_pow:real^2->num->real^2) (s:real^2) 2 = (z:real^2) /\
      ((real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((Re:real^2->real) (s:real^2)) \/
       (Re:real^2->real) (s:real^2) = (real_of_num:num->real)0 /\
       (real_le:real->real->bool) ((real_of_num:num->real)0)
       ((Im:real^2->real) (s:real^2)))
      ==> (csqrt:real^2->real^2) (z:real^2) = (s:real^2) [2]
  proof
    let z s be real^2;
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((Re:real^2->real) (s:real^2)) \/
    (Re:real^2->real) (s:real^2) = (real_of_num:num->real)0 /\
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((Im:real^2->real) (s:real^2))
    ==> (complex_pow:real^2->num->real^2) (s:real^2) 2 = (z:real^2)
    ==> (csqrt:real^2->real^2) (z:real^2) = (s:real^2) [3]
    proof
      assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
             ((Re:real^2->real) (s:real^2)) \/
             (Re:real^2->real) (s:real^2) = (real_of_num:num->real)0 /\
             (real_le:real->real->bool) ((real_of_num:num->real)0)
             ((Im:real^2->real) (s:real^2)) [4];
      assume (complex_pow:real^2->num->real^2) (s:real^2) 2 =
             (z:real^2) [5];
      (csqrt:real^2->real^2)
      ((complex_pow:real^2->num->real^2) (s:real^2) 2) =
      (vector_neg:real^2->real^2) (s:real^2)
      ==> (csqrt:real^2->real^2)
          ((complex_pow:real^2->num->real^2) (s:real^2) 2) =
          (s:real^2) [6]
      proof
        assume (csqrt:real^2->real^2)
               ((complex_pow:real^2->num->real^2) (s:real^2) 2) =
               (vector_neg:real^2->real^2) (s:real^2) [7];
        (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((Re:real^2->real) (s:real^2)) \/
        (Re:real^2->real) (s:real^2) = (real_of_num:num->real)0 /\
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((Im:real^2->real) (s:real^2))
        ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((Re:real^2->real)
            ((csqrt:real^2->real^2)
            ((complex_pow:real^2->num->real^2) (s:real^2) 2))) \/
            (Re:real^2->real)
            ((csqrt:real^2->real^2)
            ((complex_pow:real^2->num->real^2) (s:real^2) 2)) =
            (real_of_num:num->real)0 /\
            (real_le:real->real->bool) ((real_of_num:num->real)0)
            ((Im:real^2->real)
            ((csqrt:real^2->real^2)
            ((complex_pow:real^2->num->real^2) (s:real^2) 2)))
        ==> (Im:real^2->real)
            ((csqrt:real^2->real^2)
            ((complex_pow:real^2->num->real^2) (s:real^2) 2)) =
            (real_neg:real->real) ((Im:real^2->real) (s:real^2))
        ==> (Re:real^2->real)
            ((csqrt:real^2->real^2)
            ((complex_pow:real^2->num->real^2) (s:real^2) 2)) =
            (real_neg:real->real) ((Re:real^2->real) (s:real^2))
        ==> (Re:real^2->real) (s:real^2) = (real_of_num:num->real)0 /\
            (Im:real^2->real) (s:real^2) = (real_of_num:num->real)0 [8]
          from REAL_ARITH_TAC;
        (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((Re:real^2->real)
        ((csqrt:real^2->real^2)
        ((complex_pow:real^2->num->real^2) (s:real^2) 2))) \/
        (Re:real^2->real)
        ((csqrt:real^2->real^2)
        ((complex_pow:real^2->num->real^2) (s:real^2) 2)) =
        (real_of_num:num->real)0 /\
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((Im:real^2->real)
        ((csqrt:real^2->real^2)
        ((complex_pow:real^2->num->real^2) (s:real^2) 2)))
        ==> (Im:real^2->real)
            ((csqrt:real^2->real^2)
            ((complex_pow:real^2->num->real^2) (s:real^2) 2)) =
            (real_neg:real->real) ((Im:real^2->real) (s:real^2))
        ==> (Re:real^2->real)
            ((csqrt:real^2->real^2)
            ((complex_pow:real^2->num->real^2) (s:real^2) 2)) =
            (real_neg:real->real) ((Re:real^2->real) (s:real^2))
        ==> (Re:real^2->real) (s:real^2) = (real_of_num:num->real)0 /\
            (Im:real^2->real) (s:real^2) = (real_of_num:num->real)0 [9]
          by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),4,8;
        (Im:real^2->real)
        ((csqrt:real^2->real^2)
        ((complex_pow:real^2->num->real^2) (s:real^2) 2)) =
        (real_neg:real->real) ((Im:real^2->real) (s:real^2))
        ==> (Re:real^2->real)
            ((csqrt:real^2->real^2)
            ((complex_pow:real^2->num->real^2) (s:real^2) 2)) =
            (real_neg:real->real) ((Re:real^2->real) (s:real^2))
        ==> (Re:real^2->real) (s:real^2) = (real_of_num:num->real)0 /\
            (Im:real^2->real) (s:real^2) = (real_of_num:num->real)0 [10]
          by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPEC (parse_term "(s:complex) pow 2") CSQRT_PRINCIPAL)),4,9;
        (Im:real^2->real)
        ((csqrt:real^2->real^2)
        ((complex_pow:real^2->num->real^2) (s:real^2) 2)) =
        (Im:real^2->real) ((vector_neg:real^2->real^2) (s:real^2))
        ==> (Re:real^2->real)
            ((csqrt:real^2->real^2)
            ((complex_pow:real^2->num->real^2) (s:real^2) 2)) =
            (Re:real^2->real) ((vector_neg:real^2->real^2) (s:real^2))
        ==> (s:real^2) = (Cx:real->real^2) ((real_of_num:num->real)0) [11]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [RE_NEG; IM_NEG; COMPLEX_EQ; RE_CX; IM_CX]),4,10;
        (Re:real^2->real)
        ((csqrt:real^2->real^2)
        ((complex_pow:real^2->num->real^2) (s:real^2) 2)) =
        (Re:real^2->real) ((vector_neg:real^2->real^2) (s:real^2))
        ==> (s:real^2) = (Cx:real->real^2) ((real_of_num:num->real)0) [12]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (AP_TERM (parse_term "Im")))),4,7,11;
        (s:real^2) = (Cx:real->real^2) ((real_of_num:num->real)0) [13]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (AP_TERM (parse_term "Re")))),4,7,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [COMPLEX_RING (parse_term "--z = z <=> z = Cx(&0)")]),4,7,13;
      (csqrt:real^2->real^2)
      ((complex_pow:real^2->num->real^2) (s:real^2) 2) =
      (s:real^2) \/
      (csqrt:real^2->real^2)
      ((complex_pow:real^2->num->real^2) (s:real^2) 2) =
      (vector_neg:real^2->real^2) (s:real^2)
      ==> (csqrt:real^2->real^2)
          ((complex_pow:real^2->num->real^2) (s:real^2) 2) =
          (s:real^2) [14] by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),4,6;
      (complex_pow:real^2->num->real^2)
      ((csqrt:real^2->real^2)
      ((complex_pow:real^2->num->real^2) (s:real^2) 2))
      2 =
      (complex_pow:real^2->num->real^2) (s:real^2) 2
      ==> (csqrt:real^2->real^2)
          ((complex_pow:real^2->num->real^2) (s:real^2) 2) =
          (s:real^2) [15]
        by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC
  [COMPLEX_RING
     (parse_term "a pow 2 = b pow 2 <=> a = b \\/ a = --b:complex")]),4,14;
      (csqrt:real^2->real^2)
      ((complex_pow:real^2->num->real^2) (s:real^2) 2) =
      (s:real^2) [16]
        by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPEC (parse_term "(s:complex) pow 2") CSQRT)),4,15;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) SUBST_ALL_TAC SYM)),5,4,16;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN ASSUME_TAC)),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let POW_2_CSQRT = Miz3_inline.prove
 (`!z. &0 < Re z \/ Re(z) = &0 /\ &0 <= Im(z) ==> csqrt(z pow 2) = z`,
  ("@binding:Multivariate/complexes.ml:1406:4:POW_2_CSQRT:0", {miz|forall z. &0 < Re z \/ Re z = &0 /\ &0 <= Im z ==> csqrt (z pow 2) = z by MESON_TAC [CSQRT_UNIQUE];
|miz}));;

let CSQRT_EQ_0 = Miz3_inline.prove
 (`!z. csqrt z = Cx(&0) <=> z = Cx(&0)`,
  ("@binding:Multivariate/complexes.ml:1410:4:CSQRT_EQ_0:0", {miz|forall z. csqrt z = Cx (&0) <=> z = Cx (&0)
proof
  let z be real^2;
qed by (MP_TAC (SPEC `z:complex` CSQRT) THEN CONV_TAC COMPLEX_RING);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A few more complex-specific cases of vector notions.                      *)
(* ------------------------------------------------------------------------- *)

let DOT_COMPLEX_MUL_CNJ = Miz3_inline.prove
 (`!w z. w dot z = Re(w * cnj z)`,
  ("@binding:Multivariate/complexes.ml:1418:4:DOT_COMPLEX_MUL_CNJ:0", {miz|forall w z. w dot z = Re (w * cnj z)
proof
  forall w z. w dot z = Re w * Re z - Im w * --Im z [sufficient] by (REWRITE_TAC [DOT_2; RE_DEF; IM_DEF] THEN REAL_ARITH_TAC);
qed by REWRITE_TAC [cnj; complex_mul; RE; IM], sufficient;
|miz}));;

let DOT_CNJ = Miz3_inline.prove
 (`!w z. cnj w dot cnj z = w dot z`,
  ("@binding:Multivariate/complexes.ml:1423:4:DOT_CNJ:0", {miz|forall w z. cnj w dot cnj z = w dot z
proof
  forall w z.
      Re (cnj w) * Re (cnj z) + Im (cnj w) * Im (cnj z) =
      Re w * Re z + Im w * Im z [sufficient] by (REWRITE_TAC [cnj; RE; IM] THEN REAL_ARITH_TAC);
qed by REWRITE_TAC [DOT_2; GSYM RE_DEF; GSYM IM_DEF], sufficient;
|miz}));;

let LINEAR_COMPLEX_MUL = Miz3_inline.prove
 (`!c. linear (\x. c * x)`,
   ("@binding:Multivariate/complexes.ml:1428:4:LINEAR_COMPLEX_MUL:0", {miz|forall c. linear (\x. c * x) by (REWRITE_TAC [linear; COMPLEX_CMUL] THEN CONV_TAC COMPLEX_RING);
|miz}));;

let BILINEAR_COMPLEX_MUL = Miz3_inline.prove
 (`bilinear( * )`,
  ("@binding:Multivariate/complexes.ml:1432:4:BILINEAR_COMPLEX_MUL:0", {miz|bilinear (*) by (REWRITE_TAC [bilinear; linear; COMPLEX_CMUL] THEN CONV_TAC COMPLEX_RING);
|miz}));;

let LINEAR_CNJ = Miz3_inline.prove
 (`linear cnj`,
  ("@binding:Multivariate/complexes.ml:1436:4:LINEAR_CNJ:0", {miz|linear cnj by REWRITE_TAC [linear; COMPLEX_CMUL; CNJ_ADD; CNJ_MUL; CNJ_CX];
|miz}));;

let ORTHOGONAL_TRANSFORMATION_CNJ = Miz3_inline.prove
 (`orthogonal_transformation cnj`,
  ("@binding:Multivariate/complexes.ml:1440:4:ORTHOGONAL_TRANSFORMATION_CNJ:0", {miz|orthogonal_transformation cnj by REWRITE_TAC [orthogonal_transformation; LINEAR_CNJ; DOT_CNJ];
|miz}));;

let LINEAR_COMPLEX_LMUL = Miz3_inline.prove
 (`!f:real^N->complex c. linear f ==> linear (\x. c * f x)`,
  ("@binding:Multivariate/complexes.ml:1444:4:LINEAR_COMPLEX_LMUL:0", {miz|!(f:real^N->real^2) c. (linear f ==> linear (\x. c * f x))
proof
  now [first]
    let x y be real^N;
    let c be real^2;
    let f be real^N->real^2;
    assume forall x y. f (x + y) = f x + f y [hyp];
    assume forall c x. f (c % x) = Cx c * f x [hyp2];
    thus c * (f x + f y) = c * f x + c * f y by CONV_TAC COMPLEX_RING, hyp, hyp2;
  end;
  now [second]
    let c' be real;
    let c be real^2;
    let f be real^N->real^2;
    let x be real^N;
    assume forall x y. f (x + y) = f x + f y [hyp3];
    assume forall c x. f (c % x) = Cx c * f x [hyp4];
    thus c * Cx c' * f x = Cx c' * c * f x by CONV_TAC COMPLEX_RING, hyp3, hyp4;
  end;
  forall (f :real^N->real^2) c.
      (forall x y.
           (f :real^N->real^2) (x + y) =
           (f :real^N->real^2) x + (f :real^N->real^2) y) /\
      (forall c x.
           (f :real^N->real^2) (c % x) = Cx c * (f :real^N->real^2) x)
      ==> (forall x y.
               c * ((f :real^N->real^2) x + (f :real^N->real^2) y) =
               c * (f :real^N->real^2) x + c * (f :real^N->real^2) y) /\
          (forall c' x.
               c * Cx c' * (f :real^N->real^2) x =
               Cx c' * c * (f :real^N->real^2) x) [sufficient] by REPEAT STRIP_TAC, first, second;
qed by SIMP_TAC [linear; COMPLEX_CMUL], sufficient;
|miz}));;

let LINEAR_COMPLEX_RMUL = Miz3_inline.prove
 (`!f:real^N->complex c. linear f ==> linear (\x. f x * c)`,
  ("@binding:Multivariate/complexes.ml:1449:4:LINEAR_COMPLEX_RMUL:0", {miz|!(f:real^N->real^2) c. (linear f ==> linear (\x. f x * c)) by (ONCE_REWRITE_TAC [COMPLEX_MUL_SYM] THEN REWRITE_TAC [LINEAR_COMPLEX_LMUL]);
|miz}));;

let COMPLEX_CAUCHY_SCHWARZ_EQ = Miz3_inline.prove
 (`!w z. (w dot z) pow 2 + ((ii * w) dot z) pow 2 =
          norm(w) pow 2 * norm(z) pow 2`,
  ("@binding:Multivariate/complexes.ml:1453:4:COMPLEX_CAUCHY_SCHWARZ_EQ:0", {miz|forall w z.
    (w dot z) pow 2 + ((ii * w) dot z) pow 2 =
    norm w pow 2 * norm z pow 2
proof
  forall w z.
      (Re w * Re z + Im w * Im z) pow 2 +
      (Re (ii * w) * Re z + Im (ii * w) * Im z) pow 2 =
      (Re w * Re w + Im w * Im w) * (Re z * Re z + Im z * Im z) [sufficient] by (REWRITE_TAC [ii; complex_mul; RE; IM] THEN REAL_ARITH_TAC);
qed by REWRITE_TAC [NORM_POW_2; DOT_2; GSYM RE_DEF; GSYM IM_DEF], sufficient;
|miz}));;

let COMPLEX_BASIS = Miz3_inline.prove
 (`basis 1 = Cx(&1) /\ basis 2 = ii`,
  ("@binding:Multivariate/complexes.ml:1459:4:COMPLEX_BASIS:0", {miz|basis 1 = Cx (&1) /\ basis 2 = ii
proof
  &0 = Re ii /\ &1 = Im ii [sufficient2] by (REWRITE_TAC [ii] THEN SIMPLE_COMPLEX_ARITH_TAC);
  (&1 = Cx (&1)$1 /\ &0 = Cx (&1)$2) /\ &0 = ii$1 /\ &1 = ii$2 [sufficient] by REWRITE_TAC [GSYM RE_DEF; GSYM IM_DEF; RE_CX; IM_CX], sufficient2;
qed by SIMP_TAC [CART_EQ; FORALL_2; BASIS_COMPONENT; DIMINDEX_2; ARITH], sufficient;
|miz}));;

let COMPLEX_LINEAR = Miz3_inline.prove
 (`!f:complex->complex.
        (?c. f = \z. c * z) <=>
        linear f /\
        (matrix f)$1$1 = (matrix f)$2$2 /\
        (matrix f)$1$2 = --((matrix f)$2$1)`,
  ("@binding:Multivariate/complexes.ml:1465:4:COMPLEX_LINEAR:0", {miz|!f. ((exists c. f = (\z. c * z)) <=>
linear f /\
matrix f$1$1 = matrix f$2$2 /\
matrix f$1$2 = --(matrix f$2$1))
proof
  let f be real^2->real^2;
  (exists c. f = (\z. c * z))
  ==> linear f /\
      matrix f$1$1 = matrix f$2$2 /\
      matrix f$1$2 = --(matrix f$2$1) [forward]
  proof
    assume exists c. f = (\z. c * z) [given];
    consider c such that f = (\z. c * z) [given_fact] by MESON_TAC, given;
    (c * basis 1)$1 = (c * basis 2)$2 /\
    (c * basis 2)$1 = --((c * basis 1)$2) [sufficient2] by (REWRITE_TAC [COMPLEX_BASIS; GSYM RE_DEF; GSYM IM_DEF; ii] THEN SIMPLE_COMPLEX_ARITH_TAC), given_fact;
    matrix (\z. c * z)$1$1 = matrix (\z. c * z)$2$2 /\
    matrix (\z. c * z)$1$2 = --(matrix (\z. c * z)$2$1) [sufficient] by SIMP_TAC [matrix; LAMBDA_BETA; DIMINDEX_2; ARITH], given_fact, sufficient2;
  qed by ASM_REWRITE_TAC [LINEAR_COMPLEX_MUL], given_fact, sufficient;
  now [backward]
    assume linear f /\
    matrix f$1$1 = matrix f$2$2 /\
    matrix f$1$2 = --(matrix f$2$1) [hyp];
    linear f [part] by MESON_TAC, hyp;
    matrix f$1$1 = matrix f$2$2 [part2] by MESON_TAC, hyp;
    matrix f$1$2 = --(matrix f$2$1) [part3] by MESON_TAC, hyp;
    thus exists c. f = (\z. c * z)
    proof
      take complex (matrix f$1$1,matrix f$2$1);
      forall x.
          matrix f$2$2 * x$1 + --(matrix f$2$1) * x$2 =
          (complex (matrix f$2$2,matrix f$2$1) * x)$1 /\
          matrix f$2$1 * x$1 + matrix f$2$2 * x$2 =
          (complex (matrix f$2$2,matrix f$2$1) * x)$2 [sufficient4] by (REWRITE_TAC [GSYM RE_DEF; GSYM IM_DEF; IM; RE; complex_mul] THEN REAL_ARITH_TAC), part, part2, part3;
      (\x. matrix f ** x) = (\z. complex (matrix f$1$1,matrix f$2$1) * z) [sufficient3] by ASM_SIMP_TAC
        [CART_EQ;
        matrix_vector_mul;
        DIMINDEX_2;
        SUM_2;
        ARITH;
        FORALL_2;
        FUN_EQ_THM;
        LAMBDA_BETA], part, part2, part3, sufficient4;
    qed by FIRST_ASSUM
      (fun th -> GEN_REWRITE_TAC LAND_CONV [MATCH_MP MATRIX_VECTOR_MUL th]), part, part2, part3, sufficient3;
  end;
qed by EQ_TAC, forward, backward;
|miz}));;

let COMPLEX_LINEAR_ALT = Miz3_inline.prove
 (`!f:complex->complex.
        (?c. f = \z. c * z) <=> linear f /\ f(ii) = ii * f(Cx(&1))`,
  ("@binding:Multivariate/complexes.ml:1485:4:COMPLEX_LINEAR_ALT:0", {miz|forall f.
    (exists c. f = (\z. c * z)) <=> linear f /\ f ii = ii * f (Cx (&1))
proof
  let f be real^2->real^2;
  (exists c. f = (\z. c * z)) ==> linear f /\ f ii = ii * f (Cx (&1)) [forward]
  proof
    assume exists c. f = (\z. c * z) [given];
    consider c such that f = (\z. c * z) [given_fact] by MESON_TAC, given;
  qed by (ASM_REWRITE_TAC [LINEAR_COMPLEX_MUL] THEN SIMPLE_COMPLEX_ARITH_TAC), given_fact;
  now [backward]
    assume linear f /\ f ii = ii * f (Cx (&1)) [hyp];
    linear f [part] by MESON_TAC, hyp;
    f ii = ii * f (Cx (&1)) [part2] by MESON_TAC, hyp;
    thus exists c. f = (\z. c * z)
    proof
      --(matrix f$2$1 * Cx (&1)$1 + matrix f$2$2 * Cx (&1)$2) =
      matrix f$1$1 * ii$1 + matrix f$1$2 * ii$2 /\
      matrix f$1$1 * Cx (&1)$1 + matrix f$1$2 * Cx (&1)$2 =
      matrix f$2$1 * ii$1 + matrix f$2$2 * ii$2
      ==> matrix f$1$1 = matrix f$2$2 /\ matrix f$1$2 = --(matrix f$2$1) [sufficient7] by (REWRITE_TAC [GSYM RE_DEF; GSYM IM_DEF; CX_DEF; RE; IM; RE_II; IM_II] THEN REAL_ARITH_TAC), part, part2;
      --((matrix f ** Cx (&1))$2) = (matrix f ** ii)$1 /\
      (matrix f ** Cx (&1))$1 = (matrix f ** ii)$2
      ==> matrix f$1$1 = matrix f$2$2 /\ matrix f$1$2 = --(matrix f$2$1) [sufficient6] by SIMP_TAC [MATRIX_VECTOR_MUL_COMPONENT; DIMINDEX_2; ARITH; DOT_2], part, part2, sufficient7;
      --Im (matrix f ** Cx (&1)) = Re (matrix f ** ii) /\
      Re (matrix f ** Cx (&1)) = Im (matrix f ** ii)
      ==> Re (matrix f$1) = Im (matrix f$2) /\
          Im (matrix f$1) = --Re (matrix f$2) [sufficient5] by REWRITE_TAC [MATRIX_VECTOR_MUL_COMPONENT; IM_DEF; RE_DEF], sufficient6;
      (ii * (matrix f ** Cx (&1)))$1 = (matrix f ** ii)$1 /\
      (ii * (matrix f ** Cx (&1)))$2 = (matrix f ** ii)$2
      ==> matrix f$1$1 = matrix f$2$2 /\ matrix f$1$2 = --(matrix f$2$1) [sufficient4] by REWRITE_TAC [GSYM RE_DEF; GSYM IM_DEF; RE_MUL_II; IM_MUL_II], sufficient5;
      ii * (\x. matrix f ** x) (Cx (&1)) = (\x. matrix f ** x) ii
      ==> matrix f$1$1 = matrix f$2$2 /\ matrix f$1$2 = --(matrix f$2$1) [sufficient3] by REWRITE_TAC [CART_EQ; FORALL_2; DIMINDEX_2], sufficient4;
      ii * f (Cx (&1)) = f ii
      ==> matrix f$1$1 = matrix f$2$2 /\ matrix f$1$2 = --(matrix f$2$1) [sufficient2] by FIRST_ASSUM
        (fun th ->
           GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV)
             [MATCH_MP MATRIX_VECTOR_MUL th]), part, part2, sufficient3;
      matrix f$1$1 = matrix f$2$2 /\ matrix f$1$2 = --(matrix f$2$1) [sufficient] by FIRST_ASSUM ((o) MP_TAC SYM), part, part2, sufficient2;
    qed by ASM_REWRITE_TAC [COMPLEX_LINEAR], part, part2, sufficient;
  end;
qed by EQ_TAC, forward, backward;
|miz}));;

let ORTHOGONAL_TRANSFORMATION_COMPLEX_MUL = Miz3_inline.prove
 (`!c. orthogonal_transformation(\z. c * z) <=> norm c = &1`,
  ("@binding:Multivariate/complexes.ml:1501:4:ORTHOGONAL_TRANSFORMATION_COMPLEX_MUL:0", {miz|forall c. orthogonal_transformation (\z. c * z) <=> norm c = &1
proof
  forall c. (forall v. norm (c * v) = norm v) <=> norm c = &1 [sufficient]
  proof
    let c be real^2;
    (forall v. (norm :real^2->real) c = &1 \/ (norm :real^2->real) v = &0) <=>
    (norm :real^2->real) c = &1 [sufficient3]
    proof
      cases;
      suppose norm c = &1 [case_hyp];
      qed by ASM_REWRITE_TAC [], case_hyp;
      suppose ~(norm c = &1) [case_hyp2];
        norm (Cx (&1)) = &0 ==> false [sufficient5] by (REWRITE_TAC [COMPLEX_NORM_CX] THEN REAL_ARITH_TAC), case_hyp2;
        ~(forall v. (norm :real^2->real) v = &0) [sufficient4] by DISCH_THEN ((o) MP_TAC (SPEC `Cx(&1)`)), case_hyp2, sufficient5;
      qed by ASM_REWRITE_TAC [], case_hyp2, sufficient4;
    end;
    (forall v.
         (norm :real^2->real) c * (norm :real^2->real) v =
         (norm :real^2->real) v) <=>
    (norm :real^2->real) c = &1 [sufficient2] by REWRITE_TAC [REAL_RING `c * v:real = v <=> c = &1 \/ v = &0`], sufficient3;
  qed by REWRITE_TAC [COMPLEX_NORM_MUL], sufficient2;
qed by REWRITE_TAC [ORTHOGONAL_TRANSFORMATION; LINEAR_COMPLEX_MUL], sufficient;
|miz}));;

let COMPLEX_ORTHOGONAL_ROTATION = Miz3_inline.prove
 (`!f:complex->complex.
        orthogonal_transformation f /\ det(matrix f) = &1 <=>
        ?c. norm c = &1 /\ f = \z. c * z`,
  ("@binding:Multivariate/complexes.ml:1510:4:COMPLEX_ORTHOGONAL_ROTATION:0", {miz|forall f.
    orthogonal_transformation f /\ det (matrix f) = &1 <=>
    (exists c. norm c = &1 /\ f = (\z. c * z))
proof
  let f be real^2->real^2;
  (orthogonal_transformation f /\ det (matrix f) = &1 <=>
   (forall z. norm (f z) = norm z) /\ (exists c. f = (\z. c * z))) /\
  ((forall z. norm (f z) = norm z) /\ (exists c. f = (\z. c * z)) <=>
   (exists c. norm c = &1 /\ f = (\z. c * z))) [sufficient]
  proof
    thus orthogonal_transformation f /\ det (matrix f) = &1 <=>
    (forall z. norm (f z) = norm z) /\ (exists c. f = (\z. c * z))
    proof
      orthogonal_matrix (matrix f) /\ det (matrix f) = &1 <=>
      orthogonal_matrix (matrix f) /\
      matrix f$1$1 = matrix f$2$2 /\
      matrix f$1$2 = --(matrix f$2$1) [sufficient16] by (REWRITE_TAC [ORTHOGONAL_MATRIX_2; DET_2] THEN CONV_TAC REAL_RING);
      linear f /\ orthogonal_matrix (matrix f) /\ det (matrix f) = &1 <=>
      linear f /\
      orthogonal_matrix (matrix f) /\
      matrix f$1$1 = matrix f$2$2 /\
      matrix f$1$2 = --(matrix f$2$1) [sufficient15] by AP_TERM_TAC, sufficient16;
      (linear f /\ orthogonal_matrix (matrix f)) /\ det (matrix f) = &1 <=>
      (linear f /\ orthogonal_matrix (matrix f)) /\
      matrix f$1$1 = matrix f$2$2 /\
      matrix f$1$2 = --(matrix f$2$1) [sufficient14] by REWRITE_TAC [GSYM CONJ_ASSOC], sufficient15;
      orthogonal_transformation f /\ det (matrix f) = &1 <=>
      orthogonal_transformation f /\
      matrix f$1$1 = matrix f$2$2 /\
      matrix f$1$2 = --(matrix f$2$1) [sufficient13] by REWRITE_TAC [ORTHOGONAL_TRANSFORMATION_MATRIX], sufficient14;
      orthogonal_transformation f /\ det (matrix f) = &1 <=>
      (linear f /\ (forall z. norm (f z) = norm z)) /\
      matrix f$1$1 = matrix f$2$2 /\
      matrix f$1$2 = --(matrix f$2$1) [sufficient12] by REWRITE_TAC [GSYM ORTHOGONAL_TRANSFORMATION], sufficient13;
      orthogonal_transformation f /\ det (matrix f) = &1 <=>
      (forall z. norm (f z) = norm z) /\
      linear f /\
      matrix f$1$1 = matrix f$2$2 /\
      matrix f$1$2 = --(matrix f$2$1) [sufficient11] by ONCE_REWRITE_TAC [TAUT `p /\ q /\ r <=> (q /\ p) /\ r`], sufficient12;
    qed by REWRITE_TAC [COMPLEX_LINEAR], sufficient11;
    thus (forall z. norm (f z) = norm z) /\ (exists c. f = (\z. c * z)) <=>
    (exists c. norm c = &1 /\ f = (\z. c * z))
    proof
      now [sufficient5]
        let c be real^2;
        thus (\c. (forall z. norm (f z) = norm z) /\ f = (\z. c * z)) c <=>
        (\c. norm c = &1 /\ f = (\z. c * z)) c
        proof
          (forall z. norm (f z) = norm z) /\ f = (\z. c * z) <=>
          norm c = &1 /\ f = (\z. c * z) [sufficient6]
          proof
            cases;
            suppose f = (\z. c * z) [case_hyp];
              (forall z. (norm :real^2->real) c = &1 \/ (norm :real^2->real) z = &0) <=>
              (norm :real^2->real) c = &1 [sufficient8]
              proof
                cases;
                suppose norm c = &1 [case_hyp2];
                qed by ASM_REWRITE_TAC [], case_hyp2;
                suppose ~(norm c = &1) [case_hyp3];
                  norm (Cx (&1)) = &0 ==> false [sufficient10] by (REWRITE_TAC [COMPLEX_NORM_CX] THEN REAL_ARITH_TAC), case_hyp, case_hyp3;
                  ~(forall z. (norm :real^2->real) z = &0) [sufficient9] by DISCH_THEN ((o) MP_TAC (SPEC `Cx(&1)`)), case_hyp, case_hyp3, sufficient10;
                qed by ASM_REWRITE_TAC [], case_hyp, case_hyp3, sufficient9;
              end;
              (forall z.
                   (norm :real^2->real) c * (norm :real^2->real) z =
                   (norm :real^2->real) z) <=>
              (norm :real^2->real) c = &1 [sufficient7] by REWRITE_TAC [REAL_RING `c * v:real = v <=> c = &1 \/ v = &0`], sufficient8;
            qed by ASM_REWRITE_TAC [COMPLEX_NORM_MUL], case_hyp, sufficient7;
            suppose ~(f = (\z. c * z)) [case_hyp4];
            qed by ASM_REWRITE_TAC [COMPLEX_NORM_MUL], case_hyp4;
          end;
        qed by REWRITE_TAC [], sufficient6;
      end;
      forall x.
          (\c. (forall z. norm (f z) = norm z) /\ f = (\z. c * z)) x <=>
          (\c. norm c = &1 /\ f = (\z. c * z)) x [sufficient4] by X_GEN_TAC `c:complex`, sufficient5;
      (\c. (forall z. norm (f z) = norm z) /\ f = (\z. c * z)) =
      (\c. norm c = &1 /\ f = (\z. c * z)) [sufficient3] by GEN_REWRITE_TAC I [FUN_EQ_THM], sufficient4;
      (exists c. (forall z. norm (f z) = norm z) /\ f = (\z. c * z)) <=>
      (exists c. norm c = &1 /\ f = (\z. c * z)) [sufficient2] by AP_TERM_TAC, sufficient3;
    qed by REWRITE_TAC [RIGHT_AND_EXISTS_THM], sufficient2;
  end;
qed by TRANS_TAC EQ_TRANS
  `(!z. norm(f z) = norm z) /\ (?c. f = \z:complex. c * z)`, sufficient;
|miz}));;

let COMPLEX_ORTHOGONAL_ROTOINVERSION = Miz3_inline.prove
 (`!f:complex->complex.
        orthogonal_transformation f /\ det(matrix f) = -- &1 <=>
        ?c. norm c = &1 /\ f = \z. c * cnj z`,
  ("@binding:Multivariate/complexes.ml:1533:4:COMPLEX_ORTHOGONAL_ROTOINVERSION:0", {miz|!(f:real^2->real^2).
    ((orthogonal_transformation:(real^2->real^2)->bool)
     (f:real^2->real^2) /\
     (det:real^2^2->real)
     ((matrix:(real^2->real^2)->real^2^2) (f:real^2->real^2)) =
     (real_neg:real->real) ((real_of_num:num->real)1)) =
    (?(c:real^2).
         (vector_norm:real^2->real) (c:real^2) =
         (real_of_num:num->real)1 /\
         (f:real^2->real^2) =
         (\(z:real^2).
              (complex_mul:real^2->real^2->real^2) (c:real^2)
              ((cnj:real^2->real^2) (z:real^2)))) [1]
proof
  let f be real^2->real^2;
  !(c:real^2).
      (!(x:real^2).
           (f:real^2->real^2) (x:real^2) =
           (complex_mul:real^2->real^2->real^2) (c:real^2)
           ((cnj:real^2->real^2) (x:real^2))) =
      (!(x:real^2).
           (f:real^2->real^2) ((cnj:real^2->real^2) (x:real^2)) =
           (complex_mul:real^2->real^2->real^2) (c:real^2) (x:real^2)) [2]
    by MESON_TAC [CNJ_CNJ; CNJ_MUL];
  !(c:real^2).
      ((f:real^2->real^2) =
       (\(z:real^2).
            (complex_mul:real^2->real^2->real^2) (c:real^2)
            ((cnj:real^2->real^2) (z:real^2)))) =
      (f:real^2->real^2) o (cnj:real^2->real^2) =
      (\(z:real^2).
           (complex_mul:real^2->real^2->real^2) (c:real^2) (z:real^2)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUN_EQ_THM; o_THM]),2;
  (orthogonal_transformation:(real^2->real^2)->bool) (f:real^2->real^2) /\
  (det:real^2^2->real)
  ((matrix:(real^2->real^2)->real^2^2) (f:real^2->real^2)) =
  (real_neg:real->real) ((real_of_num:num->real)1)
  ==> (orthogonal_transformation:(real^2->real^2)->bool)
      ((f:real^2->real^2) o (cnj:real^2->real^2)) /\
      (det:real^2^2->real)
      ((matrix:(real^2->real^2)->real^2^2)
      ((f:real^2->real^2) o (cnj:real^2->real^2))) =
      (real_of_num:num->real)1 [4]
  proof
    assume (orthogonal_transformation:(real^2->real^2)->bool)
           (f:real^2->real^2) /\
           (det:real^2^2->real)
           ((matrix:(real^2->real^2)->real^2^2) (f:real^2->real^2)) =
           (real_neg:real->real) ((real_of_num:num->real)1) [5];
    (real_mul:real->real->real)
    ((real_neg:real->real) ((real_of_num:num->real)1))
    ((real_sub:real->real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)1)
    ((real_neg:real->real) ((real_of_num:num->real)1)))
    ((real_mul:real->real->real)
    ((real_neg:real->real) ((real_of_num:num->real)0))
    ((real_of_num:num->real)0))) =
    (real_of_num:num->real)1 [6]
      by MIZ3_HOL_CONTEXT [""] (CONV_TAC REAL_RAT_REDUCE_CONV),5;
    (real_mul:real->real->real)
    ((real_neg:real->real) ((real_of_num:num->real)1))
    ((real_sub:real->real->real)
    ((real_mul:real->real->real)
    ((Cx:real->real^2) ((real_of_num:num->real)1)$1)
    ((vector_neg:real^2->real^2) (ii:real^2)$2))
    ((real_mul:real->real->real) ((vector_neg:real^2->real^2) (ii:real^2)$1)
    ((Cx:real->real^2) ((real_of_num:num->real)1)$2))) =
    (real_of_num:num->real)1 [7]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM IM_DEF; GSYM RE_DEF; IM; RE; CX_DEF; ii; complex_neg]),5,6;
    (real_mul:real->real->real)
    ((real_neg:real->real) ((real_of_num:num->real)1))
    ((real_sub:real->real->real)
    ((real_mul:real->real->real)
    ((cnj:real^2->real^2) ((basis:num->real^2) 1)$1)
    ((cnj:real^2->real^2) ((basis:num->real^2) 2)$2))
    ((real_mul:real->real->real) ((cnj:real^2->real^2) ((basis:num->real^2) 2)$1)
    ((cnj:real^2->real^2) ((basis:num->real^2) 1)$2))) =
    (real_of_num:num->real)1 [8]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [COMPLEX_BASIS; CNJ_II; CNJ_CX]),5,7;
    (real_mul:real->real->real)
    ((real_neg:real->real) ((real_of_num:num->real)1))
    ((det:real^2^2->real)
    ((matrix:(real^2->real^2)->real^2^2) (cnj:real^2->real^2))) =
    (real_of_num:num->real)1 [9]
      by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [DET_2; MATRIX_COMPONENT; DIMINDEX_2; ARITH]),5,8;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC
  [ORTHOGONAL_TRANSFORMATION_COMPOSE;
  MATRIX_COMPOSE;
  DET_MUL;
  ORTHOGONAL_TRANSFORMATION_CNJ;
  ORTHOGONAL_TRANSFORMATION_LINEAR]),5,9;
  (orthogonal_transformation:(real^2->real^2)->bool)
  ((f:real^2->real^2) o (cnj:real^2->real^2)) /\
  (det:real^2^2->real)
  ((matrix:(real^2->real^2)->real^2^2)
  ((f:real^2->real^2) o (cnj:real^2->real^2))) =
  (real_of_num:num->real)1
  ==> (orthogonal_transformation:(real^2->real^2)->bool)
      (f:real^2->real^2) /\
      (det:real^2^2->real)
      ((matrix:(real^2->real^2)->real^2^2) (f:real^2->real^2)) =
      (real_neg:real->real) ((real_of_num:num->real)1) [10]
  proof
    assume (orthogonal_transformation:(real^2->real^2)->bool)
           ((f:real^2->real^2) o (cnj:real^2->real^2)) /\
           (det:real^2^2->real)
           ((matrix:(real^2->real^2)->real^2^2)
           ((f:real^2->real^2) o (cnj:real^2->real^2))) =
           (real_of_num:num->real)1 [11];
    (f:real^2->real^2) =
    ((f:real^2->real^2) o (cnj:real^2->real^2)) o (cnj:real^2->real^2) [12]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [FUN_EQ_THM; o_THM; CNJ_CNJ]),11;
    !(f:real^2->real^2).
    (det:real^2^2->real)
    ((matrix:(real^2->real^2)->real^2^2) (f:real^2->real^2)) =
    (real_of_num:num->real)1
    ==> (orthogonal_transformation:(real^2->real^2)->bool) (f:real^2->real^2)
    ==> (orthogonal_transformation:(real^2->real^2)->bool)
    ((f:real^2->real^2) o (cnj:real^2->real^2)) [13]
    proof
      let f be real^2->real^2;
      assume (det:real^2^2->real)
             ((matrix:(real^2->real^2)->real^2^2) (f:real^2->real^2)) =
             (real_of_num:num->real)1 [14];
      assume (orthogonal_transformation:(real^2->real^2)->bool)
             (f:real^2->real^2) [15];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC
  [ORTHOGONAL_TRANSFORMATION_COMPOSE;
  MATRIX_COMPOSE;
  DET_MUL;
  ORTHOGONAL_TRANSFORMATION_CNJ;
  ORTHOGONAL_TRANSFORMATION_LINEAR]),15,14;
    !(f:real^2->real^2).
    (det:real^2^2->real)
    ((matrix:(real^2->real^2)->real^2^2) (f:real^2->real^2)) =
    (real_of_num:num->real)1
    ==> (orthogonal_transformation:(real^2->real^2)->bool) (f:real^2->real^2)
    ==> (det:real^2^2->real)
    ((matrix:(real^2->real^2)->real^2^2)
    ((f:real^2->real^2) o (cnj:real^2->real^2))) =
    (real_neg:real->real) ((real_of_num:num->real)1) [16]
    proof
      let f be real^2->real^2;
      assume (det:real^2^2->real)
             ((matrix:(real^2->real^2)->real^2^2) (f:real^2->real^2)) =
             (real_of_num:num->real)1 [17];
      assume (orthogonal_transformation:(real^2->real^2)->bool)
             (f:real^2->real^2) [18];
      (real_mul:real->real->real) ((real_of_num:num->real)1)
      ((real_sub:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)1)
       ((real_neg:real->real) ((real_of_num:num->real)1)))
      ((real_mul:real->real->real)
       ((real_neg:real->real) ((real_of_num:num->real)0))
      ((real_of_num:num->real)0))) =
      (real_neg:real->real) ((real_of_num:num->real)1) [19]
        by MIZ3_HOL_CONTEXT [""; ""] (CONV_TAC REAL_RAT_REDUCE_CONV),18,17;
      (real_mul:real->real->real) ((real_of_num:num->real)1)
      ((real_sub:real->real->real)
       ((real_mul:real->real->real)
        ((Cx:real->real^2) ((real_of_num:num->real)1)$1)
       ((vector_neg:real^2->real^2) (ii:real^2)$2))
      ((real_mul:real->real->real)
       ((vector_neg:real^2->real^2) (ii:real^2)$1)
      ((Cx:real->real^2) ((real_of_num:num->real)1)$2))) =
      (real_neg:real->real) ((real_of_num:num->real)1) [20]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM IM_DEF; GSYM RE_DEF; IM; RE; CX_DEF; ii; complex_neg]),18,17,19;
      (real_mul:real->real->real) ((real_of_num:num->real)1)
      ((real_sub:real->real->real)
       ((real_mul:real->real->real)
        ((cnj:real^2->real^2) ((basis:num->real^2) 1)$1)
       ((cnj:real^2->real^2) ((basis:num->real^2) 2)$2))
      ((real_mul:real->real->real)
       ((cnj:real^2->real^2) ((basis:num->real^2) 2)$1)
      ((cnj:real^2->real^2) ((basis:num->real^2) 1)$2))) =
      (real_neg:real->real) ((real_of_num:num->real)1) [21]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [COMPLEX_BASIS; CNJ_II; CNJ_CX]),18,17,20;
      (real_mul:real->real->real) ((real_of_num:num->real)1)
      ((det:real^2^2->real)
      ((matrix:(real^2->real^2)->real^2^2) (cnj:real^2->real^2))) =
      (real_neg:real->real) ((real_of_num:num->real)1) [22]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [DET_2; MATRIX_COMPONENT; DIMINDEX_2; ARITH]),18,17,21;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC
  [ORTHOGONAL_TRANSFORMATION_COMPOSE;
  MATRIX_COMPOSE;
  DET_MUL;
  ORTHOGONAL_TRANSFORMATION_CNJ;
  ORTHOGONAL_TRANSFORMATION_LINEAR]),18,17,22;
    !(f:real^2->real^2).
    (orthogonal_transformation:(real^2->real^2)->bool) (f:real^2->real^2) /\
    (det:real^2^2->real)
    ((matrix:(real^2->real^2)->real^2^2) (f:real^2->real^2)) =
    (real_of_num:num->real)1
    ==> (orthogonal_transformation:(real^2->real^2)->bool)
    ((f:real^2->real^2) o (cnj:real^2->real^2)) /\
    (det:real^2^2->real)
    ((matrix:(real^2->real^2)->real^2^2)
    ((f:real^2->real^2) o (cnj:real^2->real^2))) =
    (real_neg:real->real) ((real_of_num:num->real)1) [23]
      by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),13,16;
    (orthogonal_transformation:(real^2->real^2)->bool)
    ((f:real^2->real^2) o (cnj:real^2->real^2)) /\
    (det:real^2^2->real)
    ((matrix:(real^2->real^2)->real^2^2)
    ((f:real^2->real^2) o (cnj:real^2->real^2))) =
    (real_of_num:num->real)1
    ==> (orthogonal_transformation:(real^2->real^2)->bool)
    (((f:real^2->real^2) o (cnj:real^2->real^2)) o (cnj:real^2->real^2)) /\
    (det:real^2^2->real)
    ((matrix:(real^2->real^2)->real^2^2)
    (((f:real^2->real^2) o (cnj:real^2->real^2)) o (cnj:real^2->real^2))) =
    (real_neg:real->real) ((real_of_num:num->real)1) [24] by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC
  ((parse_term "(f:complex->complex) o cnj"),
    (parse_term "f:complex->complex"))),23;
    (orthogonal_transformation:(real^2->real^2)->bool)
    (((f:real^2->real^2) o (cnj:real^2->real^2)) o (cnj:real^2->real^2)) /\
    (det:real^2^2->real)
    ((matrix:(real^2->real^2)->real^2^2)
    (((f:real^2->real^2) o (cnj:real^2->real^2)) o (cnj:real^2->real^2))) =
    (real_neg:real->real) ((real_of_num:num->real)1) [25]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),11,24;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "(f:complex->complex) = (f o cnj) o cnj") SUBST1_TAC),11,12,25;
  ((orthogonal_transformation:(real^2->real^2)->bool)
   (f:real^2->real^2) /\
   (det:real^2^2->real)
   ((matrix:(real^2->real^2)->real^2^2) (f:real^2->real^2)) =
   (real_neg:real->real) ((real_of_num:num->real)1)) =
  ((orthogonal_transformation:(real^2->real^2)->bool)
   ((f:real^2->real^2) o (cnj:real^2->real^2)) /\
   (det:real^2^2->real)
   ((matrix:(real^2->real^2)->real^2^2)
   ((f:real^2->real^2) o (cnj:real^2->real^2))) =
   (real_of_num:num->real)1) [26]
    by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),4,10;
  ((orthogonal_transformation:(real^2->real^2)->bool)
   (f:real^2->real^2) /\
   (det:real^2^2->real)
   ((matrix:(real^2->real^2)->real^2^2) (f:real^2->real^2)) =
   (real_neg:real->real) ((real_of_num:num->real)1)) =
  (?(c:real^2).
       (vector_norm:real^2->real) (c:real^2) = (real_of_num:num->real)1 /\
       (f:real^2->real^2) o (cnj:real^2->real^2) =
       (\(z:real^2).
            (complex_mul:real^2->real^2->real^2) (c:real^2) (z:real^2))) [27]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM COMPLEX_ORTHOGONAL_ROTATION]),26;
qed by MIZ3_HOL_BRANCHES [] 2 (SUBGOAL_THEN (parse_term "!c. (f = \\z. c * cnj z) = (f o cnj = \\z. c * z)")
  (fun th -> REWRITE_TAC [th])),3,27;
|miz}));;

let COMPLEX_ORTHOGONAL_TRANSFORMATION = Miz3_inline.prove
 (`!f:complex->complex.
        orthogonal_transformation f <=>
        ?c. norm c = &1 /\ ((f = \z. c * z) \/ (f = \z. c * cnj z))`,
  ("@binding:Multivariate/complexes.ml:1558:4:COMPLEX_ORTHOGONAL_TRANSFORMATION:0", {miz|forall f.
    orthogonal_transformation f <=>
    (exists c. norm c = &1 /\ (f = (\z. c * z) \/ f = (\z. c * cnj z)))
proof
  let f be real^2->real^2;
  orthogonal_transformation f <=>
  orthogonal_transformation f /\ det (matrix f) = &1 \/
  orthogonal_transformation f /\ det (matrix f) = -- &1 [sufficient2] by MESON_TAC [DET_ORTHOGONAL_MATRIX; ORTHOGONAL_TRANSFORMATION_MATRIX];
  orthogonal_transformation f <=>
  (exists c. norm c = &1 /\ f = (\z. c * z)) \/
  (exists c. norm c = &1 /\ f = (\z. c * cnj z)) [sufficient] by REWRITE_TAC
    [GSYM COMPLEX_ORTHOGONAL_ROTATION; GSYM COMPLEX_ORTHOGONAL_ROTOINVERSION], sufficient2;
qed by REWRITE_TAC [LEFT_OR_DISTRIB; EXISTS_OR_THM], sufficient;
|miz}));;
(* ------------------------------------------------------------------------- *)
(* Complex-specific theorems about sums.                                     *)
(* ------------------------------------------------------------------------- *)

let RE_VSUM = Miz3_inline.prove
 (`!f s. FINITE s ==> Re(vsum s f) = sum s (\x. Re(f x))`,
  ("@binding:Multivariate/complexes.ml:1571:4:RE_VSUM:0", {miz|!(f:?913093->real^2) s. (FINITE s ==> Re (vsum s f) = sum s (\x. Re (f x))) by SIMP_TAC [RE_DEF; VSUM_COMPONENT; DIMINDEX_2; ARITH];
|miz}));;

let IM_VSUM = Miz3_inline.prove
 (`!f s. FINITE s ==> Im(vsum s f) = sum s (\x. Im(f x))`,
  ("@binding:Multivariate/complexes.ml:1575:4:IM_VSUM:0", {miz|!(f:?913121->real^2) s. (FINITE s ==> Im (vsum s f) = sum s (\x. Im (f x))) by SIMP_TAC [IM_DEF; VSUM_COMPONENT; DIMINDEX_2; ARITH];
|miz}));;

let VSUM_COMPLEX_LMUL = Miz3_inline.prove
 (`!c f s. FINITE(s) ==> vsum s (\x. c * f x) = c * vsum s f`,
  ("@binding:Multivariate/complexes.ml:1579:4:VSUM_COMPLEX_LMUL:0", {miz|!c (f:?913151->real^2) s. (FINITE s ==> vsum s (\x. c * f x) = c * vsum s f)
proof
  let c be real^2;
  let f be ?913151->real^2;
  vsum {} (\x. c * f x) = c * vsum {} f /\
  (forall x s.
       vsum s (\x. c * f x) = c * vsum s f /\ ~(x IN s) /\ FINITE s
       ==> vsum (x INSERT s) (\x. c * f x) = c * vsum (x INSERT s) f) [sufficient] by (SIMP_TAC [VSUM_CLAUSES; COMPLEX_VEC_0; COMPLEX_MUL_RZERO] THEN SIMPLE_COMPLEX_ARITH_TAC);
qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient;
|miz}));;

let VSUM_COMPLEX_RMUL = Miz3_inline.prove
 (`!c f s. FINITE(s) ==> vsum s (\x. f x * c) = vsum s f * c`,
  ("@binding:Multivariate/complexes.ml:1585:4:VSUM_COMPLEX_RMUL:0", {miz|!c (f:?913188->real^2) s. (FINITE s ==> vsum s (\x. f x * c) = vsum s f * c) by (ONCE_REWRITE_TAC [COMPLEX_MUL_SYM] THEN REWRITE_TAC [VSUM_COMPLEX_LMUL]);
|miz}));;

let VSUM_CX = Miz3_inline.prove
 (`!f:A->real s. vsum s (\a. Cx(f a)) = Cx(sum s f)`,
  ("@binding:Multivariate/complexes.ml:1589:4:VSUM_CX:0", {miz|!(f:A->real) s. (vsum s (\a. Cx (f a)) = Cx (sum s f))
proof
  forall f (s :A->bool) i.
      1 <= i /\ i <= dimindex (:2)
      ==> sum (s :A->bool) (\x. Cx (f x)$i) = Cx (sum (s :A->bool) f)$i [sufficient] by REWRITE_TAC [DIMINDEX_2; FORALL_2; GSYM RE_DEF; GSYM IM_DEF; IM_CX; SUM_0; RE_CX; ETA_AX];
qed by SIMP_TAC [CART_EQ; VSUM_COMPONENT], sufficient;
|miz}));;

let CNJ_VSUM = Miz3_inline.prove
 (`!f s. FINITE s ==> cnj(vsum s f) = vsum s (\x. cnj(f x))`,
  ("@binding:Multivariate/complexes.ml:1595:4:CNJ_VSUM:0", {miz|!(f:?913248->real^2) s. (FINITE s ==> cnj (vsum s f) = vsum s (\x. cnj (f x)))
proof
  let f be ?913248->real^2;
  cnj (vsum {} f) = vsum {} (\x. cnj (f x)) /\
  (forall x s.
       cnj (vsum s f) = vsum s (\x. cnj (f x)) /\ ~(x IN s) /\ FINITE s
       ==> cnj (vsum (x INSERT s) f) = vsum (x INSERT s) (\x. cnj (f x))) [sufficient] by SIMP_TAC [VSUM_CLAUSES; CNJ_ADD; CNJ_CX; COMPLEX_VEC_0];
qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient;
|miz}));;

let VSUM_CX_NUMSEG = Miz3_inline.prove
 (`!f m n. vsum (m..n) (\a. Cx(f a)) = Cx(sum (m..n) f)`,
  ("@binding:Multivariate/complexes.ml:1600:4:VSUM_CX_NUMSEG:0", {miz|forall f m n. vsum (m..n) (\a. Cx (f a)) = Cx (sum (m..n) f) by SIMP_TAC [VSUM_CX; FINITE_NUMSEG];
|miz}));;

let COMPLEX_SUB_POW = Miz3_inline.prove
 (`!x y n.
        1 <= n ==> x pow n - y pow n =
                   (x - y) * vsum(0..n-1) (\i. x pow i * y pow (n - 1 - i))`,
  ("@binding:Multivariate/complexes.ml:1604:4:COMPLEX_SUB_POW:0", {miz|forall x y n.
    1 <= n
    ==> x pow n - y pow n =
        (x - y) * vsum (0..n - 1) (\i. x pow i * y pow (n - 1 - i))
proof
  forall x y n.
      1 <= n
      ==> x pow n - y pow n =
          vsum (0..n - 1)
          (\x'.
               x pow (x' + 1) * y pow (n - (x' + 1)) -
               x pow x' * y pow (n - x')) [sufficient3] by (REWRITE_TAC [VSUM_DIFFS_ALT; LE_0] THEN SIMP_TAC
    [SUB_0; SUB_ADD; SUB_REFL; complex_pow; COMPLEX_MUL_LID; COMPLEX_MUL_RID]);
  forall x y n.
      1 <= n
      ==> x pow n - y pow n =
          vsum (0..n - 1)
          (\x'.
               (x * x pow x') * y pow (n - 1 - x') -
               x pow x' * y * y pow (n - 1 - x')) [sufficient2] by SIMP_TAC
    [GSYM complex_pow;
    ADD1;
    ARITH_RULE
      `1 <= n /\ x <= n - 1
       ==> n - 1 - x = n - (x + 1) /\ SUC(n - 1 - x) = n - x`], sufficient3;
  forall x y n.
      1 <= n
      ==> x pow n - y pow n =
          vsum (0..n - 1) (\x'. (x - y) * x pow x' * y pow (n - 1 - x')) [sufficient] by REWRITE_TAC
    [COMPLEX_RING
       `(x - y) * (a * b):complex = (x * a) * b - a * (y * b)`], sufficient2;
qed by SIMP_TAC [GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG], sufficient;
|miz}));;

let COMPLEX_SUB_POW_R1 = Miz3_inline.prove
 (`!x n. 1 <= n
         ==> x pow n - Cx(&1) = (x - Cx(&1)) * vsum(0..n-1) (\i. x pow i)`,
  ("@binding:Multivariate/complexes.ml:1618:4:COMPLEX_SUB_POW_R1:0", {miz|!x n. (1 <= n
==> x pow n - Cx (&1) = (x - Cx (&1)) * vsum (0..n - 1) (\i. x pow i))
proof
  let x be real^2;
  let n be num;
  x pow n - Cx (&1) pow n =
  (x - Cx (&1)) * vsum (0..n - 1) (\i. x pow i * Cx (&1) pow (n - 1 - i))
  ==> x pow n - Cx (&1) = (x - Cx (&1)) * vsum (0..n - 1) (\i. x pow i) [sufficient] by REWRITE_TAC [COMPLEX_POW_ONE; COMPLEX_MUL_RID];
qed by DISCH_THEN
  ((o) ((o) MP_TAC (SPECL [`x:complex`; `Cx(&1)`]))
     (MATCH_MP COMPLEX_SUB_POW)), sufficient;
|miz}));;

let COMPLEX_SUB_POW_L1 = Miz3_inline.prove
 (`!x n. 1 <= n
         ==> Cx(&1) - x pow n = (Cx(&1) - x) * vsum(0..n-1) (\i. x pow i)`,
  ("@binding:Multivariate/complexes.ml:1626:4:COMPLEX_SUB_POW_L1:0", {miz|!x n. (1 <= n
==> Cx (&1) - x pow n = (Cx (&1) - x) * vsum (0..n - 1) (\i. x pow i))
proof
  forall x n.
      1 <= n
      ==> --(x pow n - Cx (&1)) =
          --(x - Cx (&1)) * vsum (0..n - 1) (\i. x pow i) [sufficient] by (SIMP_TAC [COMPLEX_SUB_POW_R1] THEN REWRITE_TAC [COMPLEX_MUL_LNEG]);
qed by ONCE_REWRITE_TAC [GSYM COMPLEX_NEG_SUB], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The complex numbers that are real (zero imaginary part).                  *)
(* ------------------------------------------------------------------------- *)

let real = new_definition
 `real z <=> Im z = &0`;;

let REAL = Miz3_inline.prove
 (`!z. real z <=> Cx(Re z) = z`,
  ("@binding:Multivariate/complexes.ml:1639:4:REAL:0", {miz|forall z. real z <=> Cx (Re z) = z by (REWRITE_TAC [COMPLEX_EQ; real; CX_DEF; RE; IM] THEN REAL_ARITH_TAC);
|miz}));;

let REAL_CNJ = Miz3_inline.prove
 (`!z. real z <=> cnj z = z`,
  ("@binding:Multivariate/complexes.ml:1643:4:REAL_CNJ:0", {miz|forall z. real z <=> cnj z = z by (REWRITE_TAC [real; cnj; COMPLEX_EQ; RE; IM] THEN REAL_ARITH_TAC);
|miz}));;

let REAL_IMP_CNJ = Miz3_inline.prove
 (`!z. real z ==> cnj z = z`,
  ("@binding:Multivariate/complexes.ml:1647:4:REAL_IMP_CNJ:0", {miz|forall z. real z ==> cnj z = z by REWRITE_TAC [REAL_CNJ];
|miz}));;

let REAL_EXISTS = Miz3_inline.prove
 (`!z. real z <=> ?x. z = Cx x`,
  ("@binding:Multivariate/complexes.ml:1651:4:REAL_EXISTS:0", {miz|forall z. real z <=> (exists x. z = Cx x) by MESON_TAC [REAL; real; IM_CX];
|miz}));;

let FORALL_REAL = Miz3_inline.prove
 (`(!z. real z ==> P z) <=> (!x. P(Cx x))`,
  ("@binding:Multivariate/complexes.ml:1655:4:FORALL_REAL:0", {miz|parameter P be real^2->bool;
(forall z. real z ==> P z) <=> (forall x. P (Cx x)) by MESON_TAC [REAL_EXISTS];
|miz}));;

let EXISTS_REAL = Miz3_inline.prove
 (`(?z. real z /\ P z) <=> (?x. P(Cx x))`,
  ("@binding:Multivariate/complexes.ml:1659:4:EXISTS_REAL:0", {miz|parameter P be real^2->bool;
(exists z. real z /\ P z) <=> (exists x. P (Cx x)) by MESON_TAC [REAL_EXISTS];
|miz}));;

let REAL_CX = Miz3_inline.prove
 (`!x. real(Cx x)`,
  ("@binding:Multivariate/complexes.ml:1663:4:REAL_CX:0", {miz|forall x. real (Cx x) by REWRITE_TAC [REAL_CNJ; CNJ_CX];
|miz}));;

let REAL_MUL_CX = Miz3_inline.prove
 (`!x z. real(Cx x * z) <=> x = &0 \/ real z`,
  ("@binding:Multivariate/complexes.ml:1667:4:REAL_MUL_CX:0", {miz|forall x z. real (Cx x * z) <=> x = &0 \/ real z by REWRITE_TAC [real; IM_MUL_CX; REAL_ENTIRE];
|miz}));;

let REAL_ADD = Miz3_inline.prove
 (`!w z. real w /\ real z ==> real(w + z)`,
  ("@binding:Multivariate/complexes.ml:1671:4:REAL_ADD:0", {miz|forall w z. real w /\ real z ==> real (w + z) by SIMP_TAC [REAL_CNJ; CNJ_ADD];
|miz}));;

let REAL_NEG = Miz3_inline.prove
 (`!z. real z ==> real(--z)`,
  ("@binding:Multivariate/complexes.ml:1675:4:REAL_NEG:0", {miz|forall z. real z ==> real (--z) by SIMP_TAC [REAL_CNJ; CNJ_NEG];
|miz}));;

let REAL_SUB = Miz3_inline.prove
 (`!w z. real w /\ real z ==> real(w - z)`,
  ("@binding:Multivariate/complexes.ml:1679:4:REAL_SUB:0", {miz|forall w z. real w /\ real z ==> real (w - z) by SIMP_TAC [REAL_CNJ; CNJ_SUB];
|miz}));;

let REAL_MUL = Miz3_inline.prove
 (`!w z. real w /\ real z ==> real(w * z)`,
  ("@binding:Multivariate/complexes.ml:1683:4:REAL_MUL:0", {miz|forall w z. real w /\ real z ==> real (w * z) by SIMP_TAC [REAL_CNJ; CNJ_MUL];
|miz}));;

let REAL_POW = Miz3_inline.prove
 (`!z n. real z ==> real(z pow n)`,
  ("@binding:Multivariate/complexes.ml:1687:4:REAL_POW:0", {miz|forall z n. real z ==> real (z pow n) by SIMP_TAC [REAL_CNJ; CNJ_POW];
|miz}));;

let REAL_INV = Miz3_inline.prove
 (`!z. real z ==> real(inv z)`,
  ("@binding:Multivariate/complexes.ml:1691:4:REAL_INV:0", {miz|forall z. real z ==> real (inv z) by SIMP_TAC [REAL_CNJ; CNJ_INV];
|miz}));;

let REAL_INV_EQ = Miz3_inline.prove
 (`!z. real(inv z) = real z`,
  ("@binding:Multivariate/complexes.ml:1695:4:REAL_INV_EQ:0", {miz|forall z. real (inv z) <=> real z by MESON_TAC [REAL_INV; COMPLEX_INV_INV];
|miz}));;

let REAL_DIV = Miz3_inline.prove
 (`!w z. real w /\ real z ==> real(w / z)`,
  ("@binding:Multivariate/complexes.ml:1699:4:REAL_DIV:0", {miz|forall w z. real w /\ real z ==> real (w / z) by SIMP_TAC [REAL_CNJ; CNJ_DIV];
|miz}));;

let REAL_VSUM = Miz3_inline.prove
 (`!f s. FINITE s /\ (!a. a IN s ==> real(f a)) ==> real(vsum s f)`,
  ("@binding:Multivariate/complexes.ml:1703:4:REAL_VSUM:0", {miz|!(f:?913875->real^2) s. (FINITE s /\ (forall a. a IN s ==> real (f a)) ==> real (vsum s f)) by SIMP_TAC [CNJ_VSUM; REAL_CNJ];
|miz}));;

let REAL_MUL_CNJ = Miz3_inline.prove
 (`(!z. real(z * cnj z)) /\ (!z. real(cnj z * z))`,
  ("@binding:Multivariate/complexes.ml:1707:4:REAL_MUL_CNJ:0", {miz|(forall z. real (z * cnj z)) /\ (forall z. real (cnj z * z)) by REWRITE_TAC [COMPLEX_MUL_CNJ; GSYM CX_POW; REAL_CX];
|miz}));;

let REAL_SEGMENT = Miz3_inline.prove
 (`!a b x. x IN segment[a,b] /\ real a /\ real b ==> real x`,
  ("@binding:Multivariate/complexes.ml:1711:4:REAL_SEGMENT:0", {miz|forall a b x. x IN segment [a,b] /\ real a /\ real b ==> real x
proof
  forall a b x u.
      ((&0 <= u /\ u <= &1) /\
       Re x = Re ((&1 - u) % a + u % b) /\
       Im x = (&1 - u) * Im a + u * Im b) /\
      Im a = &0 /\
      Im b = &0
      ==> (&1 - u) * &0 + u * &0 = &0 [sufficient] by REAL_ARITH_TAC;
qed by SIMP_TAC
  [segment;
  IN_ELIM_THM;
  real;
  COMPLEX_EQ;
  LEFT_AND_EXISTS_THM;
  LEFT_IMP_EXISTS_THM;
  IM_ADD;
  IM_CMUL], sufficient;
|miz}));;

let IN_SEGMENT_CX = Miz3_inline.prove
 (`!a b x. Cx(x) IN segment[Cx(a),Cx(b)] <=>
                a <= x /\ x <= b \/ b <= x /\ x <= a`,
  ("@binding:Multivariate/complexes.ml:1717:4:IN_SEGMENT_CX:0", {miz|forall a b x.
    Cx x IN segment [Cx a,Cx b] <=>
    a <= x /\ x <= b \/ b <= x /\ x <= a
proof
  let a b x be real;
  (exists u. (&0 <= u /\ u <= &1) /\ x = (&1 - u) * a + u * b) <=>
  a <= x /\ x <= b \/ b <= x /\ x <= a [sufficient2]
  proof
    cases;
    suppose a = b [case_hyp];
      (exists u. (&0 <= u /\ u <= &1) /\ x = b) <=> b <= x /\ x <= b [sufficient3]
      proof
        cases;
        suppose x = b [case_hyp2];
          exists u. &0 <= u /\ u <= &1 [sufficient4]
          proof
            take &0;
          qed by REWRITE_TAC [REAL_POS];
        qed by ASM_REWRITE_TAC [REAL_LE_ANTISYM], case_hyp, case_hyp2, sufficient4;
        suppose ~(x = b) [case_hyp3];
        qed by ASM_REWRITE_TAC [REAL_LE_ANTISYM], case_hyp3;
      end;
    qed by ASM_REWRITE_TAC [REAL_ARITH `(&1 - u) * b + u * b = b`], case_hyp, sufficient3;
    suppose ~(a = b) [case_hyp4];
      (exists u. (&0 <= u /\ u <= &1) /\ x = (&1 - u) * a + u * b)
      ==> a <= x /\ x <= b \/ b <= x /\ x <= a [forward]
      proof
        now [sufficient5]
          let u be real;
          assume &0 <= u [hyp];
          assume u <= &1 [hyp2];
          thus a <= (&1 - u) * a + u * b /\ (&1 - u) * a + u * b <= b \/
          b <= (&1 - u) * a + u * b /\ (&1 - u) * a + u * b <= a
          proof
            now [first]
              assume a <= b [hyp3];
              thus &0 <= u * (b - a) /\ &0 <= (&1 - u) * (b - a) \/
              &0 <= (&1 - u) * (a - b) /\ &0 <= u * (a - b)
              proof
                &0 <= u * (b - a) /\ &0 <= (&1 - u) * (b - a) [sufficient7]
                proof
                  thus &0 <= u * (b - a)
                  proof
                    &0 <= u /\ &0 <= b - a [sufficient9] by ASM_REAL_ARITH_TAC, hyp, hyp3;
                  qed by MATCH_MP_TAC REAL_LE_MUL, sufficient9;
                  thus &0 <= (&1 - u) * (b - a)
                  proof
                    &0 <= &1 - u /\ &0 <= b - a [sufficient8] by ASM_REAL_ARITH_TAC, hyp2, hyp3;
                  qed by MATCH_MP_TAC REAL_LE_MUL, sufficient8;
                end;
              qed by DISJ1_TAC, case_hyp4, hyp, hyp2, hyp3, sufficient7;
            end;
            now [second]
              assume b <= a [hyp4];
              thus &0 <= u * (b - a) /\ &0 <= (&1 - u) * (b - a) \/
              &0 <= (&1 - u) * (a - b) /\ &0 <= u * (a - b)
              proof
                &0 <= (&1 - u) * (a - b) /\ &0 <= u * (a - b) [sufficient10]
                proof
                  thus &0 <= (&1 - u) * (a - b)
                  proof
                    &0 <= &1 - u /\ &0 <= a - b [sufficient12] by ASM_REAL_ARITH_TAC, hyp2, hyp4;
                  qed by MATCH_MP_TAC REAL_LE_MUL, sufficient12;
                  thus &0 <= u * (a - b)
                  proof
                    &0 <= u /\ &0 <= a - b [sufficient11] by ASM_REAL_ARITH_TAC, hyp, hyp4;
                  qed by MATCH_MP_TAC REAL_LE_MUL, sufficient11;
                end;
              qed by DISJ2_TAC, case_hyp4, hyp, hyp2, hyp4, sufficient10;
            end;
            &0 <= u * (b - a) /\ &0 <= (&1 - u) * (b - a) \/
            &0 <= (&1 - u) * (a - b) /\ &0 <= u * (a - b) [sufficient6] by DISJ_CASES_TAC (REAL_ARITH `a <= b \/ b <= a`), case_hyp4, hyp, hyp2, first, second;
          qed by REWRITE_TAC
            [REAL_ARITH `a <= (&1 - u) * a + u * b <=> &0 <= u * (b - a)`;
            REAL_ARITH
              `b <= (&1 - u) * a + u * b <=> &0 <= (&1 - u) * (a - b)`;
            REAL_ARITH `(&1 - u) * a + u * b <= a <=> &0 <= u * (a - b)`;
            REAL_ARITH
              `(&1 - u) * a + u * b <= b <=> &0 <= (&1 - u) * (b - a)`], sufficient6;
        end;
      qed by DISCH_THEN
        (X_CHOOSE_THEN `u:real`
           (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)), case_hyp4, sufficient5;
      a <= x /\ x <= b \/ b <= x /\ x <= a
      ==> (exists u. (&0 <= u /\ u <= &1) /\ x = (&1 - u) * a + u * b) [backward]
      proof
        now [first2]
          assume a <= x [hyp5];
          assume x <= b [hyp6];
          thus exists u. (&0 <= u /\ u <= &1) /\ x = (&1 - u) * a + u * b
          proof
            &0 < b - a [fact] by ASM_REAL_ARITH_TAC, case_hyp4, hyp5, hyp6;
            take (x - a) / (b - a);
            &0 <= (x - a) / (b - a) /\ (x - a) / (b - a) <= &1 [sufficient13] by (ASM_SIMP_TAC [REAL_LE_LDIV_EQ; REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC), case_hyp4, hyp5, hyp6, fact;
          qed by thenl_ CONJ_TAC
            [ALL_TAC;
            then_ (UNDISCH_TAC `~(a:real = b)`) (CONV_TAC REAL_FIELD)], case_hyp4, hyp5, hyp6, fact, sufficient13;
        end;
        now [second2]
          assume b <= x [hyp7];
          assume x <= a [hyp8];
          thus exists u. (&0 <= u /\ u <= &1) /\ x = (&1 - u) * a + u * b
          proof
            &0 < a - b [fact2] by ASM_REAL_ARITH_TAC, case_hyp4, hyp7, hyp8;
            take (a - x) / (a - b);
            &0 <= (a - x) / (a - b) /\ (a - x) / (a - b) <= &1 [sufficient14] by (ASM_SIMP_TAC [REAL_LE_LDIV_EQ; REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC), case_hyp4, hyp7, hyp8, fact2;
          qed by thenl_ CONJ_TAC
            [ALL_TAC;
            then_ (UNDISCH_TAC `~(a:real = b)`) (CONV_TAC REAL_FIELD)], case_hyp4, hyp7, hyp8, fact2, sufficient14;
        end;
      qed by STRIP_TAC, case_hyp4, first2, second2;
    qed by EQ_TAC, forward, backward;
  end;
  (exists u. (&0 <= u /\ u <= &1) /\ Cx x = (&1 - u) % Cx a + u % Cx b) <=>
  a <= x /\ x <= b \/ b <= x /\ x <= a [sufficient] by REWRITE_TAC [COMPLEX_CMUL; GSYM CX_ADD; CX_INJ; GSYM CX_MUL], sufficient2;
qed by REWRITE_TAC [segment; IN_ELIM_THM], sufficient;
|miz}));;

let IN_SEGMENT_CX_GEN = Miz3_inline.prove
 (`!a b x.
        x IN segment[Cx a,Cx b] <=>
        Im(x) = &0 /\ (a <= Re x /\ Re x <= b \/ b <= Re x /\ Re x <= a)`,
  ("@binding:Multivariate/complexes.ml:1751:4:IN_SEGMENT_CX_GEN:0", {miz|!(a:real) (b:real) (x:real^2).
    ((x:real^2) IN
     (closed_segment:(real^2#real^2)list->real^2->bool)
     [(Cx:real->real^2) (a:real),(Cx:real->real^2) (b:real)]) =
    ((Im:real^2->real) (x:real^2) = (real_of_num:num->real)0 /\
     ((real_le:real->real->bool) (a:real)
      ((Re:real^2->real) (x:real^2)) /\
      (real_le:real->real->bool) ((Re:real^2->real) (x:real^2))
      (b:real) \/
      (real_le:real->real->bool) (b:real)
      ((Re:real^2->real) (x:real^2)) /\
      (real_le:real->real->bool) ((Re:real^2->real) (x:real^2))
      (a:real))) [1]
proof
  !(b:real) (a:real) (x:real^2).
      ((x:real^2) IN
       (closed_segment:(real^2#real^2)list->real^2->bool)
       [(Cx:real->real^2) (a:real),(Cx:real->real^2) (b:real)]) =
      ((Im:real^2->real) (x:real^2) = (real_of_num:num->real)0 /\
       ((real_le:real->real->bool) (a:real)
        ((Re:real^2->real) (x:real^2)) /\
        (real_le:real->real->bool) ((Re:real^2->real) (x:real^2))
        (b:real) \/
        (real_le:real->real->bool) (b:real)
        ((Re:real^2->real) (x:real^2)) /\
        (real_le:real->real->bool) ((Re:real^2->real) (x:real^2))
        (a:real))) [2]
  proof
    let b a be real;
    let x be real^2;
    (real:real^2->bool) (x:real^2)
    ==> ((x:real^2) IN
    (closed_segment:(real^2#real^2)list->real^2->bool)
    [(Cx:real->real^2) (a:real),(Cx:real->real^2) (b:real)]) =
    ((real:real^2->bool) (x:real^2) /\
    ((real_le:real->real->bool) (a:real) ((Re:real^2->real) (x:real^2)) /\
    (real_le:real->real->bool) ((Re:real^2->real) (x:real^2)) (b:real) \/
    (real_le:real->real->bool) (b:real) ((Re:real^2->real) (x:real^2)) /\
    (real_le:real->real->bool) ((Re:real^2->real) (x:real^2)) (a:real))) [3]
    proof
      assume (real:real^2->bool) (x:real^2) [4];
      ((Cx:real->real^2) ((Re:real^2->real) (x:real^2)) IN
       (closed_segment:(real^2#real^2)list->real^2->bool)
       [(Cx:real->real^2) (a:real),(Cx:real->real^2) (b:real)]) =
      ((real:real^2->bool)
       ((Cx:real->real^2) ((Re:real^2->real) (x:real^2))) /\
       ((real_le:real->real->bool) (a:real)
        ((Re:real^2->real)
        ((Cx:real->real^2) ((Re:real^2->real) (x:real^2)))) /\
        (real_le:real->real->bool)
        ((Re:real^2->real)
        ((Cx:real->real^2) ((Re:real^2->real) (x:real^2))))
        (b:real) \/
        (real_le:real->real->bool) (b:real)
        ((Re:real^2->real)
        ((Cx:real->real^2) ((Re:real^2->real) (x:real^2)))) /\
        (real_le:real->real->bool)
        ((Re:real^2->real)
        ((Cx:real->real^2) ((Re:real^2->real) (x:real^2))))
        (a:real))) [5] from REWRITE_TAC [IN_SEGMENT_CX; REAL_CX; RE_CX];
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM ((o) ((o) SUBST1_TAC SYM) (REWRITE_RULE [REAL]))),4,5;
    ~(real:real^2->bool) (x:real^2)
    ==> ((x:real^2) IN
    (closed_segment:(real^2#real^2)list->real^2->bool)
    [(Cx:real->real^2) (a:real),(Cx:real->real^2) (b:real)]) =
    ((real:real^2->bool) (x:real^2) /\
    ((real_le:real->real->bool) (a:real) ((Re:real^2->real) (x:real^2)) /\
    (real_le:real->real->bool) ((Re:real^2->real) (x:real^2)) (b:real) \/
    (real_le:real->real->bool) (b:real) ((Re:real^2->real) (x:real^2)) /\
    (real_le:real->real->bool) ((Re:real^2->real) (x:real^2)) (a:real))) [6]
    proof
      assume ~(real:real^2->bool) (x:real^2) [7];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [REAL_SEGMENT; REAL_CX]),7;
    ((x:real^2) IN
    (closed_segment:(real^2#real^2)list->real^2->bool)
    [(Cx:real->real^2) (a:real),(Cx:real->real^2) (b:real)]) =
    ((real:real^2->bool) (x:real^2) /\
    ((real_le:real->real->bool) (a:real) ((Re:real^2->real) (x:real^2)) /\
    (real_le:real->real->bool) ((Re:real^2->real) (x:real^2)) (b:real) \/
    (real_le:real->real->bool) (b:real) ((Re:real^2->real) (x:real^2)) /\
    (real_le:real->real->bool) ((Re:real^2->real) (x:real^2)) (a:real))) [8]
      by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "real x")),3,6;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM real]),8;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let RE_POS_SEGMENT = Miz3_inline.prove
 (`!a b x. x IN segment[a,b] /\ &0 < Re a /\ &0 < Re b ==> &0 < Re x`,
  ("@binding:Multivariate/complexes.ml:1761:4:RE_POS_SEGMENT:0", {miz|forall a b x.
    x IN segment [a,b] /\ &0 < Re a /\ &0 < Re b ==> &0 < Re x
proof
  forall a b x u.
      ((&0 <= u /\ u <= &1) /\
       Re x = (&1 - u) * Re a + u * Re b /\
       Im x = Im ((&1 - u) % a + u % b)) /\
      &0 < Re a /\
      &0 < Re b
      ==> &0 < (&1 - u) * Re a + u * Re b [sufficient]
  proof
    let a b x be real^2;
    let u be real;
    assume ((&0 <= u /\ u <= &1) /\
     Re x = (&1 - u) * Re a + u * Re b /\
     Im x = Im ((&1 - u) % a + u % b)) /\
    &0 < Re a /\
    &0 < Re b [hyp];
    &0 <= (&1 - u) * Re a /\
    &0 <= u * Re b /\
    ~((&1 - u) * Re a = &0 /\ u * Re b = &0) [sufficient2] by (ASM_SIMP_TAC [REAL_LE_MUL; REAL_SUB_LE; REAL_LT_IMP_LE; REAL_ENTIRE] THEN ASM_REAL_ARITH_TAC), hyp;
  qed by MATCH_MP_TAC
    (REAL_ARITH
       `&0 <= x /\ &0 <= y /\ ~(x = &0 /\ y = &0) ==> &0 < x + y`), sufficient2;
qed by SIMP_TAC
  [segment;
  IN_ELIM_THM;
  real;
  COMPLEX_EQ;
  LEFT_AND_EXISTS_THM;
  LEFT_IMP_EXISTS_THM;
  RE_ADD;
  RE_CMUL], sufficient;
|miz}));;

let CONVEX_REAL = Miz3_inline.prove
 (`convex real`,
  ("@binding:Multivariate/complexes.ml:1770:4:CONVEX_REAL:0", {miz|convex real by (REWRITE_TAC [convex; IN; COMPLEX_CMUL] THEN SIMP_TAC [REAL_ADD; REAL_MUL; REAL_CX]);
|miz}));;

let IMAGE_CX = Miz3_inline.prove
 (`!s. IMAGE Cx s = {z | real z /\ Re(z) IN s}`,
  ("@binding:Multivariate/complexes.ml:1775:4:IMAGE_CX:0", {miz|forall s. IMAGE Cx s = {z | real z /\ Re z IN s} by (REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN MESON_TAC [RE_CX; REAL]);
|miz}));;

let SUBSPACE_REAL = Miz3_inline.prove
 (`subspace real`,
  ("@binding:Multivariate/complexes.ml:1779:4:SUBSPACE_REAL:0", {miz|subspace real by (REWRITE_TAC [subspace] THEN SIMP_TAC [COMPLEX_CMUL; COMPLEX_VEC_0; IN; REAL_CX; REAL_ADD; REAL_MUL]);
|miz}));;

let DIM_REAL = Miz3_inline.prove
 (`dim real = 1`,
  ("@binding:Multivariate/complexes.ml:1784:4:DIM_REAL:0", {miz|dim real = 1 by (ONCE_REWRITE_TAC [SET_RULE `real = {x | real x}`] THEN SIMP_TAC [real; IM_DEF; DIM_SPECIAL_HYPERPLANE; DIMINDEX_2; ARITH]);
|miz}));;

let INTERIOR_REAL = Miz3_inline.prove
 (`interior real = {}`,
  ("@binding:Multivariate/complexes.ml:1789:4:INTERIOR_REAL:0", {miz|interior real = {}
proof
  dim real < dimindex (:2) [sufficient] by REWRITE_TAC [DIM_REAL; DIMINDEX_2; ARITH];
qed by MATCH_MP_TAC EMPTY_INTERIOR_LOWDIM, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Useful bound-type theorems for real quantities.                           *)
(* ------------------------------------------------------------------------- *)

let REAL_NORM = Miz3_inline.prove
 (`!z. real z ==> norm(z) = abs(Re z)`,
  ("@binding:Multivariate/complexes.ml:1798:4:REAL_NORM:0", {miz|forall z. real z ==> norm z = abs (Re z)
proof
  forall z. Im z = &0 ==> sqrt (Re z pow 2 + &0 pow 2) = abs (Re z) [sufficient] by (CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC [POW_2_SQRT_ABS; REAL_ADD_RID]);
qed by SIMP_TAC [real; complex_norm], sufficient;
|miz}));;

let REAL_NORM_POS = Miz3_inline.prove
 (`!z. real z /\ &0 <= Re z ==> norm(z) = Re(z)`,
  ("@binding:Multivariate/complexes.ml:1803:4:REAL_NORM_POS:0", {miz|forall z. real z /\ &0 <= Re z ==> norm z = Re z by (SIMP_TAC [REAL_NORM] THEN REAL_ARITH_TAC);
|miz}));;

let COMPLEX_NORM_VSUM_SUM_RE = Miz3_inline.prove
 (`!f s. FINITE s /\ (!x. x IN s ==> real(f x) /\ &0 <= Re(f x))
         ==> norm(vsum s f) = sum s (\x. Re(f x))`,
  ("@binding:Multivariate/complexes.ml:1807:4:COMPLEX_NORM_VSUM_SUM_RE:0", {miz|!(f:?914522->real^2) s. (FINITE s /\ (forall x. x IN s ==> real (f x) /\ &0 <= Re (f x))
==> norm (vsum s f) = sum s (\x. Re (f x)))
proof
  forall f (s :?914522->bool).
      FINITE (s :?914522->bool) /\
      (forall x.
           x IN (s :?914522->bool) ==> real (f x) /\ &0 <= Re (f x))
      ==> norm (vsum (s :?914522->bool) f) =
          Re (vsum (s :?914522->bool) f) [sufficient]
  proof
    let f be ?914522->real^2;
    let s be ?914522->bool;
    assume FINITE s /\ (forall x. x IN s ==> real (f x) /\ &0 <= Re (f x)) [hyp];
    real (vsum s f) /\ &0 <= Re (vsum s f) [sufficient2] by ASM_SIMP_TAC [REAL_VSUM; RE_VSUM; SUM_POS_LE], hyp;
  qed by MATCH_MP_TAC REAL_NORM_POS, sufficient2;
qed by SIMP_TAC [GSYM RE_VSUM], sufficient;
|miz}));;

let COMPLEX_NORM_VSUM_BOUND = Miz3_inline.prove
 (`!s f:A->complex g:A->complex.
        FINITE s /\ (!x. x IN s ==> real(g x) /\ norm(f x) <= Re(g x))
        ==> norm(vsum s f) <= norm(vsum s g)`,
  ("@binding:Multivariate/complexes.ml:1814:4:COMPLEX_NORM_VSUM_BOUND:0", {miz|!s (f:A->real^2) g. (FINITE s /\ (forall x. x IN s ==> real (g x) /\ norm (f x) <= Re (g x))
==> norm (vsum s f) <= norm (vsum s g))
proof
  let s be A->bool;
  let f g be A->real^2;
  assume FINITE s /\ (forall x. x IN s ==> real (g x) /\ norm (f x) <= Re (g x)) [hyp];
  exists y. norm (vsum s f) <= y /\ y <= norm (vsum s g) [sufficient]
  proof
    take sum s (\x. norm (f x));
    exists y. sum s (\x. norm (f x)) <= y /\ y <= norm (vsum s g) [sufficient3]
    proof
      take sum s (\x. Re (g x));
      FINITE s /\ (forall x. x IN s ==> real (g x) /\ &0 <= Re (g x)) [sufficient6] by ASM_MESON_TAC [REAL_LE_TRANS; NORM_POS_LE], hyp;
      norm (vsum s g) = sum s (\x. Re (g x)) [sufficient5] by MATCH_MP_TAC COMPLEX_NORM_VSUM_SUM_RE, sufficient6;
      sum s (\x. Re (g x)) <= norm (vsum s g) [sufficient4] by MATCH_MP_TAC (REAL_ARITH `x:real = y ==> y <= x`), sufficient5;
    qed by ASM_SIMP_TAC [SUM_LE], hyp, sufficient4;
    sum s (\x. norm (f x)) <= norm (vsum s g) [sufficient2] by MATCH_MP_TAC REAL_LE_TRANS, sufficient3;
  qed by ASM_SIMP_TAC [VSUM_NORM], hyp, sufficient2;
qed by MATCH_MP_TAC REAL_LE_TRANS, sufficient;
|miz}));;

let COMPLEX_NORM_VSUM_BOUND_SUBSET = Miz3_inline.prove
 (`!f:A->complex g:A->complex s t.
        FINITE s /\ t SUBSET s /\
        (!x. x IN s ==> real(g x) /\ norm(f x) <= Re(g x))
        ==> norm(vsum t f) <= norm(vsum s g)`,
  ("@binding:Multivariate/complexes.ml:1828:4:COMPLEX_NORM_VSUM_BOUND_SUBSET:0", {miz|!(f:A->real^2) g s t. (FINITE s /\
t SUBSET s /\
(forall x. x IN s ==> real (g x) /\ norm (f x) <= Re (g x))
==> norm (vsum t f) <= norm (vsum s g))
proof
  let f g be A->real^2;
  let s t be A->bool;
  assume FINITE s /\
  t SUBSET s /\
  (forall x. x IN s ==> real (g x) /\ norm (f x) <= Re (g x)) [hyp];
  exists y. norm (vsum t f) <= y /\ y <= norm (vsum s g) [sufficient]
  proof
    take norm (vsum t g);
    thus norm (vsum t f) <= norm (vsum t g) by ASM_MESON_TAC [COMPLEX_NORM_VSUM_BOUND; SUBSET; FINITE_SUBSET], hyp;
    thus norm (vsum t g) <= norm (vsum s g)
    proof
      norm (vsum t g) = sum t (\x. Re (g x)) /\
      norm (vsum s g) = sum s (\x. Re (g x)) [first]
      proof
        thus norm (vsum t g) = sum t (\x. Re (g x))
        proof
          FINITE t /\ (forall x. x IN t ==> real (g x) /\ &0 <= Re (g x)) [sufficient3] by ASM_MESON_TAC [REAL_LE_TRANS; NORM_POS_LE; FINITE_SUBSET; SUBSET], hyp;
        qed by MATCH_MP_TAC COMPLEX_NORM_VSUM_SUM_RE, sufficient3;
        thus norm (vsum s g) = sum s (\x. Re (g x))
        proof
          FINITE s /\ (forall x. x IN s ==> real (g x) /\ &0 <= Re (g x)) [sufficient2] by ASM_MESON_TAC [REAL_LE_TRANS; NORM_POS_LE; FINITE_SUBSET; SUBSET], hyp;
        qed by MATCH_MP_TAC COMPLEX_NORM_VSUM_SUM_RE, sufficient2;
      end;
      sum t (\x. Re (g x)) <= sum s (\x. Re (g x)) [second]
      proof
        FINITE t /\
        FINITE s /\
        (forall x. x IN t DIFF s ==> (\x. Re (g x)) x <= &0) /\
        (forall x. x IN s DIFF t ==> &0 <= (\x. Re (g x)) x) [sufficient4] by (REWRITE_TAC [IN_DIFF] THEN ASM_MESON_TAC [REAL_LE_TRANS; NORM_POS_LE; FINITE_SUBSET; SUBSET]), hyp;
      qed by MATCH_MP_TAC SUM_SUBSET, sufficient4;
    qed by SUBGOAL_THEN
      `norm(vsum t (g:A->complex)) = sum t (\x. Re(g x)) /\
        norm(vsum s g) = sum s (\x. Re(g x))`
      (CONJUNCTS_THEN SUBST1_TAC), hyp, first, second;
  end;
qed by MATCH_MP_TAC REAL_LE_TRANS, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Geometric progression.                                                    *)
(* ------------------------------------------------------------------------- *)

let VSUM_GP_BASIC = Miz3_inline.prove
 (`!x n. (Cx(&1) - x) * vsum(0..n) (\i. x pow i) = Cx(&1) - x pow (SUC n)`,
  ("@binding:Multivariate/complexes.ml:1849:4:VSUM_GP_BASIC:0", {miz|forall x n.
    (Cx (&1) - x) * vsum (0..n) (\i. x pow i) = Cx (&1) - x pow SUC n
proof
  let x be real^2;
  (Cx (&1) - x) * vsum (0..0) (\i. x pow i) = Cx (&1) - x pow SUC 0 [base] by REWRITE_TAC [VSUM_CLAUSES_NUMSEG; complex_pow; COMPLEX_MUL_RID; LE_0];
  now [step]
    let n be num;
    assume (Cx (&1) - x) * vsum (0..n) (\i. x pow i) = Cx (&1) - x pow SUC n [hyp];
    thus (Cx (&1) - x) * vsum (0..SUC n) (\i. x pow i) =
    Cx (&1) - x pow SUC (SUC n)
    proof
      (Cx (&1) - x) * (vsum (0..n) (\i. x pow i) + x * x pow n) =
      Cx (&1) - x * x * x pow n [sufficient2] by (ASM_REWRITE_TAC [COMPLEX_ADD_LDISTRIB; complex_pow] THEN SIMPLE_COMPLEX_ARITH_TAC), hyp;
      (Cx (&1) - x) *
      (if 0 <= SUC n
       then vsum (0..n) (\i. x pow i) + x pow SUC n
       else vsum (0..n) (\i. x pow i)) =
      Cx (&1) - x pow SUC (SUC n) [sufficient] by REWRITE_TAC [complex_pow; COMPLEX_MUL_RID; LE_0], sufficient2;
    qed by REWRITE_TAC [VSUM_CLAUSES_NUMSEG], sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let VSUM_GP_MULTIPLIED = Miz3_inline.prove
 (`!x m n. m <= n
           ==> ((Cx(&1) - x) * vsum(m..n) (\i. x pow i) =
                x pow m - x pow (SUC n))`,
  ("@binding:Multivariate/complexes.ml:1856:4:VSUM_GP_MULTIPLIED:0", {miz|forall x m n.
    m <= n
    ==> (Cx (&1) - x) * vsum (m..n) (\i. x pow i) =
        x pow m - x pow SUC n
proof
  let x be real^2;
  let m n be num;
  assume m <= n [hyp];
  x pow m - x pow (SUC (n - m) + m) = x pow m - x pow SUC n [sufficient2] by ASM_SIMP_TAC [ARITH_RULE `m <= n ==> (SUC(n - m) + m = SUC n)`], hyp;
  (Cx (&1) - x pow SUC (n - m)) * x pow m = x pow m - x pow SUC n [sufficient] by REWRITE_TAC [COMPLEX_SUB_RDISTRIB; GSYM COMPLEX_POW_ADD; COMPLEX_MUL_LID], sufficient2;
qed by ASM_SIMP_TAC
  [VSUM_OFFSET_0;
  COMPLEX_POW_ADD;
  FINITE_NUMSEG;
  COMPLEX_MUL_ASSOC;
  VSUM_GP_BASIC;
  VSUM_COMPLEX_RMUL], hyp, sufficient;
|miz}));;

let VSUM_GP = Miz3_inline.prove
 (`!x m n.
        vsum(m..n) (\i. x pow i) =
                if n < m then Cx(&0)
                else if x = Cx(&1) then Cx(&((n + 1) - m))
                else (x pow m - x pow (SUC n)) / (Cx(&1) - x)`,
  ("@binding:Multivariate/complexes.ml:1866:4:VSUM_GP:0", {miz|!x m n. (vsum (m..n) (\i. x pow i) =
(if n < m
 then Cx (&0)
 else if x = Cx (&1)
      then Cx (&((n + 1) - m))
      else (x pow m - x pow SUC n) / (Cx (&1) - x)))
proof
  let x be real^2;
  let m n be num;
  now [first]
    assume n < m [hyp];
    thus vsum (m..n) (\i. x pow i) =
    (if n < m
     then Cx (&0)
     else if x = Cx (&1)
          then Cx (&((n + 1) - m))
          else (x pow m - x pow SUC n) / (Cx (&1) - x)) by ASM_SIMP_TAC [VSUM_TRIV_NUMSEG; COMPLEX_VEC_0], hyp;
  end;
  now [second]
    assume ~(n < m) /\ m <= n [hyp2];
    thus vsum (m..n) (\i. x pow i) =
    (if n < m
     then Cx (&0)
     else if x = Cx (&1)
          then Cx (&((n + 1) - m))
          else (x pow m - x pow SUC n) / (Cx (&1) - x))
    proof
      vsum (m..n) (\i. x pow i) =
      (if x = Cx (&1)
       then Cx (&((n + 1) - m))
       else (x pow m - x pow SUC n) / (Cx (&1) - x)) [sufficient]
      proof
        cases;
        suppose x = Cx (&1) [case_hyp];
          vsum (m..n) (\i. x pow i) = Cx (&((n + 1) - m)) [reduced] by (ASM_REWRITE_TAC [COMPLEX_POW_ONE; VSUM_CONST_NUMSEG; COMPLEX_MUL_RID] THEN REWRITE_TAC [COMPLEX_CMUL; COMPLEX_MUL_RID]), hyp2, case_hyp;
        qed by REWRITE_TAC, case_hyp, reduced;
        suppose ~(x = Cx (&1)) [case_hyp2];
          ~(x = Cx (&1)) /\
          (Cx (&1) - x) * vsum (m..n) (\i. x pow i) = x pow m - x pow SUC n [sufficient2] by ASM_SIMP_TAC [COMPLEX_DIV_LMUL; COMPLEX_SUB_0; VSUM_GP_MULTIPLIED], hyp2, case_hyp2;
          vsum (m..n) (\i. x pow i) = (x pow m - x pow SUC n) / (Cx (&1) - x) [reduced2] by MATCH_MP_TAC
            (COMPLEX_FIELD
               `~(z = Cx(&1)) /\ (Cx(&1) - z) * x = y ==> x = y / (Cx(&1) - z)`), sufficient2;
        qed by REWRITE_TAC, case_hyp2, reduced2;
      end;
    qed by ASM_SIMP_TAC [VSUM_TRIV_NUMSEG; COMPLEX_VEC_0], hyp2, sufficient;
  end;
qed by DISJ_CASES_TAC (ARITH_RULE `n < m \/ ~(n < m) /\ m <= n:num`), first, second;
|miz}));;

let VSUM_GP_OFFSET = Miz3_inline.prove
 (`!x m n. vsum(m..m+n) (\i. x pow i) =
                if x = Cx(&1) then Cx(&n) + Cx(&1)
                else x pow m * (Cx(&1) - x pow (SUC n)) / (Cx(&1) - x)`,
  ("@binding:Multivariate/complexes.ml:1882:4:VSUM_GP_OFFSET:0", {miz|forall x m n.
    vsum (m..m + n) (\i. x pow i) =
    (if x = Cx (&1)
     then Cx (&n) + Cx (&1)
     else x pow m * (Cx (&1) - x pow SUC n) / (Cx (&1) - x))
proof
  let x be real^2;
  let m n be num;
  (if x = Cx (&1)
   then Cx (&(((m + n) + 1) - m))
   else (x pow m - x pow SUC (m + n)) / (Cx (&1) - x)) =
  (if x = Cx (&1)
   then Cx (&n) + Cx (&1)
   else x pow m * (Cx (&1) - x pow SUC n) / (Cx (&1) - x)) [sufficient]
  proof
    cases;
    suppose x = Cx (&1) [case_hyp];
      &(((m + n) + 1) - m) = &(n + 1) [sufficient4] by (AP_TERM_TAC THEN ARITH_TAC), case_hyp;
      Cx (&(((m + n) + 1) - m)) = Cx (&(n + 1)) [sufficient3] by AP_TERM_TAC, sufficient4;
      Cx (&(((m + n) + 1) - m)) = Cx (&n) + Cx (&1) [sufficient2] by REWRITE_TAC [REAL_OF_NUM_ADD; GSYM CX_ADD], sufficient3;
      Cx (&(((m + n) + 1) - m)) =
      (if true
       then Cx (&n) + Cx (&1)
       else x pow m * (Cx (&1) - x pow SUC n) / (Cx (&1) - x)) [reduced] by ASM_REWRITE_TAC [], case_hyp, sufficient2;
    qed by REWRITE_TAC, case_hyp, reduced;
    suppose ~(x = Cx (&1)) [case_hyp2];
      (x pow m - x pow SUC (m + n)) / (Cx (&1) - x) =
      x pow m * (Cx (&1) - x pow SUC n) / (Cx (&1) - x) [sufficient5] by (REWRITE_TAC [complex_div; complex_pow; COMPLEX_POW_ADD] THEN SIMPLE_COMPLEX_ARITH_TAC), case_hyp2;
      (x pow m - x pow SUC (m + n)) / (Cx (&1) - x) =
      (if false
       then Cx (&n) + Cx (&1)
       else x pow m * (Cx (&1) - x pow SUC n) / (Cx (&1) - x)) [reduced2] by ASM_REWRITE_TAC [], case_hyp2, sufficient5;
    qed by REWRITE_TAC, case_hyp2, reduced2;
  end;
qed by REWRITE_TAC [VSUM_GP; ARITH_RULE `~(m + n < m:num)`], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Basics about polynomial functions: extremal behaviour and root counts.    *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_SUB_POLYFUN = Miz3_inline.prove
 (`!a x y n.
   1 <= n
   ==> vsum(0..n) (\i. a i * x pow i) - vsum(0..n) (\i. a i * y pow i) =
       (x - y) *
       vsum(0..n-1) (\j. vsum(j+1..n) (\i. a i * y pow (i - j - 1)) * x pow j)`,
  ("@binding:Multivariate/complexes.ml:1897:4:COMPLEX_SUB_POLYFUN:0", {miz|forall a x y n.
    1 <= n
    ==> vsum (0..n) (\i. a i * x pow i) -
        vsum (0..n) (\i. a i * y pow i) =
        (x - y) *
        vsum (0..n - 1)
        (\j. vsum (j + 1..n) (\i. a i * y pow (i - j - 1)) * x pow j)
proof
  let a be num->real^2;
  let x y be real^2;
  let n be num;
  assume 1 <= n [hyp];
  (forall j j'.
       (0 <= j /\ j <= n - 1) /\ j + 1 <= j' /\ j' <= n
       ==> (1 <= j' /\ j' <= n) /\ 0 <= j /\ j <= j' - 1) /\
  (forall i j.
       (1 <= i /\ i <= n) /\ 0 <= j /\ j <= i - 1
       ==> (0 <= j /\ j <= n - 1) /\ j + 1 <= i /\ i <= n) [sufficient13] by ARITH_TAC, hyp;
  (forall j j'.
       (0 <= j /\ j <= n - 1) /\ j + 1 <= j' /\ j' <= n
       ==> (1 <= j' /\ j' <= n) /\ 0 <= j /\ j <= j' - 1) /\
  (forall i j.
       (1 <= i /\ i <= n) /\ 0 <= j /\ j <= i - 1
       ==> ((0 <= j /\ j <= n - 1) /\ j + 1 <= i /\ i <= n) /\
           (a i * y pow (i - (j + 1))) * x pow j =
           a i * x pow j * y pow (i - (j + 1))) [sufficient12] by REWRITE_TAC [COMPLEX_MUL_AC], sufficient13;
  (forall j j'.
       (0 <= j /\ j <= n - 1) /\ j + 1 <= j' /\ j' <= n
       ==> (1 <= j' /\ j' <= n) /\ 0 <= j /\ j <= j' - 1) /\
  (forall i j.
       (1 <= i /\ i <= n) /\ 0 <= j /\ j <= i - 1
       ==> ((0 <= j /\ j <= n - 1) /\ j + 1 <= i /\ i <= n) /\
           (a i * y pow (i - j - 1)) * x pow j =
           a i * x pow j * y pow (i - 1 - j)) [sufficient11] by REWRITE_TAC [ARITH_RULE `a - b - c:num = a - (b + c)`; ADD_SYM], sufficient12;
  (forall y.
       y IN {j,j' | j IN 0..n - 1 /\ j' IN j + 1..n}
       ==> (\(x,y). y,x) y IN {i,j | i IN 1..n /\ j IN 0..i - 1} /\
           (\(x,y). y,x) ((\(x,y). y,x) y) = y) /\
  (forall x'.
       x' IN {i,j | i IN 1..n /\ j IN 0..i - 1}
       ==> (\(x,y). y,x) x' IN {j,j' | j IN 0..n - 1 /\ j' IN j + 1..n} /\
           (\(x,y). y,x) ((\(x,y). y,x) x') = x' /\
           (\(j,j'). (a j' * y pow (j' - j - 1)) * x pow j)
           ((\(x,y). y,x) x') =
           (\(i,j). a i * x pow j * y pow (i - 1 - j)) x') [sufficient10] by REWRITE_TAC [FORALL_IN_GSPEC; IN_ELIM_PAIR_THM; IN_NUMSEG], sufficient11;
  exists h k.
      (forall y.
           y IN {j,j' | j IN 0..n - 1 /\ j' IN j + 1..n}
           ==> k y IN {i,j | i IN 1..n /\ j IN 0..i - 1} /\ h (k y) = y) /\
      (forall x'.
           x' IN {i,j | i IN 1..n /\ j IN 0..i - 1}
           ==> h x' IN {j,j' | j IN 0..n - 1 /\ j' IN j + 1..n} /\
               k (h x') = x' /\
               (\(j,j'). (a j' * y pow (j' - j - 1)) * x pow j) (h x') =
               (\(i,j). a i * x pow j * y pow (i - 1 - j)) x') [sufficient9] by REPEAT (EXISTS_TAC `\(x:num,y:num). (y,x)`), hyp, sufficient10;
  vsum {i,j | i IN 1..n /\ j IN 0..i - 1}
  (\(i,j). a i * x pow j * y pow (i - 1 - j)) =
  vsum {j,j' | j IN 0..n - 1 /\ j' IN j + 1..n}
  (\(j,j'). (a j' * y pow (j' - j - 1)) * x pow j) [sufficient8] by MATCH_MP_TAC VSUM_EQ_GENERAL_INVERSES, sufficient9;
  vsum (1..n)
  (\i. a i * vsum (0..i - 1) (\i'. x pow i' * y pow (i - 1 - i'))) =
  vsum (0..n - 1)
  (\j. vsum (j + 1..n) (\i. a i * y pow (i - j - 1)) * x pow j) [sufficient7] by SIMP_TAC
    [GSYM VSUM_COMPLEX_LMUL;
    GSYM VSUM_COMPLEX_RMUL;
    FINITE_NUMSEG;
    VSUM_VSUM_PRODUCT;
    FINITE_NUMSEG], hyp, sufficient8;
  (x - y) *
  vsum (1..n)
  (\i. a i * vsum (0..i - 1) (\i'. x pow i' * y pow (i - 1 - i'))) =
  (x - y) *
  vsum (0..n - 1)
  (\j. vsum (j + 1..n) (\i. a i * y pow (i - j - 1)) * x pow j) [sufficient6] by AP_TERM_TAC, sufficient7;
  vsum (1..n)
  (\i.
       (x - y) *
       a i *
       vsum (0..i - 1) (\i'. x pow i' * y pow (i - 1 - i'))) =
  (x - y) *
  vsum (0..n - 1)
  (\j. vsum (j + 1..n) (\i. a i * y pow (i - j - 1)) * x pow j) [sufficient5] by SIMP_TAC [VSUM_COMPLEX_LMUL; FINITE_NUMSEG], hyp, sufficient6;
  vsum (1..n)
  (\i.
       a i *
       (x - y) *
       vsum (0..i - 1) (\i'. x pow i' * y pow (i - 1 - i'))) =
  (x - y) *
  vsum (0..n - 1)
  (\j. vsum (j + 1..n) (\i. a i * y pow (i - j - 1)) * x pow j) [sufficient4] by ONCE_REWRITE_TAC [COMPLEX_RING `a * x * s:complex = x * a * s`], sufficient5;
  vsum (0 + 1..n) (\i. a i * (x pow i - y pow i)) =
  (x - y) *
  vsum (0..n - 1)
  (\j. vsum (j + 1..n) (\i. a i * y pow (i - j - 1)) * x pow j) [sufficient3] by SIMP_TAC [COMPLEX_SUB_POW; ADD_CLAUSES], hyp, sufficient4;
  (\i. a i * (x pow i - y pow i)) 0 +
  vsum (0 + 1..n) (\i. a i * (x pow i - y pow i)) =
  (x - y) *
  vsum (0..n - 1)
  (\j. vsum (j + 1..n) (\i. a i * y pow (i - j - 1)) * x pow j) [sufficient2] by REWRITE_TAC
    [COMPLEX_SUB_REFL; complex_pow; COMPLEX_MUL_RZERO; COMPLEX_ADD_LID], sufficient3;
  vsum (0..n) (\i. a i * (x pow i - y pow i)) =
  (x - y) *
  vsum (0..n - 1)
  (\j. vsum (j + 1..n) (\i. a i * y pow (i - j - 1)) * x pow j) [sufficient] by GEN_REWRITE_TAC LAND_CONV [MATCH_MP VSUM_CLAUSES_LEFT (SPEC_ALL LE_0)], hyp, sufficient2;
qed by REWRITE_TAC [GSYM VSUM_SUB_NUMSEG; GSYM COMPLEX_SUB_LDISTRIB], sufficient;
|miz}));;

let COMPLEX_SUB_POLYFUN_ALT = Miz3_inline.prove
 (`!a x y n.
    1 <= n
    ==> vsum(0..n) (\i. a i * x pow i) - vsum(0..n) (\i. a i * y pow i) =
        (x - y) *
        vsum(0..n-1) (\j. vsum(0..n-j-1) (\k. a(j+k+1) * y pow k) * x pow j)`,
  ("@binding:Multivariate/complexes.ml:1919:4:COMPLEX_SUB_POLYFUN_ALT:0", {miz|!(a:num->real^2) (x:real^2) (y:real^2) (n:num).
    1 <= (n:num)
    ==> (vector_sub:real^2->real^2->real^2)
        ((vsum:(num->bool)->(num->real^2)->real^2) (0..(n:num))
        (\(i:num).
             (complex_mul:real^2->real^2->real^2)
             ((a:num->real^2) (i:num))
             ((complex_pow:real^2->num->real^2) (x:real^2) (i:num))))
        ((vsum:(num->bool)->(num->real^2)->real^2) (0..(n:num))
        (\(i:num).
             (complex_mul:real^2->real^2->real^2)
             ((a:num->real^2) (i:num))
             ((complex_pow:real^2->num->real^2) (y:real^2) (i:num)))) =
        (complex_mul:real^2->real^2->real^2)
        ((vector_sub:real^2->real^2->real^2) (x:real^2) (y:real^2))
        ((vsum:(num->bool)->(num->real^2)->real^2) (0..(n:num) - 1)
        (\(j:num).
             (complex_mul:real^2->real^2->real^2)
             ((vsum:(num->bool)->(num->real^2)->real^2)
              (0..(n:num) - (j:num) - 1)
             (\(k:num).
                  (complex_mul:real^2->real^2->real^2)
                  ((a:num->real^2) ((j:num) + (k:num) + 1))
                  ((complex_pow:real^2->num->real^2) (y:real^2)
                  (k:num))))
             ((complex_pow:real^2->num->real^2) (x:real^2) (j:num)))) [1]
proof
  !(n:num) (a:num->real^2) (y:real^2) (x:real^2).
      1 <= (n:num)
      ==> (vector_sub:real^2->real^2->real^2)
          ((vsum:(num->bool)->(num->real^2)->real^2) (0..(n:num))
          (\(i:num).
               (complex_mul:real^2->real^2->real^2)
               ((a:num->real^2) (i:num))
               ((complex_pow:real^2->num->real^2) (x:real^2) (i:num))))
          ((vsum:(num->bool)->(num->real^2)->real^2) (0..(n:num))
          (\(i:num).
               (complex_mul:real^2->real^2->real^2)
               ((a:num->real^2) (i:num))
               ((complex_pow:real^2->num->real^2) (y:real^2) (i:num)))) =
          (complex_mul:real^2->real^2->real^2)
          ((vector_sub:real^2->real^2->real^2) (x:real^2) (y:real^2))
          ((vsum:(num->bool)->(num->real^2)->real^2) (0..(n:num) - 1)
          (\(j:num).
               (complex_mul:real^2->real^2->real^2)
               ((vsum:(num->bool)->(num->real^2)->real^2)
                (0..(n:num) - (j:num) - 1)
               (\(k:num).
                    (complex_mul:real^2->real^2->real^2)
                    ((a:num->real^2) ((j:num) + (k:num) + 1))
                    ((complex_pow:real^2->num->real^2) (y:real^2)
                    (k:num))))
               ((complex_pow:real^2->num->real^2) (x:real^2) (j:num)))) [2]
  proof
    let n be num;
    let a be num->real^2;
    let y x be real^2;
    assume 1 <= (n:num) [3];
    !(j:num).
    0 <= (j:num) /\ (j:num) <= (n:num) - 1
    ==> (\(j:num).
       (complex_mul:real^2->real^2->real^2)
       ((vsum:(num->bool)->(num->real^2)->real^2)
        ((j:num) + 1..(n:num))
       (\(i:num).
            (complex_mul:real^2->real^2->real^2)
            ((a:num->real^2) (i:num))
            ((complex_pow:real^2->num->real^2) (y:real^2)
            ((i:num) - (j:num) - 1))))
       ((complex_pow:real^2->num->real^2) (x:real^2) (j:num)))
    (j:num) =
    (\(j:num).
       (complex_mul:real^2->real^2->real^2)
       ((vsum:(num->bool)->(num->real^2)->real^2)
        (0..(n:num) - (j:num) - 1)
       (\(k:num).
            (complex_mul:real^2->real^2->real^2)
            ((a:num->real^2) ((j:num) + (k:num) + 1))
            ((complex_pow:real^2->num->real^2) (y:real^2) (k:num))))
       ((complex_pow:real^2->num->real^2) (x:real^2) (j:num)))
    (j:num) [4]
    proof
      let j be num;
      (j:num) <= (n:num) - 1
      ==> 0 <= (j:num)
      ==> (\(j:num).
               (complex_mul:real^2->real^2->real^2)
               ((vsum:(num->bool)->(num->real^2)->real^2)
                ((j:num) + 1..(n:num))
               (\(i:num).
                    (complex_mul:real^2->real^2->real^2)
                    ((a:num->real^2) (i:num))
                    ((complex_pow:real^2->num->real^2) (y:real^2)
                    ((i:num) - (j:num) - 1))))
               ((complex_pow:real^2->num->real^2) (x:real^2) (j:num)))
          (j:num) =
          (\(j:num).
               (complex_mul:real^2->real^2->real^2)
               ((vsum:(num->bool)->(num->real^2)->real^2)
                (0..(n:num) - (j:num) - 1)
               (\(k:num).
                    (complex_mul:real^2->real^2->real^2)
                    ((a:num->real^2) ((j:num) + (k:num) + 1))
                    ((complex_pow:real^2->num->real^2) (y:real^2)
                    (k:num))))
               ((complex_pow:real^2->num->real^2) (x:real^2) (j:num)))
          (j:num) [5]
      proof
        assume (j:num) <= (n:num) - 1 [6];
        assume 0 <= (j:num) [7];
        !(y:num).
            (y:num) <= (n:num) - (j:num) - 1
            ==> 0 <= (y:num)
            ==> (j:num) + 1 <= (j:num) + (y:num) + 1 [8]
        proof
          let y be num;
          assume (y:num) <= (n:num) - (j:num) - 1 [9];
          assume 0 <= (y:num) [10];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_ARITH_TAC),3,7,6,10,9;
        !(y:num).
            (y:num) <= (n:num) - (j:num) - 1
            ==> 0 <= (y:num)
            ==> (j:num) + (y:num) + 1 <= (n:num) [11]
        proof
          let y be num;
          assume (y:num) <= (n:num) - (j:num) - 1 [12];
          assume 0 <= (y:num) [13];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_ARITH_TAC),3,7,6,13,12;
        !(y:num).
            (y:num) <= (n:num) - (j:num) - 1
            ==> 0 <= (y:num)
            ==> ((j:num) + (y:num) + 1) - ((j:num) + 1) = (y:num) [14]
        proof
          let y be num;
          assume (y:num) <= (n:num) - (j:num) - 1 [15];
          assume 0 <= (y:num) [16];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_ARITH_TAC),3,7,6,16,15;
        !(x:num).
            (x:num) <= (n:num)
            ==> (j:num) + 1 <= (x:num)
            ==> 0 <= (x:num) - ((j:num) + 1) [17]
        proof
          let x be num;
          assume (x:num) <= (n:num) [18];
          assume (j:num) + 1 <= (x:num) [19];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_ARITH_TAC),3,7,6,19,18;
        !(x:num).
            (x:num) <= (n:num)
            ==> (j:num) + 1 <= (x:num)
            ==> (x:num) - ((j:num) + 1) <= (n:num) - (j:num) - 1 [20]
        proof
          let x be num;
          assume (x:num) <= (n:num) [21];
          assume (j:num) + 1 <= (x:num) [22];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_ARITH_TAC),3,7,6,22,21;
        !(x:num).
            (x:num) <= (n:num)
            ==> (j:num) + 1 <= (x:num)
            ==> (j:num) + (x:num) - ((j:num) + 1) + 1 = (x:num) [23]
        proof
          let x be num;
          assume (x:num) <= (n:num) [24];
          assume (j:num) + 1 <= (x:num) [25];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_ARITH_TAC),3,7,6,25,24;
        !(x:num).
            (x:num) <= (n:num)
            ==> (j:num) + 1 <= (x:num)
            ==> (complex_mul:real^2->real^2->real^2)
                ((a:num->real^2)
                ((j:num) + (x:num) - ((j:num) + 1) + 1))
                ((complex_pow:real^2->num->real^2) (y:real^2)
                ((x:num) - ((j:num) + 1))) =
                (complex_mul:real^2->real^2->real^2)
                ((a:num->real^2) (x:num))
                ((complex_pow:real^2->num->real^2) (y:real^2)
                ((x:num) - (j:num) - 1)) [26]
        proof
          let x be num;
          assume (x:num) <= (n:num) [27];
          assume (j:num) + 1 <= (x:num) [28];
          (j:num) + (x:num) - ((j:num) + 1) + 1 = (x:num) [29]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_ARITH_TAC),3,7,6,28,27;
          (x:num) - ((j:num) + 1) = (x:num) - (j:num) - 1 [30]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_ARITH_TAC),3,7,6,28,27;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (TRY (then_ BINOP_TAC AP_TERM_TAC)),3,7,6,28,27,29,30;
        (!(y:num).
             0 <= (y:num) /\ (y:num) <= (n:num) - (j:num) - 1
             ==> ((j:num) + 1 <= (j:num) + (y:num) + 1 /\
                  (j:num) + (y:num) + 1 <= (n:num)) /\
                 ((j:num) + (y:num) + 1) - ((j:num) + 1) = (y:num)) /\
        (!(x:num).
             (j:num) + 1 <= (x:num) /\ (x:num) <= (n:num)
             ==> (0 <= (x:num) - ((j:num) + 1) /\
                  (x:num) - ((j:num) + 1) <= (n:num) - (j:num) - 1) /\
                 (j:num) + (x:num) - ((j:num) + 1) + 1 = (x:num) /\
                 (complex_mul:real^2->real^2->real^2)
                 ((a:num->real^2)
                 ((j:num) + (x:num) - ((j:num) + 1) + 1))
                 ((complex_pow:real^2->num->real^2) (y:real^2)
                 ((x:num) - ((j:num) + 1))) =
                 (complex_mul:real^2->real^2->real^2)
                 ((a:num->real^2) (x:num))
                 ((complex_pow:real^2->num->real^2) (y:real^2)
                 ((x:num) - (j:num) - 1))) [31]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 7 (REPEAT STRIP_TAC),3,7,6,8,11,14,17,20,23,26;
        (!(y:num).
             (y:num) IN 0..(n:num) - (j:num) - 1
             ==> (\(k:num). (j:num) + (k:num) + 1) (y:num) IN
                 (j:num) + 1..(n:num) /\
                 (\(i:num). (i:num) - ((j:num) + 1))
                 ((\(k:num). (j:num) + (k:num) + 1) (y:num)) =
                 (y:num)) /\
        (!(x:num).
             (x:num) IN (j:num) + 1..(n:num)
             ==> (\(i:num). (i:num) - ((j:num) + 1)) (x:num) IN
                 0..(n:num) - (j:num) - 1 /\
                 (\(k:num). (j:num) + (k:num) + 1)
                 ((\(i:num). (i:num) - ((j:num) + 1)) (x:num)) =
                 (x:num) /\
                 (\(k:num).
                      (complex_mul:real^2->real^2->real^2)
                      ((a:num->real^2) ((j:num) + (k:num) + 1))
                      ((complex_pow:real^2->num->real^2) (y:real^2)
                      (k:num)))
                 ((\(i:num). (i:num) - ((j:num) + 1)) (x:num)) =
                 (\(i:num).
                      (complex_mul:real^2->real^2->real^2)
                      ((a:num->real^2) (i:num))
                      ((complex_pow:real^2->num->real^2) (y:real^2)
                      ((i:num) - (j:num) - 1)))
                 (x:num)) [32]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN_NUMSEG])),3,7,6,31;
        ?(h:num->num) (k:num->num).
            (!(y:num).
                 (y:num) IN 0..(n:num) - (j:num) - 1
                 ==> (k:num->num) (y:num) IN (j:num) + 1..(n:num) /\
                     (h:num->num) ((k:num->num) (y:num)) = (y:num)) /\
            (!(x:num).
                 (x:num) IN (j:num) + 1..(n:num)
                 ==> (h:num->num) (x:num) IN 0..(n:num) - (j:num) - 1 /\
                     (k:num->num) ((h:num->num) (x:num)) = (x:num) /\
                     (\(k:num).
                          (complex_mul:real^2->real^2->real^2)
                          ((a:num->real^2) ((j:num) + (k:num) + 1))
                          ((complex_pow:real^2->num->real^2) (y:real^2)
                          (k:num)))
                     ((h:num->num) (x:num)) =
                     (\(i:num).
                          (complex_mul:real^2->real^2->real^2)
                          ((a:num->real^2) (i:num))
                          ((complex_pow:real^2->num->real^2) (y:real^2)
                          ((i:num) - (j:num) - 1)))
                     (x:num)) [33]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "\\i. i - (j + 1)"; parse_term "\\k. j + k + 1"])),3,7,6,32;
        (vsum:(num->bool)->(num->real^2)->real^2)
        ((j:num) + 1..(n:num))
        (\(i:num).
             (complex_mul:real^2->real^2->real^2)
             ((a:num->real^2) (i:num))
             ((complex_pow:real^2->num->real^2) (y:real^2)
             ((i:num) - (j:num) - 1))) =
        (vsum:(num->bool)->(num->real^2)->real^2)
        (0..(n:num) - (j:num) - 1)
        (\(k:num).
             (complex_mul:real^2->real^2->real^2)
             ((a:num->real^2) ((j:num) + (k:num) + 1))
             ((complex_pow:real^2->num->real^2) (y:real^2) (k:num))) [34]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC VSUM_EQ_GENERAL_INVERSES),3,7,6,33;
        (complex_mul:real^2->real^2->real^2)
        ((vsum:(num->bool)->(num->real^2)->real^2)
         ((j:num) + 1..(n:num))
        (\(i:num).
             (complex_mul:real^2->real^2->real^2)
             ((a:num->real^2) (i:num))
             ((complex_pow:real^2->num->real^2) (y:real^2)
             ((i:num) - (j:num) - 1)))) =
        (complex_mul:real^2->real^2->real^2)
        ((vsum:(num->bool)->(num->real^2)->real^2)
         (0..(n:num) - (j:num) - 1)
        (\(k:num).
             (complex_mul:real^2->real^2->real^2)
             ((a:num->real^2) ((j:num) + (k:num) + 1))
             ((complex_pow:real^2->num->real^2) (y:real^2) (k:num)))) [35]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_TERM_TAC),3,7,6,34;
        (complex_mul:real^2->real^2->real^2)
        ((vsum:(num->bool)->(num->real^2)->real^2)
         ((j:num) + 1..(n:num))
        (\(i:num).
             (complex_mul:real^2->real^2->real^2)
             ((a:num->real^2) (i:num))
             ((complex_pow:real^2->num->real^2) (y:real^2)
             ((i:num) - (j:num) - 1))))
        ((complex_pow:real^2->num->real^2) (x:real^2) (j:num)) =
        (complex_mul:real^2->real^2->real^2)
        ((vsum:(num->bool)->(num->real^2)->real^2)
         (0..(n:num) - (j:num) - 1)
        (\(k:num).
             (complex_mul:real^2->real^2->real^2)
             ((a:num->real^2) ((j:num) + (k:num) + 1))
             ((complex_pow:real^2->num->real^2) (y:real^2) (k:num))))
        ((complex_pow:real^2->num->real^2) (x:real^2) (j:num)) [36]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_THM_TAC),3,7,6,35;
      qed
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [])),3,7,6,36;
    qed
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC)),3,5;
    !(x':num).
    0 <= (x':num) /\ (x':num) <= (n:num) - 1
    ==> (\(j:num).
       (complex_mul:real^2->real^2->real^2)
       ((vsum:(num->bool)->(num->real^2)->real^2)
        ((j:num) + 1..(n:num))
       (\(i:num).
            (complex_mul:real^2->real^2->real^2)
            ((a:num->real^2) (i:num))
            ((complex_pow:real^2->num->real^2) (y:real^2)
            ((i:num) - (j:num) - 1))))
       ((complex_pow:real^2->num->real^2) (x:real^2) (j:num)))
    (x':num) =
    (\(j:num).
       (complex_mul:real^2->real^2->real^2)
       ((vsum:(num->bool)->(num->real^2)->real^2)
        (0..(n:num) - (j:num) - 1)
       (\(k:num).
            (complex_mul:real^2->real^2->real^2)
            ((a:num->real^2) ((j:num) + (k:num) + 1))
            ((complex_pow:real^2->num->real^2) (y:real^2) (k:num))))
       ((complex_pow:real^2->num->real^2) (x:real^2) (j:num)))
    (x':num) [37]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "j:num"))),3,4;
    (vsum:(num->bool)->(num->real^2)->real^2) (0..(n:num) - 1)
    (\(j:num).
    (complex_mul:real^2->real^2->real^2)
    ((vsum:(num->bool)->(num->real^2)->real^2) ((j:num) + 1..(n:num))
    (\(i:num).
    (complex_mul:real^2->real^2->real^2) ((a:num->real^2) (i:num))
    ((complex_pow:real^2->num->real^2) (y:real^2)
    ((i:num) - (j:num) - 1))))
    ((complex_pow:real^2->num->real^2) (x:real^2) (j:num))) =
    (vsum:(num->bool)->(num->real^2)->real^2) (0..(n:num) - 1)
    (\(j:num).
    (complex_mul:real^2->real^2->real^2)
    ((vsum:(num->bool)->(num->real^2)->real^2) (0..(n:num) - (j:num) - 1)
    (\(k:num).
    (complex_mul:real^2->real^2->real^2)
    ((a:num->real^2) ((j:num) + (k:num) + 1))
    ((complex_pow:real^2->num->real^2) (y:real^2) (k:num))))
    ((complex_pow:real^2->num->real^2) (x:real^2) (j:num))) [38]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC VSUM_EQ_NUMSEG),3,37;
    (complex_mul:real^2->real^2->real^2)
    ((vector_sub:real^2->real^2->real^2) (x:real^2) (y:real^2))
    ((vsum:(num->bool)->(num->real^2)->real^2) (0..(n:num) - 1)
    (\(j:num).
    (complex_mul:real^2->real^2->real^2)
    ((vsum:(num->bool)->(num->real^2)->real^2) ((j:num) + 1..(n:num))
    (\(i:num).
    (complex_mul:real^2->real^2->real^2) ((a:num->real^2) (i:num))
    ((complex_pow:real^2->num->real^2) (y:real^2)
    ((i:num) - (j:num) - 1))))
    ((complex_pow:real^2->num->real^2) (x:real^2) (j:num)))) =
    (complex_mul:real^2->real^2->real^2)
    ((vector_sub:real^2->real^2->real^2) (x:real^2) (y:real^2))
    ((vsum:(num->bool)->(num->real^2)->real^2) (0..(n:num) - 1)
    (\(j:num).
    (complex_mul:real^2->real^2->real^2)
    ((vsum:(num->bool)->(num->real^2)->real^2) (0..(n:num) - (j:num) - 1)
    (\(k:num).
    (complex_mul:real^2->real^2->real^2)
    ((a:num->real^2) ((j:num) + (k:num) + 1))
    ((complex_pow:real^2->num->real^2) (y:real^2) (k:num))))
    ((complex_pow:real^2->num->real^2) (x:real^2) (j:num)))) [39]
      by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),3,38;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [COMPLEX_SUB_POLYFUN]),3,39;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let COMPLEX_POLYFUN_LINEAR_FACTOR = Miz3_inline.prove
 (`!a c n. ?b. !z. vsum(0..n) (\i. c(i) * z pow i) =
                   (z - a) * vsum(0..n-1) (\i. b(i) * z pow i) +
                    vsum(0..n) (\i. c(i) * a pow i)`,
  ("@binding:Multivariate/complexes.ml:1934:4:COMPLEX_POLYFUN_LINEAR_FACTOR:0", {miz|forall a c n.
    exists b.
        forall z.
            vsum (0..n) (\i. c i * z pow i) =
            (z - a) * vsum (0..n - 1) (\i. b i * z pow i) +
            vsum (0..n) (\i. c i * a pow i)
proof
  let a be real^2;
  let c be num->real^2;
  let n be num;
  exists b.
      forall z.
          vsum (0..n) (\i. c i * z pow i) -
          vsum (0..n) (\i. c i * a pow i) =
          (z - a) * vsum (0..n - 1) (\i. b i * z pow i) [sufficient]
  proof
    cases;
    suppose n = 0 [case_hyp];
      take (\(i :num).
       ((Cx :real->real^2)
        ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))));
      forall z. vec 0 = (z - a) * vec 0 [sufficient3] by REWRITE_TAC [COMPLEX_VEC_0; COMPLEX_MUL_RZERO];
      forall z.
          c 0 * Cx (&1) - c 0 * Cx (&1) =
          (z - a) * vsum (0..0 - 1) (\i. Cx (&0)) [sufficient2] by REWRITE_TAC [COMPLEX_SUB_REFL; GSYM COMPLEX_VEC_0; VSUM_0], sufficient3;
    qed by ASM_SIMP_TAC [VSUM_SING; NUMSEG_SING; complex_pow; COMPLEX_MUL_LZERO], case_hyp, sufficient2;
    suppose ~(n = 0) [case_hyp2];
      exists b.
          forall z.
              (z - a) *
              vsum (0..n - 1)
              (\j. vsum (j + 1..n) (\i. c i * a pow (i - j - 1)) * z pow j) =
              (z - a) * vsum (0..n - 1) (\i. b i * z pow i) [sufficient4]
      proof
        take \j. vsum (j + 1..n) (\i. c i * a pow (i - j - 1));
      qed by REWRITE_TAC [];
    qed by ASM_SIMP_TAC [COMPLEX_SUB_POLYFUN; LE_1], case_hyp2, sufficient4;
  end;
qed by REWRITE_TAC [GSYM COMPLEX_EQ_SUB_RADD], sufficient;
|miz}));;

let COMPLEX_POLYFUN_LINEAR_FACTOR_ROOT = Miz3_inline.prove
 (`!a c n. vsum(0..n) (\i. c(i) * a pow i) = Cx(&0)
           ==> ?b. !z. vsum(0..n) (\i. c(i) * z pow i) =
                      (z - a) * vsum(0..n-1) (\i. b(i) * z pow i)`,
  ("@binding:Multivariate/complexes.ml:1948:4:COMPLEX_POLYFUN_LINEAR_FACTOR_ROOT:0", {miz|forall a c n.
    vsum (0..n) (\i. c i * a pow i) = Cx (&0)
    ==> (exists b.
             forall z.
                 vsum (0..n) (\i. c i * z pow i) =
                 (z - a) * vsum (0..n - 1) (\i. b i * z pow i)) by MESON_TAC [COMPLEX_POLYFUN_LINEAR_FACTOR; COMPLEX_ADD_RID];
|miz}));;

let COMPLEX_POLYFUN_EXTREMAL_LEMMA = Miz3_inline.prove
 (`!c n e. &0 < e
           ==> ?M. !z. M <= norm(z)
                       ==> norm(vsum(0..n) (\i. c(i) * z pow i))
                               <= e * norm(z) pow (n + 1)`,
  ("@binding:Multivariate/complexes.ml:1954:4:COMPLEX_POLYFUN_EXTREMAL_LEMMA:0", {miz|!c n e. (&0 < e
==> (exists M.
         forall z.
             M <= norm z
             ==> norm (vsum (0..n) (\i. c i * z pow i)) <=
                 e * norm z pow (n + 1)))
proof
  let c be num->real^2;
  forall e.
      &0 < e
      ==> (exists M.
               forall z.
                   M <= norm z
                   ==> norm (vsum (0..0) (\i. c i * z pow i)) <=
                       e * norm z pow (0 + 1)) [base]
  proof
    forall e.
        &0 < e
        ==> (exists M.
                 forall z.
                     M <= norm z
                     ==> norm (c 0 * z pow 0) <= e * norm z pow (0 + 1)) [sufficient]
    proof
      let e be real;
      assume &0 < e [hyp];
      exists M.
          forall z.
              M <= (norm :real^2->real) z
              ==> (norm :real^2->real) (c 0) <= e * (norm :real^2->real) z [sufficient2]
      proof
        take norm (c 0) / e;
      qed by (ASM_SIMP_TAC [REAL_LE_LDIV_EQ] THEN REWRITE_TAC [REAL_MUL_AC]), hyp;
    qed by REWRITE_TAC [ADD_CLAUSES; complex_pow; REAL_POW_1; COMPLEX_MUL_RID], sufficient2;
  qed by SIMP_TAC [VSUM_CLAUSES_NUMSEG; LE_0], sufficient;
  now [step]
    let n be num;
    assume forall e.
        &0 < e
        ==> (exists M.
                 forall z.
                     M <= norm z
                     ==> norm (vsum (0..n) (\i. c i * z pow i)) <=
                         e * norm z pow (n + 1)) [hyp2];
    thus forall e.
        &0 < e
        ==> (exists M.
                 forall z.
                     M <= norm z
                     ==> norm (vsum (0..SUC n) (\i. c i * z pow i)) <=
                         e * norm z pow (SUC n + 1))
    proof
      forall e.
          &0 < e
          ==> (exists M.
                   forall z.
                       M <= norm z
                       ==> norm
                           (vsum (0..n) (\i. c i * z pow i) +
                            c (SUC n) * z pow SUC n) <=
                           e * norm z pow (SUC n + 1)) [sufficient3]
      proof
        let e be real;
        assume &0 < e [hyp3];
        (exists M.
             forall z.
                 M <= norm z
                 ==> norm (vsum (0..n) (\i. c i * z pow i)) <=
                     &1 / &2 * norm z pow (n + 1))
        ==> (exists M.
                 forall z.
                     M <= norm z
                     ==> norm
                         (vsum (0..n) (\i. c i * z pow i) +
                          c (SUC n) * z pow SUC n) <=
                         e * norm z pow (SUC n + 1)) [sufficient4]
        proof
          assume exists M.
              forall z.
                  M <= norm z
                  ==> norm (vsum (0..n) (\i. c i * z pow i)) <=
                      &1 / &2 * norm z pow (n + 1) [given];
          consider M such that forall z.
              M <= norm z
              ==> norm (vsum (0..n) (\i. c i * z pow i)) <=
                  &1 / &2 * norm z pow (n + 1) [given_fact] by MESON_TAC, given;
          take max M ((&1 / &2 + norm (c (n + 1))) / e);
          let z be real^2;
          M <= norm z /\ (&1 / &2 + norm (c (n + 1))) / e <= norm z
          ==> norm (vsum (0..n) (\i. c i * z pow i) + c (SUC n) * z pow SUC n) <=
              e * norm z pow (SUC n + 1) [sufficient5]
          proof
            assume M <= norm z /\ (&1 / &2 + norm (c (n + 1))) / e <= norm z [hyp4];
            M <= norm z
            ==> norm (vsum (0..n) (\i. c i * z pow i)) <=
                &1 / &2 * norm z pow (n + 1) [fact] by SPEC `z:complex`, given_fact;
            &1 / &2 + norm (c (n + 1)) <= e * norm z pow 1 /\
            &0 <= norm z pow (n + 1) [sufficient12] by (ONCE_REWRITE_TAC [REAL_MUL_SYM] THEN ASM_SIMP_TAC [GSYM REAL_LE_LDIV_EQ; REAL_POW_LE; NORM_POS_LE; REAL_POW_1]), hyp3, hyp4;
            (&1 / &2 + norm (c (n + 1))) * norm z pow (n + 1) <=
            (e * norm z pow 1) * norm z pow (n + 1) [sufficient11] by MATCH_MP_TAC REAL_LE_RMUL, sufficient12;
            (&1 / &2 + norm (c (n + 1))) * norm z pow (n + 1) <=
            e * norm z pow 1 * norm z pow (n + 1) [sufficient10] by REWRITE_TAC [REAL_MUL_ASSOC], sufficient11;
            (&1 / &2 + norm (c (n + 1))) * norm z pow (n + 1) <=
            e * norm z pow (1 + n + 1) [sufficient9] by GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [REAL_POW_ADD], hyp3, hyp4, sufficient10;
            &1 / &2 * norm z pow (n + 1) + norm (c (SUC n) * z pow SUC n) <=
            e * norm z pow (SUC n + 1) [sufficient8] by SIMP_TAC
              [ADD1;
              COMPLEX_NORM_MUL;
              COMPLEX_NORM_POW;
              GSYM REAL_ADD_RDISTRIB;
              ARITH_RULE `(n + 1) + 1 = 1 + n + 1`], hyp3, hyp4, sufficient9;
            norm (vsum (0..n) (\i. c i * z pow i)) <= &1 / &2 * norm z pow (n + 1)
            ==> norm (vsum (0..n) (\i. c i * z pow i) + c (SUC n) * z pow SUC n) <=
                e * norm z pow (SUC n + 1) [sufficient7] by MATCH_MP_TAC
              (NORM_ARITH
                 `a + norm(y) <= b ==> norm(x) <= a ==> norm(x + y) <= b`), sufficient8;
            (M <= norm z
             ==> norm (vsum (0..n) (\i. c i * z pow i)) <=
                 &1 / &2 * norm z pow (n + 1))
            ==> norm (vsum (0..n) (\i. c i * z pow i) + c (SUC n) * z pow SUC n) <=
                e * norm z pow (SUC n + 1) [sufficient6] by ASM_REWRITE_TAC [], hyp3, hyp4, sufficient7;
          qed by MATCH_MP_TAC, sufficient6, fact;
        qed by REWRITE_TAC [REAL_MAX_LE], sufficient5;
      qed by FIRST_X_ASSUM
        ((o) MP_TAC (C MATCH_MP (REAL_ARITH `&0 < &1 / &2`))), hyp2, hyp3, sufficient4;
    qed by SIMP_TAC [VSUM_CLAUSES_NUMSEG; LE_0], hyp2, sufficient3;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let COMPLEX_POLYFUN_EXTREMAL = Miz3_inline.prove
 (`!c n. (!k. k IN 1..n ==> c(k) = Cx(&0)) \/
         !B. eventually (\z. norm(vsum(0..n) (\i. c(i) * z pow i)) >= B)
                        at_infinity`,
  ("@binding:Multivariate/complexes.ml:1979:4:COMPLEX_POLYFUN_EXTREMAL:0", {miz|!c n. ((forall k. k IN 1..n ==> c k = Cx (&0)) \/
(forall B.
     eventually (\z. norm (vsum (0..n) (\i. c i * z pow i)) >= B)
     at_infinity))
proof
  let c be num->real^2;
  forall n.
      (forall m.
           m < n
           ==> (forall k. k IN 1..m ==> c k = Cx (&0)) \/
               (forall B.
                    eventually
                    (\z. norm (vsum (0..m) (\i. c i * z pow i)) >= B)
                    at_infinity))
      ==> (forall k. k IN 1..n ==> c k = Cx (&0)) \/
          (forall B.
               eventually
               (\z. norm (vsum (0..n) (\i. c i * z pow i)) >= B)
               at_infinity) [sufficient]
  proof
    let n be num;
    assume forall m.
        m < n
        ==> (forall k. k IN 1..m ==> c k = Cx (&0)) \/
            (forall B.
                 eventually
                 (\z. norm (vsum (0..m) (\i. c i * z pow i)) >= B)
                 at_infinity) [hyp];
    cases;
    suppose n = 0 [case_hyp];
    qed by ASM_REWRITE_TAC [NUMSEG_CLAUSES; ARITH; NOT_IN_EMPTY], case_hyp;
    suppose ~(n = 0) [case_hyp2];
      (forall k. k IN 1..n ==> c k = Cx (&0)) \/
      (forall B.
           eventually
           (\z. norm (vsum (n INSERT (0..n - 1)) (\i. c i * z pow i)) >= B)
           at_infinity) [sufficient4]
      proof
        cases;
        suppose c n = Cx (&0) [case_hyp3];
          n - 1 < n
          ==> (forall k. k IN 1..n - 1 ==> c k = Cx (&0)) \/
              (forall B.
                   eventually
                   (\z. norm (vsum (0..n - 1) (\i. c i * z pow i)) >= B)
                   at_infinity) [fact] by SPEC `n - 1`, hyp;
          n - 1 < n [first] by ASM_ARITH_TAC, case_hyp2;
          (forall k. k IN 1..n - 1 ==> c k = Cx (&0)) \/
          (forall B.
               eventually (\z. norm (vsum (0..n - 1) (\i. c i * z pow i)) >= B)
               at_infinity)
          ==> (forall k. k IN 1..n ==> c k = Cx (&0)) \/
              (forall B.
                   eventually
                   (\z.
                        norm (vsum (n INSERT (0..n - 1)) (\i. c i * z pow i)) >=
                        B)
                   at_infinity) [second]
          proof
            (forall k. 1 <= k /\ k <= n - 1 ==> c k = Cx (&0)) \/
            (forall B.
                 eventually (\z. norm (vsum (0..n - 1) (\i. c i * z pow i)) >= B)
                 at_infinity)
            ==> (forall k. k = n \/ 1 <= k /\ k <= n - 1 ==> c k = Cx (&0)) \/
                (forall B.
                     eventually
                     (\z.
                          norm
                          (if 0 <= n /\ n <= n - 1
                           then vsum (0..n - 1) (\i. c i * z pow i)
                           else c n * z pow n + vsum (0..n - 1) (\i. c i * z pow i)) >=
                          B)
                     at_infinity) [sufficient7] by (ASM_REWRITE_TAC [COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; COND_ID] THEN ASM_MESON_TAC []), case_hyp2, case_hyp3;
            (forall k. k IN 1..n - 1 ==> c k = Cx (&0)) \/
            (forall B.
                 eventually (\z. norm (vsum (0..n - 1) (\i. c i * z pow i)) >= B)
                 at_infinity)
            ==> (forall k. k IN n INSERT (1..n - 1) ==> c k = Cx (&0)) \/
                (forall B.
                     eventually
                     (\z.
                          norm (vsum (n INSERT (0..n - 1)) (\i. c i * z pow i)) >=
                          B)
                     at_infinity) [sufficient6] by SIMP_TAC [IN_INSERT; VSUM_CLAUSES; FINITE_NUMSEG; IN_NUMSEG], case_hyp2, case_hyp3, sufficient7;
          qed by ASM_SIMP_TAC [GSYM NUMSEG_RREC; LE_1], case_hyp2, case_hyp3, sufficient6;
          (n - 1 < n
           ==> (forall k. k IN 1..n - 1 ==> c k = Cx (&0)) \/
               (forall B.
                    eventually
                    (\z. norm (vsum (0..n - 1) (\i. c i * z pow i)) >= B)
                    at_infinity))
          ==> (forall k. k IN 1..n ==> c k = Cx (&0)) \/
              (forall B.
                   eventually
                   (\z.
                        norm (vsum (n INSERT (0..n - 1)) (\i. c i * z pow i)) >=
                        B)
                   at_infinity) [sufficient5] by ANTS_TAC, case_hyp2, case_hyp3, first, second;
        qed by MATCH_MP_TAC, sufficient5, fact;
        suppose ~(c n = Cx (&0)) [case_hyp4];
          (exists M.
               forall z.
                   M <= norm z
                   ==> norm (vsum (0..n - 1) (\i. c i * z pow i)) <=
                       norm (c n) / &2 * norm z pow n)
          ==> (forall B.
                   eventually
                   (\z.
                        norm
                        (c n * z pow n + vsum (0..n - 1) (\i. c i * z pow i)) >=
                        B)
                   at_infinity) [sufficient13]
          proof
            assume exists M.
                forall z.
                    M <= norm z
                    ==> norm (vsum (0..n - 1) (\i. c i * z pow i)) <=
                        norm (c n) / &2 * norm z pow n [given2];
            consider M such that forall z.
                M <= norm z
                ==> norm (vsum (0..n - 1) (\i. c i * z pow i)) <=
                    norm (c n) / &2 * norm z pow n [given_fact] by MESON_TAC, given2;
            let B be real;
            exists b.
                forall x.
                    norm x >= b
                    ==> norm (c n * x pow n + vsum (0..n - 1) (\i. c i * x pow i)) >=
                        B [sufficient14]
            proof
              take max M (max (&1) ((abs B + &1) / (norm (c n) / &2)));
              now [sufficient15]
                let z be real^2;
                thus norm z >= max M (max (&1) ((abs B + &1) / (norm (c n) / &2)))
                ==> norm (c n * z pow n + vsum (0..n - 1) (\i. c i * z pow i)) >= B
                proof
                  M <= norm z /\
                  &1 <= norm z /\
                  (abs B + &1) / (norm (c n) / &2) <= norm z
                  ==> B <= norm (c n * z pow n + vsum (0..n - 1) (\i. c i * z pow i)) [sufficient16]
                  proof
                    assume M <= norm z /\
                    &1 <= norm z /\
                    (abs B + &1) / (norm (c n) / &2) <= norm z [hyp2];
                    M <= norm z
                    ==> norm (vsum (0..n - 1) (\i. c i * z pow i)) <=
                        norm (c n) / &2 * norm z pow n [fact2] by SPEC `z:complex`, given_fact;
                    exists y. (abs B + &1) / (norm (c n) / &2) <= y /\ y <= norm z pow n [sufficient23]
                    proof
                      take norm z pow 1;
                      thus (abs B + &1) / (norm (c n) / &2) <= norm z pow 1 by ASM_REWRITE_TAC [REAL_POW_1], hyp, case_hyp2, case_hyp4, hyp2;
                      thus norm z pow 1 <= norm z pow n
                      proof
                        &1 <= norm z /\ 1 <= n [sufficient24] by ASM_SIMP_TAC [LE_1], hyp, case_hyp2, case_hyp4, hyp2;
                      qed by MATCH_MP_TAC REAL_POW_MONO, sufficient24;
                    end;
                    (abs B + &1) / (norm (c n) / &2) <= norm z pow n [sufficient22] by MATCH_MP_TAC REAL_LE_TRANS, sufficient23;
                    abs B + &1 <= norm z pow n * norm (c n) / &2 [sufficient21] by ASM_SIMP_TAC
                      [GSYM REAL_LE_LDIV_EQ; COMPLEX_NORM_NZ; REAL_LT_DIV; REAL_OF_NUM_LT; ARITH], hyp, case_hyp2, case_hyp4, hyp2, sufficient22;
                    abs B + &1 <=
                    norm (c n) * norm z pow n - norm (c n) / &2 * norm z pow n [sufficient20] by REWRITE_TAC [REAL_ARITH `c * x - c / &2 * x = x * c / &2`], sufficient21;
                    abs B + &1 <= norm (c n * z pow n) - norm (c n) / &2 * norm z pow n [sufficient19] by REWRITE_TAC [COMPLEX_NORM_MUL; COMPLEX_NORM_POW], sufficient20;
                    norm (vsum (0..n - 1) (\i. c i * z pow i)) <=
                    norm (c n) / &2 * norm z pow n
                    ==> B <= norm (c n * z pow n + vsum (0..n - 1) (\i. c i * z pow i)) [sufficient18] by MATCH_MP_TAC
                      (NORM_ARITH
                         `abs b + &1 <= norm(y) - a ==> norm(x) <= a ==> b <= norm(y + x)`), sufficient19;
                    (M <= norm z
                     ==> norm (vsum (0..n - 1) (\i. c i * z pow i)) <=
                         norm (c n) / &2 * norm z pow n)
                    ==> B <= norm (c n * z pow n + vsum (0..n - 1) (\i. c i * z pow i)) [sufficient17] by ASM_REWRITE_TAC [], hyp, case_hyp2, case_hyp4, hyp2, sufficient18;
                  qed by MATCH_MP_TAC, sufficient17, fact2;
                qed by REWRITE_TAC [real_ge; REAL_MAX_LE], sufficient16;
              end;
            qed by X_GEN_TAC `z:complex`, hyp, case_hyp2, case_hyp4, given_fact, sufficient15;
          qed by REWRITE_TAC [EVENTUALLY_AT_INFINITY], sufficient14;
          (exists M.
               forall z.
                   M <= norm z
                   ==> norm (vsum (0..n - 1) (\i. c i * z pow i)) <=
                       norm (c n) / &2 * norm z pow n)
          ==> (forall B.
                   eventually
                   (\z.
                        norm
                        (if 0 <= n /\ n <= n - 1
                         then vsum (0..n - 1) (\i. c i * z pow i)
                         else c n * z pow n + vsum (0..n - 1) (\i. c i * z pow i)) >=
                        B)
                   at_infinity) [sufficient12] by ASM_SIMP_TAC [ARITH_RULE `~(n = 0) ==> ~(n <= n - 1)`], hyp, case_hyp2, case_hyp4, sufficient13;
          (exists M.
               forall z.
                   M <= norm z
                   ==> norm (vsum (0..n - 1) (\i. c i * z pow i)) <=
                       norm (c n) / &2 * norm z pow n)
          ==> (forall B.
                   eventually
                   (\z.
                        norm (vsum (n INSERT (0..n - 1)) (\i. c i * z pow i)) >=
                        B)
                   at_infinity) [sufficient11] by SIMP_TAC [IN_INSERT; VSUM_CLAUSES; FINITE_NUMSEG; IN_NUMSEG], hyp, case_hyp2, case_hyp4, sufficient12;
          (&0 < norm (c n) / &2
           ==> (exists M.
                    forall z.
                        M <= norm z
                        ==> norm (vsum (0..n - 1) (\i. c i * z pow i)) <=
                            norm (c n) / &2 * norm z pow n))
          ==> (forall B.
                   eventually
                   (\z.
                        norm (vsum (n INSERT (0..n - 1)) (\i. c i * z pow i)) >=
                        B)
                   at_infinity) [sufficient10] by ASM_SIMP_TAC [COMPLEX_NORM_NZ; REAL_LT_DIV; REAL_OF_NUM_LT; ARITH], hyp, case_hyp2, case_hyp4, sufficient11;
          (&0 < norm (c n) / &2
           ==> (exists M.
                    forall z.
                        M <= norm z
                        ==> norm (vsum (0..n - 1) (\i. c i * z pow i)) <=
                            norm (c n) / &2 * norm z pow (n - 1 + 1)))
          ==> (forall B.
                   eventually
                   (\z.
                        norm (vsum (n INSERT (0..n - 1)) (\i. c i * z pow i)) >=
                        B)
                   at_infinity) [sufficient9] by ASM_SIMP_TAC [SUB_ADD; LE_1], hyp, case_hyp2, case_hyp4, sufficient10;
          forall B.
              eventually
              (\z. norm (vsum (n INSERT (0..n - 1)) (\i. c i * z pow i)) >= B)
              at_infinity [sufficient8] by MP_TAC
            (ISPECL
               [`c:num->complex`;
               `n - 1`;
               `norm(c(n:num):complex) / &2`] COMPLEX_POLYFUN_EXTREMAL_LEMMA), hyp, case_hyp2, case_hyp4, sufficient9;
        qed by DISJ2_TAC, hyp, case_hyp2, case_hyp4, sufficient8;
      end;
      0 <= n
      ==> (forall k. k IN 1..n ==> c k = Cx (&0)) \/
          (forall B.
               eventually
               (\z.
                    norm (vsum (n INSERT (0..n - 1)) (\i. c i * z pow i)) >=
                    B)
               at_infinity) [sufficient3] by DISCH_THEN (K ALL_TAC), hyp, case_hyp2, sufficient4;
      0 <= n
      ==> (forall k. k IN 1..n ==> c k = Cx (&0)) \/
          (forall B.
               eventually (\z. norm (vsum (0..n) (\i. c i * z pow i)) >= B)
               at_infinity) [sufficient2] by SIMP_TAC [GSYM NUMSEG_RREC], hyp, case_hyp2, sufficient3;
    qed by MP_TAC (ARITH_RULE `0 <= n`), hyp, case_hyp2, sufficient2;
  end;
qed by MATCH_MP_TAC num_WF, sufficient;
|miz}));;

let COMPLEX_POLYFUN_ROOTBOUND = Miz3_inline.prove
 (`!n c. ~(!i. i IN 0..n ==> c(i) = Cx(&0))
         ==> FINITE {z | vsum(0..n) (\i. c(i) * z pow i) = Cx(&0)} /\
             CARD {z | vsum(0..n) (\i. c(i) * z pow i) = Cx(&0)} <= n`,
  ("@binding:Multivariate/complexes.ml:2015:4:COMPLEX_POLYFUN_ROOTBOUND:0", {miz|!(n:num) (c:num->real^2).
    ~(!(i:num).
          (i:num) IN 0..(n:num)
          ==> (c:num->real^2) (i:num) =
              (Cx:real->real^2) ((real_of_num:num->real)0))
    ==> (FINITE:(real^2->bool)->bool)
        {(z:real^2) | (vsum:(num->bool)->(num->real^2)->real^2)
                      (0..(n:num))
                      (\(i:num).
                           (complex_mul:real^2->real^2->real^2)
                           ((c:num->real^2) (i:num))
                           ((complex_pow:real^2->num->real^2)
                            (z:real^2)
                           (i:num))) =
                      (Cx:real->real^2) ((real_of_num:num->real)0)} /\
        (CARD:(real^2->bool)->num)
        {(z:real^2) | (vsum:(num->bool)->(num->real^2)->real^2)
                      (0..(n:num))
                      (\(i:num).
                           (complex_mul:real^2->real^2->real^2)
                           ((c:num->real^2) (i:num))
                           ((complex_pow:real^2->num->real^2)
                            (z:real^2)
                           (i:num))) =
                      (Cx:real->real^2) ((real_of_num:num->real)0)} <=
        (n:num) [1]
proof
  !(c:num->real^2).
      (!(i:num).
           (i:num) IN 0..0
           ==> (c:num->real^2) (i:num) =
               (Cx:real->real^2) ((real_of_num:num->real)0)) \/
      (FINITE:(real^2->bool)->bool)
      {(z:real^2) | (vsum:(num->bool)->(num->real^2)->real^2) (0..0)
                    (\(i:num).
                         (complex_mul:real^2->real^2->real^2)
                         ((c:num->real^2) (i:num))
                         ((complex_pow:real^2->num->real^2) (z:real^2)
                         (i:num))) =
                    (Cx:real->real^2) ((real_of_num:num->real)0)} /\
      (CARD:(real^2->bool)->num)
      {(z:real^2) | (vsum:(num->bool)->(num->real^2)->real^2) (0..0)
                    (\(i:num).
                         (complex_mul:real^2->real^2->real^2)
                         ((c:num->real^2) (i:num))
                         ((complex_pow:real^2->num->real^2) (z:real^2)
                         (i:num))) =
                    (Cx:real->real^2) ((real_of_num:num->real)0)} <=
      0 [2]
  proof
    let c be num->real^2;
    (c:num->real^2) 0 = (Cx:real->real^2) ((real_of_num:num->real)0)
    ==> (!(i:num).
    (i:num) = 0
    ==> (c:num->real^2) 0 = (Cx:real->real^2) ((real_of_num:num->real)0)) \/
    (FINITE:(real^2->bool)->bool)
    {(z:real^2) | (complex_mul:real^2->real^2->real^2) ((c:num->real^2) 0)
            ((Cx:real->real^2) ((real_of_num:num->real)1)) =
            (Cx:real->real^2) ((real_of_num:num->real)0)} /\
    (CARD:(real^2->bool)->num)
    {(z:real^2) | (complex_mul:real^2->real^2->real^2) ((c:num->real^2) 0)
            ((Cx:real->real^2) ((real_of_num:num->real)1)) =
            (Cx:real->real^2) ((real_of_num:num->real)0)} <=
    0 [3]
    proof
      assume (c:num->real^2) 0 =
             (Cx:real->real^2) ((real_of_num:num->real)0) [4];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [COMPLEX_MUL_RID]),4;
    ~((c:num->real^2) 0 = (Cx:real->real^2) ((real_of_num:num->real)0))
    ==> (!(i:num).
    (i:num) = 0
    ==> (c:num->real^2) 0 = (Cx:real->real^2) ((real_of_num:num->real)0)) \/
    (FINITE:(real^2->bool)->bool)
    {(z:real^2) | (complex_mul:real^2->real^2->real^2) ((c:num->real^2) 0)
            ((Cx:real->real^2) ((real_of_num:num->real)1)) =
            (Cx:real->real^2) ((real_of_num:num->real)0)} /\
    (CARD:(real^2->bool)->num)
    {(z:real^2) | (complex_mul:real^2->real^2->real^2) ((c:num->real^2) 0)
            ((Cx:real->real^2) ((real_of_num:num->real)1)) =
            (Cx:real->real^2) ((real_of_num:num->real)0)} <=
    0 [5]
    proof
      assume ~((c:num->real^2) 0 =
               (Cx:real->real^2) ((real_of_num:num->real)0)) [6];
      (!(i:num). ~((i:num) = 0)) \/
      (FINITE:(real^2->bool)->bool) {(z:real^2) | (F:bool)} /\
      (CARD:(real^2->bool)->num) {(z:real^2) | (F:bool)} <= 0 [7]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [EMPTY_GSPEC; FINITE_RULES; CARD_CLAUSES; LE_REFL]),6;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [COMPLEX_MUL_RID]),6,7;
    (!(i:num).
    (i:num) = 0
    ==> (c:num->real^2) 0 = (Cx:real->real^2) ((real_of_num:num->real)0)) \/
    (FINITE:(real^2->bool)->bool)
    {(z:real^2) | (complex_mul:real^2->real^2->real^2) ((c:num->real^2) 0)
        ((Cx:real->real^2) ((real_of_num:num->real)1)) =
        (Cx:real->real^2) ((real_of_num:num->real)0)} /\
    (CARD:(real^2->bool)->num)
    {(z:real^2) | (complex_mul:real^2->real^2->real^2) ((c:num->real^2) 0)
        ((Cx:real->real^2) ((real_of_num:num->real)1)) =
        (Cx:real->real^2) ((real_of_num:num->real)0)} <=
    0 [8]
      by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "c 0 = Cx(&0)")),3,5;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [NUMSEG_SING; VSUM_SING; IN_SING; complex_pow]),8;
  !(n:num).
      (!(c:num->real^2).
           (!(i:num).
                (i:num) IN 0..(n:num)
                ==> (c:num->real^2) (i:num) =
                    (Cx:real->real^2) ((real_of_num:num->real)0)) \/
           (FINITE:(real^2->bool)->bool)
           {(z:real^2) | (vsum:(num->bool)->(num->real^2)->real^2)
                         (0..(n:num))
                         (\(i:num).
                              (complex_mul:real^2->real^2->real^2)
                              ((c:num->real^2) (i:num))
                              ((complex_pow:real^2->num->real^2)
                               (z:real^2)
                              (i:num))) =
                         (Cx:real->real^2) ((real_of_num:num->real)0)} /\
           (CARD:(real^2->bool)->num)
           {(z:real^2) | (vsum:(num->bool)->(num->real^2)->real^2)
                         (0..(n:num))
                         (\(i:num).
                              (complex_mul:real^2->real^2->real^2)
                              ((c:num->real^2) (i:num))
                              ((complex_pow:real^2->num->real^2)
                               (z:real^2)
                              (i:num))) =
                         (Cx:real->real^2) ((real_of_num:num->real)0)} <=
           (n:num))
      ==> (!(c:num->real^2).
               (!(i:num).
                    (i:num) IN 0..(SUC:num->num) (n:num)
                    ==> (c:num->real^2) (i:num) =
                        (Cx:real->real^2) ((real_of_num:num->real)0)) \/
               (FINITE:(real^2->bool)->bool)
               {(z:real^2) | (vsum:(num->bool)->(num->real^2)->real^2)
                             (0..(SUC:num->num) (n:num))
                             (\(i:num).
                                  (complex_mul:real^2->real^2->real^2)
                                  ((c:num->real^2) (i:num))
                                  ((complex_pow:real^2->num->real^2)
                                   (z:real^2)
                                  (i:num))) =
                             (Cx:real->real^2)
                             ((real_of_num:num->real)0)} /\
               (CARD:(real^2->bool)->num)
               {(z:real^2) | (vsum:(num->bool)->(num->real^2)->real^2)
                             (0..(SUC:num->num) (n:num))
                             (\(i:num).
                                  (complex_mul:real^2->real^2->real^2)
                                  ((c:num->real^2) (i:num))
                                  ((complex_pow:real^2->num->real^2)
                                   (z:real^2)
                                  (i:num))) =
                             (Cx:real->real^2)
                             ((real_of_num:num->real)0)} <=
               (SUC:num->num) (n:num)) [9]
  proof
    let n be num;
    assume !(c:num->real^2).
               (!(i:num).
                    (i:num) IN 0..(n:num)
                    ==> (c:num->real^2) (i:num) =
                        (Cx:real->real^2) ((real_of_num:num->real)0)) \/
               (FINITE:(real^2->bool)->bool)
               {(z:real^2) | (vsum:(num->bool)->(num->real^2)->real^2)
                             (0..(n:num))
                             (\(i:num).
                                  (complex_mul:real^2->real^2->real^2)
                                  ((c:num->real^2) (i:num))
                                  ((complex_pow:real^2->num->real^2)
                                   (z:real^2)
                                  (i:num))) =
                             (Cx:real->real^2)
                             ((real_of_num:num->real)0)} /\
               (CARD:(real^2->bool)->num)
               {(z:real^2) | (vsum:(num->bool)->(num->real^2)->real^2)
                             (0..(n:num))
                             (\(i:num).
                                  (complex_mul:real^2->real^2->real^2)
                                  ((c:num->real^2) (i:num))
                                  ((complex_pow:real^2->num->real^2)
                                   (z:real^2)
                                  (i:num))) =
                             (Cx:real->real^2)
                             ((real_of_num:num->real)0)} <=
               (n:num) [10];
    !(c:num->real^2).
    (!(i:num).
    (i:num) IN 0..(SUC:num->num) (n:num)
    ==> (c:num->real^2) (i:num) =
       (Cx:real->real^2) ((real_of_num:num->real)0)) \/
    (FINITE:(real^2->bool)->bool)
    {(z:real^2) | (vsum:(num->bool)->(num->real^2)->real^2)
            (0..(SUC:num->num) (n:num))
            (\(i:num).
                 (complex_mul:real^2->real^2->real^2)
                 ((c:num->real^2) (i:num))
                 ((complex_pow:real^2->num->real^2) (z:real^2) (i:num))) =
            (Cx:real->real^2) ((real_of_num:num->real)0)} /\
    (CARD:(real^2->bool)->num)
    {(z:real^2) | (vsum:(num->bool)->(num->real^2)->real^2)
            (0..(SUC:num->num) (n:num))
            (\(i:num).
                 (complex_mul:real^2->real^2->real^2)
                 ((c:num->real^2) (i:num))
                 ((complex_pow:real^2->num->real^2) (z:real^2) (i:num))) =
            (Cx:real->real^2) ((real_of_num:num->real)0)} <=
    (SUC:num->num) (n:num) [11]
    proof
      let c be num->real^2;
      {(z:real^2) | (vsum:(num->bool)->(num->real^2)->real^2)
                    (0..(SUC:num->num) (n:num))
                    (\(i:num).
                         (complex_mul:real^2->real^2->real^2)
                         ((c:num->real^2) (i:num))
                         ((complex_pow:real^2->num->real^2) (z:real^2)
                         (i:num))) =
                    (Cx:real->real^2) ((real_of_num:num->real)0)} =
      {}
      ==> (!(i:num).
               (i:num) IN 0..(SUC:num->num) (n:num)
               ==> (c:num->real^2) (i:num) =
                   (Cx:real->real^2) ((real_of_num:num->real)0)) \/
          (FINITE:(real^2->bool)->bool)
          {(z:real^2) | (vsum:(num->bool)->(num->real^2)->real^2)
                        (0..(SUC:num->num) (n:num))
                        (\(i:num).
                             (complex_mul:real^2->real^2->real^2)
                             ((c:num->real^2) (i:num))
                             ((complex_pow:real^2->num->real^2)
                              (z:real^2)
                             (i:num))) =
                        (Cx:real->real^2) ((real_of_num:num->real)0)} /\
          (CARD:(real^2->bool)->num)
          {(z:real^2) | (vsum:(num->bool)->(num->real^2)->real^2)
                        (0..(SUC:num->num) (n:num))
                        (\(i:num).
                             (complex_mul:real^2->real^2->real^2)
                             ((c:num->real^2) (i:num))
                             ((complex_pow:real^2->num->real^2)
                              (z:real^2)
                             (i:num))) =
                        (Cx:real->real^2) ((real_of_num:num->real)0)} <=
          (SUC:num->num) (n:num) [12]
      proof
        assume {(z:real^2) | (vsum:(num->bool)->(num->real^2)->real^2)
                             (0..(SUC:num->num) (n:num))
                             (\(i:num).
                                  (complex_mul:real^2->real^2->real^2)
                                  ((c:num->real^2) (i:num))
                                  ((complex_pow:real^2->num->real^2)
                                   (z:real^2)
                                  (i:num))) =
                             (Cx:real->real^2)
                             ((real_of_num:num->real)0)} =
               {} [13];
      qed
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [FINITE_RULES; CARD_CLAUSES; LE_0]),10,13;
      ~({(z:real^2) | (vsum:(num->bool)->(num->real^2)->real^2)
                      (0..(SUC:num->num) (n:num))
                      (\(i:num).
                           (complex_mul:real^2->real^2->real^2)
                           ((c:num->real^2) (i:num))
                           ((complex_pow:real^2->num->real^2)
                            (z:real^2)
                           (i:num))) =
                      (Cx:real->real^2) ((real_of_num:num->real)0)} =
        {})
      ==> (!(i:num).
               (i:num) IN 0..(SUC:num->num) (n:num)
               ==> (c:num->real^2) (i:num) =
                   (Cx:real->real^2) ((real_of_num:num->real)0)) \/
          (FINITE:(real^2->bool)->bool)
          {(z:real^2) | (vsum:(num->bool)->(num->real^2)->real^2)
                        (0..(SUC:num->num) (n:num))
                        (\(i:num).
                             (complex_mul:real^2->real^2->real^2)
                             ((c:num->real^2) (i:num))
                             ((complex_pow:real^2->num->real^2)
                              (z:real^2)
                             (i:num))) =
                        (Cx:real->real^2) ((real_of_num:num->real)0)} /\
          (CARD:(real^2->bool)->num)
          {(z:real^2) | (vsum:(num->bool)->(num->real^2)->real^2)
                        (0..(SUC:num->num) (n:num))
                        (\(i:num).
                             (complex_mul:real^2->real^2->real^2)
                             ((c:num->real^2) (i:num))
                             ((complex_pow:real^2->num->real^2)
                              (z:real^2)
                             (i:num))) =
                        (Cx:real->real^2) ((real_of_num:num->real)0)} <=
          (SUC:num->num) (n:num) [14]
      proof
        assume ~({(z:real^2) | (vsum:(num->bool)->(num->real^2)->real^2)
                               (0..(SUC:num->num) (n:num))
                               (\(i:num).
                                    (complex_mul:real^2->real^2->real^2)
                                    ((c:num->real^2) (i:num))
                                    ((complex_pow:real^2->num->real^2)
                                     (z:real^2)
                                    (i:num))) =
                               (Cx:real->real^2)
                               ((real_of_num:num->real)0)} =
                 {}) [15];
        !(a:real^2).
            (a:real^2) IN
            {(z:real^2) | (vsum:(num->bool)->(num->real^2)->real^2)
                          (0..(SUC:num->num) (n:num))
                          (\(i:num).
                               (complex_mul:real^2->real^2->real^2)
                               ((c:num->real^2) (i:num))
                               ((complex_pow:real^2->num->real^2)
                                (z:real^2)
                               (i:num))) =
                          (Cx:real->real^2) ((real_of_num:num->real)0)}
            ==> (!(i:num).
                     (i:num) IN 0..(SUC:num->num) (n:num)
                     ==> (c:num->real^2) (i:num) =
                         (Cx:real->real^2) ((real_of_num:num->real)0)) \/
                (FINITE:(real^2->bool)->bool)
                {(z:real^2) | (vsum:(num->bool)->(num->real^2)->real^2)
                              (0..(SUC:num->num) (n:num))
                              (\(i:num).
                                   (complex_mul:real^2->real^2->real^2)
                                   ((c:num->real^2) (i:num))
                                   ((complex_pow:real^2->num->real^2)
                                    (z:real^2)
                                   (i:num))) =
                              (Cx:real->real^2)
                              ((real_of_num:num->real)0)} /\
                (CARD:(real^2->bool)->num)
                {(z:real^2) | (vsum:(num->bool)->(num->real^2)->real^2)
                              (0..(SUC:num->num) (n:num))
                              (\(i:num).
                                   (complex_mul:real^2->real^2->real^2)
                                   ((c:num->real^2) (i:num))
                                   ((complex_pow:real^2->num->real^2)
                                    (z:real^2)
                                   (i:num))) =
                              (Cx:real->real^2)
                              ((real_of_num:num->real)0)} <=
                (SUC:num->num) (n:num) [16]
        proof
          let a be real^2;
          (vsum:(num->bool)->(num->real^2)->real^2)
          (0..(SUC:num->num) (n:num))
          (\(i:num).
               (complex_mul:real^2->real^2->real^2)
               ((c:num->real^2) (i:num))
               ((complex_pow:real^2->num->real^2) (a:real^2) (i:num))) =
          (Cx:real->real^2) ((real_of_num:num->real)0)
          ==> (!(i:num).
                   (i:num) IN 0..(SUC:num->num) (n:num)
                   ==> (c:num->real^2) (i:num) =
                       (Cx:real->real^2) ((real_of_num:num->real)0)) \/
              (FINITE:(real^2->bool)->bool)
              {(z:real^2) | (vsum:(num->bool)->(num->real^2)->real^2)
                            (0..(SUC:num->num) (n:num))
                            (\(i:num).
                                 (complex_mul:real^2->real^2->real^2)
                                 ((c:num->real^2) (i:num))
                                 ((complex_pow:real^2->num->real^2)
                                  (z:real^2)
                                 (i:num))) =
                            (Cx:real->real^2)
                            ((real_of_num:num->real)0)} /\
              (CARD:(real^2->bool)->num)
              {(z:real^2) | (vsum:(num->bool)->(num->real^2)->real^2)
                            (0..(SUC:num->num) (n:num))
                            (\(i:num).
                                 (complex_mul:real^2->real^2->real^2)
                                 ((c:num->real^2) (i:num))
                                 ((complex_pow:real^2->num->real^2)
                                  (z:real^2)
                                 (i:num))) =
                            (Cx:real->real^2)
                            ((real_of_num:num->real)0)} <=
              (SUC:num->num) (n:num) [17]
          proof
            assume (vsum:(num->bool)->(num->real^2)->real^2)
                   (0..(SUC:num->num) (n:num))
                   (\(i:num).
                        (complex_mul:real^2->real^2->real^2)
                        ((c:num->real^2) (i:num))
                        ((complex_pow:real^2->num->real^2) (a:real^2)
                        (i:num))) =
                   (Cx:real->real^2) ((real_of_num:num->real)0) [18];
            !(b:num->real^2).
                (!(z:real^2).
                     (vsum:(num->bool)->(num->real^2)->real^2)
                     (0..(SUC:num->num) (n:num))
                     (\(i:num).
                          (complex_mul:real^2->real^2->real^2)
                          ((c:num->real^2) (i:num))
                          ((complex_pow:real^2->num->real^2) (z:real^2)
                          (i:num))) =
                     (complex_mul:real^2->real^2->real^2)
                     ((vector_sub:real^2->real^2->real^2) (z:real^2)
                     (a:real^2))
                     ((vsum:(num->bool)->(num->real^2)->real^2)
                      (0..(SUC:num->num) (n:num) - 1)
                     (\(i:num).
                          (complex_mul:real^2->real^2->real^2)
                          ((b:num->real^2) (i:num))
                          ((complex_pow:real^2->num->real^2) (z:real^2)
                          (i:num)))))
                ==> (!(i:num).
                         (i:num) IN 0..(SUC:num->num) (n:num)
                         ==> (c:num->real^2) (i:num) =
                             (Cx:real->real^2)
                             ((real_of_num:num->real)0)) \/
                    (FINITE:(real^2->bool)->bool)
                    {(z:real^2) | (vsum:(num->bool)->(num->real^2)->real^2)
                                  (0..(SUC:num->num) (n:num))
                                  (\(i:num).
                                       (complex_mul:real^2->real^2->real^2)
                                       ((c:num->real^2) (i:num))
                                       ((complex_pow:real^2->num->real^2)
                                        (z:real^2)
                                       (i:num))) =
                                  (Cx:real->real^2)
                                  ((real_of_num:num->real)0)} /\
                    (CARD:(real^2->bool)->num)
                    {(z:real^2) | (vsum:(num->bool)->(num->real^2)->real^2)
                                  (0..(SUC:num->num) (n:num))
                                  (\(i:num).
                                       (complex_mul:real^2->real^2->real^2)
                                       ((c:num->real^2) (i:num))
                                       ((complex_pow:real^2->num->real^2)
                                        (z:real^2)
                                       (i:num))) =
                                  (Cx:real->real^2)
                                  ((real_of_num:num->real)0)} <=
                    (SUC:num->num) (n:num) [19]
            proof
              let b be num->real^2;
              assume !(z:real^2).
                         (vsum:(num->bool)->(num->real^2)->real^2)
                         (0..(SUC:num->num) (n:num))
                         (\(i:num).
                              (complex_mul:real^2->real^2->real^2)
                              ((c:num->real^2) (i:num))
                              ((complex_pow:real^2->num->real^2)
                               (z:real^2)
                              (i:num))) =
                         (complex_mul:real^2->real^2->real^2)
                         ((vector_sub:real^2->real^2->real^2)
                          (z:real^2)
                         (a:real^2))
                         ((vsum:(num->bool)->(num->real^2)->real^2)
                          (0..(SUC:num->num) (n:num) - 1)
                         (\(i:num).
                              (complex_mul:real^2->real^2->real^2)
                              ((b:num->real^2) (i:num))
                              ((complex_pow:real^2->num->real^2)
                               (z:real^2)
                              (i:num)))) [20];
              (!(i:num).
                   (i:num) IN 0..(n:num)
                   ==> (b:num->real^2) (i:num) =
                       (Cx:real->real^2) ((real_of_num:num->real)0))
              ==> (!(i:num).
                       (i:num) IN 0..(SUC:num->num) (n:num)
                       ==> (c:num->real^2) (i:num) =
                           (Cx:real->real^2) ((real_of_num:num->real)0)) \/
                  (FINITE:(real^2->bool)->bool)
                  ((a:real^2) INSERT
                   {(z:real^2) | (vsum:(num->bool)->(num->real^2)->real^2)
                                 (0..(n:num))
                                 (\(i:num).
                                      (complex_mul:real^2->real^2->real^2)
                                      ((b:num->real^2) (i:num))
                                      ((complex_pow:real^2->num->real^2)
                                       (z:real^2)
                                      (i:num))) =
                                 (Cx:real->real^2)
                                 ((real_of_num:num->real)0)}) /\
                  (CARD:(real^2->bool)->num)
                  ((a:real^2) INSERT
                   {(z:real^2) | (vsum:(num->bool)->(num->real^2)->real^2)
                                 (0..(n:num))
                                 (\(i:num).
                                      (complex_mul:real^2->real^2->real^2)
                                      ((b:num->real^2) (i:num))
                                      ((complex_pow:real^2->num->real^2)
                                       (z:real^2)
                                      (i:num))) =
                                 (Cx:real->real^2)
                                 ((real_of_num:num->real)0)}) <=
                  (SUC:num->num) (n:num) [21]
              proof
                assume !(i:num).
                           (i:num) IN 0..(n:num)
                           ==> (b:num->real^2) (i:num) =
                               (Cx:real->real^2)
                               ((real_of_num:num->real)0) [22];
                !(i:num).
                    (i:num) <= (SUC:num->num) (n:num)
                    ==> (!(k:num).
                             1 <= (k:num) /\
                             (k:num) <= (SUC:num->num) (n:num)
                             ==> (c:num->real^2) (k:num) =
                                 (Cx:real->real^2)
                                 ((real_of_num:num->real)0))
                    ==> (c:num->real^2) 0 =
                        (Cx:real->real^2) ((real_of_num:num->real)0)
                    ==> (c:num->real^2) (i:num) =
                        (Cx:real->real^2) ((real_of_num:num->real)0) [23]
                proof
                  let i be num;
                  assume (i:num) <= (SUC:num->num) (n:num) [24];
                  assume !(k:num).
                             1 <= (k:num) /\
                             (k:num) <= (SUC:num->num) (n:num)
                             ==> (c:num->real^2) (k:num) =
                                 (Cx:real->real^2)
                                 ((real_of_num:num->real)0) [25];
                  assume (c:num->real^2) 0 =
                         (Cx:real->real^2) ((real_of_num:num->real)0) [26];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [LE_1]),18,22,26,25,24;
                !(i:num).
                    (i:num) <= (SUC:num->num) (n:num)
                    ==> (!(B:real).
                             ?(b:real).
                                 !(x:real^2).
                                     (real_le:real->real->bool)
                                     (b:real)
                                     ((vector_norm:real^2->real)
                                     (x:real^2))
                                     ==> (real_le:real->real->bool)
                                         (B:real)
                                         ((real_of_num:num->real)0))
                    ==> (c:num->real^2) 0 =
                        (Cx:real->real^2) ((real_of_num:num->real)0)
                    ==> (c:num->real^2) (i:num) =
                        (Cx:real->real^2) ((real_of_num:num->real)0) [27]
                proof
                  let i be num;
                  assume (i:num) <= (SUC:num->num) (n:num) [28];
                  assume !(B:real).
                             ?(b:real).
                                 !(x:real^2).
                                     (real_le:real->real->bool)
                                     (b:real)
                                     ((vector_norm:real^2->real)
                                     (x:real^2))
                                     ==> (real_le:real->real->bool)
                                         (B:real)
                                         ((real_of_num:num->real)0) [29];
                  assume (c:num->real^2) 0 =
                         (Cx:real->real^2) ((real_of_num:num->real)0) [30];
                  !(b:real).
                      ?(x:real^2).
                          (real_le:real->real->bool) (b:real)
                          ((vector_norm:real^2->real) (x:real^2)) [31]
                  proof
                    let b be real;
                    ((real_le:real->real->bool)
                     ((real_of_num:num->real)0)
                     (b:real)
                     ==> (?(x:real^2).
                              (vector_norm:real^2->real) (x:real^2) =
                              (b:real)))
                    ==> (?(x:real^2).
                             (real_le:real->real->bool) (b:real)
                             ((vector_norm:real^2->real) (x:real^2))) [32]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [NORM_POS_LE; REAL_LE_TOTAL; REAL_LE_TRANS]),18,22,30,28;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC
  (SPEC (parse_term "b:real")
     (INST_TYPE [((parse_type "2"), (parse_type "N"))] VECTOR_CHOOSE_SIZE))),18,22,30,28,32;
                  ~(?(b:real).
                        !(x:real^2).
                            ~(real_le:real->real->bool) (b:real)
                             ((vector_norm:real^2->real) (x:real^2))) [33]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [NOT_EXISTS_THM; NOT_FORALL_THM]),18,22,30,28,31;
                  (?(b:real).
                       !(x:real^2).
                           ~(real_le:real->real->bool) (b:real)
                            ((vector_norm:real^2->real) (x:real^2)))
                  ==> (c:num->real^2) (i:num) =
                      (Cx:real->real^2) ((real_of_num:num->real)0) [34]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "~a ==> a ==> b"))),18,22,30,28,33;
                  (?(b:real).
                       !(x:real^2).
                           (real_le:real->real->bool) (b:real)
                           ((vector_norm:real^2->real) (x:real^2))
                           ==> (real_le:real->real->bool)
                               ((real_of_num:num->real)1)
                               ((real_of_num:num->real)0))
                  ==> (c:num->real^2) (i:num) =
                      (Cx:real->real^2) ((real_of_num:num->real)0) [35]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),18,22,30,28,34;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "&1")))),18,22,30,29,28,35;
                (c:num->real^2) 0 =
                (Cx:real->real^2) ((real_of_num:num->real)0)
                ==> (!(k:num).
                         1 <= (k:num) /\
                         (k:num) <= (SUC:num->num) (n:num)
                         ==> (c:num->real^2) (k:num) =
                             (Cx:real->real^2)
                             ((real_of_num:num->real)0)) \/
                    (!(B:real).
                         ?(b:real).
                             !(x:real^2).
                                 (real_le:real->real->bool) (b:real)
                                 ((vector_norm:real^2->real)
                                 (x:real^2))
                                 ==> (real_le:real->real->bool)
                                     (B:real)
                                     ((real_of_num:num->real)0))
                ==> (!(i:num).
                         (i:num) <= (SUC:num->num) (n:num)
                         ==> (c:num->real^2) (i:num) =
                             (Cx:real->real^2)
                             ((real_of_num:num->real)0)) [36]
                  by MIZ3_HOL_BRANCHES [""; ""] 2 (REPEAT STRIP_TAC),18,22,23,27;
                (complex_mul:real^2->real^2->real^2)
                ((c:num->real^2) 0)
                ((Cx:real->real^2) ((real_of_num:num->real)1)) =
                (Cx:real->real^2) ((real_of_num:num->real)0)
                ==> (!(k:num).
                         1 <= (k:num) /\
                         (k:num) <= (SUC:num->num) (n:num)
                         ==> (c:num->real^2) (k:num) =
                             (Cx:real->real^2)
                             ((real_of_num:num->real)0)) \/
                    (!(B:real).
                         (eventually:(real^2->bool)->(real^2)net->bool)
                         (\(z:real^2).
                              (real_ge:real->real->bool)
                              ((real_of_num:num->real)0)
                              (B:real))
                         (at_infinity:(real^2)net))
                ==> (!(i:num).
                         (i:num) <= (SUC:num->num) (n:num)
                         ==> (c:num->real^2) (i:num) =
                             (Cx:real->real^2)
                             ((real_of_num:num->real)0)) [37]
                  by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [COMPLEX_MUL_RID; real_ge; EVENTUALLY_AT_INFINITY]),18,22,36;
                (complex_mul:real^2->real^2->real^2)
                ((c:num->real^2) 0)
                ((Cx:real->real^2) ((real_of_num:num->real)1)) =
                (complex_mul:real^2->real^2->real^2)
                ((vector_sub:real^2->real^2->real^2)
                 ((vec:num->real^2) 0)
                (a:real^2))
                ((vec:num->real^2) 0)
                ==> (!(k:num).
                         1 <= (k:num) /\
                         (k:num) <= (SUC:num->num) (n:num)
                         ==> (c:num->real^2) (k:num) =
                             (vec:num->real^2) 0) \/
                    (!(B:real).
                         (eventually:(real^2->bool)->(real^2)net->bool)
                         (\(z:real^2).
                              (real_ge:real->real->bool)
                              ((vector_norm:real^2->real)
                              ((complex_mul:real^2->real^2->real^2)
                               ((vector_sub:real^2->real^2->real^2)
                                (z:real^2)
                               (a:real^2))
                              ((vec:num->real^2) 0)))
                              (B:real))
                         (at_infinity:(real^2)net))
                ==> (!(i:num).
                         (i:num) <= (SUC:num->num) (n:num)
                         ==> (c:num->real^2) (i:num) =
                             (vec:num->real^2) 0) [38]
                  by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [COMPLEX_VEC_0; COMPLEX_MUL_RZERO; COMPLEX_NORM_NUM]),18,22,37;
                (vsum:(num->bool)->(num->real^2)->real^2)
                (0..(SUC:num->num) (n:num))
                (\(i:num).
                     if (i:num) = 0
                     then (complex_mul:real^2->real^2->real^2)
                          ((c:num->real^2) 0)
                          ((Cx:real->real^2)
                          ((real_of_num:num->real)1))
                     else (Cx:real->real^2) ((real_of_num:num->real)0)) =
                (complex_mul:real^2->real^2->real^2)
                ((vector_sub:real^2->real^2->real^2)
                 ((Cx:real->real^2) ((real_of_num:num->real)0))
                (a:real^2))
                ((vsum:(num->bool)->(num->real^2)->real^2) (0..(n:num))
                (\(x:num).
                     (Cx:real->real^2) ((real_of_num:num->real)0)))
                ==> (!(k:num).
                         (k:num) IN 1..(SUC:num->num) (n:num)
                         ==> (c:num->real^2) (k:num) =
                             (Cx:real->real^2)
                             ((real_of_num:num->real)0)) \/
                    (!(B:real).
                         (eventually:(real^2->bool)->(real^2)net->bool)
                         (\(z:real^2).
                              (real_ge:real->real->bool)
                              ((vector_norm:real^2->real)
                              ((complex_mul:real^2->real^2->real^2)
                               ((vector_sub:real^2->real^2->real^2)
                                (z:real^2)
                               (a:real^2))
                              ((vsum:(num->bool)->(num->real^2)->real^2)
                               (0..(n:num))
                              (\(x:num).
                                   (Cx:real->real^2)
                                   ((real_of_num:num->real)0)))))
                              (B:real))
                         (at_infinity:(real^2)net))
                ==> (!(i:num).
                         (i:num) IN 0..(SUC:num->num) (n:num)
                         ==> (c:num->real^2) (i:num) =
                             (Cx:real->real^2)
                             ((real_of_num:num->real)0)) [39]
                  by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [VSUM_0; GSYM COMPLEX_VEC_0; VSUM_DELTA; IN_NUMSEG; LE_0]),18,22,38;
                (vsum:(num->bool)->(num->real^2)->real^2)
                (0..(SUC:num->num) (n:num))
                (\(i:num).
                     (complex_mul:real^2->real^2->real^2)
                     ((c:num->real^2) (i:num))
                     ((complex_pow:real^2->num->real^2)
                      ((Cx:real->real^2) ((real_of_num:num->real)0))
                     (i:num))) =
                (complex_mul:real^2->real^2->real^2)
                ((vector_sub:real^2->real^2->real^2)
                 ((Cx:real->real^2) ((real_of_num:num->real)0))
                (a:real^2))
                ((vsum:(num->bool)->(num->real^2)->real^2) (0..(n:num))
                (\(x:num).
                     (Cx:real->real^2) ((real_of_num:num->real)0)))
                ==> (!(k:num).
                         (k:num) IN 1..(SUC:num->num) (n:num)
                         ==> (c:num->real^2) (k:num) =
                             (Cx:real->real^2)
                             ((real_of_num:num->real)0)) \/
                    (!(B:real).
                         (eventually:(real^2->bool)->(real^2)net->bool)
                         (\(z:real^2).
                              (real_ge:real->real->bool)
                              ((vector_norm:real^2->real)
                              ((complex_mul:real^2->real^2->real^2)
                               ((vector_sub:real^2->real^2->real^2)
                                (z:real^2)
                               (a:real^2))
                              ((vsum:(num->bool)->(num->real^2)->real^2)
                               (0..(n:num))
                              (\(x:num).
                                   (Cx:real->real^2)
                                   ((real_of_num:num->real)0)))))
                              (B:real))
                         (at_infinity:(real^2)net))
                ==> (!(i:num).
                         (i:num) IN 0..(SUC:num->num) (n:num)
                         ==> (c:num->real^2) (i:num) =
                             (Cx:real->real^2)
                             ((real_of_num:num->real)0)) [40]
                  by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [COMPLEX_POW_ZERO; COND_RAND; COMPLEX_MUL_RZERO]),18,22,39;
                (vsum:(num->bool)->(num->real^2)->real^2)
                (0..(SUC:num->num) (n:num))
                (\(i:num).
                     (complex_mul:real^2->real^2->real^2)
                     ((c:num->real^2) (i:num))
                     ((complex_pow:real^2->num->real^2)
                      ((Cx:real->real^2) ((real_of_num:num->real)0))
                     (i:num))) =
                (complex_mul:real^2->real^2->real^2)
                ((vector_sub:real^2->real^2->real^2)
                 ((Cx:real->real^2) ((real_of_num:num->real)0))
                (a:real^2))
                ((vsum:(num->bool)->(num->real^2)->real^2)
                 (0..(SUC:num->num) (n:num) - 1)
                (\(i:num).
                     (complex_mul:real^2->real^2->real^2)
                     ((b:num->real^2) (i:num))
                     ((complex_pow:real^2->num->real^2)
                      ((Cx:real->real^2) ((real_of_num:num->real)0))
                     (i:num))))
                ==> (!(k:num).
                         (k:num) IN 1..(SUC:num->num) (n:num)
                         ==> (c:num->real^2) (k:num) =
                             (Cx:real->real^2)
                             ((real_of_num:num->real)0)) \/
                    (!(B:real).
                         (eventually:(real^2->bool)->(real^2)net->bool)
                         (\(z:real^2).
                              (real_ge:real->real->bool)
                              ((vector_norm:real^2->real)
                              ((complex_mul:real^2->real^2->real^2)
                               ((vector_sub:real^2->real^2->real^2)
                                (z:real^2)
                               (a:real^2))
                              ((vsum:(num->bool)->(num->real^2)->real^2)
                               (0..(SUC:num->num) (n:num) - 1)
                              (\(i:num).
                                   (complex_mul:real^2->real^2->real^2)
                                   ((b:num->real^2) (i:num))
                                   ((complex_pow:real^2->num->real^2)
                                    (z:real^2)
                                   (i:num))))))
                              (B:real))
                         (at_infinity:(real^2)net))
                ==> (!(i:num).
                         (i:num) IN 0..(SUC:num->num) (n:num)
                         ==> (c:num->real^2) (i:num) =
                             (Cx:real->real^2)
                             ((real_of_num:num->real)0)) [41]
                  by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [SUC_SUB1; COMPLEX_MUL_LZERO]),18,22,40;
                (!(k:num).
                     (k:num) IN 1..(SUC:num->num) (n:num)
                     ==> (c:num->real^2) (k:num) =
                         (Cx:real->real^2) ((real_of_num:num->real)0)) \/
                (!(B:real).
                     (eventually:(real^2->bool)->(real^2)net->bool)
                     (\(z:real^2).
                          (real_ge:real->real->bool)
                          ((vector_norm:real^2->real)
                          ((complex_mul:real^2->real^2->real^2)
                           ((vector_sub:real^2->real^2->real^2)
                            (z:real^2)
                           (a:real^2))
                          ((vsum:(num->bool)->(num->real^2)->real^2)
                           (0..(SUC:num->num) (n:num) - 1)
                          (\(i:num).
                               (complex_mul:real^2->real^2->real^2)
                               ((b:num->real^2) (i:num))
                               ((complex_pow:real^2->num->real^2)
                                (z:real^2)
                               (i:num))))))
                          (B:real))
                     (at_infinity:(real^2)net))
                ==> (!(i:num).
                         (i:num) IN 0..(SUC:num->num) (n:num)
                         ==> (c:num->real^2) (i:num) =
                             (Cx:real->real^2)
                             ((real_of_num:num->real)0)) [42]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "Cx(&0)")))),18,20,22,41;
                (!(k:num).
                     (k:num) IN 1..(SUC:num->num) (n:num)
                     ==> (c:num->real^2) (k:num) =
                         (Cx:real->real^2) ((real_of_num:num->real)0)) \/
                (!(B:real).
                     (eventually:(real^2->bool)->(real^2)net->bool)
                     (\(z:real^2).
                          (real_ge:real->real->bool)
                          ((vector_norm:real^2->real)
                          ((vsum:(num->bool)->(num->real^2)->real^2)
                           (0..(SUC:num->num) (n:num))
                          (\(i:num).
                               (complex_mul:real^2->real^2->real^2)
                               ((c:num->real^2) (i:num))
                               ((complex_pow:real^2->num->real^2)
                                (z:real^2)
                               (i:num)))))
                          (B:real))
                     (at_infinity:(real^2)net))
                ==> (!(i:num).
                         (i:num) IN 0..(SUC:num->num) (n:num)
                         ==> (c:num->real^2) (i:num) =
                             (Cx:real->real^2)
                             ((real_of_num:num->real)0)) [43]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),18,20,22,42;
                !(i:num).
                    (i:num) IN 0..(SUC:num->num) (n:num)
                    ==> (c:num->real^2) (i:num) =
                        (Cx:real->real^2) ((real_of_num:num->real)0) [44] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC
  (SPECL [parse_term "c:num->complex"; parse_term "SUC n"]
     COMPLEX_POLYFUN_EXTREMAL)),18,20,22,43;
                (!(i:num).
                     (i:num) IN 0..(SUC:num->num) (n:num)
                     ==> (c:num->real^2) (i:num) =
                         (Cx:real->real^2) ((real_of_num:num->real)0)) \/
                (FINITE:(real^2->bool)->bool)
                ((a:real^2) INSERT
                 {(z:real^2) | (vsum:(num->bool)->(num->real^2)->real^2)
                               (0..(n:num))
                               (\(x:num).
                                    (complex_mul:real^2->real^2->real^2)
                                    ((Cx:real->real^2)
                                    ((real_of_num:num->real)0))
                                    ((complex_pow:real^2->num->real^2)
                                     (z:real^2)
                                    (x:num))) =
                               (Cx:real->real^2)
                               ((real_of_num:num->real)0)}) /\
                (CARD:(real^2->bool)->num)
                ((a:real^2) INSERT
                 {(z:real^2) | (vsum:(num->bool)->(num->real^2)->real^2)
                               (0..(n:num))
                               (\(x:num).
                                    (complex_mul:real^2->real^2->real^2)
                                    ((Cx:real->real^2)
                                    ((real_of_num:num->real)0))
                                    ((complex_pow:real^2->num->real^2)
                                     (z:real^2)
                                    (x:num))) =
                               (Cx:real->real^2)
                               ((real_of_num:num->real)0)}) <=
                (SUC:num->num) (n:num) [45]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISJ1_TAC),18,20,22,44;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [CARD_CLAUSES; FINITE_RULES]),18,20,22,45;
              (CARD:(real^2->bool)->num)
              {(z:real^2) | (vsum:(num->bool)->(num->real^2)->real^2)
                            (0..(n:num))
                            (\(i:num).
                                 (complex_mul:real^2->real^2->real^2)
                                 ((b:num->real^2) (i:num))
                                 ((complex_pow:real^2->num->real^2)
                                  (z:real^2)
                                 (i:num))) =
                            (Cx:real->real^2)
                            ((real_of_num:num->real)0)} <=
              (n:num)
              ==> (FINITE:(real^2->bool)->bool)
                  {(z:real^2) | (vsum:(num->bool)->(num->real^2)->real^2)
                                (0..(n:num))
                                (\(i:num).
                                     (complex_mul:real^2->real^2->real^2)
                                     ((b:num->real^2) (i:num))
                                     ((complex_pow:real^2->num->real^2)
                                      (z:real^2)
                                     (i:num))) =
                                (Cx:real->real^2)
                                ((real_of_num:num->real)0)}
              ==> (!(i:num).
                       (i:num) IN 0..(SUC:num->num) (n:num)
                       ==> (c:num->real^2) (i:num) =
                           (Cx:real->real^2) ((real_of_num:num->real)0)) \/
                  (FINITE:(real^2->bool)->bool)
                  ((a:real^2) INSERT
                   {(z:real^2) | (vsum:(num->bool)->(num->real^2)->real^2)
                                 (0..(n:num))
                                 (\(i:num).
                                      (complex_mul:real^2->real^2->real^2)
                                      ((b:num->real^2) (i:num))
                                      ((complex_pow:real^2->num->real^2)
                                       (z:real^2)
                                      (i:num))) =
                                 (Cx:real->real^2)
                                 ((real_of_num:num->real)0)}) /\
                  (CARD:(real^2->bool)->num)
                  ((a:real^2) INSERT
                   {(z:real^2) | (vsum:(num->bool)->(num->real^2)->real^2)
                                 (0..(n:num))
                                 (\(i:num).
                                      (complex_mul:real^2->real^2->real^2)
                                      ((b:num->real^2) (i:num))
                                      ((complex_pow:real^2->num->real^2)
                                       (z:real^2)
                                      (i:num))) =
                                 (Cx:real->real^2)
                                 ((real_of_num:num->real)0)}) <=
                  (SUC:num->num) (n:num) [46]
              proof
                assume (CARD:(real^2->bool)->num)
                       {(z:real^2) | (vsum:(num->bool)->(num->real^2)->real^2)
                                     (0..(n:num))
                                     (\(i:num).
                                          (complex_mul:real^2->real^2->real^2)
                                          ((b:num->real^2) (i:num))
                                          ((complex_pow:real^2->num->real^2)
                                           (z:real^2)
                                          (i:num))) =
                                     (Cx:real->real^2)
                                     ((real_of_num:num->real)0)} <=
                       (n:num) [47];
                assume (FINITE:(real^2->bool)->bool)
                       {(z:real^2) | (vsum:(num->bool)->(num->real^2)->real^2)
                                     (0..(n:num))
                                     (\(i:num).
                                          (complex_mul:real^2->real^2->real^2)
                                          ((b:num->real^2) (i:num))
                                          ((complex_pow:real^2->num->real^2)
                                           (z:real^2)
                                          (i:num))) =
                                     (Cx:real->real^2)
                                     ((real_of_num:num->real)0)} [48];
                (!(i:num).
                     (i:num) IN 0..(SUC:num->num) (n:num)
                     ==> (c:num->real^2) (i:num) =
                         (Cx:real->real^2) ((real_of_num:num->real)0)) \/
                (if (a:real^2) IN
                    {(z:real^2) | (vsum:(num->bool)->(num->real^2)->real^2)
                                  (0..(n:num))
                                  (\(i:num).
                                       (complex_mul:real^2->real^2->real^2)
                                       ((b:num->real^2) (i:num))
                                       ((complex_pow:real^2->num->real^2)
                                        (z:real^2)
                                       (i:num))) =
                                  (Cx:real->real^2)
                                  ((real_of_num:num->real)0)}
                 then (CARD:(real^2->bool)->num)
                      {(z:real^2) | (vsum:(num->bool)->(num->real^2)->real^2)
                                    (0..(n:num))
                                    (\(i:num).
                                         (complex_mul:real^2->real^2->real^2)
                                         ((b:num->real^2) (i:num))
                                         ((complex_pow:real^2->num->real^2)
                                          (z:real^2)
                                         (i:num))) =
                                    (Cx:real->real^2)
                                    ((real_of_num:num->real)0)}
                 else (SUC:num->num)
                      ((CARD:(real^2->bool)->num)
                      {(z:real^2) | (vsum:(num->bool)->(num->real^2)->real^2)
                                    (0..(n:num))
                                    (\(i:num).
                                         (complex_mul:real^2->real^2->real^2)
                                         ((b:num->real^2) (i:num))
                                         ((complex_pow:real^2->num->real^2)
                                          (z:real^2)
                                         (i:num))) =
                                    (Cx:real->real^2)
                                    ((real_of_num:num->real)0)})) <=
                (SUC:num->num) (n:num) [49]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_ARITH_TAC),18,20,48,47;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [CARD_CLAUSES; FINITE_RULES]),18,20,48,47,49;
              (!(i:num).
                   (i:num) IN 0..(n:num)
                   ==> (b:num->real^2) (i:num) =
                       (Cx:real->real^2) ((real_of_num:num->real)0)) \/
              (FINITE:(real^2->bool)->bool)
              {(z:real^2) | (vsum:(num->bool)->(num->real^2)->real^2)
                            (0..(n:num))
                            (\(i:num).
                                 (complex_mul:real^2->real^2->real^2)
                                 ((b:num->real^2) (i:num))
                                 ((complex_pow:real^2->num->real^2)
                                  (z:real^2)
                                 (i:num))) =
                            (Cx:real->real^2)
                            ((real_of_num:num->real)0)} /\
              (CARD:(real^2->bool)->num)
              {(z:real^2) | (vsum:(num->bool)->(num->real^2)->real^2)
                            (0..(n:num))
                            (\(i:num).
                                 (complex_mul:real^2->real^2->real^2)
                                 ((b:num->real^2) (i:num))
                                 ((complex_pow:real^2->num->real^2)
                                  (z:real^2)
                                 (i:num))) =
                            (Cx:real->real^2)
                            ((real_of_num:num->real)0)} <=
              (n:num)
              ==> (!(i:num).
                       (i:num) IN 0..(SUC:num->num) (n:num)
                       ==> (c:num->real^2) (i:num) =
                           (Cx:real->real^2) ((real_of_num:num->real)0)) \/
                  (FINITE:(real^2->bool)->bool)
                  ((a:real^2) INSERT
                   {(z:real^2) | (vsum:(num->bool)->(num->real^2)->real^2)
                                 (0..(n:num))
                                 (\(i:num).
                                      (complex_mul:real^2->real^2->real^2)
                                      ((b:num->real^2) (i:num))
                                      ((complex_pow:real^2->num->real^2)
                                       (z:real^2)
                                      (i:num))) =
                                 (Cx:real->real^2)
                                 ((real_of_num:num->real)0)}) /\
                  (CARD:(real^2->bool)->num)
                  ((a:real^2) INSERT
                   {(z:real^2) | (vsum:(num->bool)->(num->real^2)->real^2)
                                 (0..(n:num))
                                 (\(i:num).
                                      (complex_mul:real^2->real^2->real^2)
                                      ((b:num->real^2) (i:num))
                                      ((complex_pow:real^2->num->real^2)
                                       (z:real^2)
                                      (i:num))) =
                                 (Cx:real->real^2)
                                 ((real_of_num:num->real)0)}) <=
                  (SUC:num->num) (n:num) [50]
                by MIZ3_HOL_BRANCHES [""; ""] 2 (STRIP_TAC),18,20,21,46;
              (!(i:num).
                   (i:num) IN 0..(SUC:num->num) (n:num)
                   ==> (c:num->real^2) (i:num) =
                       (Cx:real->real^2) ((real_of_num:num->real)0)) \/
              (FINITE:(real^2->bool)->bool)
              ((a:real^2) INSERT
               {(z:real^2) | (vsum:(num->bool)->(num->real^2)->real^2)
                             (0..(n:num))
                             (\(i:num).
                                  (complex_mul:real^2->real^2->real^2)
                                  ((b:num->real^2) (i:num))
                                  ((complex_pow:real^2->num->real^2)
                                   (z:real^2)
                                  (i:num))) =
                             (Cx:real->real^2)
                             ((real_of_num:num->real)0)}) /\
              (CARD:(real^2->bool)->num)
              ((a:real^2) INSERT
               {(z:real^2) | (vsum:(num->bool)->(num->real^2)->real^2)
                             (0..(n:num))
                             (\(i:num).
                                  (complex_mul:real^2->real^2->real^2)
                                  ((b:num->real^2) (i:num))
                                  ((complex_pow:real^2->num->real^2)
                                   (z:real^2)
                                  (i:num))) =
                             (Cx:real->real^2)
                             ((real_of_num:num->real)0)}) <=
              (SUC:num->num) (n:num) [51]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "b:num->complex")))),10,18,20,50;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC
  [COMPLEX_ENTIRE;
  COMPLEX_SUB_0;
  SUC_SUB1;
  SET_RULE (parse_term "{z | z = a \\/ P z} = a INSERT {z | P z}")]),10,18,20,51;
            (?(b:num->real^2).
                 !(z:real^2).
                     (vsum:(num->bool)->(num->real^2)->real^2)
                     (0..(SUC:num->num) (n:num))
                     (\(i:num).
                          (complex_mul:real^2->real^2->real^2)
                          ((c:num->real^2) (i:num))
                          ((complex_pow:real^2->num->real^2) (z:real^2)
                          (i:num))) =
                     (complex_mul:real^2->real^2->real^2)
                     ((vector_sub:real^2->real^2->real^2) (z:real^2)
                     (a:real^2))
                     ((vsum:(num->bool)->(num->real^2)->real^2)
                      (0..(SUC:num->num) (n:num) - 1)
                     (\(i:num).
                          (complex_mul:real^2->real^2->real^2)
                          ((b:num->real^2) (i:num))
                          ((complex_pow:real^2->num->real^2) (z:real^2)
                          (i:num)))))
            ==> (!(i:num).
                     (i:num) IN 0..(SUC:num->num) (n:num)
                     ==> (c:num->real^2) (i:num) =
                         (Cx:real->real^2) ((real_of_num:num->real)0)) \/
                (FINITE:(real^2->bool)->bool)
                {(z:real^2) | (vsum:(num->bool)->(num->real^2)->real^2)
                              (0..(SUC:num->num) (n:num))
                              (\(i:num).
                                   (complex_mul:real^2->real^2->real^2)
                                   ((c:num->real^2) (i:num))
                                   ((complex_pow:real^2->num->real^2)
                                    (z:real^2)
                                   (i:num))) =
                              (Cx:real->real^2)
                              ((real_of_num:num->real)0)} /\
                (CARD:(real^2->bool)->num)
                {(z:real^2) | (vsum:(num->bool)->(num->real^2)->real^2)
                              (0..(SUC:num->num) (n:num))
                              (\(i:num).
                                   (complex_mul:real^2->real^2->real^2)
                                   ((c:num->real^2) (i:num))
                                   ((complex_pow:real^2->num->real^2)
                                    (z:real^2)
                                   (i:num))) =
                              (Cx:real->real^2)
                              ((real_of_num:num->real)0)} <=
                (SUC:num->num) (n:num) [52]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "b:num->complex"))),10,18,19;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP COMPLEX_POLYFUN_LINEAR_FACTOR_ROOT))),10,18,52;
        qed
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IN_ELIM_THM]),10,17;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM
  ((o) (X_CHOOSE_THEN (parse_term "a:complex") MP_TAC)
     (GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]))),10,15,16;
    qed
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC
  (parse_term "{z | vsum(0..SUC n) (\\i. c(i) * z pow i) = Cx(&0)} = {}")),10,12,14;
  qed by MIZ3_HOL_BRANCHES [""] 1 (GEN_TAC),10,11;
  !(n:num) (c:num->real^2).
      (!(i:num).
           (i:num) IN 0..(n:num)
           ==> (c:num->real^2) (i:num) =
               (Cx:real->real^2) ((real_of_num:num->real)0)) \/
      (FINITE:(real^2->bool)->bool)
      {(z:real^2) | (vsum:(num->bool)->(num->real^2)->real^2)
                    (0..(n:num))
                    (\(i:num).
                         (complex_mul:real^2->real^2->real^2)
                         ((c:num->real^2) (i:num))
                         ((complex_pow:real^2->num->real^2) (z:real^2)
                         (i:num))) =
                    (Cx:real->real^2) ((real_of_num:num->real)0)} /\
      (CARD:(real^2->bool)->num)
      {(z:real^2) | (vsum:(num->bool)->(num->real^2)->real^2)
                    (0..(n:num))
                    (\(i:num).
                         (complex_mul:real^2->real^2->real^2)
                         ((c:num->real^2) (i:num))
                         ((complex_pow:real^2->num->real^2) (z:real^2)
                         (i:num))) =
                    (Cx:real->real^2) ((real_of_num:num->real)0)} <=
      (n:num) [53] by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,9;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [TAUT (parse_term "~a ==> b <=> a \\/ b")]),53;
|miz}));;

let COMPLEX_POLYFUN_FINITE_ROOTS = Miz3_inline.prove
 (`!n c. FINITE {x | vsum(0..n) (\i. c i * x pow i) = Cx(&0)} <=>
         ?i. i IN 0..n /\ ~(c i = Cx(&0))`,
  ("@binding:Multivariate/complexes.ml:2050:4:COMPLEX_POLYFUN_FINITE_ROOTS:0", {miz|forall n c.
    FINITE {x | vsum (0..n) (\i. c i * x pow i) = Cx (&0)} <=>
    (exists i. i IN 0..n /\ ~(c i = Cx (&0)))
proof
  let n be num;
  let c be num->real^2;
  FINITE {x | vsum (0..n) (\i. c i * x pow i) = Cx (&0)}
  ==> ~(forall i. i IN 0..n ==> c i = Cx (&0)) [forward]
  proof
    (forall i. i IN 0..n ==> c i = vec 0)
    ==> ~(FINITE :(real^2->bool)->bool) {x | true} [sufficient5] by REWRITE_TAC
      [SET_RULE `{x | T} = (:complex)`;
      GSYM INFINITE;
      EUCLIDEAN_SPACE_INFINITE];
    (forall i. i IN 0..n ==> c i = Cx (&0))
    ==> ~(FINITE :(real^2->bool)->bool)
         {x | vsum (0..n) (\x. Cx (&0)) = Cx (&0)} [sufficient4] by SIMP_TAC [GSYM COMPLEX_VEC_0; VSUM_0], sufficient5;
    ~ ~(forall i. i IN 0..n ==> c i = Cx (&0))
    ==> ~FINITE {x | vsum (0..n) (\i. c i * x pow i) = Cx (&0)} [sufficient3] by SIMP_TAC [COMPLEX_MUL_LZERO], sufficient4;
  qed by ONCE_REWRITE_TAC [GSYM CONTRAPOS_THM], sufficient3;
  ~(forall i. i IN 0..n ==> c i = Cx (&0))
  ==> FINITE {x | vsum (0..n) (\i. c i * x pow i) = Cx (&0)} [backward] by SIMP_TAC [COMPLEX_POLYFUN_ROOTBOUND];
  FINITE {x | vsum (0..n) (\i. c i * x pow i) = Cx (&0)} <=>
  ~(forall i. i IN 0..n ==> c i = Cx (&0)) [sufficient2] by EQ_TAC, forward, backward;
  FINITE {x | vsum (0..n) (\i. c i * x pow i) = Cx (&0)} <=>
  (exists i. ~(i IN 0..n ==> c i = Cx (&0))) [sufficient] by REWRITE_TAC [GSYM NOT_FORALL_THM], sufficient2;
qed by REWRITE_TAC [TAUT `a /\ ~b <=> ~(a ==> b)`], sufficient;
|miz}));;

let COMPLEX_POLYFUN_EQ_0 = Miz3_inline.prove
 (`!n c. (!z. vsum(0..n) (\i. c i * z pow i) = Cx(&0)) <=>
         (!i. i IN 0..n ==> c i = Cx(&0))`,
  ("@binding:Multivariate/complexes.ml:2061:4:COMPLEX_POLYFUN_EQ_0:0", {miz|forall n c.
    (forall z. vsum (0..n) (\i. c i * z pow i) = Cx (&0)) <=>
    (forall i. i IN 0..n ==> c i = Cx (&0))
proof
  let n be num;
  let c be num->real^2;
  now [forward]
    assume forall z. vsum (0..n) (\i. c i * z pow i) = Cx (&0) [hyp];
    thus forall i. i IN 0..n ==> c i = Cx (&0)
    proof
      FINITE {z | vsum (0..n) (\i. c i * z pow i) = Cx (&0)} /\
      CARD {z | vsum (0..n) (\i. c i * z pow i) = Cx (&0)} <= n
      ==> false [sufficient2] by ASM_REWRITE_TAC
        [EUCLIDEAN_SPACE_INFINITE;
        GSYM INFINITE;
        DE_MORGAN_THM;
        SET_RULE `{x | T} = (:complex)`], hyp;
      ~ ~(forall i. i IN 0..n ==> c i = Cx (&0)) [sufficient] by DISCH_THEN ((o) MP_TAC (MATCH_MP COMPLEX_POLYFUN_ROOTBOUND)), hyp, sufficient2;
    qed by GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`], hyp, sufficient;
  end;
  now [backward]
    assume forall i. i IN 0..n ==> c i = Cx (&0) [hyp2];
    thus forall z. vsum (0..n) (\i. c i * z pow i) = Cx (&0) by (ASM_SIMP_TAC [IN_NUMSEG; LE_0; COMPLEX_MUL_LZERO] THEN REWRITE_TAC [GSYM COMPLEX_VEC_0; VSUM_0]), hyp2;
  end;
qed by EQ_TAC, forward, backward;
|miz}));;

let COMPLEX_POLYFUN_EQ_CONST = Miz3_inline.prove
 (`!n c k. (!z. vsum(0..n) (\i. c i * z pow i) = k) <=>
           c 0 = k /\ (!i. i IN 1..n ==> c i = Cx(&0))`,
  ("@binding:Multivariate/complexes.ml:2072:4:COMPLEX_POLYFUN_EQ_CONST:0", {miz|forall n c k.
    (forall z. vsum (0..n) (\i. c i * z pow i) = k) <=>
    c 0 = k /\ (forall i. i IN 1..n ==> c i = Cx (&0))
proof
  let n be num;
  let c be num->real^2;
  let k be real^2;
  exists y.
      ((forall z. vsum (0..n) (\i. c i * z pow i) = k) <=> y) /\
      (y <=> c 0 = k /\ (forall i. i IN 1..n ==> c i = Cx (&0))) [sufficient]
  proof
    take forall x.
        vsum (0..n) (\i. (if i = 0 then c 0 - k else c i) * x pow i) =
        Cx (&0);
    thus (forall z. vsum (0..n) (\i. c i * z pow i) = k) <=>
    (forall x.
         vsum (0..n) (\i. (if i = 0 then c 0 - k else c i) * x pow i) =
         Cx (&0))
    proof
      now [sufficient7]
        let z be real^2;
        thus c 0 + vsum (0 + 1..n) (\i. c i * z pow i) = k <=>
        c 0 + vsum (0 + 1..n) (\i. (if i = 0 then c 0 - k else c i) * z pow i) =
        k
        proof
          forall x.
              x IN 0 + 1..n
              ==> (\i. c i * z pow i) x =
                  (\i. (if i = 0 then c 0 - k else c i) * z pow i) x [sufficient11]
          proof
            let x be num;
            0 + 1 <= x /\ x <= n
            ==> c x * z pow x = (if x = 0 then c 0 - k else c x) * z pow x [sufficient12]
            proof
              cases;
              suppose x = 0 [case_hyp];
              qed by ASM_REWRITE_TAC [ARITH], case_hyp;
              suppose ~(x = 0) [case_hyp2];
              qed by REWRITE_TAC, case_hyp2;
            end;
          qed by REWRITE_TAC [IN_NUMSEG], sufficient12;
          vsum (0 + 1..n) (\i. c i * z pow i) =
          vsum (0 + 1..n) (\i. (if i = 0 then c 0 - k else c i) * z pow i) [sufficient10] by MATCH_MP_TAC VSUM_EQ, sufficient11;
          c 0 + vsum (0 + 1..n) (\i. c i * z pow i) =
          c 0 + vsum (0 + 1..n) (\i. (if i = 0 then c 0 - k else c i) * z pow i) [sufficient9] by AP_TERM_TAC, sufficient10;
          (=) (c 0 + vsum (0 + 1..n) (\i. c i * z pow i)) =
          (=)
          (c 0 +
           vsum (0 + 1..n) (\i. (if i = 0 then c 0 - k else c i) * z pow i)) [sufficient8] by AP_TERM_TAC, sufficient9;
        qed by AP_THM_TAC, sufficient8;
      end;
      (\z. c 0 + vsum (0 + 1..n) (\i. c i * z pow i) = k) =
      (\x.
           c 0 +
           vsum (0 + 1..n) (\i. (if i = 0 then c 0 - k else c i) * x pow i) =
           k) [sufficient6] by ABS_TAC, sufficient7;
      (forall z. c 0 + vsum (0 + 1..n) (\i. c i * z pow i) = k) <=>
      (forall x.
           c 0 +
           vsum (0 + 1..n) (\i. (if i = 0 then c 0 - k else c i) * x pow i) =
           k) [sufficient5] by AP_TERM_TAC, sufficient6;
      (forall z. c 0 + vsum (0 + 1..n) (\i. c i * z pow i) = k) <=>
      (forall x.
           c 0 - k +
           vsum (0 + 1..n) (\i. (if i = 0 then c 0 - k else c i) * x pow i) =
           Cx (&0)) [sufficient4] by REWRITE_TAC [COMPLEX_RING `(c - k) + s = Cx(&0) <=> c + s = k`], sufficient5;
    qed by SIMP_TAC [VSUM_CLAUSES_LEFT; LE_0; complex_pow; COMPLEX_MUL_RID], sufficient4;
    thus (forall x.
         vsum (0..n) (\i. (if i = 0 then c 0 - k else c i) * x pow i) =
         Cx (&0)) <=>
    c 0 = k /\ (forall i. i IN 1..n ==> c i = Cx (&0))
    proof
      (0 <= n ==> (if 0 = 0 then c 0 - k else c 0) = Cx (&0)) /\
      (forall i.
           ~(i = 0) ==> i <= n ==> (if i = 0 then c 0 - k else c i) = Cx (&0)) <=>
      c 0 = k /\ (forall i. 1 <= i /\ i <= n ==> c i = Cx (&0)) [sufficient3] by (SIMP_TAC [LE_0; COMPLEX_SUB_0] THEN MESON_TAC [LE_1]);
      (forall i. i <= n ==> (if i = 0 then c 0 - k else c i) = Cx (&0)) <=>
      c 0 = k /\ (forall i. 1 <= i /\ i <= n ==> c i = Cx (&0)) [sufficient2] by GEN_REWRITE_TAC LAND_CONV
        [MESON [] `(!n. P n) <=> P 0 /\ (!n. ~(n = 0) ==> P n)`], sufficient3;
    qed by REWRITE_TAC [COMPLEX_POLYFUN_EQ_0; IN_NUMSEG; LE_0], sufficient2;
  end;
qed by MATCH_MP_TAC EQ_TRANS, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Complex products.                                                         *)
(* ------------------------------------------------------------------------- *)

let cproduct = new_definition
  `cproduct = iterate (( * ):complex->complex->complex)`;;

let NEUTRAL_COMPLEX_MUL = Miz3_inline.prove
 (`neutral(( * ):complex->complex->complex) = Cx(&1)`,
  ("@binding:Multivariate/complexes.ml:2097:4:NEUTRAL_COMPLEX_MUL:0", {miz|neutral (*) = Cx (&1)
proof
  forall y. (\x. forall y. x * y = y /\ y * x = y) y <=> y = Cx (&1) [sufficient2] by MESON_TAC [COMPLEX_MUL_LID; COMPLEX_MUL_RID];
  (@x. forall y. x * y = y /\ y * x = y) = Cx (&1) [sufficient] by MATCH_MP_TAC SELECT_UNIQUE, sufficient2;
qed by REWRITE_TAC [neutral], sufficient;
|miz}));;

let MONOIDAL_COMPLEX_MUL = Miz3_inline.prove
 (`monoidal(( * ):complex->complex->complex)`,
  ("@binding:Multivariate/complexes.ml:2102:4:MONOIDAL_COMPLEX_MUL:0", {miz|monoidal (*) by (REWRITE_TAC [monoidal; NEUTRAL_COMPLEX_MUL] THEN SIMPLE_COMPLEX_ARITH_TAC);
|miz}));;

let CPRODUCT_CLAUSES = Miz3_inline.prove
 (`(!f. cproduct {} f = Cx(&1)) /\
   (!x f s. FINITE(s)
            ==> (cproduct (x INSERT s) f =
                 if x IN s then cproduct s f else f(x) * cproduct s f))`,
  ("@binding:Multivariate/complexes.ml:2106:4:CPRODUCT_CLAUSES:0", {miz|(forall (f :?916701->real^2).
     cproduct {} (f :?916701->real^2) = Cx (&1)) /\
(forall x f (s :?916743->bool).
     FINITE (s :?916743->bool)
     ==> cproduct (x INSERT (s :?916743->bool)) f =
         (if x IN (s :?916743->bool)
          then cproduct (s :?916743->bool) f
          else f x * cproduct (s :?916743->bool) f))
proof
  monoidal (*) [sufficient3] by REWRITE_TAC [MONOIDAL_COMPLEX_MUL];
  (forall (f :?916701->real^2).
       iterate (*) {} (f :?916701->real^2) = neutral (*)) /\
  (forall f x (s :?916743->bool).
       FINITE (s :?916743->bool)
       ==> iterate (*) (x INSERT (s :?916743->bool)) f =
           (if x IN (s :?916743->bool)
            then iterate (*) (s :?916743->bool) f
            else f x * iterate (*) (s :?916743->bool) f)) [sufficient2] by MATCH_MP_TAC ITERATE_CLAUSES, sufficient3;
  (forall (f :?916701->real^2).
       iterate (*) {} (f :?916701->real^2) = neutral (*)) /\
  (forall x f (s :?916743->bool).
       FINITE (s :?916743->bool)
       ==> iterate (*) (x INSERT (s :?916743->bool)) f =
           (if x IN (s :?916743->bool)
            then iterate (*) (s :?916743->bool) f
            else f x * iterate (*) (s :?916743->bool) f)) [sufficient] by ONCE_REWRITE_TAC [SWAP_FORALL_THM], sufficient2;
qed by REWRITE_TAC [cproduct; GSYM NEUTRAL_COMPLEX_MUL], sufficient;
|miz}));;

let CPRODUCT_EQ_0 = Miz3_inline.prove
 (`!f s. FINITE s ==> (cproduct s f = Cx(&0) <=> ?x. x IN s /\ f(x) = Cx(&0))`,
  ("@binding:Multivariate/complexes.ml:2115:4:CPRODUCT_EQ_0:0", {miz|!(f:?916783->real^2) s. (FINITE s
==> (cproduct s f = Cx (&0) <=> (exists x. x IN s /\ f x = Cx (&0))))
proof
  let f be ?916783->real^2;
  (cproduct {} f = Cx (&0) <=> (exists x. x IN {} /\ f x = Cx (&0))) /\
  (forall x s.
       (cproduct s f = Cx (&0) <=> (exists x. x IN s /\ f x = Cx (&0))) /\
       ~(x IN s) /\
       FINITE s
       ==> (cproduct (x INSERT s) f = Cx (&0) <=>
            (exists x'. x' IN x INSERT s /\ f x' = Cx (&0)))) [sufficient] by (SIMP_TAC
    [CPRODUCT_CLAUSES;
    COMPLEX_ENTIRE;
    IN_INSERT;
    CX_INJ;
    REAL_OF_NUM_EQ;
    ARITH;
    NOT_IN_EMPTY] THEN MESON_TAC []);
qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient;
|miz}));;

let CPRODUCT_INV = Miz3_inline.prove
 (`!f s. FINITE s ==> cproduct s (\x. inv(f x)) = inv(cproduct s f)`,
  ("@binding:Multivariate/complexes.ml:2122:4:CPRODUCT_INV:0", {miz|!(f:?916810->real^2) s. (FINITE s ==> cproduct s (\x. inv (f x)) = inv (cproduct s f))
proof
  let f be ?916810->real^2;
  cproduct {} (\x. inv (f x)) = inv (cproduct {} f) /\
  (forall x s.
       cproduct s (\x. inv (f x)) = inv (cproduct s f) /\
       ~(x IN s) /\
       FINITE s
       ==> cproduct (x INSERT s) (\x. inv (f x)) =
           inv (cproduct (x INSERT s) f)) [sufficient] by SIMP_TAC [CPRODUCT_CLAUSES; COMPLEX_INV_1; COMPLEX_INV_MUL];
qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient;
|miz}));;

let CPRODUCT_MUL = Miz3_inline.prove
 (`!f g s. FINITE s
           ==> cproduct s (\x. f x * g x) = cproduct s f * cproduct s g`,
  ("@binding:Multivariate/complexes.ml:2127:4:CPRODUCT_MUL:0", {miz|!(f:?916845->real^2) g s. (FINITE s ==> cproduct s (\x. f x * g x) = cproduct s f * cproduct s g)
proof
  let f be ?916845->real^2;
  let g be ?916845->real^2;
  cproduct {} (\x. f x * g x) = cproduct {} f * cproduct {} g /\
  (forall x s.
       cproduct s (\x. f x * g x) = cproduct s f * cproduct s g /\
       ~(x IN s) /\
       FINITE s
       ==> cproduct (x INSERT s) (\x. f x * g x) =
           cproduct (x INSERT s) f * cproduct (x INSERT s) g) [sufficient] by SIMP_TAC [CPRODUCT_CLAUSES; COMPLEX_MUL_AC; COMPLEX_MUL_LID];
qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient;
|miz}));;

let CPRODUCT_EQ_1 = Miz3_inline.prove
 (`!f s. (!x:A. x IN s ==> (f(x) = Cx(&1))) ==> (cproduct s f = Cx(&1))`,
  ("@binding:Multivariate/complexes.ml:2133:4:CPRODUCT_EQ_1:0", {miz|!(f:A->real^2) s. ((forall x. x IN s ==> f x = Cx (&1)) ==> cproduct s f = Cx (&1)) by (REWRITE_TAC [cproduct; GSYM NEUTRAL_COMPLEX_MUL] THEN SIMP_TAC [ITERATE_EQ_NEUTRAL; MONOIDAL_COMPLEX_MUL]);
|miz}));;

let CPRODUCT_1 = Miz3_inline.prove
 (`!s. cproduct s (\n. Cx(&1)) = Cx(&1)`,
  ("@binding:Multivariate/complexes.ml:2138:4:CPRODUCT_1:0", {miz|!(s:?916903->bool). (cproduct s (\n. Cx (&1)) = Cx (&1)) by SIMP_TAC [CPRODUCT_EQ_1];
|miz}));;

let CPRODUCT_POW = Miz3_inline.prove
 (`!f s n. FINITE s
           ==> cproduct s (\x. f x pow n) = (cproduct s f) pow n`,
  ("@binding:Multivariate/complexes.ml:2142:4:CPRODUCT_POW:0", {miz|!(f:?916938->real^2) s n. (FINITE s ==> cproduct s (\x. f x pow n) = cproduct s f pow n)
proof
  let f be ?916938->real^2;
  let s be ?916938->bool;
  FINITE s
  ==> (forall n. cproduct s (\x. f x pow n) = cproduct s f pow n) [sufficient]
  proof
    assume FINITE s [hyp];
    cproduct s (\x. f x pow 0) = cproduct s f pow 0 [base] by ASM_SIMP_TAC [complex_pow; CPRODUCT_MUL; CPRODUCT_1];
    now [step]
      let n be num;
      assume cproduct s (\x. f x pow n) = cproduct s f pow n [hyp2];
      thus cproduct s (\x. f x pow SUC n) = cproduct s f pow SUC n by ASM_SIMP_TAC [complex_pow; CPRODUCT_MUL; CPRODUCT_1], hyp, hyp2;
    end;
  qed by INDUCT_TAC, base, step;
qed by REWRITE_TAC [RIGHT_FORALL_IMP_THM], sufficient;
|miz}));;

let NORM_CPRODUCT = Miz3_inline.prove
 (`!f s. FINITE s ==> norm(cproduct s f) = product s (\x. norm(f x))`,
  ("@binding:Multivariate/complexes.ml:2149:4:NORM_CPRODUCT:0", {miz|!(f:?916973->real^2) s. (FINITE s ==> norm (cproduct s f) = product s (\x. norm (f x)))
proof
  let f be ?916973->real^2;
  norm (cproduct {} f) = product {} (\x. norm (f x)) /\
  (forall x s.
       norm (cproduct s f) = product s (\x. norm (f x)) /\
       ~(x IN s) /\
       FINITE s
       ==> norm (cproduct (x INSERT s) f) =
           product (x INSERT s) (\x. norm (f x))) [sufficient] by SIMP_TAC
    [CPRODUCT_CLAUSES;
    COMPLEX_NORM_CX;
    REAL_ABS_NUM;
    CPRODUCT_MUL;
    PRODUCT_CLAUSES;
    COMPLEX_NORM_MUL];
qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient;
|miz}));;

let CPRODUCT_EQ = Miz3_inline.prove
 (`!f g s. (!x. x IN s ==> (f x = g x)) ==> cproduct s f = cproduct s g`,
  ("@binding:Multivariate/complexes.ml:2155:4:CPRODUCT_EQ:0", {miz|!(f:?917006->real^2) g s. ((forall x. x IN s ==> f x = g x) ==> cproduct s f = cproduct s g)
proof
  monoidal (*) [sufficient2] by REWRITE_TAC [MONOIDAL_COMPLEX_MUL];
  forall f g s.
      (forall (x :?917006).
           (x :?917006) IN s ==> f (x :?917006) = g (x :?917006))
      ==> iterate (*) s f = iterate (*) s g [sufficient] by MATCH_MP_TAC ITERATE_EQ, sufficient2;
qed by REWRITE_TAC [cproduct], sufficient;
|miz}));;

let CPRODUCT_SING = Miz3_inline.prove
 (`!f x. cproduct {x} f = f(x)`,
  ("@binding:Multivariate/complexes.ml:2160:4:CPRODUCT_SING:0", {miz|!(f:?917035->real^2) x. (cproduct {x} f = f x) by SIMP_TAC [CPRODUCT_CLAUSES; FINITE_RULES; NOT_IN_EMPTY; COMPLEX_MUL_RID];
|miz}));;

let CPRODUCT_CLAUSES_NUMSEG = Miz3_inline.prove
 (`(!m. cproduct(m..0) f = if m = 0 then f(0) else Cx(&1)) /\
   (!m n. cproduct(m..SUC n) f = if m <= SUC n then cproduct(m..n) f * f(SUC n)
                                 else cproduct(m..n) f)`,
  ("@binding:Multivariate/complexes.ml:2164:4:CPRODUCT_CLAUSES_NUMSEG:0", {miz|parameter f be num->real^2;
(forall m. cproduct (m..0) f = (if m = 0 then f 0 else Cx (&1))) /\
(forall m n.
     cproduct (m..SUC n) f =
     (if m <= SUC n
      then cproduct (m..n) f * f (SUC n)
      else cproduct (m..n) f))
proof
  now [first]
    let m be num;
    thus cproduct (if m = 0 then {0} else {}) f =
    (if m = 0 then f 0 else Cx (&1))
    proof
      cases;
      suppose m = 0 [case_hyp];
      qed by ASM_SIMP_TAC [CPRODUCT_SING; CPRODUCT_CLAUSES; FINITE_NUMSEG; IN_NUMSEG], case_hyp;
      suppose ~(m = 0) [case_hyp2];
      qed by ASM_SIMP_TAC [CPRODUCT_SING; CPRODUCT_CLAUSES; FINITE_NUMSEG; IN_NUMSEG], case_hyp2;
    end;
  end;
  now [second]
    let m n be num;
    thus cproduct (if m <= SUC n then SUC n INSERT (m..n) else m..n) f =
    (if m <= SUC n
     then cproduct (m..n) f * f (SUC n)
     else cproduct (m..n) f)
    proof
      cases;
      suppose m <= SUC n [case_hyp3];
        (if SUC n <= n
         then cproduct (m..n) f
         else f (SUC n) * cproduct (m..n) f) =
        cproduct (m..n) f * f (SUC n) [sufficient2] by REWRITE_TAC [ARITH_RULE `~(SUC n <= n)`; COMPLEX_MUL_AC];
        cproduct (SUC n INSERT (m..n)) f =
        (if true then cproduct (m..n) f * f (SUC n) else cproduct (m..n) f) [reduced] by ASM_SIMP_TAC [CPRODUCT_SING; CPRODUCT_CLAUSES; FINITE_NUMSEG; IN_NUMSEG], case_hyp3, sufficient2;
      qed by REWRITE_TAC, case_hyp3, reduced;
      suppose ~(m <= SUC n) [case_hyp4];
      qed by REWRITE_TAC, case_hyp4;
    end;
  end;
  (forall m.
       cproduct (if m = 0 then {0} else {}) f =
       (if m = 0 then f 0 else Cx (&1))) /\
  (forall m n.
       cproduct (if m <= SUC n then SUC n INSERT (m..n) else m..n) f =
       (if m <= SUC n
        then cproduct (m..n) f * f (SUC n)
        else cproduct (m..n) f)) [sufficient] by REPEAT STRIP_TAC, first, second;
qed by REWRITE_TAC [NUMSEG_CLAUSES], sufficient;
|miz}));;

let CPRODUCT_CLAUSES_RIGHT = Miz3_inline.prove
 (`!f m n. 0 < n /\ m <= n ==> cproduct(m..n) f = cproduct(m..n-1) f * (f n)`,
  ("@binding:Multivariate/complexes.ml:2173:4:CPRODUCT_CLAUSES_RIGHT:0", {miz|forall f m n.
    0 < n /\ m <= n ==> cproduct (m..n) f = cproduct (m..n - 1) f * f n
proof
  let f be num->real^2;
  let m be num;
  0 < 0 /\ m <= 0 ==> cproduct (m..0) f = cproduct (m..0 - 1) f * f 0 [base] by SIMP_TAC [LT_REFL; CPRODUCT_CLAUSES_NUMSEG; SUC_SUB1];
  now [step]
    let n be num;
    thus 0 < SUC n /\ m <= SUC n
    ==> cproduct (m..SUC n) f = cproduct (m..SUC n - 1) f * f (SUC n) by SIMP_TAC [LT_REFL; CPRODUCT_CLAUSES_NUMSEG; SUC_SUB1];
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let CPRODUCT_CLAUSES_LEFT = Miz3_inline.prove
 (`!f m n. m <= n ==> cproduct(m..n) f = f m * cproduct(m + 1..n) f`,
  ("@binding:Multivariate/complexes.ml:2178:4:CPRODUCT_CLAUSES_LEFT:0", {miz|forall f m n.
    m <= n ==> cproduct (m..n) f = f m * cproduct (m + 1..n) f by (SIMP_TAC [GSYM NUMSEG_LREC; CPRODUCT_CLAUSES; FINITE_NUMSEG; IN_NUMSEG] THEN ARITH_TAC);
|miz}));;

let CPRODUCT_IMAGE = Miz3_inline.prove
 (`!f g s. (!x y. x IN s /\ y IN s /\ f x = f y ==> (x = y))
           ==> (cproduct (IMAGE f s) g = cproduct s (g o f))`,
  ("@binding:Multivariate/complexes.ml:2183:4:CPRODUCT_IMAGE:0", {miz|!(f:?917260->?917236) g s. ((forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y)
==> cproduct (IMAGE f s) g = cproduct s (g o f))
proof
  monoidal (*) [sufficient2] by REWRITE_TAC [MONOIDAL_COMPLEX_MUL];
  forall (f :?917260->?917236) g s.
      (forall x y.
           x IN s /\
           y IN s /\
           (f :?917260->?917236) x = (f :?917260->?917236) y
           ==> x = y)
      ==> iterate (*) (IMAGE (f :?917260->?917236) s) g =
          iterate (*) s (g o (f :?917260->?917236)) [sufficient] by MATCH_MP_TAC ITERATE_IMAGE, sufficient2;
qed by REWRITE_TAC [cproduct; GSYM NEUTRAL_COMPLEX_MUL], sufficient;
|miz}));;

let CPRODUCT_OFFSET = Miz3_inline.prove
 (`!f m p. cproduct(m+p..n+p) f = cproduct(m..n) (\i. f(i + p))`,
  ("@binding:Multivariate/complexes.ml:2189:4:CPRODUCT_OFFSET:0", {miz|parameter n be num;
forall f m p.
    cproduct (m + p..n + p) f = cproduct (m..n) (\i. f (i + p)) by (SIMP_TAC [NUMSEG_OFFSET_IMAGE; CPRODUCT_IMAGE; EQ_ADD_RCANCEL; FINITE_NUMSEG] THEN REWRITE_TAC [o_DEF]);
|miz}));;

let CPRODUCT_CONST = Miz3_inline.prove
 (`!c s. FINITE s ==> cproduct s (\x. c) = c pow (CARD s)`,
  ("@binding:Multivariate/complexes.ml:2195:4:CPRODUCT_CONST:0", {miz|!c (s:?917338->bool). (FINITE s ==> cproduct s (\x. c) = c pow CARD s)
proof
  let c be real^2;
  (cproduct :(?917338->bool)->(?917338->real^2)->real^2)
  ({} :?917338->bool)
  (\x. c) =
  c pow CARD ({} :?917338->bool) /\
  (forall x s.
       (cproduct :(?917338->bool)->(?917338->real^2)->real^2) s (\x. c) =
       c pow CARD s /\
       ~(x IN s) /\
       FINITE s
       ==> (cproduct :(?917338->bool)->(?917338->real^2)->real^2)
           (x INSERT s)
           (\x. c) =
           c pow CARD (x INSERT s)) [sufficient] by SIMP_TAC [CPRODUCT_CLAUSES; CARD_CLAUSES; complex_pow];
qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient;
|miz}));;

let CPRODUCT_CONST_NUMSEG = Miz3_inline.prove
 (`!c m n. cproduct (m..n) (\x. c) = c pow ((n + 1) - m)`,
  ("@binding:Multivariate/complexes.ml:2200:4:CPRODUCT_CONST_NUMSEG:0", {miz|forall c m n. cproduct (m..n) (\x. c) = c pow ((n + 1) - m) by SIMP_TAC [CPRODUCT_CONST; CARD_NUMSEG; FINITE_NUMSEG];
|miz}));;

let CPRODUCT_PAIR = Miz3_inline.prove
 (`!f m n. cproduct(2*m..2*n+1) f = cproduct(m..n) (\i. f(2*i) * f(2*i+1))`,
  ("@binding:Multivariate/complexes.ml:2204:4:CPRODUCT_PAIR:0", {miz|forall f m n.
    cproduct (2 * m..2 * n + 1) f =
    cproduct (m..n) (\i. f (2 * i) * f (2 * i + 1)) by (MP_TAC (MATCH_MP ITERATE_PAIR MONOIDAL_COMPLEX_MUL) THEN REWRITE_TAC [cproduct; NEUTRAL_COMPLEX_MUL]);
|miz}));;

let CPRODUCT_REFLECT = Miz3_inline.prove
 (`!x m n. cproduct(m..n) x =
           if n < m then Cx(&1) else cproduct(0..n-m) (\i. x(n - i))`,
  ("@binding:Multivariate/complexes.ml:2209:4:CPRODUCT_REFLECT:0", {miz|forall x m n.
    cproduct (m..n) x =
    (if n < m then Cx (&1) else cproduct (0..n - m) (\i. x (n - i)))
proof
  let x be num->real^2;
  let m n be num;
  iterate (*) (m..n) x =
  (if n < m then Cx (&1) else iterate (*) (0..n - m) (\i. x (n - i))) [sufficient] by (GEN_REWRITE_TAC LAND_CONV [MATCH_MP ITERATE_REFLECT MONOIDAL_COMPLEX_MUL] THEN REWRITE_TAC [NEUTRAL_COMPLEX_MUL]);
qed by REWRITE_TAC [cproduct], sufficient;
|miz}));;

let CNJ_CPRODUCT = Miz3_inline.prove
 (`!f s. FINITE s ==> cnj(cproduct s f) = cproduct s (\i. cnj(f i))`,
  ("@binding:Multivariate/complexes.ml:2217:4:CNJ_CPRODUCT:0", {miz|!(f:?917534->real^2) s. (FINITE s ==> cnj (cproduct s f) = cproduct s (\i. cnj (f i)))
proof
  let f be ?917534->real^2;
  cnj (cproduct {} f) = cproduct {} (\i. cnj (f i)) /\
  (forall x s.
       cnj (cproduct s f) = cproduct s (\i. cnj (f i)) /\
       ~(x IN s) /\
       FINITE s
       ==> cnj (cproduct (x INSERT s) f) =
           cproduct (x INSERT s) (\i. cnj (f i))) [sufficient] by SIMP_TAC [CPRODUCT_CLAUSES; CNJ_MUL; CNJ_CX];
qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient;
|miz}));;

let CX_PRODUCT = Miz3_inline.prove
 (`!f s. FINITE s ==> Cx(product s f) = cproduct s (\i. Cx(f i))`,
  ("@binding:Multivariate/complexes.ml:2222:4:CX_PRODUCT:0", {miz|!(f:?917561->real) s. (FINITE s ==> Cx (product s f) = cproduct s (\i. Cx (f i)))
proof
  let f be ?917561->real;
  cproduct {} (\i. Cx (f i)) = Cx (product {} f) /\
  (forall x s.
       cproduct s (\i. Cx (f i)) = Cx (product s f) /\
       ~(x IN s) /\
       FINITE s
       ==> cproduct (x INSERT s) (\i. Cx (f i)) =
           Cx (product (x INSERT s) f)) [sufficient2] by SIMP_TAC [CPRODUCT_CLAUSES; PRODUCT_CLAUSES; GSYM CX_MUL];
  forall s. FINITE s ==> cproduct s (\i. Cx (f i)) = Cx (product s f) [sufficient] by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by CONV_TAC (ONCE_DEPTH_CONV SYM_CONV), sufficient;
|miz}));;

let CPRODUCT_SUPERSET = Miz3_inline.prove
 (`!f:A->complex u v.
        u SUBSET v /\ (!x. x IN v /\ ~(x IN u) ==> f(x) = Cx(&1))
        ==> cproduct v f = cproduct u f`,
  ("@binding:Multivariate/complexes.ml:2228:4:CPRODUCT_SUPERSET:0", {miz|!(f:A->real^2) u v. (u SUBSET v /\ (forall x. x IN v /\ ~(x IN u) ==> f x = Cx (&1))
==> cproduct v f = cproduct u f) by REWRITE_TAC [cproduct; GSYM NEUTRAL_COMPLEX_MUL; MATCH_MP ITERATE_SUPERSET MONOIDAL_COMPLEX_MUL];
|miz}));;

let CPRODUCT_UNION = Miz3_inline.prove
 (`!f s t. FINITE s /\ FINITE t /\ DISJOINT s t
           ==> (cproduct (s UNION t) f = cproduct s f * cproduct t f)`,
  ("@binding:Multivariate/complexes.ml:2235:4:CPRODUCT_UNION:0", {miz|!(f:?917635->real^2) s t. (FINITE s /\ FINITE t /\ DISJOINT s t
==> cproduct (s UNION t) f = cproduct s f * cproduct t f) by SIMP_TAC [cproduct; ITERATE_UNION; MONOIDAL_COMPLEX_MUL];
|miz}));;

let th = Miz3_inline.prove
 (`(!f g s.   (!x. x IN s ==> f(x) = g(x))
              ==> cproduct s (\i. f(i)) = cproduct s g) /\
   (!f g a b. (!i. a <= i /\ i <= b ==> f(i) = g(i))
              ==> cproduct(a..b) (\i. f(i)) = cproduct(a..b) g) /\
   (!f g p.   (!x. p x ==> f x = g x)
              ==> cproduct {y | p y} (\i. f(i)) = cproduct {y | p y} g)`,
  ("@binding:Multivariate/complexes.ml:2240:9:__miz3_local_86395:0", {miz|(forall f g s.
     (forall (x :?917696).
          (x :?917696) IN s ==> f (x :?917696) = g (x :?917696))
     ==> cproduct s (\i. f i) = cproduct s g) /\
(forall f g a b.
     (forall i. a <= i /\ i <= b ==> f i = g i)
     ==> cproduct (a..b) (\i. f i) = cproduct (a..b) g) /\
(forall f g (p :?917814->bool).
     (forall x. (p :?917814->bool) x ==> f x = g x)
     ==> cproduct {y | (p :?917814->bool) y} (\i. f i) =
         cproduct {y | (p :?917814->bool) y} g)
proof
  now [branch]
    let f g be ?917696->real^2;
    let s be ?917696->bool;
    assume forall x. x IN s ==> f x = g x [hyp];
    thus cproduct s (\i. f i) = cproduct s g
    proof
      forall x. x IN s ==> (\i. f i) x = g x [sufficient] by ASM_SIMP_TAC [IN_ELIM_THM; IN_NUMSEG], hyp;
    qed by MATCH_MP_TAC CPRODUCT_EQ, sufficient;
  end;
  now [branch2]
    let f g be num->real^2;
    let a b be num;
    assume forall i. a <= i /\ i <= b ==> f i = g i [hyp2];
    thus cproduct (a..b) (\i. f i) = cproduct (a..b) g
    proof
      forall x. x IN a..b ==> (\i. f i) x = g x [sufficient2] by ASM_SIMP_TAC [IN_ELIM_THM; IN_NUMSEG], hyp2;
    qed by MATCH_MP_TAC CPRODUCT_EQ, sufficient2;
  end;
  now [branch3]
    let f g be ?917814->real^2;
    let p be ?917814->bool;
    assume forall x. p x ==> f x = g x [hyp3];
    thus cproduct {y | p y} (\i. f i) = cproduct {y | p y} g
    proof
      forall x. x IN {y | p y} ==> (\i. f i) x = g x [sufficient3] by ASM_SIMP_TAC [IN_ELIM_THM; IN_NUMSEG], hyp3;
    qed by MATCH_MP_TAC CPRODUCT_EQ, sufficient3;
  end;
qed by REPEAT STRIP_TAC, branch, branch2, branch3;
|miz})) in
  extend_basic_congs (map SPEC_ALL (CONJUNCTS th));;

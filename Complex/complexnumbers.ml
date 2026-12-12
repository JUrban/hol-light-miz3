(* ========================================================================= *)
(* Basic definitions and properties of complex numbers.                      *)
(* ========================================================================= *)

needs "Library/transc.ml";;

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Definition of complex number type.                                        *)
(* ------------------------------------------------------------------------- *)

let complex_tybij_raw =
  new_type_definition "complex" ("complex","coords")
   (Miz3_inline.prove(`?x:real#real. T`,("@binding:Complex/complexnumbers.ml:15:3:__miz3_local_612:0", {miz|(((?) :(real#real->bool)->bool) (\(x :real#real). (T :bool))) by REWRITE_TAC [];
|miz})));;

let complex_tybij = (Miz3_inline.theorem "@binding:Complex/complexnumbers.ml:17:4:complex_tybij:0" {miz|(!(a:complex).
     (complex:real#real->complex)
     ((coords:complex->real#real) (a:complex)) =
     (a:complex)) /\
(!(r:real#real).
     (coords:complex->real#real)
     ((complex:real#real->complex) (r:real#real)) =
     (r:real#real)) [1] by ACCEPT_TAC (REWRITE_RULE [] complex_tybij_raw);
|miz});;

(* ------------------------------------------------------------------------- *)
(* Real and imaginary parts of a number.                                     *)
(* ------------------------------------------------------------------------- *)

let RE_DEF = new_definition
  `Re(z) = FST(coords(z))`;;

let IM_DEF = new_definition
  `Im(z) = SND(coords(z))`;;

(* ------------------------------------------------------------------------- *)
(* Set up overloading.                                                       *)
(* ------------------------------------------------------------------------- *)

do_list overload_interface
 ["+",`complex_add:complex->complex->complex`;
  "-",`complex_sub:complex->complex->complex`;
  "*",`complex_mul:complex->complex->complex`;
  "/",`complex_div:complex->complex->complex`;
  "--",`complex_neg:complex->complex`;
  "pow",`complex_pow:complex->num->complex`;
  "inv",`complex_inv:complex->complex`];;

let prioritize_complex() = prioritize_overload(mk_type("complex",[]));;

(* ------------------------------------------------------------------------- *)
(* Complex absolute value (modulus).                                         *)
(* ------------------------------------------------------------------------- *)

make_overloadable "norm" `:A->real`;;
overload_interface("norm",`complex_norm:complex->real`);;

let complex_norm = new_definition
  `norm(z) = sqrt(Re(z) pow 2 + Im(z) pow 2)`;;

(* ------------------------------------------------------------------------- *)
(* Imaginary unit (too inconvenient to use "i"!)                             *)
(* ------------------------------------------------------------------------- *)

let ii = new_definition
  `ii = complex(&0,&1)`;;

(* ------------------------------------------------------------------------- *)
(* Injection from reals.                                                     *)
(* ------------------------------------------------------------------------- *)

let CX_DEF = new_definition
  `Cx(a) = complex(a,&0)`;;

(* ------------------------------------------------------------------------- *)
(* Arithmetic operations.                                                    *)
(* ------------------------------------------------------------------------- *)

let complex_neg = new_definition
  `--z = complex(--(Re(z)),--(Im(z)))`;;

let complex_add = new_definition
  `w + z = complex(Re(w) + Re(z),Im(w) + Im(z))`;;

let complex_sub = new_definition
  `w - z = w + --z`;;

let complex_mul = new_definition
  `w * z = complex(Re(w) * Re(z) - Im(w) * Im(z),
                   Re(w) * Im(z) + Im(w) * Re(z))`;;

let complex_inv = new_definition
  `inv(z) = complex(Re(z) / (Re(z) pow 2 + Im(z) pow 2),
                    --(Im(z)) / (Re(z) pow 2 + Im(z) pow 2))`;;

let complex_div = new_definition
  `w / z = w * inv(z)`;;

let complex_pow = new_recursive_definition num_RECURSION
  `(x pow 0 = Cx(&1)) /\
   (!n. x pow (SUC n) = x * x pow n)`;;

(* ------------------------------------------------------------------------- *)
(* Various handy rewrites.                                                   *)
(* ------------------------------------------------------------------------- *)

let RE = Miz3_inline.prove
 (`(Re(complex(x,y)) = x)`,
  ("@binding:Complex/complexnumbers.ml:100:4:RE:0", {miz|parameter y x be real;
Re (complex (x,y)) = x by REWRITE_TAC [RE_DEF; complex_tybij];
|miz}));;

let IM = Miz3_inline.prove
 (`Im(complex(x,y)) = y`,
  ("@binding:Complex/complexnumbers.ml:104:4:IM:0", {miz|parameter x y be real;
Im (complex (x,y)) = y by REWRITE_TAC [IM_DEF; complex_tybij];
|miz}));;

let COMPLEX = Miz3_inline.prove
 (`complex(Re(z),Im(z)) = z`,
  ("@binding:Complex/complexnumbers.ml:108:4:COMPLEX:0", {miz|parameter z be complex;
complex (Re z,Im z) = z by REWRITE_TAC [IM_DEF; RE_DEF; complex_tybij];
|miz}));;

let COMPLEX_EQ = Miz3_inline.prove
 (`!w z. (w = z) <=> (Re(w) = Re(z)) /\ (Im(w) = Im(z))`,
  ("@binding:Complex/complexnumbers.ml:112:4:COMPLEX_EQ:0", {miz|!(w:complex) (z:complex). (w = z <=> Re w = Re z /\ Im w = Im z) by (REWRITE_TAC [RE_DEF; IM_DEF; GSYM PAIR_EQ] THEN MESON_TAC [complex_tybij]);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Crude tactic to automate very simple algebraic equivalences.              *)
(* ------------------------------------------------------------------------- *)

let SIMPLE_COMPLEX_ARITH_TAC =
  REWRITE_TAC[COMPLEX_EQ; RE; IM; CX_DEF;
              complex_add; complex_neg; complex_sub; complex_mul] THEN
  REAL_ARITH_TAC;;

let SIMPLE_COMPLEX_ARITH tm = prove(tm,SIMPLE_COMPLEX_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Basic algebraic properties that can be proved automatically by this.      *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_ADD_SYM = Miz3_inline.prove
 (`!x y. x + y = y + x`,
  ("@binding:Complex/complexnumbers.ml:131:4:COMPLEX_ADD_SYM:0", {miz|!(x:complex) (y:complex).
    (complex_add:complex->complex->complex) (x:complex) (y:complex) =
    (complex_add:complex->complex->complex) (y:complex) (x:complex) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_ADD_ASSOC = Miz3_inline.prove
 (`!x y z. x + y + z = (x + y) + z`,
  ("@binding:Complex/complexnumbers.ml:135:4:COMPLEX_ADD_ASSOC:0", {miz|!(x:complex) (y:complex) (z:complex).
    (complex_add:complex->complex->complex) (x:complex)
    ((complex_add:complex->complex->complex) (y:complex) (z:complex)) =
    (complex_add:complex->complex->complex)
    ((complex_add:complex->complex->complex) (x:complex) (y:complex))
    (z:complex) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_ADD_LID = Miz3_inline.prove
 (`!x. Cx(&0) + x = x`,
  ("@binding:Complex/complexnumbers.ml:139:4:COMPLEX_ADD_LID:0", {miz|!(x:complex).
    (complex_add:complex->complex->complex)
    ((Cx:real->complex) ((real_of_num:num->real)0))
    (x:complex) =
    (x:complex) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_ADD_LINV = Miz3_inline.prove
 (`!x. --x + x = Cx(&0)`,
  ("@binding:Complex/complexnumbers.ml:143:4:COMPLEX_ADD_LINV:0", {miz|!(x:complex).
    (complex_add:complex->complex->complex)
    ((complex_neg:complex->complex) (x:complex))
    (x:complex) =
    (Cx:real->complex) ((real_of_num:num->real)0) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_MUL_SYM = Miz3_inline.prove
 (`!x y. x * y = y * x`,
  ("@binding:Complex/complexnumbers.ml:147:4:COMPLEX_MUL_SYM:0", {miz|!(x:complex) (y:complex).
    (complex_mul:complex->complex->complex) (x:complex) (y:complex) =
    (complex_mul:complex->complex->complex) (y:complex) (x:complex) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_MUL_ASSOC = Miz3_inline.prove
 (`!x y z. x * y * z = (x * y) * z`,
  ("@binding:Complex/complexnumbers.ml:151:4:COMPLEX_MUL_ASSOC:0", {miz|!(x:complex) (y:complex) (z:complex).
    (complex_mul:complex->complex->complex) (x:complex)
    ((complex_mul:complex->complex->complex) (y:complex) (z:complex)) =
    (complex_mul:complex->complex->complex)
    ((complex_mul:complex->complex->complex) (x:complex) (y:complex))
    (z:complex) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_MUL_LID = Miz3_inline.prove
 (`!x. Cx(&1) * x = x`,
  ("@binding:Complex/complexnumbers.ml:155:4:COMPLEX_MUL_LID:0", {miz|!(x:complex).
    (complex_mul:complex->complex->complex)
    ((Cx:real->complex) ((real_of_num:num->real)1))
    (x:complex) =
    (x:complex) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_ADD_LDISTRIB = Miz3_inline.prove
 (`!x y z. x * (y + z) = x * y + x * z`,
  ("@binding:Complex/complexnumbers.ml:159:4:COMPLEX_ADD_LDISTRIB:0", {miz|!(x:complex) (y:complex) (z:complex).
    (complex_mul:complex->complex->complex) (x:complex)
    ((complex_add:complex->complex->complex) (y:complex) (z:complex)) =
    (complex_add:complex->complex->complex)
    ((complex_mul:complex->complex->complex) (x:complex) (y:complex))
    ((complex_mul:complex->complex->complex) (x:complex) (z:complex)) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_ADD_AC = Miz3_inline.prove
 (`(m + n = n + m) /\ ((m + n) + p = m + n + p) /\ (m + n + p = n + m + p)`,
  ("@binding:Complex/complexnumbers.ml:163:4:COMPLEX_ADD_AC:0", {miz|parameter n m p be complex;
(complex_add:complex->complex->complex) (m:complex) (n:complex) =
(complex_add:complex->complex->complex) (n:complex) (m:complex) /\
(complex_add:complex->complex->complex)
((complex_add:complex->complex->complex) (m:complex) (n:complex))
(p:complex) =
(complex_add:complex->complex->complex) (m:complex)
((complex_add:complex->complex->complex) (n:complex) (p:complex)) /\
(complex_add:complex->complex->complex) (m:complex)
((complex_add:complex->complex->complex) (n:complex) (p:complex)) =
(complex_add:complex->complex->complex) (n:complex)
((complex_add:complex->complex->complex) (m:complex) (p:complex)) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_MUL_AC = Miz3_inline.prove
 (`(m * n = n * m) /\ ((m * n) * p = m * n * p) /\ (m * n * p = n * m * p)`,
  ("@binding:Complex/complexnumbers.ml:167:4:COMPLEX_MUL_AC:0", {miz|parameter n m p be complex;
(complex_mul:complex->complex->complex) (m:complex) (n:complex) =
(complex_mul:complex->complex->complex) (n:complex) (m:complex) /\
(complex_mul:complex->complex->complex)
((complex_mul:complex->complex->complex) (m:complex) (n:complex))
(p:complex) =
(complex_mul:complex->complex->complex) (m:complex)
((complex_mul:complex->complex->complex) (n:complex) (p:complex)) /\
(complex_mul:complex->complex->complex) (m:complex)
((complex_mul:complex->complex->complex) (n:complex) (p:complex)) =
(complex_mul:complex->complex->complex) (n:complex)
((complex_mul:complex->complex->complex) (m:complex) (p:complex)) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_ADD_RID = Miz3_inline.prove
 (`!x. x + Cx(&0) = x`,
  ("@binding:Complex/complexnumbers.ml:171:4:COMPLEX_ADD_RID:0", {miz|!(x:complex).
    (complex_add:complex->complex->complex) (x:complex)
    ((Cx:real->complex) ((real_of_num:num->real)0)) =
    (x:complex) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_MUL_RID = Miz3_inline.prove
 (`!x. x * Cx(&1) = x`,
  ("@binding:Complex/complexnumbers.ml:175:4:COMPLEX_MUL_RID:0", {miz|!(x:complex).
    (complex_mul:complex->complex->complex) (x:complex)
    ((Cx:real->complex) ((real_of_num:num->real)1)) =
    (x:complex) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_ADD_RINV = Miz3_inline.prove
 (`!x. x + --x = Cx(&0)`,
  ("@binding:Complex/complexnumbers.ml:179:4:COMPLEX_ADD_RINV:0", {miz|!(x:complex).
    (complex_add:complex->complex->complex) (x:complex)
    ((complex_neg:complex->complex) (x:complex)) =
    (Cx:real->complex) ((real_of_num:num->real)0) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_ADD_RDISTRIB = Miz3_inline.prove
 (`!x y z. (x + y) * z = x * z + y * z`,
  ("@binding:Complex/complexnumbers.ml:183:4:COMPLEX_ADD_RDISTRIB:0", {miz|!(x:complex) (y:complex) (z:complex).
    (complex_mul:complex->complex->complex)
    ((complex_add:complex->complex->complex) (x:complex) (y:complex))
    (z:complex) =
    (complex_add:complex->complex->complex)
    ((complex_mul:complex->complex->complex) (x:complex) (z:complex))
    ((complex_mul:complex->complex->complex) (y:complex) (z:complex)) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_EQ_ADD_LCANCEL = Miz3_inline.prove
 (`!x y z. (x + y = x + z) <=> (y = z)`,
  ("@binding:Complex/complexnumbers.ml:187:4:COMPLEX_EQ_ADD_LCANCEL:0", {miz|!(x:complex) (y:complex) (z:complex).
    ((complex_add:complex->complex->complex) (x:complex) (y:complex) =
     (complex_add:complex->complex->complex) (x:complex) (z:complex)) =
    (y:complex) =
    (z:complex) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_EQ_ADD_RCANCEL = Miz3_inline.prove
 (`!x y z. (x + z = y + z) <=> (x = y)`,
  ("@binding:Complex/complexnumbers.ml:191:4:COMPLEX_EQ_ADD_RCANCEL:0", {miz|!(x:complex) (y:complex) (z:complex).
    ((complex_add:complex->complex->complex) (x:complex) (z:complex) =
     (complex_add:complex->complex->complex) (y:complex) (z:complex)) =
    (x:complex) =
    (y:complex) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_MUL_RZERO = Miz3_inline.prove
 (`!x. x * Cx(&0) = Cx(&0)`,
  ("@binding:Complex/complexnumbers.ml:195:4:COMPLEX_MUL_RZERO:0", {miz|!(x:complex).
    (complex_mul:complex->complex->complex) (x:complex)
    ((Cx:real->complex) ((real_of_num:num->real)0)) =
    (Cx:real->complex) ((real_of_num:num->real)0) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_MUL_LZERO = Miz3_inline.prove
 (`!x. Cx(&0) * x = Cx(&0)`,
  ("@binding:Complex/complexnumbers.ml:199:4:COMPLEX_MUL_LZERO:0", {miz|!(x:complex).
    (complex_mul:complex->complex->complex)
    ((Cx:real->complex) ((real_of_num:num->real)0))
    (x:complex) =
    (Cx:real->complex) ((real_of_num:num->real)0) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_NEG_NEG = Miz3_inline.prove
 (`!x. --(--x) = x`,
  ("@binding:Complex/complexnumbers.ml:203:4:COMPLEX_NEG_NEG:0", {miz|!(x:complex).
    (complex_neg:complex->complex)
    ((complex_neg:complex->complex) (x:complex)) =
    (x:complex) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_MUL_RNEG = Miz3_inline.prove
 (`!x y. x * --y = --(x * y)`,
  ("@binding:Complex/complexnumbers.ml:207:4:COMPLEX_MUL_RNEG:0", {miz|!(x:complex) (y:complex).
    (complex_mul:complex->complex->complex) (x:complex)
    ((complex_neg:complex->complex) (y:complex)) =
    (complex_neg:complex->complex)
    ((complex_mul:complex->complex->complex) (x:complex) (y:complex)) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_MUL_LNEG = Miz3_inline.prove
 (`!x y. --x * y = --(x * y)`,
  ("@binding:Complex/complexnumbers.ml:211:4:COMPLEX_MUL_LNEG:0", {miz|!(x:complex) (y:complex).
    (complex_mul:complex->complex->complex)
    ((complex_neg:complex->complex) (x:complex))
    (y:complex) =
    (complex_neg:complex->complex)
    ((complex_mul:complex->complex->complex) (x:complex) (y:complex)) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_NEG_ADD = Miz3_inline.prove
 (`!x y. --(x + y) = --x + --y`,
  ("@binding:Complex/complexnumbers.ml:215:4:COMPLEX_NEG_ADD:0", {miz|!(x:complex) (y:complex).
    (complex_neg:complex->complex)
    ((complex_add:complex->complex->complex) (x:complex) (y:complex)) =
    (complex_add:complex->complex->complex)
    ((complex_neg:complex->complex) (x:complex))
    ((complex_neg:complex->complex) (y:complex)) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_NEG_0 = Miz3_inline.prove
 (`--Cx(&0) = Cx(&0)`,
  ("@binding:Complex/complexnumbers.ml:219:4:COMPLEX_NEG_0:0", {miz|(complex_neg:complex->complex)
((Cx:real->complex) ((real_of_num:num->real)0)) =
(Cx:real->complex) ((real_of_num:num->real)0) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_EQ_ADD_LCANCEL_0 = Miz3_inline.prove
 (`!x y. (x + y = x) <=> (y = Cx(&0))`,
  ("@binding:Complex/complexnumbers.ml:223:4:COMPLEX_EQ_ADD_LCANCEL_0:0", {miz|!(x:complex) (y:complex).
    ((complex_add:complex->complex->complex) (x:complex) (y:complex) =
     (x:complex)) =
    (y:complex) =
    (Cx:real->complex) ((real_of_num:num->real)0) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_EQ_ADD_RCANCEL_0 = Miz3_inline.prove
 (`!x y. (x + y = y) <=> (x = Cx(&0))`,
  ("@binding:Complex/complexnumbers.ml:227:4:COMPLEX_EQ_ADD_RCANCEL_0:0", {miz|!(x:complex) (y:complex).
    ((complex_add:complex->complex->complex) (x:complex) (y:complex) =
     (y:complex)) =
    (x:complex) =
    (Cx:real->complex) ((real_of_num:num->real)0) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_LNEG_UNIQ = Miz3_inline.prove
 (`!x y. (x + y = Cx(&0)) <=> (x = --y)`,
  ("@binding:Complex/complexnumbers.ml:231:4:COMPLEX_LNEG_UNIQ:0", {miz|!(x:complex) (y:complex).
    ((complex_add:complex->complex->complex) (x:complex) (y:complex) =
     (Cx:real->complex) ((real_of_num:num->real)0)) =
    (x:complex) =
    (complex_neg:complex->complex) (y:complex) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_RNEG_UNIQ = Miz3_inline.prove
 (`!x y. (x + y = Cx(&0)) <=> (y = --x)`,
  ("@binding:Complex/complexnumbers.ml:235:4:COMPLEX_RNEG_UNIQ:0", {miz|!(x:complex) (y:complex).
    ((complex_add:complex->complex->complex) (x:complex) (y:complex) =
     (Cx:real->complex) ((real_of_num:num->real)0)) =
    (y:complex) =
    (complex_neg:complex->complex) (x:complex) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_NEG_LMUL = Miz3_inline.prove
 (`!x y. --(x * y) = --x * y`,
  ("@binding:Complex/complexnumbers.ml:239:4:COMPLEX_NEG_LMUL:0", {miz|!(x:complex) (y:complex).
    (complex_neg:complex->complex)
    ((complex_mul:complex->complex->complex) (x:complex) (y:complex)) =
    (complex_mul:complex->complex->complex)
    ((complex_neg:complex->complex) (x:complex))
    (y:complex) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_NEG_RMUL = Miz3_inline.prove
 (`!x y. --(x * y) = x * --y`,
  ("@binding:Complex/complexnumbers.ml:243:4:COMPLEX_NEG_RMUL:0", {miz|!(x:complex) (y:complex).
    (complex_neg:complex->complex)
    ((complex_mul:complex->complex->complex) (x:complex) (y:complex)) =
    (complex_mul:complex->complex->complex) (x:complex)
    ((complex_neg:complex->complex) (y:complex)) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_NEG_MUL2 = Miz3_inline.prove
 (`!x y. --x * --y = x * y`,
  ("@binding:Complex/complexnumbers.ml:247:4:COMPLEX_NEG_MUL2:0", {miz|!(x:complex) (y:complex).
    (complex_mul:complex->complex->complex)
    ((complex_neg:complex->complex) (x:complex))
    ((complex_neg:complex->complex) (y:complex)) =
    (complex_mul:complex->complex->complex) (x:complex) (y:complex) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_SUB_ADD = Miz3_inline.prove
 (`!x y. x - y + y = x`,
  ("@binding:Complex/complexnumbers.ml:251:4:COMPLEX_SUB_ADD:0", {miz|!(x:complex) (y:complex).
    (complex_add:complex->complex->complex)
    ((complex_sub:complex->complex->complex) (x:complex) (y:complex))
    (y:complex) =
    (x:complex) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_SUB_ADD2 = Miz3_inline.prove
 (`!x y. y + x - y = x`,
  ("@binding:Complex/complexnumbers.ml:255:4:COMPLEX_SUB_ADD2:0", {miz|!(x:complex) (y:complex).
    (complex_add:complex->complex->complex) (y:complex)
    ((complex_sub:complex->complex->complex) (x:complex) (y:complex)) =
    (x:complex) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_SUB_REFL = Miz3_inline.prove
 (`!x. x - x = Cx(&0)`,
  ("@binding:Complex/complexnumbers.ml:259:4:COMPLEX_SUB_REFL:0", {miz|!(x:complex).
    (complex_sub:complex->complex->complex) (x:complex) (x:complex) =
    (Cx:real->complex) ((real_of_num:num->real)0) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_SUB_0 = Miz3_inline.prove
 (`!x y. (x - y = Cx(&0)) <=> (x = y)`,
  ("@binding:Complex/complexnumbers.ml:263:4:COMPLEX_SUB_0:0", {miz|!(x:complex) (y:complex).
    ((complex_sub:complex->complex->complex) (x:complex) (y:complex) =
     (Cx:real->complex) ((real_of_num:num->real)0)) =
    (x:complex) =
    (y:complex) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_NEG_EQ_0 = Miz3_inline.prove
 (`!x. (--x = Cx(&0)) <=> (x = Cx(&0))`,
  ("@binding:Complex/complexnumbers.ml:267:4:COMPLEX_NEG_EQ_0:0", {miz|!(x:complex).
    ((complex_neg:complex->complex) (x:complex) =
     (Cx:real->complex) ((real_of_num:num->real)0)) =
    (x:complex) =
    (Cx:real->complex) ((real_of_num:num->real)0) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_NEG_SUB = Miz3_inline.prove
 (`!x y. --(x - y) = y - x`,
  ("@binding:Complex/complexnumbers.ml:271:4:COMPLEX_NEG_SUB:0", {miz|!(x:complex) (y:complex).
    (complex_neg:complex->complex)
    ((complex_sub:complex->complex->complex) (x:complex) (y:complex)) =
    (complex_sub:complex->complex->complex) (y:complex) (x:complex) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_ADD_SUB = Miz3_inline.prove
 (`!x y. (x + y) - x = y`,
  ("@binding:Complex/complexnumbers.ml:275:4:COMPLEX_ADD_SUB:0", {miz|!(x:complex) (y:complex).
    (complex_sub:complex->complex->complex)
    ((complex_add:complex->complex->complex) (x:complex) (y:complex))
    (x:complex) =
    (y:complex) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_NEG_EQ = Miz3_inline.prove
 (`!x y. (--x = y) <=> (x = --y)`,
  ("@binding:Complex/complexnumbers.ml:279:4:COMPLEX_NEG_EQ:0", {miz|!(x:complex) (y:complex).
    ((complex_neg:complex->complex) (x:complex) = (y:complex)) =
    (x:complex) =
    (complex_neg:complex->complex) (y:complex) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_NEG_MINUS1 = Miz3_inline.prove
 (`!x. --x = --Cx(&1) * x`,
  ("@binding:Complex/complexnumbers.ml:283:4:COMPLEX_NEG_MINUS1:0", {miz|!(x:complex).
    (complex_neg:complex->complex) (x:complex) =
    (complex_mul:complex->complex->complex)
    ((complex_neg:complex->complex)
    ((Cx:real->complex) ((real_of_num:num->real)1)))
    (x:complex) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_SUB_SUB = Miz3_inline.prove
 (`!x y. x - y - x = --y`,
  ("@binding:Complex/complexnumbers.ml:287:4:COMPLEX_SUB_SUB:0", {miz|!(x:complex) (y:complex).
    (complex_sub:complex->complex->complex)
    ((complex_sub:complex->complex->complex) (x:complex) (y:complex))
    (x:complex) =
    (complex_neg:complex->complex) (y:complex) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_ADD2_SUB2 = Miz3_inline.prove
 (`!a b c d. (a + b) - (c + d) = a - c + b - d`,
  ("@binding:Complex/complexnumbers.ml:291:4:COMPLEX_ADD2_SUB2:0", {miz|!(a:complex) (b:complex) (c:complex) (d:complex).
    (complex_sub:complex->complex->complex)
    ((complex_add:complex->complex->complex) (a:complex) (b:complex))
    ((complex_add:complex->complex->complex) (c:complex) (d:complex)) =
    (complex_add:complex->complex->complex)
    ((complex_sub:complex->complex->complex) (a:complex) (c:complex))
    ((complex_sub:complex->complex->complex) (b:complex) (d:complex)) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_SUB_LZERO = Miz3_inline.prove
 (`!x. Cx(&0) - x = --x`,
  ("@binding:Complex/complexnumbers.ml:295:4:COMPLEX_SUB_LZERO:0", {miz|!(x:complex).
    (complex_sub:complex->complex->complex)
    ((Cx:real->complex) ((real_of_num:num->real)0))
    (x:complex) =
    (complex_neg:complex->complex) (x:complex) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_SUB_RZERO = Miz3_inline.prove
 (`!x. x - Cx(&0) = x`,
  ("@binding:Complex/complexnumbers.ml:299:4:COMPLEX_SUB_RZERO:0", {miz|!(x:complex).
    (complex_sub:complex->complex->complex) (x:complex)
    ((Cx:real->complex) ((real_of_num:num->real)0)) =
    (x:complex) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_SUB_LNEG = Miz3_inline.prove
 (`!x y. --x - y = --(x + y)`,
  ("@binding:Complex/complexnumbers.ml:303:4:COMPLEX_SUB_LNEG:0", {miz|!(x:complex) (y:complex).
    (complex_sub:complex->complex->complex)
    ((complex_neg:complex->complex) (x:complex))
    (y:complex) =
    (complex_neg:complex->complex)
    ((complex_add:complex->complex->complex) (x:complex) (y:complex)) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_SUB_RNEG = Miz3_inline.prove
 (`!x y. x - --y = x + y`,
  ("@binding:Complex/complexnumbers.ml:307:4:COMPLEX_SUB_RNEG:0", {miz|!(x:complex) (y:complex).
    (complex_sub:complex->complex->complex) (x:complex)
    ((complex_neg:complex->complex) (y:complex)) =
    (complex_add:complex->complex->complex) (x:complex) (y:complex) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_SUB_NEG2 = Miz3_inline.prove
 (`!x y. --x - --y = y - x`,
  ("@binding:Complex/complexnumbers.ml:311:4:COMPLEX_SUB_NEG2:0", {miz|!(x:complex) (y:complex).
    (complex_sub:complex->complex->complex)
    ((complex_neg:complex->complex) (x:complex))
    ((complex_neg:complex->complex) (y:complex)) =
    (complex_sub:complex->complex->complex) (y:complex) (x:complex) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_SUB_TRIANGLE = Miz3_inline.prove
 (`!a b c. a - b + b - c = a - c`,
  ("@binding:Complex/complexnumbers.ml:315:4:COMPLEX_SUB_TRIANGLE:0", {miz|!(a:complex) (b:complex) (c:complex).
    (complex_add:complex->complex->complex)
    ((complex_sub:complex->complex->complex) (a:complex) (b:complex))
    ((complex_sub:complex->complex->complex) (b:complex) (c:complex)) =
    (complex_sub:complex->complex->complex) (a:complex) (c:complex) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_EQ_SUB_LADD = Miz3_inline.prove
 (`!x y z. (x = y - z) <=> (x + z = y)`,
  ("@binding:Complex/complexnumbers.ml:319:4:COMPLEX_EQ_SUB_LADD:0", {miz|!(x:complex) (y:complex) (z:complex).
    ((x:complex) =
     (complex_sub:complex->complex->complex) (y:complex) (z:complex)) =
    (complex_add:complex->complex->complex) (x:complex) (z:complex) =
    (y:complex) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_EQ_SUB_RADD = Miz3_inline.prove
 (`!x y z. (x - y = z) <=> (x = z + y)`,
  ("@binding:Complex/complexnumbers.ml:323:4:COMPLEX_EQ_SUB_RADD:0", {miz|!(x:complex) (y:complex) (z:complex).
    ((complex_sub:complex->complex->complex) (x:complex) (y:complex) =
     (z:complex)) =
    (x:complex) =
    (complex_add:complex->complex->complex) (z:complex) (y:complex) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_SUB_SUB2 = Miz3_inline.prove
 (`!x y. x - (x - y) = y`,
  ("@binding:Complex/complexnumbers.ml:327:4:COMPLEX_SUB_SUB2:0", {miz|!(x:complex) (y:complex).
    (complex_sub:complex->complex->complex) (x:complex)
    ((complex_sub:complex->complex->complex) (x:complex) (y:complex)) =
    (y:complex) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_ADD_SUB2 = Miz3_inline.prove
 (`!x y. x - (x + y) = --y`,
  ("@binding:Complex/complexnumbers.ml:331:4:COMPLEX_ADD_SUB2:0", {miz|!(x:complex) (y:complex).
    (complex_sub:complex->complex->complex) (x:complex)
    ((complex_add:complex->complex->complex) (x:complex) (y:complex)) =
    (complex_neg:complex->complex) (y:complex) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_DIFFSQ = Miz3_inline.prove
 (`!x y. (x + y) * (x - y) = x * x - y * y`,
  ("@binding:Complex/complexnumbers.ml:335:4:COMPLEX_DIFFSQ:0", {miz|!(x:complex) (y:complex).
    (complex_mul:complex->complex->complex)
    ((complex_add:complex->complex->complex) (x:complex) (y:complex))
    ((complex_sub:complex->complex->complex) (x:complex) (y:complex)) =
    (complex_sub:complex->complex->complex)
    ((complex_mul:complex->complex->complex) (x:complex) (x:complex))
    ((complex_mul:complex->complex->complex) (y:complex) (y:complex)) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_EQ_NEG2 = Miz3_inline.prove
 (`!x y. (--x = --y) <=> (x = y)`,
  ("@binding:Complex/complexnumbers.ml:339:4:COMPLEX_EQ_NEG2:0", {miz|!(x:complex) (y:complex).
    ((complex_neg:complex->complex) (x:complex) =
     (complex_neg:complex->complex) (y:complex)) =
    (x:complex) =
    (y:complex) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_SUB_LDISTRIB = Miz3_inline.prove
 (`!x y z. x * (y - z) = x * y - x * z`,
  ("@binding:Complex/complexnumbers.ml:343:4:COMPLEX_SUB_LDISTRIB:0", {miz|!(x:complex) (y:complex) (z:complex).
    (complex_mul:complex->complex->complex) (x:complex)
    ((complex_sub:complex->complex->complex) (y:complex) (z:complex)) =
    (complex_sub:complex->complex->complex)
    ((complex_mul:complex->complex->complex) (x:complex) (y:complex))
    ((complex_mul:complex->complex->complex) (x:complex) (z:complex)) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_SUB_RDISTRIB = Miz3_inline.prove
 (`!x y z. (x - y) * z = x * z - y * z`,
  ("@binding:Complex/complexnumbers.ml:347:4:COMPLEX_SUB_RDISTRIB:0", {miz|!(x:complex) (y:complex) (z:complex).
    (complex_mul:complex->complex->complex)
    ((complex_sub:complex->complex->complex) (x:complex) (y:complex))
    (z:complex) =
    (complex_sub:complex->complex->complex)
    ((complex_mul:complex->complex->complex) (x:complex) (z:complex))
    ((complex_mul:complex->complex->complex) (y:complex) (z:complex)) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_MUL_2 = Miz3_inline.prove
 (`!x. &2 * x = x + x`,
  ("@binding:Complex/complexnumbers.ml:351:4:COMPLEX_MUL_2:0", {miz|!(x:real). (&2 * x = x + x) by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Homomorphic embedding properties for Cx mapping.                          *)
(* ------------------------------------------------------------------------- *)

let CX_INJ = Miz3_inline.prove
 (`!x y. (Cx(x) = Cx(y)) <=> (x = y)`,
  ("@binding:Complex/complexnumbers.ml:359:4:CX_INJ:0", {miz|!(x:real) (y:real). (Cx x = Cx y <=> x = y) by REWRITE_TAC [CX_DEF; COMPLEX_EQ; RE; IM];
|miz}));;

let CX_NEG = Miz3_inline.prove
 (`!x. Cx(--x) = --(Cx(x))`,
  ("@binding:Complex/complexnumbers.ml:363:4:CX_NEG:0", {miz|!(x:real).
    (Cx:real->complex) ((real_neg:real->real) (x:real)) =
    (complex_neg:complex->complex) ((Cx:real->complex) (x:real)) [1] by REWRITE_TAC [CX_DEF; complex_neg; RE; IM; REAL_NEG_0];
|miz}));;

let CX_INV = Miz3_inline.prove
 (`!x. Cx(inv x) = inv(Cx x)`,
  ("@binding:Complex/complexnumbers.ml:367:4:CX_INV:0", {miz|!(x:real).
    (Cx:real->complex) ((real_inv:real->real) (x:real)) =
    (complex_inv:complex->complex) ((Cx:real->complex) (x:real)) [1]
proof
  let x be real;
  (x:real) = (real_of_num:num->real)0
  ==> (real_inv:real->real) (x:real) =
      (real_mul:real->real->real) (x:real)
      ((real_mul:real->real->real) ((real_inv:real->real) (x:real))
      ((real_inv:real->real) (x:real))) [2]
  proof
    assume (x:real) = (real_of_num:num->real)0 [3];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [REAL_INV_0; REAL_MUL_LZERO]),3;
  ~((x:real) = (real_of_num:num->real)0)
  ==> (real_inv:real->real) (x:real) =
      (real_mul:real->real->real) (x:real)
      ((real_mul:real->real->real) ((real_inv:real->real) (x:real))
      ((real_inv:real->real) (x:real))) [4]
  proof
    assume ~((x:real) = (real_of_num:num->real)0) [5];
    (real_of_num:num->real)1 =
    (real_mul:real->real->real) (x:real)
    ((real_inv:real->real) (x:real)) [6]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [REAL_MUL_RINV]),5;
    (real_mul:real->real->real) ((real_of_num:num->real)1) =
    (real_mul:real->real->real)
    ((real_mul:real->real->real) (x:real)
    ((real_inv:real->real) (x:real))) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),5,6;
    (real_mul:real->real->real) ((real_of_num:num->real)1)
    ((real_inv:real->real) (x:real)) =
    (real_mul:real->real->real)
    ((real_mul:real->real->real) (x:real)
    ((real_inv:real->real) (x:real)))
    ((real_inv:real->real) (x:real)) [8]
      by MIZ3_HOL_BRANCHES [""] 1 (AP_THM_TAC),5,7;
    (real_inv:real->real) (x:real) =
    (real_mul:real->real->real)
    ((real_mul:real->real->real) (x:real)
    ((real_inv:real->real) (x:real)))
    ((real_inv:real->real) (x:real)) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID]),5,8;
    (real_inv:real->real) (x:real) =
    (real_mul:real->real->real) (x:real)
    ((real_mul:real->real->real) ((real_inv:real->real) (x:real))
    ((real_inv:real->real) (x:real))) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_MUL_ASSOC]),5,9;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [REAL_INV_0; REAL_MUL_LZERO]),5,10;
  (real_inv:real->real) (x:real) =
  (real_mul:real->real->real) (x:real)
  ((real_mul:real->real->real) ((real_inv:real->real) (x:real))
  ((real_inv:real->real) (x:real))) [11]
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "x = &0")),2,4;
  (real_inv:real->real) (x:real) =
  (real_mul:real->real->real) (x:real)
  ((real_inv:real->real)
  ((real_add:real->real->real)
   ((real_mul:real->real->real) (x:real) (x:real))
  ((real_of_num:num->real)0))) [12]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_ADD_RID; REAL_INV_MUL]),11;
  (complex:real#real->complex)
  ((real_inv:real->real) (x:real),(real_of_num:num->real)0) =
  (complex:real#real->complex)
  ((real_mul:real->real->real) (x:real)
   ((real_inv:real->real)
   ((real_add:real->real->real) ((real_pow:real->num->real) (x:real) 2)
   ((real_pow:real->num->real) ((real_of_num:num->real)0) 2))),
   (real_of_num:num->real)0) [13]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [COMPLEX_EQ; REAL_POW_2; REAL_MUL_RZERO; RE; IM]),12;
  (complex:real#real->complex)
  ((real_inv:real->real) (x:real),(real_of_num:num->real)0) =
  (complex:real#real->complex)
  ((real_div:real->real->real) (x:real)
   ((real_add:real->real->real) ((real_pow:real->num->real) (x:real) 2)
   ((real_pow:real->num->real) ((real_of_num:num->real)0) 2)),
   (real_div:real->real->real)
   ((real_neg:real->real) ((real_of_num:num->real)0))
   ((real_add:real->real->real) ((real_pow:real->num->real) (x:real) 2)
   ((real_pow:real->num->real) ((real_of_num:num->real)0) 2))) [14]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [real_div; REAL_NEG_0; REAL_MUL_LZERO]),13;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [CX_DEF; complex_inv; RE; IM]),14;
|miz}));;

let CX_ADD = Miz3_inline.prove
 (`!x y. Cx(x + y) = Cx(x) + Cx(y)`,
  ("@binding:Complex/complexnumbers.ml:380:4:CX_ADD:0", {miz|!(x:real) (y:real).
    (Cx:real->complex) ((real_add:real->real->real) (x:real) (y:real)) =
    (complex_add:complex->complex->complex)
    ((Cx:real->complex) (x:real))
    ((Cx:real->complex) (y:real)) [1] by REWRITE_TAC [CX_DEF; complex_add; RE; IM; REAL_ADD_LID];
|miz}));;

let CX_SUB = Miz3_inline.prove
 (`!x y. Cx(x - y) = Cx(x) - Cx(y)`,
  ("@binding:Complex/complexnumbers.ml:384:4:CX_SUB:0", {miz|!(x:real) (y:real).
    (Cx:real->complex) ((real_sub:real->real->real) (x:real) (y:real)) =
    (complex_sub:complex->complex->complex)
    ((Cx:real->complex) (x:real))
    ((Cx:real->complex) (y:real)) [1] by REWRITE_TAC [complex_sub; real_sub; CX_ADD; CX_NEG];
|miz}));;

let CX_MUL = Miz3_inline.prove
 (`!x y. Cx(x * y) = Cx(x) * Cx(y)`,
  ("@binding:Complex/complexnumbers.ml:388:4:CX_MUL:0", {miz|!(x:real) (y:real).
    (Cx:real->complex) ((real_mul:real->real->real) (x:real) (y:real)) =
    (complex_mul:complex->complex->complex)
    ((Cx:real->complex) (x:real))
    ((Cx:real->complex) (y:real)) [1]
proof
  !(x:real) (y:real).
      (complex:real#real->complex)
      ((real_mul:real->real->real) (x:real) (y:real),
       (real_of_num:num->real)0) =
      (complex:real#real->complex)
      ((real_sub:real->real->real)
       ((real_mul:real->real->real) (x:real) (y:real))
       ((real_of_num:num->real)0),
       (real_add:real->real->real) ((real_of_num:num->real)0)
       ((real_of_num:num->real)0)) [2]
    by REWRITE_TAC [REAL_SUB_RZERO; REAL_ADD_RID];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [CX_DEF; complex_mul; RE; IM; REAL_MUL_LZERO; REAL_MUL_RZERO]),2;
|miz}));;

let CX_DIV = Miz3_inline.prove
 (`!x y. Cx(x / y) = Cx(x) / Cx(y)`,
  ("@binding:Complex/complexnumbers.ml:393:4:CX_DIV:0", {miz|!(x:real) (y:real).
    (Cx:real->complex) ((real_div:real->real->real) (x:real) (y:real)) =
    (complex_div:complex->complex->complex)
    ((Cx:real->complex) (x:real))
    ((Cx:real->complex) (y:real)) [1] by REWRITE_TAC [complex_div; real_div; CX_MUL; CX_INV];
|miz}));;

let CX_POW = Miz3_inline.prove
 (`!x n. Cx(x pow n) = Cx(x) pow n`,
  ("@binding:Complex/complexnumbers.ml:397:4:CX_POW:0", {miz|!(x:real) (n:num).
    (Cx:real->complex) ((real_pow:real->num->real) (x:real) (n:num)) =
    (complex_pow:complex->num->complex) ((Cx:real->complex) (x:real))
    (n:num) [1]
proof
  let x be real;
  (Cx:real->complex) ((real_pow:real->num->real) (x:real) 0) =
  (complex_pow:complex->num->complex) ((Cx:real->complex) (x:real)) 0 [2]
    by ASM_REWRITE_TAC [complex_pow; real_pow; CX_MUL];
  !(n:num).
      (Cx:real->complex) ((real_pow:real->num->real) (x:real) (n:num)) =
      (complex_pow:complex->num->complex) ((Cx:real->complex) (x:real))
      (n:num)
      ==> (Cx:real->complex)
          ((real_pow:real->num->real) (x:real)
          ((SUC:num->num) (n:num))) =
          (complex_pow:complex->num->complex)
          ((Cx:real->complex) (x:real))
          ((SUC:num->num) (n:num)) [3]
  proof
    let n be num;
    assume (Cx:real->complex)
           ((real_pow:real->num->real) (x:real) (n:num)) =
           (complex_pow:complex->num->complex)
           ((Cx:real->complex) (x:real))
           (n:num) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [complex_pow; real_pow; CX_MUL]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let CX_ABS = Miz3_inline.prove
 (`!x. Cx(abs x) = Cx(norm(Cx(x)))`,
  ("@binding:Complex/complexnumbers.ml:402:4:CX_ABS:0", {miz|!(x:real).
    (Cx:real->complex) ((real_abs:real->real) (x:real)) =
    (Cx:real->complex)
    ((complex_norm:complex->real) ((Cx:real->complex) (x:real))) [1]
proof
  !(x:real).
      (real_abs:real->real) (x:real) =
      (sqrt:real->real) ((real_mul:real->real->real) (x:real) (x:real)) [2]
    by REWRITE_TAC [GSYM REAL_POW_2; POW_2_SQRT_ABS];
  !(x:real).
      (real_abs:real->real) (x:real) =
      (sqrt:real->real)
      ((real_add:real->real->real)
       ((real_pow:real->num->real) (x:real) 2)
      ((real_pow:real->num->real) ((real_of_num:num->real)0) 2)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_POW_2; REAL_MUL_LZERO; REAL_ADD_RID]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [CX_DEF; complex_norm; COMPLEX_EQ; RE; IM]),3;
|miz}));;

let COMPLEX_NORM_CX = Miz3_inline.prove
 (`!x. norm(Cx(x)) = abs(x)`,
  ("@binding:Complex/complexnumbers.ml:408:4:COMPLEX_NORM_CX:0", {miz|!(x:real).
    (complex_norm:complex->real) ((Cx:real->complex) (x:real)) =
    (real_abs:real->real) (x:real) [1] by REWRITE_TAC [GSYM CX_INJ; CX_ABS];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A convenient lemma that we need a few times below.                        *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_ENTIRE = Miz3_inline.prove
 (`!x y. (x * y = Cx(&0)) <=> (x = Cx(&0)) \/ (y = Cx(&0))`,
  ("@binding:Complex/complexnumbers.ml:416:4:COMPLEX_ENTIRE:0", {miz|!(x:complex) (y:complex).
    ((complex_mul:complex->complex->complex) (x:complex) (y:complex) =
     (Cx:real->complex) ((real_of_num:num->real)0)) =
    ((x:complex) = (Cx:real->complex) ((real_of_num:num->real)0) \/
     (y:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) [1]
proof
  !(x:complex) (y:complex).
      ((real_add:real->real->real)
       ((real_pow:real->num->real)
        ((real_sub:real->real->real)
         ((real_mul:real->real->real) ((Re:complex->real) (x:complex))
         ((Re:complex->real) (y:complex)))
        ((real_mul:real->real->real) ((Im:complex->real) (x:complex))
        ((Im:complex->real) (y:complex))))
       2)
       ((real_pow:real->num->real)
        ((real_add:real->real->real)
         ((real_mul:real->real->real) ((Re:complex->real) (x:complex))
         ((Im:complex->real) (y:complex)))
        ((real_mul:real->real->real) ((Im:complex->real) (x:complex))
        ((Re:complex->real) (y:complex))))
       2) =
       (real_of_num:num->real)0) =
      ((real_add:real->real->real)
       ((real_pow:real->num->real) ((Re:complex->real) (x:complex)) 2)
       ((real_pow:real->num->real) ((Im:complex->real) (x:complex)) 2) =
       (real_of_num:num->real)0 \/
       (real_add:real->real->real)
       ((real_pow:real->num->real) ((Re:complex->real) (y:complex)) 2)
       ((real_pow:real->num->real) ((Im:complex->real) (y:complex)) 2) =
       (real_of_num:num->real)0) [2] by CONV_TAC REAL_RING;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [COMPLEX_EQ; complex_mul; RE; IM; CX_DEF; GSYM REAL_SOS_EQ_0]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Powers.                                                                   *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_POW_ADD = Miz3_inline.prove
 (`!x m n. x pow (m + n) = x pow m * x pow n`,
  ("@binding:Complex/complexnumbers.ml:425:4:COMPLEX_POW_ADD:0", {miz|!(x:complex) (m:num) (n:num).
    (complex_pow:complex->num->complex) (x:complex) ((m:num) + (n:num)) =
    (complex_mul:complex->complex->complex)
    ((complex_pow:complex->num->complex) (x:complex) (m:num))
    ((complex_pow:complex->num->complex) (x:complex) (n:num)) [1]
proof
  let x be complex;
  !(n:num).
      (complex_pow:complex->num->complex) (x:complex) (0 + (n:num)) =
      (complex_mul:complex->complex->complex)
      ((complex_pow:complex->num->complex) (x:complex) 0)
      ((complex_pow:complex->num->complex) (x:complex) (n:num)) [2] by ASM_REWRITE_TAC
  [ADD_CLAUSES; complex_pow; COMPLEX_MUL_LID; COMPLEX_MUL_ASSOC];
  !(m:num).
      (!(n:num).
           (complex_pow:complex->num->complex) (x:complex)
           ((m:num) + (n:num)) =
           (complex_mul:complex->complex->complex)
           ((complex_pow:complex->num->complex) (x:complex) (m:num))
           ((complex_pow:complex->num->complex) (x:complex) (n:num)))
      ==> (!(n:num).
               (complex_pow:complex->num->complex) (x:complex)
               ((SUC:num->num) (m:num) + (n:num)) =
               (complex_mul:complex->complex->complex)
               ((complex_pow:complex->num->complex) (x:complex)
               ((SUC:num->num) (m:num)))
               ((complex_pow:complex->num->complex) (x:complex)
               (n:num))) [3]
  proof
    let m be num;
    assume !(n:num).
               (complex_pow:complex->num->complex) (x:complex)
               ((m:num) + (n:num)) =
               (complex_mul:complex->complex->complex)
               ((complex_pow:complex->num->complex) (x:complex)
               (m:num))
               ((complex_pow:complex->num->complex) (x:complex)
               (n:num)) [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC
  [ADD_CLAUSES; complex_pow; COMPLEX_MUL_LID; COMPLEX_MUL_ASSOC]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let COMPLEX_POW_POW = Miz3_inline.prove
 (`!x m n. (x pow m) pow n = x pow (m * n)`,
  ("@binding:Complex/complexnumbers.ml:431:4:COMPLEX_POW_POW:0", {miz|!(x:complex) (m:num) (n:num).
    (complex_pow:complex->num->complex)
    ((complex_pow:complex->num->complex) (x:complex) (m:num))
    (n:num) =
    (complex_pow:complex->num->complex) (x:complex) ((m:num) * (n:num)) [1]
proof
  let x be complex;
  !(m:num) (n:num).
      (complex_pow:complex->num->complex)
      ((complex_pow:complex->num->complex) (x:complex) (m:num))
      (n:num) =
      (complex_pow:complex->num->complex) (x:complex)
      ((m:num) * (n:num)) [2]
  proof
    let m be num;
    (complex_pow:complex->num->complex)
    ((complex_pow:complex->num->complex) (x:complex) (m:num))
    0 =
    (complex_pow:complex->num->complex) (x:complex) ((m:num) * 0) [3]
      by ASM_REWRITE_TAC [complex_pow; MULT_CLAUSES; COMPLEX_POW_ADD];
    !(n:num).
        (complex_pow:complex->num->complex)
        ((complex_pow:complex->num->complex) (x:complex) (m:num))
        (n:num) =
        (complex_pow:complex->num->complex) (x:complex)
        ((m:num) * (n:num))
        ==> (complex_pow:complex->num->complex)
            ((complex_pow:complex->num->complex) (x:complex) (m:num))
            ((SUC:num->num) (n:num)) =
            (complex_pow:complex->num->complex) (x:complex)
            ((m:num) * (SUC:num->num) (n:num)) [4]
    proof
      let n be num;
      assume (complex_pow:complex->num->complex)
             ((complex_pow:complex->num->complex) (x:complex) (m:num))
             (n:num) =
             (complex_pow:complex->num->complex) (x:complex)
             ((m:num) * (n:num)) [5];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [complex_pow; MULT_CLAUSES; COMPLEX_POW_ADD]),5;
  qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

let COMPLEX_POW_1 = Miz3_inline.prove
 (`!x. x pow 1 = x`,
  ("@binding:Complex/complexnumbers.ml:436:4:COMPLEX_POW_1:0", {miz|!(x:complex).
    (complex_pow:complex->num->complex) (x:complex) 1 = (x:complex) [1]
proof
  !(x:complex).
      (complex_pow:complex->num->complex) (x:complex)
      ((SUC:num->num) 0) =
      (x:complex) [2] by REWRITE_TAC [complex_pow; COMPLEX_MUL_RID];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [num_CONV (parse_term "1")]),2;
|miz}));;

let COMPLEX_POW_2 = Miz3_inline.prove
 (`!x. x pow 2 = x * x`,
  ("@binding:Complex/complexnumbers.ml:440:4:COMPLEX_POW_2:0", {miz|!(x:complex).
    (complex_pow:complex->num->complex) (x:complex) 2 =
    (complex_mul:complex->complex->complex) (x:complex) (x:complex) [1]
proof
  !(x:complex).
      (complex_pow:complex->num->complex) (x:complex)
      ((SUC:num->num) 1) =
      (complex_mul:complex->complex->complex) (x:complex) (x:complex) [2]
    by REWRITE_TAC [complex_pow; COMPLEX_POW_1];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [num_CONV (parse_term "2")]),2;
|miz}));;

let COMPLEX_POW_NEG = Miz3_inline.prove
 (`!x n. (--x) pow n = if EVEN n then x pow n else --(x pow n)`,
  ("@binding:Complex/complexnumbers.ml:444:4:COMPLEX_POW_NEG:0", {miz|!(x:complex) (n:num).
    (complex_pow:complex->num->complex)
    ((complex_neg:complex->complex) (x:complex))
    (n:num) =
    (if (EVEN:num->bool) (n:num)
     then (complex_pow:complex->num->complex) (x:complex) (n:num)
     else (complex_neg:complex->complex)
          ((complex_pow:complex->num->complex) (x:complex) (n:num))) [1]
proof
  let x be complex;
  (complex_pow:complex->num->complex)
  ((complex_neg:complex->complex) (x:complex))
  0 =
  (if (EVEN:num->bool) 0
   then (complex_pow:complex->num->complex) (x:complex) 0
   else (complex_neg:complex->complex)
        ((complex_pow:complex->num->complex) (x:complex) 0)) [2]
    by ASM_REWRITE_TAC [complex_pow; EVEN];
  !(n:num).
      (complex_pow:complex->num->complex)
      ((complex_neg:complex->complex) (x:complex))
      (n:num) =
      (if (EVEN:num->bool) (n:num)
       then (complex_pow:complex->num->complex) (x:complex) (n:num)
       else (complex_neg:complex->complex)
            ((complex_pow:complex->num->complex) (x:complex) (n:num)))
      ==> (complex_pow:complex->num->complex)
          ((complex_neg:complex->complex) (x:complex))
          ((SUC:num->num) (n:num)) =
          (if (EVEN:num->bool) ((SUC:num->num) (n:num))
           then (complex_pow:complex->num->complex) (x:complex)
                ((SUC:num->num) (n:num))
           else (complex_neg:complex->complex)
                ((complex_pow:complex->num->complex) (x:complex)
                ((SUC:num->num) (n:num)))) [3]
  proof
    let n be num;
    assume (complex_pow:complex->num->complex)
           ((complex_neg:complex->complex) (x:complex))
           (n:num) =
           (if (EVEN:num->bool) (n:num)
            then (complex_pow:complex->num->complex) (x:complex)
                 (n:num)
            else (complex_neg:complex->complex)
                 ((complex_pow:complex->num->complex) (x:complex)
                 (n:num))) [4];
    (EVEN:num->bool) (n:num)
    ==> (complex_mul:complex->complex->complex)
        ((complex_neg:complex->complex) (x:complex))
        (if (EVEN:num->bool) (n:num)
         then (complex_pow:complex->num->complex) (x:complex) (n:num)
         else (complex_neg:complex->complex)
              ((complex_pow:complex->num->complex) (x:complex) (n:num))) =
        (if ~(EVEN:num->bool) (n:num)
         then (complex_mul:complex->complex->complex) (x:complex)
              ((complex_pow:complex->num->complex) (x:complex) (n:num))
         else (complex_neg:complex->complex)
              ((complex_mul:complex->complex->complex) (x:complex)
              ((complex_pow:complex->num->complex) (x:complex) (n:num)))) [5]
    proof
      assume (EVEN:num->bool) (n:num) [6];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [COMPLEX_MUL_RNEG; COMPLEX_MUL_LNEG; COMPLEX_NEG_NEG]),4,6;
    ~(EVEN:num->bool) (n:num)
    ==> (complex_mul:complex->complex->complex)
        ((complex_neg:complex->complex) (x:complex))
        (if (EVEN:num->bool) (n:num)
         then (complex_pow:complex->num->complex) (x:complex) (n:num)
         else (complex_neg:complex->complex)
              ((complex_pow:complex->num->complex) (x:complex) (n:num))) =
        (if ~(EVEN:num->bool) (n:num)
         then (complex_mul:complex->complex->complex) (x:complex)
              ((complex_pow:complex->num->complex) (x:complex) (n:num))
         else (complex_neg:complex->complex)
              ((complex_mul:complex->complex->complex) (x:complex)
              ((complex_pow:complex->num->complex) (x:complex) (n:num)))) [7]
    proof
      assume ~(EVEN:num->bool) (n:num) [8];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [COMPLEX_MUL_RNEG; COMPLEX_MUL_LNEG; COMPLEX_NEG_NEG]),4,8;
    (complex_mul:complex->complex->complex)
    ((complex_neg:complex->complex) (x:complex))
    (if (EVEN:num->bool) (n:num)
     then (complex_pow:complex->num->complex) (x:complex) (n:num)
     else (complex_neg:complex->complex)
          ((complex_pow:complex->num->complex) (x:complex) (n:num))) =
    (if ~(EVEN:num->bool) (n:num)
     then (complex_mul:complex->complex->complex) (x:complex)
          ((complex_pow:complex->num->complex) (x:complex) (n:num))
     else (complex_neg:complex->complex)
          ((complex_mul:complex->complex->complex) (x:complex)
          ((complex_pow:complex->num->complex) (x:complex) (n:num)))) [9]
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "EVEN n")),4,5,7;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [complex_pow; EVEN]),4,9;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let COMPLEX_POW_ONE = Miz3_inline.prove
 (`!n. Cx(&1) pow n = Cx(&1)`,
  ("@binding:Complex/complexnumbers.ml:451:4:COMPLEX_POW_ONE:0", {miz|!(n:num).
    (complex_pow:complex->num->complex)
    ((Cx:real->complex) ((real_of_num:num->real)1))
    (n:num) =
    (Cx:real->complex) ((real_of_num:num->real)1) [1]
proof
  (complex_pow:complex->num->complex)
  ((Cx:real->complex) ((real_of_num:num->real)1))
  0 =
  (Cx:real->complex) ((real_of_num:num->real)1) [2]
    by ASM_REWRITE_TAC [complex_pow; COMPLEX_MUL_LID];
  !(n:num).
      (complex_pow:complex->num->complex)
      ((Cx:real->complex) ((real_of_num:num->real)1))
      (n:num) =
      (Cx:real->complex) ((real_of_num:num->real)1)
      ==> (complex_pow:complex->num->complex)
          ((Cx:real->complex) ((real_of_num:num->real)1))
          ((SUC:num->num) (n:num)) =
          (Cx:real->complex) ((real_of_num:num->real)1) [3]
  proof
    let n be num;
    assume (complex_pow:complex->num->complex)
           ((Cx:real->complex) ((real_of_num:num->real)1))
           (n:num) =
           (Cx:real->complex) ((real_of_num:num->real)1) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [complex_pow; COMPLEX_MUL_LID]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let COMPLEX_POW_MUL = Miz3_inline.prove
 (`!x y n. (x * y) pow n = (x pow n) * (y pow n)`,
  ("@binding:Complex/complexnumbers.ml:455:4:COMPLEX_POW_MUL:0", {miz|!(x:complex) (y:complex) (n:num).
    (complex_pow:complex->num->complex)
    ((complex_mul:complex->complex->complex) (x:complex) (y:complex))
    (n:num) =
    (complex_mul:complex->complex->complex)
    ((complex_pow:complex->num->complex) (x:complex) (n:num))
    ((complex_pow:complex->num->complex) (y:complex) (n:num)) [1]
proof
  let x be complex;
  !(y:complex) (n:num).
      (complex_pow:complex->num->complex)
      ((complex_mul:complex->complex->complex) (x:complex) (y:complex))
      (n:num) =
      (complex_mul:complex->complex->complex)
      ((complex_pow:complex->num->complex) (x:complex) (n:num))
      ((complex_pow:complex->num->complex) (y:complex) (n:num)) [2]
  proof
    let y be complex;
    (complex_pow:complex->num->complex)
    ((complex_mul:complex->complex->complex) (x:complex) (y:complex))
    0 =
    (complex_mul:complex->complex->complex)
    ((complex_pow:complex->num->complex) (x:complex) 0)
    ((complex_pow:complex->num->complex) (y:complex) 0) [3]
      by ASM_REWRITE_TAC [complex_pow; COMPLEX_MUL_LID; COMPLEX_MUL_AC];
    !(n:num).
        (complex_pow:complex->num->complex)
        ((complex_mul:complex->complex->complex) (x:complex)
        (y:complex))
        (n:num) =
        (complex_mul:complex->complex->complex)
        ((complex_pow:complex->num->complex) (x:complex) (n:num))
        ((complex_pow:complex->num->complex) (y:complex) (n:num))
        ==> (complex_pow:complex->num->complex)
            ((complex_mul:complex->complex->complex) (x:complex)
            (y:complex))
            ((SUC:num->num) (n:num)) =
            (complex_mul:complex->complex->complex)
            ((complex_pow:complex->num->complex) (x:complex)
            ((SUC:num->num) (n:num)))
            ((complex_pow:complex->num->complex) (y:complex)
            ((SUC:num->num) (n:num))) [4]
    proof
      let n be num;
      assume (complex_pow:complex->num->complex)
             ((complex_mul:complex->complex->complex) (x:complex)
             (y:complex))
             (n:num) =
             (complex_mul:complex->complex->complex)
             ((complex_pow:complex->num->complex) (x:complex) (n:num))
             ((complex_pow:complex->num->complex) (y:complex) (n:num)) [5];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [complex_pow; COMPLEX_MUL_LID; COMPLEX_MUL_AC]),5;
  qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

let COMPLEX_POW_II_2 = Miz3_inline.prove
 (`ii pow 2 = --Cx(&1)`,
  ("@binding:Complex/complexnumbers.ml:460:4:COMPLEX_POW_II_2:0", {miz|(complex_pow:complex->num->complex) (ii:complex) 2 =
(complex_neg:complex->complex)
((Cx:real->complex) ((real_of_num:num->real)1)) [1]
proof
  (complex:real#real->complex)
  ((real_sub:real->real->real)
   ((real_mul:real->real->real) ((real_of_num:num->real)0)
   ((real_of_num:num->real)0))
   ((real_mul:real->real->real) ((real_of_num:num->real)1)
   ((real_of_num:num->real)1)),
   (real_add:real->real->real)
   ((real_mul:real->real->real) ((real_of_num:num->real)0)
   ((real_of_num:num->real)1))
   ((real_mul:real->real->real) ((real_of_num:num->real)1)
   ((real_of_num:num->real)0))) =
  (complex:real#real->complex)
  ((real_neg:real->real) ((real_of_num:num->real)1),
   (real_neg:real->real) ((real_of_num:num->real)0)) [2]
    by CONV_TAC REAL_RAT_REDUCE_CONV;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ii; COMPLEX_POW_2; complex_mul; CX_DEF; RE; IM; complex_neg]),2;
|miz}));;

let COMPLEX_POW_EQ_0 = Miz3_inline.prove
 (`!x n. (x pow n = Cx(&0)) <=> (x = Cx(&0)) /\ ~(n = 0)`,
  ("@binding:Complex/complexnumbers.ml:465:4:COMPLEX_POW_EQ_0:0", {miz|!(x:complex) (n:num).
    ((complex_pow:complex->num->complex) (x:complex) (n:num) =
     (Cx:real->complex) ((real_of_num:num->real)0)) =
    ((x:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
     ~((n:num) = 0)) [1]
proof
  let x be complex;
  ~((Cx:real->complex) ((real_of_num:num->real)1) =
    (Cx:real->complex) ((real_of_num:num->real)0)) [2]
    by SIMPLE_COMPLEX_ARITH_TAC;
  ((complex_pow:complex->num->complex) (x:complex) 0 =
   (Cx:real->complex) ((real_of_num:num->real)0)) =
  ((x:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
   ~(0 = 0)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC [NOT_SUC; complex_pow; COMPLEX_ENTIRE]),2;
  !(n:num).
      ((complex_pow:complex->num->complex) (x:complex) (n:num) =
       (Cx:real->complex) ((real_of_num:num->real)0)) =
      ((x:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
       ~((n:num) = 0))
      ==> ((complex_pow:complex->num->complex) (x:complex)
           ((SUC:num->num) (n:num)) =
           (Cx:real->complex) ((real_of_num:num->real)0)) =
          ((x:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
           ~((SUC:num->num) (n:num) = 0)) [4]
  proof
    let n be num;
    assume ((complex_pow:complex->num->complex) (x:complex) (n:num) =
            (Cx:real->complex) ((real_of_num:num->real)0)) =
           ((x:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
            ~((n:num) = 0)) [5];
    ((x:complex) = (Cx:real->complex) ((real_of_num:num->real)0) \/
     (x:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
     ~((n:num) = 0)) =
    (x:complex) =
    (Cx:real->complex) ((real_of_num:num->real)0) [6]
      by MIZ3_HOL_CONTEXT [""] (CONV_TAC TAUT),5;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [NOT_SUC; complex_pow; COMPLEX_ENTIRE]),5,6;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Norms (aka "moduli").                                                     *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_NORM_CX = Miz3_inline.prove
 (`!x. norm(Cx x) = abs(x)`,
  ("@binding:Complex/complexnumbers.ml:475:4:COMPLEX_NORM_CX:0", {miz|!(x:real).
    (complex_norm:complex->real) ((Cx:real->complex) (x:real)) =
    (real_abs:real->real) (x:real) [1]
proof
  let x be real;
  (sqrt:real->real) ((real_mul:real->real->real) (x:real) (x:real)) =
  (real_abs:real->real) (x:real) [2]
    by REWRITE_TAC [GSYM REAL_POW_2; POW_2_SQRT_ABS];
  (sqrt:real->real)
  ((real_add:real->real->real) ((real_pow:real->num->real) (x:real) 2)
  ((real_pow:real->num->real) ((real_of_num:num->real)0) 2)) =
  (real_abs:real->real) (x:real) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_POW_2; REAL_MUL_LZERO; REAL_ADD_RID]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [complex_norm; CX_DEF; RE; IM]),3;
|miz}));;

let COMPLEX_NORM_POS = Miz3_inline.prove
 (`!z. &0 <= norm(z)`,
  ("@binding:Complex/complexnumbers.ml:481:4:COMPLEX_NORM_POS:0", {miz|!(z:complex).
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((complex_norm:complex->real) (z:complex)) [1] by SIMP_TAC [complex_norm; SQRT_POS_LE; REAL_POW_2; REAL_LE_SQUARE; REAL_LE_ADD];
|miz}));;

let COMPLEX_ABS_NORM = Miz3_inline.prove
 (`!z. abs(norm z) = norm z`,
  ("@binding:Complex/complexnumbers.ml:486:4:COMPLEX_ABS_NORM:0", {miz|!(z:complex).
    (real_abs:real->real) ((complex_norm:complex->real) (z:complex)) =
    (complex_norm:complex->real) (z:complex) [1] by REWRITE_TAC [real_abs; COMPLEX_NORM_POS];
|miz}));;

let COMPLEX_NORM_ZERO = Miz3_inline.prove
 (`!z. (norm z = &0) <=> (z = Cx(&0))`,
  ("@binding:Complex/complexnumbers.ml:490:4:COMPLEX_NORM_ZERO:0", {miz|!(z:complex).
    ((complex_norm:complex->real) (z:complex) =
     (real_of_num:num->real)0) =
    (z:complex) =
    (Cx:real->complex) ((real_of_num:num->real)0) [1]
proof
  let z be complex;
  ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
   ((Re:complex->real) (z:complex)) =
   (real_of_num:num->real)0 /\
   (real_mul:real->real->real) ((Im:complex->real) (z:complex))
   ((Im:complex->real) (z:complex)) =
   (real_of_num:num->real)0) =
  ((Re:complex->real) (z:complex) = (real_of_num:num->real)0 /\
   (Im:complex->real) (z:complex) = (real_of_num:num->real)0) [2]
    by REWRITE_TAC [REAL_ENTIRE];
  ((real_add:real->real->real)
   ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
   ((Re:complex->real) (z:complex)))
   ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
   ((Im:complex->real) (z:complex))) =
   (real_of_num:num->real)0) =
  ((Re:complex->real) (z:complex) = (real_of_num:num->real)0 /\
   (Im:complex->real) (z:complex) = (real_of_num:num->real)0) [3]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [REAL_LE_SQUARE;
  REAL_ARITH
    (parse_term
       "&0 <= x /\\ &0 <= y ==> ((x + y = &0) <=> (x = &0) /\\ (y = &0))")]),2;
  ((real_add:real->real->real)
   ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
   ((Re:complex->real) (z:complex)))
   ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
   ((Im:complex->real) (z:complex))) =
   (real_of_num:num->real)0) =
  (z:complex) =
  (Cx:real->complex) ((real_of_num:num->real)0) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [COMPLEX_EQ; RE; IM; CX_DEF]),3;
  ((sqrt:real->real)
   ((real_add:real->real->real)
    ((real_pow:real->num->real) ((Re:complex->real) (z:complex)) 2)
   ((real_pow:real->num->real) ((Im:complex->real) (z:complex)) 2)) =
   (sqrt:real->real) ((real_of_num:num->real)0)) =
  (z:complex) =
  (Cx:real->complex) ((real_of_num:num->real)0) [5]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [REAL_POW_2; REAL_LE_SQUARE; REAL_LE_ADD; REAL_POS; SQRT_INJ]),4;
  ((sqrt:real->real)
   ((real_add:real->real->real)
    ((real_pow:real->num->real) ((Re:complex->real) (z:complex)) 2)
   ((real_pow:real->num->real) ((Im:complex->real) (z:complex)) 2)) =
   (real_of_num:num->real)0) =
  (z:complex) =
  (Cx:real->complex) ((real_of_num:num->real)0) [6]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV) [GSYM SQRT_0]),5;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [complex_norm]),6;
|miz}));;

let COMPLEX_NORM_NUM = Miz3_inline.prove
 (`norm(Cx(&n)) = &n`,
  ("@binding:Complex/complexnumbers.ml:500:4:COMPLEX_NORM_NUM:0", {miz|parameter n be num;
(complex_norm:complex->real)
((Cx:real->complex) ((real_of_num:num->real)(n:num))) =
(real_of_num:num->real)(n:num) [1] by REWRITE_TAC [COMPLEX_NORM_CX; REAL_ABS_NUM];
|miz}));;

let COMPLEX_NORM_0 = Miz3_inline.prove
 (`norm(Cx(&0)) = &0`,
  ("@binding:Complex/complexnumbers.ml:504:4:COMPLEX_NORM_0:0", {miz|(complex_norm:complex->real)
((Cx:real->complex) ((real_of_num:num->real)0)) =
(real_of_num:num->real)0 [1] by MESON_TAC [COMPLEX_NORM_ZERO];
|miz}));;

let COMPLEX_NORM_NZ = Miz3_inline.prove
 (`!z. &0 < norm(z) <=> ~(z = Cx(&0))`,
  ("@binding:Complex/complexnumbers.ml:508:4:COMPLEX_NORM_NZ:0", {miz|!(z:complex).
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((complex_norm:complex->real) (z:complex)) =
    ~((z:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) [1] by MESON_TAC [COMPLEX_NORM_ZERO; COMPLEX_ABS_NORM; REAL_ABS_NZ];
|miz}));;

let COMPLEX_NORM_NEG = Miz3_inline.prove
 (`!z. norm(--z) = norm(z)`,
  ("@binding:Complex/complexnumbers.ml:512:4:COMPLEX_NORM_NEG:0", {miz|!(z:complex).
    (complex_norm:complex->real)
    ((complex_neg:complex->complex) (z:complex)) =
    (complex_norm:complex->real) (z:complex) [1]
proof
  !(z:complex).
      (sqrt:real->real)
      ((real_add:real->real->real)
       ((real_mul:real->real->real)
        ((real_neg:real->real) ((Re:complex->real) (z:complex)))
       ((real_neg:real->real) ((Re:complex->real) (z:complex))))
      ((real_mul:real->real->real)
       ((real_neg:real->real) ((Im:complex->real) (z:complex)))
      ((real_neg:real->real) ((Im:complex->real) (z:complex))))) =
      (sqrt:real->real)
      ((real_add:real->real->real)
       ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
       ((Re:complex->real) (z:complex)))
      ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
      ((Im:complex->real) (z:complex)))) [2]
  proof
    let z be complex;
    (real_add:real->real->real)
    ((real_mul:real->real->real)
    ((real_neg:real->real) ((Re:complex->real) (z:complex)))
    ((real_neg:real->real) ((Re:complex->real) (z:complex))))
    ((real_mul:real->real->real)
    ((real_neg:real->real) ((Im:complex->real) (z:complex)))
    ((real_neg:real->real) ((Im:complex->real) (z:complex)))) =
    (real_add:real->real->real)
    ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
    ((Re:complex->real) (z:complex)))
    ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
    ((Im:complex->real) (z:complex))) [3] by REAL_ARITH_TAC;
  qed by MIZ3_HOL_BRANCHES [] 1 (AP_TERM_TAC),3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [complex_neg; complex_norm; REAL_POW_2; RE; IM]),2;
|miz}));;

let COMPLEX_NORM_MUL = Miz3_inline.prove
 (`!w z. norm(w * z) = norm(w) * norm(z)`,
  ("@binding:Complex/complexnumbers.ml:517:4:COMPLEX_NORM_MUL:0", {miz|!(w:complex) (z:complex).
    (complex_norm:complex->real)
    ((complex_mul:complex->complex->complex) (w:complex) (z:complex)) =
    (real_mul:real->real->real)
    ((complex_norm:complex->real) (w:complex))
    ((complex_norm:complex->real) (z:complex)) [1]
proof
  let w z be complex;
  (real_add:real->real->real)
  ((real_mul:real->real->real)
   ((real_sub:real->real->real)
    ((real_mul:real->real->real) ((Re:complex->real) (w:complex))
    ((Re:complex->real) (z:complex)))
   ((real_mul:real->real->real) ((Im:complex->real) (w:complex))
   ((Im:complex->real) (z:complex))))
  ((real_sub:real->real->real)
   ((real_mul:real->real->real) ((Re:complex->real) (w:complex))
   ((Re:complex->real) (z:complex)))
  ((real_mul:real->real->real) ((Im:complex->real) (w:complex))
  ((Im:complex->real) (z:complex)))))
  ((real_mul:real->real->real)
   ((real_add:real->real->real)
    ((real_mul:real->real->real) ((Re:complex->real) (w:complex))
    ((Im:complex->real) (z:complex)))
   ((real_mul:real->real->real) ((Im:complex->real) (w:complex))
   ((Re:complex->real) (z:complex))))
  ((real_add:real->real->real)
   ((real_mul:real->real->real) ((Re:complex->real) (w:complex))
   ((Im:complex->real) (z:complex)))
  ((real_mul:real->real->real) ((Im:complex->real) (w:complex))
  ((Re:complex->real) (z:complex))))) =
  (real_mul:real->real->real)
  ((real_add:real->real->real)
   ((real_mul:real->real->real) ((Re:complex->real) (w:complex))
   ((Re:complex->real) (w:complex)))
  ((real_mul:real->real->real) ((Im:complex->real) (w:complex))
  ((Im:complex->real) (w:complex))))
  ((real_add:real->real->real)
   ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
   ((Re:complex->real) (z:complex)))
  ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
  ((Im:complex->real) (z:complex)))) [2] by REAL_ARITH_TAC;
  (sqrt:real->real)
  ((real_add:real->real->real)
   ((real_mul:real->real->real)
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((Re:complex->real) (w:complex))
     ((Re:complex->real) (z:complex)))
    ((real_mul:real->real->real) ((Im:complex->real) (w:complex))
    ((Im:complex->real) (z:complex))))
   ((real_sub:real->real->real)
    ((real_mul:real->real->real) ((Re:complex->real) (w:complex))
    ((Re:complex->real) (z:complex)))
   ((real_mul:real->real->real) ((Im:complex->real) (w:complex))
   ((Im:complex->real) (z:complex)))))
  ((real_mul:real->real->real)
   ((real_add:real->real->real)
    ((real_mul:real->real->real) ((Re:complex->real) (w:complex))
    ((Im:complex->real) (z:complex)))
   ((real_mul:real->real->real) ((Im:complex->real) (w:complex))
   ((Re:complex->real) (z:complex))))
  ((real_add:real->real->real)
   ((real_mul:real->real->real) ((Re:complex->real) (w:complex))
   ((Im:complex->real) (z:complex)))
  ((real_mul:real->real->real) ((Im:complex->real) (w:complex))
  ((Re:complex->real) (z:complex)))))) =
  (sqrt:real->real)
  ((real_mul:real->real->real)
   ((real_add:real->real->real)
    ((real_mul:real->real->real) ((Re:complex->real) (w:complex))
    ((Re:complex->real) (w:complex)))
   ((real_mul:real->real->real) ((Im:complex->real) (w:complex))
   ((Im:complex->real) (w:complex))))
  ((real_add:real->real->real)
   ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
   ((Re:complex->real) (z:complex)))
  ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
  ((Im:complex->real) (z:complex))))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (AP_TERM_TAC),2;
  (sqrt:real->real)
  ((real_add:real->real->real)
   ((real_pow:real->num->real)
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((Re:complex->real) (w:complex))
     ((Re:complex->real) (z:complex)))
    ((real_mul:real->real->real) ((Im:complex->real) (w:complex))
    ((Im:complex->real) (z:complex))))
   2)
  ((real_pow:real->num->real)
   ((real_add:real->real->real)
    ((real_mul:real->real->real) ((Re:complex->real) (w:complex))
    ((Im:complex->real) (z:complex)))
   ((real_mul:real->real->real) ((Im:complex->real) (w:complex))
   ((Re:complex->real) (z:complex))))
  2)) =
  (real_mul:real->real->real)
  ((sqrt:real->real)
  ((real_add:real->real->real)
   ((real_pow:real->num->real) ((Re:complex->real) (w:complex)) 2)
  ((real_pow:real->num->real) ((Im:complex->real) (w:complex)) 2)))
  ((sqrt:real->real)
  ((real_add:real->real->real)
   ((real_pow:real->num->real) ((Re:complex->real) (z:complex)) 2)
  ((real_pow:real->num->real) ((Im:complex->real) (z:complex)) 2))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [GSYM SQRT_MUL; REAL_POW_2; REAL_LE_ADD; REAL_LE_SQUARE]),3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [complex_norm; complex_mul; RE; IM]),4;
|miz}));;

let COMPLEX_NORM_POW = Miz3_inline.prove
 (`!z n. norm(z pow n) = norm(z) pow n`,
  ("@binding:Complex/complexnumbers.ml:524:4:COMPLEX_NORM_POW:0", {miz|!(z:complex) (n:num).
    (complex_norm:complex->real)
    ((complex_pow:complex->num->complex) (z:complex) (n:num)) =
    (real_pow:real->num->real)
    ((complex_norm:complex->real) (z:complex))
    (n:num) [1]
proof
  let z be complex;
  (complex_norm:complex->real)
  ((complex_pow:complex->num->complex) (z:complex) 0) =
  (real_pow:real->num->real) ((complex_norm:complex->real) (z:complex))
  0 [2]
    by ASM_REWRITE_TAC [complex_pow; real_pow; COMPLEX_NORM_NUM; COMPLEX_NORM_MUL];
  !(n:num).
      (complex_norm:complex->real)
      ((complex_pow:complex->num->complex) (z:complex) (n:num)) =
      (real_pow:real->num->real)
      ((complex_norm:complex->real) (z:complex))
      (n:num)
      ==> (complex_norm:complex->real)
          ((complex_pow:complex->num->complex) (z:complex)
          ((SUC:num->num) (n:num))) =
          (real_pow:real->num->real)
          ((complex_norm:complex->real) (z:complex))
          ((SUC:num->num) (n:num)) [3]
  proof
    let n be num;
    assume (complex_norm:complex->real)
           ((complex_pow:complex->num->complex) (z:complex) (n:num)) =
           (real_pow:real->num->real)
           ((complex_norm:complex->real) (z:complex))
           (n:num) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [complex_pow; real_pow; COMPLEX_NORM_NUM; COMPLEX_NORM_MUL]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let COMPLEX_NORM_INV = Miz3_inline.prove
 (`!z. norm(inv z) = inv(norm z)`,
  ("@binding:Complex/complexnumbers.ml:529:4:COMPLEX_NORM_INV:0", {miz|!(z:complex).
    (complex_norm:complex->real)
    ((complex_inv:complex->complex) (z:complex)) =
    (real_inv:real->real) ((complex_norm:complex->real) (z:complex)) [1]
proof
  let z be complex;
  (real_add:real->real->real)
  ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
  ((Re:complex->real) (z:complex)))
  ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
  ((Im:complex->real) (z:complex))) =
  (real_of_num:num->real)0
  ==> (sqrt:real->real)
      ((real_mul:real->real->real)
       ((real_add:real->real->real)
        ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
        ((Re:complex->real) (z:complex)))
       ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
       ((Im:complex->real) (z:complex))))
      ((real_mul:real->real->real)
       ((real_inv:real->real)
       ((real_add:real->real->real)
        ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
        ((Re:complex->real) (z:complex)))
       ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
       ((Im:complex->real) (z:complex)))))
      ((real_inv:real->real)
      ((real_add:real->real->real)
       ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
       ((Re:complex->real) (z:complex)))
      ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
      ((Im:complex->real) (z:complex))))))) =
      (real_inv:real->real)
      ((sqrt:real->real)
      ((real_add:real->real->real)
       ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
       ((Re:complex->real) (z:complex)))
      ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
      ((Im:complex->real) (z:complex))))) [2]
  proof
    assume (real_add:real->real->real)
           ((real_mul:real->real->real)
            ((Re:complex->real) (z:complex))
           ((Re:complex->real) (z:complex)))
           ((real_mul:real->real->real)
            ((Im:complex->real) (z:complex))
           ((Im:complex->real) (z:complex))) =
           (real_of_num:num->real)0 [3];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [REAL_INV_0; SQRT_0; REAL_MUL_LZERO]),3;
  ~((real_add:real->real->real)
    ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
    ((Re:complex->real) (z:complex)))
    ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
    ((Im:complex->real) (z:complex))) =
    (real_of_num:num->real)0)
  ==> (sqrt:real->real)
      ((real_mul:real->real->real)
       ((real_add:real->real->real)
        ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
        ((Re:complex->real) (z:complex)))
       ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
       ((Im:complex->real) (z:complex))))
      ((real_mul:real->real->real)
       ((real_inv:real->real)
       ((real_add:real->real->real)
        ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
        ((Re:complex->real) (z:complex)))
       ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
       ((Im:complex->real) (z:complex)))))
      ((real_inv:real->real)
      ((real_add:real->real->real)
       ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
       ((Re:complex->real) (z:complex)))
      ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
      ((Im:complex->real) (z:complex))))))) =
      (real_inv:real->real)
      ((sqrt:real->real)
      ((real_add:real->real->real)
       ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
       ((Re:complex->real) (z:complex)))
      ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
      ((Im:complex->real) (z:complex))))) [4]
  proof
    assume ~((real_add:real->real->real)
             ((real_mul:real->real->real)
              ((Re:complex->real) (z:complex))
             ((Re:complex->real) (z:complex)))
             ((real_mul:real->real->real)
              ((Im:complex->real) (z:complex))
             ((Im:complex->real) (z:complex))) =
             (real_of_num:num->real)0) [5];
    (sqrt:real->real)
    ((real_mul:real->real->real)
     ((real_mul:real->real->real)
      ((real_add:real->real->real)
       ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
       ((Re:complex->real) (z:complex)))
      ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
      ((Im:complex->real) (z:complex))))
     ((real_inv:real->real)
     ((real_add:real->real->real)
      ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
      ((Re:complex->real) (z:complex)))
     ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
     ((Im:complex->real) (z:complex))))))
    ((real_mul:real->real->real)
     ((real_add:real->real->real)
      ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
      ((Re:complex->real) (z:complex)))
     ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
     ((Im:complex->real) (z:complex))))
    ((real_inv:real->real)
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
     ((Re:complex->real) (z:complex)))
    ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
    ((Im:complex->real) (z:complex))))))) =
    (real_of_num:num->real)1 [6]
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [REAL_MUL_RINV; REAL_MUL_LID; SQRT_1]),5;
    (sqrt:real->real)
    ((real_mul:real->real->real)
     ((real_add:real->real->real)
      ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
      ((Re:complex->real) (z:complex)))
     ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
     ((Im:complex->real) (z:complex))))
    ((real_mul:real->real->real)
     ((real_add:real->real->real)
      ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
      ((Re:complex->real) (z:complex)))
     ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
     ((Im:complex->real) (z:complex))))
    ((real_mul:real->real->real)
     ((real_inv:real->real)
     ((real_add:real->real->real)
      ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
      ((Re:complex->real) (z:complex)))
     ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
     ((Im:complex->real) (z:complex)))))
    ((real_inv:real->real)
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
     ((Re:complex->real) (z:complex)))
    ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
    ((Im:complex->real) (z:complex)))))))) =
    (real_of_num:num->real)1 [7]
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC
  [AC REAL_MUL_AC (parse_term "a * a * b * b:real = (a * b) * (a * b)")]),5,6;
    (real_mul:real->real->real)
    ((sqrt:real->real)
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
     ((Re:complex->real) (z:complex)))
    ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
    ((Im:complex->real) (z:complex)))))
    ((sqrt:real->real)
    ((real_mul:real->real->real)
     ((real_add:real->real->real)
      ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
      ((Re:complex->real) (z:complex)))
     ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
     ((Im:complex->real) (z:complex))))
    ((real_mul:real->real->real)
     ((real_inv:real->real)
     ((real_add:real->real->real)
      ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
      ((Re:complex->real) (z:complex)))
     ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
     ((Im:complex->real) (z:complex)))))
    ((real_inv:real->real)
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
     ((Re:complex->real) (z:complex)))
    ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
    ((Im:complex->real) (z:complex)))))))) =
    (real_of_num:num->real)1 [8]
      by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC
  [GSYM SQRT_MUL; REAL_LE_MUL; REAL_LE_INV_EQ; REAL_LE_ADD; REAL_LE_SQUARE]),5,7;
    (real_inv:real->real)
    ((sqrt:real->real)
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
     ((Re:complex->real) (z:complex)))
    ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
    ((Im:complex->real) (z:complex))))) =
    (sqrt:real->real)
    ((real_mul:real->real->real)
     ((real_add:real->real->real)
      ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
      ((Re:complex->real) (z:complex)))
     ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
     ((Im:complex->real) (z:complex))))
    ((real_mul:real->real->real)
     ((real_inv:real->real)
     ((real_add:real->real->real)
      ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
      ((Re:complex->real) (z:complex)))
     ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
     ((Im:complex->real) (z:complex)))))
    ((real_inv:real->real)
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
     ((Re:complex->real) (z:complex)))
    ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
    ((Im:complex->real) (z:complex))))))) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC REAL_MUL_RINV_UNIQ),5,8;
    (sqrt:real->real)
    ((real_mul:real->real->real)
     ((real_add:real->real->real)
      ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
      ((Re:complex->real) (z:complex)))
     ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
     ((Im:complex->real) (z:complex))))
    ((real_mul:real->real->real)
     ((real_inv:real->real)
     ((real_add:real->real->real)
      ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
      ((Re:complex->real) (z:complex)))
     ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
     ((Im:complex->real) (z:complex)))))
    ((real_inv:real->real)
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
     ((Re:complex->real) (z:complex)))
    ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
    ((Im:complex->real) (z:complex))))))) =
    (real_inv:real->real)
    ((sqrt:real->real)
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
     ((Re:complex->real) (z:complex)))
    ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
    ((Im:complex->real) (z:complex))))) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC SYM_CONV),5,9;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),5,10;
  (sqrt:real->real)
  ((real_mul:real->real->real)
   ((real_add:real->real->real)
    ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
    ((Re:complex->real) (z:complex)))
   ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
   ((Im:complex->real) (z:complex))))
  ((real_mul:real->real->real)
   ((real_inv:real->real)
   ((real_add:real->real->real)
    ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
    ((Re:complex->real) (z:complex)))
   ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
   ((Im:complex->real) (z:complex)))))
  ((real_inv:real->real)
  ((real_add:real->real->real)
   ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
   ((Re:complex->real) (z:complex)))
  ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
  ((Im:complex->real) (z:complex))))))) =
  (real_inv:real->real)
  ((sqrt:real->real)
  ((real_add:real->real->real)
   ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
   ((Re:complex->real) (z:complex)))
  ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
  ((Im:complex->real) (z:complex))))) [11]
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "Re z * Re z + Im z * Im z = &0")),2,4;
  (sqrt:real->real)
  ((real_add:real->real->real)
   ((real_mul:real->real->real)
    ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
    ((real_inv:real->real)
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
     ((Re:complex->real) (z:complex)))
    ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
    ((Im:complex->real) (z:complex))))))
   ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
   ((real_inv:real->real)
   ((real_add:real->real->real)
    ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
    ((Re:complex->real) (z:complex)))
   ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
   ((Im:complex->real) (z:complex)))))))
  ((real_mul:real->real->real)
   ((real_mul:real->real->real)
    ((real_neg:real->real) ((Im:complex->real) (z:complex)))
   ((real_inv:real->real)
   ((real_add:real->real->real)
    ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
    ((Re:complex->real) (z:complex)))
   ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
   ((Im:complex->real) (z:complex))))))
  ((real_mul:real->real->real)
   ((real_neg:real->real) ((Im:complex->real) (z:complex)))
  ((real_inv:real->real)
  ((real_add:real->real->real)
   ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
   ((Re:complex->real) (z:complex)))
  ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
  ((Im:complex->real) (z:complex)))))))) =
  (real_inv:real->real)
  ((sqrt:real->real)
  ((real_add:real->real->real)
   ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
   ((Re:complex->real) (z:complex)))
  ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
  ((Im:complex->real) (z:complex))))) [12]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [REAL_ARITH
     (parse_term
        "(r * d) * r * d + (--i * d) * --i * d =\n                          (r * r + i * i) * d * d:real")]),11;
  (sqrt:real->real)
  ((real_add:real->real->real)
   ((real_pow:real->num->real)
    ((real_div:real->real->real) ((Re:complex->real) (z:complex))
    ((real_add:real->real->real)
     ((real_pow:real->num->real) ((Re:complex->real) (z:complex)) 2)
    ((real_pow:real->num->real) ((Im:complex->real) (z:complex)) 2)))
   2)
  ((real_pow:real->num->real)
   ((real_div:real->real->real)
    ((real_neg:real->real) ((Im:complex->real) (z:complex)))
   ((real_add:real->real->real)
    ((real_pow:real->num->real) ((Re:complex->real) (z:complex)) 2)
   ((real_pow:real->num->real) ((Im:complex->real) (z:complex)) 2)))
  2)) =
  (real_inv:real->real)
  ((sqrt:real->real)
  ((real_add:real->real->real)
   ((real_pow:real->num->real) ((Re:complex->real) (z:complex)) 2)
  ((real_pow:real->num->real) ((Im:complex->real) (z:complex)) 2))) [13]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_POW_2; real_div]),12;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [complex_norm; complex_inv; RE; IM]),13;
|miz}));;

let COMPLEX_NORM_DIV = Miz3_inline.prove
 (`!w z. norm(w / z) = norm(w) / norm(z)`,
  ("@binding:Complex/complexnumbers.ml:544:4:COMPLEX_NORM_DIV:0", {miz|!(w:complex) (z:complex).
    (complex_norm:complex->real)
    ((complex_div:complex->complex->complex) (w:complex) (z:complex)) =
    (real_div:real->real->real)
    ((complex_norm:complex->real) (w:complex))
    ((complex_norm:complex->real) (z:complex)) [1] by REWRITE_TAC [complex_div; real_div; COMPLEX_NORM_INV; COMPLEX_NORM_MUL];
|miz}));;

let COMPLEX_NORM_TRIANGLE = Miz3_inline.prove
 (`!w z. norm(w + z) <= norm(w) + norm(z)`,
  ("@binding:Complex/complexnumbers.ml:548:4:COMPLEX_NORM_TRIANGLE:0", {miz|!(w:complex) (z:complex).
    (real_le:real->real->bool)
    ((complex_norm:complex->real)
    ((complex_add:complex->complex->complex) (w:complex) (z:complex)))
    ((real_add:real->real->real)
     ((complex_norm:complex->real) (w:complex))
    ((complex_norm:complex->real) (z:complex))) [1]
proof
  let w z be complex;
  (real_le:real->real->bool) ((real_of_num:num->real)0)
  ((real_mul:real->real->real)
   ((real_sub:real->real->real)
    ((real_mul:real->real->real) ((Re:complex->real) (w:complex))
    ((Im:complex->real) (z:complex)))
   ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
   ((Im:complex->real) (w:complex))))
  ((real_sub:real->real->real)
   ((real_mul:real->real->real) ((Re:complex->real) (w:complex))
   ((Im:complex->real) (z:complex)))
  ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
  ((Im:complex->real) (w:complex))))) [2]
    by REWRITE_TAC [REAL_LE_SQUARE];
  (real_le:real->real->bool)
  ((real_mul:real->real->real)
   ((real_add:real->real->real)
    ((real_mul:real->real->real) ((Re:complex->real) (w:complex))
    ((Re:complex->real) (z:complex)))
   ((real_mul:real->real->real) ((Im:complex->real) (w:complex))
   ((Im:complex->real) (z:complex))))
  ((real_add:real->real->real)
   ((real_mul:real->real->real) ((Re:complex->real) (w:complex))
   ((Re:complex->real) (z:complex)))
  ((real_mul:real->real->real) ((Im:complex->real) (w:complex))
  ((Im:complex->real) (z:complex)))))
  ((real_mul:real->real->real)
   ((real_add:real->real->real)
    ((real_mul:real->real->real) ((Re:complex->real) (w:complex))
    ((Re:complex->real) (w:complex)))
   ((real_mul:real->real->real) ((Im:complex->real) (w:complex))
   ((Im:complex->real) (w:complex))))
  ((real_add:real->real->real)
   ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
   ((Re:complex->real) (z:complex)))
  ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
  ((Im:complex->real) (z:complex))))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [REAL_ARITH
     (parse_term
        "(rw * rz + iw * iz) * (rw * rz + iw * iz) <=\n    (rw * rw + iw * iw) * (rz * rz + iz * iz) <=>\n    &0 <= (rw * iz - rz * iw) * (rw * iz - rz * iw)")]),2;
  (real_le:real->real->bool) ((real_of_num:num->real)0)
  ((sqrt:real->real)
  ((real_mul:real->real->real)
   ((real_add:real->real->real)
    ((real_mul:real->real->real) ((Re:complex->real) (w:complex))
    ((Re:complex->real) (w:complex)))
   ((real_mul:real->real->real) ((Im:complex->real) (w:complex))
   ((Im:complex->real) (w:complex))))
  ((real_add:real->real->real)
   ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
   ((Re:complex->real) (z:complex)))
  ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
  ((Im:complex->real) (z:complex)))))) /\
  (real_le:real->real->bool)
  ((real_abs:real->real)
  ((real_add:real->real->real)
   ((real_mul:real->real->real) ((Re:complex->real) (w:complex))
   ((Re:complex->real) (z:complex)))
  ((real_mul:real->real->real) ((Im:complex->real) (w:complex))
  ((Im:complex->real) (z:complex)))))
  ((real_abs:real->real)
  ((sqrt:real->real)
  ((real_mul:real->real->real)
   ((real_add:real->real->real)
    ((real_mul:real->real->real) ((Re:complex->real) (w:complex))
    ((Re:complex->real) (w:complex)))
   ((real_mul:real->real->real) ((Im:complex->real) (w:complex))
   ((Im:complex->real) (w:complex))))
  ((real_add:real->real->real)
   ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
   ((Re:complex->real) (z:complex)))
  ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
  ((Im:complex->real) (z:complex))))))) [4] by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [SQRT_POS_LE;
  REAL_POW_2;
  REAL_LE_ADD;
  REAL_LE_SQUARE;
  REAL_LE_SQUARE_ABS;
  SQRT_POW_2;
  REAL_LE_MUL]),3;
  (real_le:real->real->bool)
  ((real_add:real->real->real)
   ((real_mul:real->real->real) ((Re:complex->real) (w:complex))
   ((Re:complex->real) (z:complex)))
  ((real_mul:real->real->real) ((Im:complex->real) (w:complex))
  ((Im:complex->real) (z:complex))))
  ((sqrt:real->real)
  ((real_mul:real->real->real)
   ((real_add:real->real->real)
    ((real_mul:real->real->real) ((Re:complex->real) (w:complex))
    ((Re:complex->real) (w:complex)))
   ((real_mul:real->real->real) ((Im:complex->real) (w:complex))
   ((Im:complex->real) (w:complex))))
  ((real_add:real->real->real)
   ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
   ((Re:complex->real) (z:complex)))
  ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
  ((Im:complex->real) (z:complex)))))) [5] by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (REAL_ARITH (parse_term "&0 <= y /\\ abs(x) <= abs(y) ==> x <= y"))),4;
  (real_le:real->real->bool)
  ((real_add:real->real->real)
   ((real_mul:real->real->real) ((Re:complex->real) (w:complex))
   ((Re:complex->real) (z:complex)))
  ((real_mul:real->real->real) ((Im:complex->real) (w:complex))
  ((Im:complex->real) (z:complex))))
  ((real_mul:real->real->real)
   ((sqrt:real->real)
   ((real_add:real->real->real)
    ((real_mul:real->real->real) ((Re:complex->real) (w:complex))
    ((Re:complex->real) (w:complex)))
   ((real_mul:real->real->real) ((Im:complex->real) (w:complex))
   ((Im:complex->real) (w:complex)))))
  ((sqrt:real->real)
  ((real_add:real->real->real)
   ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
   ((Re:complex->real) (z:complex)))
  ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
  ((Im:complex->real) (z:complex)))))) [6]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [GSYM SQRT_MUL; REAL_POW_2; REAL_LE_ADD; REAL_LE_SQUARE]),5;
  (real_le:real->real->bool)
  ((real_add:real->real->real)
   ((real_mul:real->real->real)
    ((real_add:real->real->real) ((Re:complex->real) (w:complex))
    ((Re:complex->real) (z:complex)))
   ((real_add:real->real->real) ((Re:complex->real) (w:complex))
   ((Re:complex->real) (z:complex))))
  ((real_mul:real->real->real)
   ((real_add:real->real->real) ((Im:complex->real) (w:complex))
   ((Im:complex->real) (z:complex)))
  ((real_add:real->real->real) ((Im:complex->real) (w:complex))
  ((Im:complex->real) (z:complex)))))
  ((real_add:real->real->real)
   ((real_add:real->real->real)
    ((real_mul:real->real->real) ((Re:complex->real) (w:complex))
    ((Re:complex->real) (w:complex)))
   ((real_mul:real->real->real) ((Im:complex->real) (w:complex))
   ((Im:complex->real) (w:complex))))
  ((real_add:real->real->real)
   ((real_add:real->real->real)
    ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
    ((Re:complex->real) (z:complex)))
   ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
   ((Im:complex->real) (z:complex))))
  ((real_mul:real->real->real) ((real_of_num:num->real)2)
  ((real_mul:real->real->real)
   ((sqrt:real->real)
   ((real_add:real->real->real)
    ((real_mul:real->real->real) ((Re:complex->real) (w:complex))
    ((Re:complex->real) (w:complex)))
   ((real_mul:real->real->real) ((Im:complex->real) (w:complex))
   ((Im:complex->real) (w:complex)))))
  ((sqrt:real->real)
  ((real_add:real->real->real)
   ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
   ((Re:complex->real) (z:complex)))
  ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
  ((Im:complex->real) (z:complex))))))))) [7]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [REAL_ARITH
     (parse_term
        "(rw + rz) * (rw + rz) + (iw + iz) * (iw + iz) <=\n    (rw * rw + iw * iw) + (rz * rz + iz * iz) + &2 * other <=>\n    rw * rz + iw * iz <= other")]),6;
  (real_le:real->real->bool)
  ((real_add:real->real->real)
   ((real_pow:real->num->real)
    ((real_add:real->real->real) ((Re:complex->real) (w:complex))
    ((Re:complex->real) (z:complex)))
   2)
  ((real_pow:real->num->real)
   ((real_add:real->real->real) ((Im:complex->real) (w:complex))
   ((Im:complex->real) (z:complex)))
  2))
  ((real_add:real->real->real)
   ((real_pow:real->num->real)
    ((sqrt:real->real)
    ((real_add:real->real->real)
     ((real_pow:real->num->real) ((Re:complex->real) (w:complex)) 2)
    ((real_pow:real->num->real) ((Im:complex->real) (w:complex)) 2)))
   2)
  ((real_add:real->real->real)
   ((real_pow:real->num->real)
    ((sqrt:real->real)
    ((real_add:real->real->real)
     ((real_pow:real->num->real) ((Re:complex->real) (z:complex)) 2)
    ((real_pow:real->num->real) ((Im:complex->real) (z:complex)) 2)))
   2)
  ((real_mul:real->real->real) ((real_of_num:num->real)2)
  ((real_mul:real->real->real)
   ((sqrt:real->real)
   ((real_add:real->real->real)
    ((real_pow:real->num->real) ((Re:complex->real) (w:complex)) 2)
   ((real_pow:real->num->real) ((Im:complex->real) (w:complex)) 2)))
  ((sqrt:real->real)
  ((real_add:real->real->real)
   ((real_pow:real->num->real) ((Re:complex->real) (z:complex)) 2)
  ((real_pow:real->num->real) ((Im:complex->real) (z:complex)) 2))))))) [8]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [SQRT_POW_2; REAL_POW_2; REAL_LE_ADD; REAL_LE_SQUARE]),7;
  (real_le:real->real->bool)
  ((real_add:real->real->real)
   ((real_mul:real->real->real)
    ((real_add:real->real->real) ((Re:complex->real) (w:complex))
    ((Re:complex->real) (z:complex)))
   ((real_add:real->real->real) ((Re:complex->real) (w:complex))
   ((Re:complex->real) (z:complex))))
  ((real_mul:real->real->real)
   ((real_add:real->real->real) ((Im:complex->real) (w:complex))
   ((Im:complex->real) (z:complex)))
  ((real_add:real->real->real) ((Im:complex->real) (w:complex))
  ((Im:complex->real) (z:complex)))))
  ((real_add:real->real->real)
   ((real_mul:real->real->real)
    ((sqrt:real->real)
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((Re:complex->real) (w:complex))
     ((Re:complex->real) (w:complex)))
    ((real_mul:real->real->real) ((Im:complex->real) (w:complex))
    ((Im:complex->real) (w:complex)))))
   ((sqrt:real->real)
   ((real_add:real->real->real)
    ((real_mul:real->real->real) ((Re:complex->real) (w:complex))
    ((Re:complex->real) (w:complex)))
   ((real_mul:real->real->real) ((Im:complex->real) (w:complex))
   ((Im:complex->real) (w:complex))))))
  ((real_add:real->real->real)
   ((real_mul:real->real->real)
    ((sqrt:real->real)
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
     ((Re:complex->real) (z:complex)))
    ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
    ((Im:complex->real) (z:complex)))))
   ((sqrt:real->real)
   ((real_add:real->real->real)
    ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
    ((Re:complex->real) (z:complex)))
   ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
   ((Im:complex->real) (z:complex))))))
  ((real_mul:real->real->real) ((real_of_num:num->real)2)
  ((real_mul:real->real->real)
   ((sqrt:real->real)
   ((real_add:real->real->real)
    ((real_mul:real->real->real) ((Re:complex->real) (w:complex))
    ((Re:complex->real) (w:complex)))
   ((real_mul:real->real->real) ((Im:complex->real) (w:complex))
   ((Im:complex->real) (w:complex)))))
  ((sqrt:real->real)
  ((real_add:real->real->real)
   ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
   ((Re:complex->real) (z:complex)))
  ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
  ((Im:complex->real) (z:complex))))))))) [9]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM REAL_POW_2]),8;
  (real_le:real->real->bool)
  ((real_add:real->real->real)
   ((real_mul:real->real->real)
    ((real_add:real->real->real) ((Re:complex->real) (w:complex))
    ((Re:complex->real) (z:complex)))
   ((real_add:real->real->real) ((Re:complex->real) (w:complex))
   ((Re:complex->real) (z:complex))))
  ((real_mul:real->real->real)
   ((real_add:real->real->real) ((Im:complex->real) (w:complex))
   ((Im:complex->real) (z:complex)))
  ((real_add:real->real->real) ((Im:complex->real) (w:complex))
  ((Im:complex->real) (z:complex)))))
  ((real_mul:real->real->real)
   ((real_add:real->real->real)
    ((sqrt:real->real)
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((Re:complex->real) (w:complex))
     ((Re:complex->real) (w:complex)))
    ((real_mul:real->real->real) ((Im:complex->real) (w:complex))
    ((Im:complex->real) (w:complex)))))
   ((sqrt:real->real)
   ((real_add:real->real->real)
    ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
    ((Re:complex->real) (z:complex)))
   ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
   ((Im:complex->real) (z:complex))))))
  ((real_add:real->real->real)
   ((sqrt:real->real)
   ((real_add:real->real->real)
    ((real_mul:real->real->real) ((Re:complex->real) (w:complex))
    ((Re:complex->real) (w:complex)))
   ((real_mul:real->real->real) ((Im:complex->real) (w:complex))
   ((Im:complex->real) (w:complex)))))
  ((sqrt:real->real)
  ((real_add:real->real->real)
   ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
   ((Re:complex->real) (z:complex)))
  ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
  ((Im:complex->real) (z:complex))))))) [10]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC RAND_CONV
  [REAL_ARITH (parse_term "(a + b) * (a + b) = a * a + b * b + &2 * a * b")]),9;
  (real_le:real->real->bool) ((real_of_num:num->real)0)
  ((real_add:real->real->real)
   ((sqrt:real->real)
   ((real_add:real->real->real)
    ((real_pow:real->num->real) ((Re:complex->real) (w:complex)) 2)
   ((real_pow:real->num->real) ((Im:complex->real) (w:complex)) 2)))
  ((sqrt:real->real)
  ((real_add:real->real->real)
   ((real_pow:real->num->real) ((Re:complex->real) (z:complex)) 2)
  ((real_pow:real->num->real) ((Im:complex->real) (z:complex)) 2)))) /\
  (real_le:real->real->bool)
  ((real_abs:real->real)
  ((sqrt:real->real)
  ((real_add:real->real->real)
   ((real_pow:real->num->real)
    ((real_add:real->real->real) ((Re:complex->real) (w:complex))
    ((Re:complex->real) (z:complex)))
   2)
  ((real_pow:real->num->real)
   ((real_add:real->real->real) ((Im:complex->real) (w:complex))
   ((Im:complex->real) (z:complex)))
  2))))
  ((real_abs:real->real)
  ((real_add:real->real->real)
   ((sqrt:real->real)
   ((real_add:real->real->real)
    ((real_pow:real->num->real) ((Re:complex->real) (w:complex)) 2)
   ((real_pow:real->num->real) ((Im:complex->real) (w:complex)) 2)))
  ((sqrt:real->real)
  ((real_add:real->real->real)
   ((real_pow:real->num->real) ((Re:complex->real) (z:complex)) 2)
  ((real_pow:real->num->real) ((Im:complex->real) (z:complex)) 2))))) [11] by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [SQRT_POS_LE;
  REAL_POW_2;
  REAL_LE_ADD;
  REAL_LE_SQUARE;
  REAL_LE_SQUARE_ABS;
  SQRT_POW_2]),10;
  (real_le:real->real->bool)
  ((sqrt:real->real)
  ((real_add:real->real->real)
   ((real_pow:real->num->real)
    ((real_add:real->real->real) ((Re:complex->real) (w:complex))
    ((Re:complex->real) (z:complex)))
   2)
  ((real_pow:real->num->real)
   ((real_add:real->real->real) ((Im:complex->real) (w:complex))
   ((Im:complex->real) (z:complex)))
  2)))
  ((real_add:real->real->real)
   ((sqrt:real->real)
   ((real_add:real->real->real)
    ((real_pow:real->num->real) ((Re:complex->real) (w:complex)) 2)
   ((real_pow:real->num->real) ((Im:complex->real) (w:complex)) 2)))
  ((sqrt:real->real)
  ((real_add:real->real->real)
   ((real_pow:real->num->real) ((Re:complex->real) (z:complex)) 2)
  ((real_pow:real->num->real) ((Im:complex->real) (z:complex)) 2)))) [12]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (REAL_ARITH (parse_term "&0 <= y /\\ abs(x) <= abs(y) ==> x <= y"))),11;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [complex_norm; complex_add; RE; IM]),12;
|miz}));;

let COMPLEX_NORM_TRIANGLE_SUB = Miz3_inline.prove
 (`!w z. norm(w) <= norm(w + z) + norm(z)`,
  ("@binding:Complex/complexnumbers.ml:572:4:COMPLEX_NORM_TRIANGLE_SUB:0", {miz|!(w:complex) (z:complex).
    (real_le:real->real->bool)
    ((complex_norm:complex->real) (w:complex))
    ((real_add:real->real->real)
     ((complex_norm:complex->real)
     ((complex_add:complex->complex->complex) (w:complex) (z:complex)))
    ((complex_norm:complex->real) (z:complex))) [1] by MESON_TAC
  [COMPLEX_NORM_TRIANGLE;
  COMPLEX_NORM_NEG;
  COMPLEX_ADD_ASSOC;
  COMPLEX_ADD_RINV;
  COMPLEX_ADD_RID];
|miz}));;

let COMPLEX_NORM_ABS_NORM = Miz3_inline.prove
 (`!w z. abs(norm w - norm z) <= norm(w - z)`,
  ("@binding:Complex/complexnumbers.ml:577:4:COMPLEX_NORM_ABS_NORM:0", {miz|!(w:complex) (z:complex).
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real)
     ((complex_norm:complex->real) (w:complex))
    ((complex_norm:complex->real) (z:complex))))
    ((complex_norm:complex->real)
    ((complex_sub:complex->complex->complex) (w:complex) (z:complex))) [1]
proof
  let w z be complex;
  (real_le:real->real->bool)
  ((real_sub:real->real->real)
   ((complex_norm:complex->real) (w:complex))
  ((complex_norm:complex->real) (z:complex)))
  ((complex_norm:complex->real)
  ((complex_sub:complex->complex->complex) (w:complex) (z:complex))) /\
  (real_le:real->real->bool)
  ((real_sub:real->real->real)
   ((complex_norm:complex->real) (z:complex))
  ((complex_norm:complex->real) (w:complex)))
  ((complex_norm:complex->real)
  ((complex_sub:complex->complex->complex) (w:complex) (z:complex))) [2] by MESON_TAC
  [COMPLEX_NEG_SUB;
  COMPLEX_NORM_NEG;
  REAL_LE_SUB_RADD;
  complex_sub;
  COMPLEX_NORM_TRIANGLE_SUB];
qed
  by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term "a - b <= x /\\ b - a <= x ==> abs(a - b) <= x:real"))),2;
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
  ("@binding:Complex/complexnumbers.ml:596:4:CNJ_INJ:0", {miz|!(w:complex) (z:complex). (cnj w = cnj z <=> w = z) by REWRITE_TAC [cnj; COMPLEX_EQ; RE; IM; REAL_EQ_NEG2];
|miz}));;

let CNJ_CNJ = Miz3_inline.prove
 (`!z. cnj(cnj z) = z`,
  ("@binding:Complex/complexnumbers.ml:600:4:CNJ_CNJ:0", {miz|!(z:complex). (cnj (cnj z) = z) by REWRITE_TAC [cnj; COMPLEX_EQ; RE; IM; REAL_NEG_NEG];
|miz}));;

let CNJ_CX = Miz3_inline.prove
 (`!x. cnj(Cx x) = Cx x`,
  ("@binding:Complex/complexnumbers.ml:604:4:CNJ_CX:0", {miz|!(x:real). (cnj (Cx x) = Cx x) by REWRITE_TAC [cnj; COMPLEX_EQ; CX_DEF; REAL_NEG_0; RE; IM];
|miz}));;

let COMPLEX_NORM_CNJ = Miz3_inline.prove
 (`!z. norm(cnj z) = norm(z)`,
  ("@binding:Complex/complexnumbers.ml:608:4:COMPLEX_NORM_CNJ:0", {miz|!(z:complex).
    (complex_norm:complex->real) ((cnj:complex->complex) (z:complex)) =
    (complex_norm:complex->real) (z:complex) [1]
proof
  !(z:complex).
      (sqrt:real->real)
      ((real_add:real->real->real)
       ((real_mul:real->real->real)
        ((Re:complex->real)
        ((complex:real#real->complex)
        ((Re:complex->real) (z:complex),
         (real_neg:real->real) ((Im:complex->real) (z:complex)))))
       ((Re:complex->real)
       ((complex:real#real->complex)
       ((Re:complex->real) (z:complex),
        (real_neg:real->real) ((Im:complex->real) (z:complex))))))
      ((real_mul:real->real->real)
       ((Im:complex->real)
       ((complex:real#real->complex)
       ((Re:complex->real) (z:complex),
        (real_neg:real->real) ((Im:complex->real) (z:complex)))))
      ((Im:complex->real)
      ((complex:real#real->complex)
      ((Re:complex->real) (z:complex),
       (real_neg:real->real) ((Im:complex->real) (z:complex))))))) =
      (sqrt:real->real)
      ((real_add:real->real->real)
       ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
       ((Re:complex->real) (z:complex)))
      ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
      ((Im:complex->real) (z:complex)))) [2]
    by REWRITE_TAC [REAL_MUL_LNEG; REAL_MUL_RNEG; RE; IM; REAL_NEG_NEG];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [complex_norm; cnj; REAL_POW_2]),2;
|miz}));;

let CNJ_NEG = Miz3_inline.prove
 (`!z. cnj(--z) = --(cnj z)`,
  ("@binding:Complex/complexnumbers.ml:613:4:CNJ_NEG:0", {miz|!(z:complex).
    (cnj:complex->complex) ((complex_neg:complex->complex) (z:complex)) =
    (complex_neg:complex->complex) ((cnj:complex->complex) (z:complex)) [1] by REWRITE_TAC [cnj; complex_neg; COMPLEX_EQ; RE; IM];
|miz}));;

let CNJ_INV = Miz3_inline.prove
 (`!z. cnj(inv z) = inv(cnj z)`,
  ("@binding:Complex/complexnumbers.ml:617:4:CNJ_INV:0", {miz|!(z:complex).
    (cnj:complex->complex) ((complex_inv:complex->complex) (z:complex)) =
    (complex_inv:complex->complex) ((cnj:complex->complex) (z:complex)) [1]
proof
  !(z:complex).
      (real_div:real->real->real) ((Re:complex->real) (z:complex))
      ((real_add:real->real->real)
       ((real_pow:real->num->real) ((Re:complex->real) (z:complex)) 2)
      ((real_pow:real->num->real) ((Im:complex->real) (z:complex)) 2)) =
      (real_div:real->real->real) ((Re:complex->real) (z:complex))
      ((real_add:real->real->real)
       ((real_pow:real->num->real) ((Re:complex->real) (z:complex)) 2)
      ((real_pow:real->num->real)
       ((real_neg:real->real) ((Im:complex->real) (z:complex)))
      2)) /\
      (real_neg:real->real)
      ((real_div:real->real->real)
       ((real_neg:real->real) ((Im:complex->real) (z:complex)))
      ((real_add:real->real->real)
       ((real_pow:real->num->real) ((Re:complex->real) (z:complex)) 2)
      ((real_pow:real->num->real) ((Im:complex->real) (z:complex)) 2))) =
      (real_div:real->real->real)
      ((real_neg:real->real)
      ((real_neg:real->real) ((Im:complex->real) (z:complex))))
      ((real_add:real->real->real)
       ((real_pow:real->num->real) ((Re:complex->real) (z:complex)) 2)
      ((real_pow:real->num->real)
       ((real_neg:real->real) ((Im:complex->real) (z:complex)))
      2)) [2] by REWRITE_TAC
  [real_div; REAL_NEG_NEG; REAL_POW_2; REAL_MUL_LNEG; REAL_MUL_RNEG];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [cnj; complex_inv; COMPLEX_EQ; RE; IM]),2;
|miz}));;

let CNJ_ADD = Miz3_inline.prove
 (`!w z. cnj(w + z) = cnj(w) + cnj(z)`,
  ("@binding:Complex/complexnumbers.ml:623:4:CNJ_ADD:0", {miz|!(w:complex) (z:complex).
    (cnj:complex->complex)
    ((complex_add:complex->complex->complex) (w:complex) (z:complex)) =
    (complex_add:complex->complex->complex)
    ((cnj:complex->complex) (w:complex))
    ((cnj:complex->complex) (z:complex)) [1]
proof
  !(w:complex) (z:complex).
      (real_neg:real->real)
      ((real_add:real->real->real) ((Im:complex->real) (w:complex))
      ((Im:complex->real) (z:complex))) =
      (real_add:real->real->real)
      ((real_neg:real->real) ((Im:complex->real) (w:complex)))
      ((real_neg:real->real) ((Im:complex->real) (z:complex))) [2]
    by REWRITE_TAC [REAL_NEG_ADD; REAL_MUL_LNEG; REAL_MUL_RNEG; REAL_NEG_NEG];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [cnj; complex_add; COMPLEX_EQ; RE; IM]),2;
|miz}));;

let CNJ_SUB = Miz3_inline.prove
 (`!w z. cnj(w - z) = cnj(w) - cnj(z)`,
  ("@binding:Complex/complexnumbers.ml:628:4:CNJ_SUB:0", {miz|!(w:complex) (z:complex).
    (cnj:complex->complex)
    ((complex_sub:complex->complex->complex) (w:complex) (z:complex)) =
    (complex_sub:complex->complex->complex)
    ((cnj:complex->complex) (w:complex))
    ((cnj:complex->complex) (z:complex)) [1] by REWRITE_TAC [complex_sub; CNJ_ADD; CNJ_NEG];
|miz}));;

let CNJ_MUL = Miz3_inline.prove
 (`!w z. cnj(w * z) = cnj(w) * cnj(z)`,
  ("@binding:Complex/complexnumbers.ml:632:4:CNJ_MUL:0", {miz|!(w:complex) (z:complex).
    (cnj:complex->complex)
    ((complex_mul:complex->complex->complex) (w:complex) (z:complex)) =
    (complex_mul:complex->complex->complex)
    ((cnj:complex->complex) (w:complex))
    ((cnj:complex->complex) (z:complex)) [1]
proof
  !(w:complex) (z:complex).
      (real_sub:real->real->real)
      ((real_mul:real->real->real) ((Re:complex->real) (w:complex))
      ((Re:complex->real) (z:complex)))
      ((real_mul:real->real->real) ((Im:complex->real) (w:complex))
      ((Im:complex->real) (z:complex))) =
      (real_sub:real->real->real)
      ((real_mul:real->real->real) ((Re:complex->real) (w:complex))
      ((Re:complex->real) (z:complex)))
      ((real_mul:real->real->real)
       ((real_neg:real->real) ((Im:complex->real) (w:complex)))
      ((real_neg:real->real) ((Im:complex->real) (z:complex)))) /\
      (real_neg:real->real)
      ((real_add:real->real->real)
       ((real_mul:real->real->real) ((Re:complex->real) (w:complex))
       ((Im:complex->real) (z:complex)))
      ((real_mul:real->real->real) ((Im:complex->real) (w:complex))
      ((Re:complex->real) (z:complex)))) =
      (real_add:real->real->real)
      ((real_mul:real->real->real) ((Re:complex->real) (w:complex))
      ((real_neg:real->real) ((Im:complex->real) (z:complex))))
      ((real_mul:real->real->real)
       ((real_neg:real->real) ((Im:complex->real) (w:complex)))
      ((Re:complex->real) (z:complex))) [2]
    by REWRITE_TAC [REAL_NEG_ADD; REAL_MUL_LNEG; REAL_MUL_RNEG; REAL_NEG_NEG];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [cnj; complex_mul; COMPLEX_EQ; RE; IM]),2;
|miz}));;

let CNJ_DIV = Miz3_inline.prove
 (`!w z. cnj(w / z) = cnj(w) / cnj(z)`,
  ("@binding:Complex/complexnumbers.ml:637:4:CNJ_DIV:0", {miz|!(w:complex) (z:complex).
    (cnj:complex->complex)
    ((complex_div:complex->complex->complex) (w:complex) (z:complex)) =
    (complex_div:complex->complex->complex)
    ((cnj:complex->complex) (w:complex))
    ((cnj:complex->complex) (z:complex)) [1] by REWRITE_TAC [complex_div; CNJ_MUL; CNJ_INV];
|miz}));;

let CNJ_POW = Miz3_inline.prove
 (`!z n. cnj(z pow n) = cnj(z) pow n`,
  ("@binding:Complex/complexnumbers.ml:641:4:CNJ_POW:0", {miz|!(z:complex) (n:num).
    (cnj:complex->complex)
    ((complex_pow:complex->num->complex) (z:complex) (n:num)) =
    (complex_pow:complex->num->complex)
    ((cnj:complex->complex) (z:complex))
    (n:num) [1]
proof
  let z be complex;
  (cnj:complex->complex)
  ((complex_pow:complex->num->complex) (z:complex) 0) =
  (complex_pow:complex->num->complex)
  ((cnj:complex->complex) (z:complex))
  0 [2] by ASM_REWRITE_TAC [complex_pow; CNJ_MUL; CNJ_CX];
  !(n:num).
      (cnj:complex->complex)
      ((complex_pow:complex->num->complex) (z:complex) (n:num)) =
      (complex_pow:complex->num->complex)
      ((cnj:complex->complex) (z:complex))
      (n:num)
      ==> (cnj:complex->complex)
          ((complex_pow:complex->num->complex) (z:complex)
          ((SUC:num->num) (n:num))) =
          (complex_pow:complex->num->complex)
          ((cnj:complex->complex) (z:complex))
          ((SUC:num->num) (n:num)) [3]
  proof
    let n be num;
    assume (cnj:complex->complex)
           ((complex_pow:complex->num->complex) (z:complex) (n:num)) =
           (complex_pow:complex->num->complex)
           ((cnj:complex->complex) (z:complex))
           (n:num) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [complex_pow; CNJ_MUL; CNJ_CX]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Conversion of (complex-type) rational constant to ML rational number.     *)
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
(* Conversions to perform operations if coefficients are rational constants. *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_RAT_MUL_CONV =
  GEN_REWRITE_CONV I [GSYM CX_MUL] THENC RAND_CONV REAL_RAT_MUL_CONV;;

let COMPLEX_RAT_ADD_CONV =
  GEN_REWRITE_CONV I [GSYM CX_ADD] THENC RAND_CONV REAL_RAT_ADD_CONV;;

let COMPLEX_RAT_EQ_CONV =
  GEN_REWRITE_CONV I [CX_INJ] THENC REAL_RAT_EQ_CONV;;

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
(* Instantiate polynomial normalizer.                                        *)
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
  ("@binding:Complex/complexnumbers.ml:698:4:COMPLEX_POLY_CLAUSES:0", {miz|(!(x:complex) (y:complex) (z:complex).
     (complex_add:complex->complex->complex) (x:complex)
     ((complex_add:complex->complex->complex) (y:complex) (z:complex)) =
     (complex_add:complex->complex->complex)
     ((complex_add:complex->complex->complex) (x:complex) (y:complex))
     (z:complex)) /\
(!(x:complex) (y:complex).
     (complex_add:complex->complex->complex) (x:complex) (y:complex) =
     (complex_add:complex->complex->complex) (y:complex) (x:complex)) /\
(!(x:complex).
     (complex_add:complex->complex->complex)
     ((Cx:real->complex) ((real_of_num:num->real)0))
     (x:complex) =
     (x:complex)) /\
(!(x:complex) (y:complex) (z:complex).
     (complex_mul:complex->complex->complex) (x:complex)
     ((complex_mul:complex->complex->complex) (y:complex) (z:complex)) =
     (complex_mul:complex->complex->complex)
     ((complex_mul:complex->complex->complex) (x:complex) (y:complex))
     (z:complex)) /\
(!(x:complex) (y:complex).
     (complex_mul:complex->complex->complex) (x:complex) (y:complex) =
     (complex_mul:complex->complex->complex) (y:complex) (x:complex)) /\
(!(x:complex).
     (complex_mul:complex->complex->complex)
     ((Cx:real->complex) ((real_of_num:num->real)1))
     (x:complex) =
     (x:complex)) /\
(!(x:complex).
     (complex_mul:complex->complex->complex)
     ((Cx:real->complex) ((real_of_num:num->real)0))
     (x:complex) =
     (Cx:real->complex) ((real_of_num:num->real)0)) /\
(!(x:complex) (y:complex) (z:complex).
     (complex_mul:complex->complex->complex) (x:complex)
     ((complex_add:complex->complex->complex) (y:complex) (z:complex)) =
     (complex_add:complex->complex->complex)
     ((complex_mul:complex->complex->complex) (x:complex) (y:complex))
     ((complex_mul:complex->complex->complex) (x:complex) (z:complex))) /\
(!(x:complex).
     (complex_pow:complex->num->complex) (x:complex) 0 =
     (Cx:real->complex) ((real_of_num:num->real)1)) /\
(!(x:complex) (n:num).
     (complex_pow:complex->num->complex) (x:complex)
     ((SUC:num->num) (n:num)) =
     (complex_mul:complex->complex->complex) (x:complex)
     ((complex_pow:complex->num->complex) (x:complex) (n:num))) [1]
proof
  (!(x:complex) (y:complex) (z:complex).
       (complex_add:complex->complex->complex) (x:complex)
       ((complex_add:complex->complex->complex) (y:complex)
       (z:complex)) =
       (complex_add:complex->complex->complex)
       ((complex_add:complex->complex->complex) (x:complex)
       (y:complex))
       (z:complex)) /\
  (!(x:complex) (y:complex).
       (complex_add:complex->complex->complex) (x:complex) (y:complex) =
       (complex_add:complex->complex->complex) (y:complex) (x:complex)) /\
  (!(x:complex).
       (complex_add:complex->complex->complex)
       ((Cx:real->complex) ((real_of_num:num->real)0))
       (x:complex) =
       (x:complex)) /\
  (!(x:complex) (y:complex) (z:complex).
       (complex_mul:complex->complex->complex) (x:complex)
       ((complex_mul:complex->complex->complex) (y:complex)
       (z:complex)) =
       (complex_mul:complex->complex->complex)
       ((complex_mul:complex->complex->complex) (x:complex)
       (y:complex))
       (z:complex)) /\
  (!(x:complex) (y:complex).
       (complex_mul:complex->complex->complex) (x:complex) (y:complex) =
       (complex_mul:complex->complex->complex) (y:complex) (x:complex)) /\
  (!(x:complex).
       (complex_mul:complex->complex->complex)
       ((Cx:real->complex) ((real_of_num:num->real)1))
       (x:complex) =
       (x:complex)) /\
  (!(x:complex).
       (complex_mul:complex->complex->complex)
       ((Cx:real->complex) ((real_of_num:num->real)0))
       (x:complex) =
       (Cx:real->complex) ((real_of_num:num->real)0)) /\
  (!(x:complex) (y:complex) (z:complex).
       (complex_mul:complex->complex->complex) (x:complex)
       ((complex_add:complex->complex->complex) (y:complex)
       (z:complex)) =
       (complex_add:complex->complex->complex)
       ((complex_mul:complex->complex->complex) (x:complex)
       (y:complex))
       ((complex_mul:complex->complex->complex) (x:complex)
       (z:complex))) [2] by SIMPLE_COMPLEX_ARITH_TAC;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [complex_pow]),2;
|miz}))
and COMPLEX_POLY_NEG_CLAUSES = Miz3_inline.prove
 (`(!x. --x = Cx(-- &1) * x) /\
   (!x y. x - y = x + Cx(-- &1) * y)`,
  ("@binding:Complex/complexnumbers.ml:710:4:COMPLEX_POLY_NEG_CLAUSES:0", {miz|(!(x:complex).
     (complex_neg:complex->complex) (x:complex) =
     (complex_mul:complex->complex->complex)
     ((Cx:real->complex)
     ((real_neg:real->real) ((real_of_num:num->real)1)))
     (x:complex)) /\
(!(x:complex) (y:complex).
     (complex_sub:complex->complex->complex) (x:complex) (y:complex) =
     (complex_add:complex->complex->complex) (x:complex)
     ((complex_mul:complex->complex->complex)
      ((Cx:real->complex)
      ((real_neg:real->real) ((real_of_num:num->real)1)))
     (y:complex))) [1] by SIMPLE_COMPLEX_ARITH_TAC;
|miz}));;

let COMPLEX_POLY_NEG_CONV,COMPLEX_POLY_ADD_CONV,COMPLEX_POLY_SUB_CONV,
    COMPLEX_POLY_MUL_CONV,COMPLEX_POLY_POW_CONV,COMPLEX_POLY_CONV =
  SEMIRING_NORMALIZERS_CONV COMPLEX_POLY_CLAUSES COMPLEX_POLY_NEG_CLAUSES
   (is_complex_const,
    COMPLEX_RAT_ADD_CONV,COMPLEX_RAT_MUL_CONV,COMPLEX_RAT_POW_CONV)
   (<);;

let COMPLEX_RAT_INV_CONV =
  GEN_REWRITE_CONV I [GSYM CX_INV] THENC RAND_CONV REAL_RAT_INV_CONV;;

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
    if not(is_comb tm) || is_complex_const tm then REFL tm else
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

let COMPLEX_MUL_LINV = Miz3_inline.prove
 (`!z. ~(z = Cx(&0)) ==> (inv(z) * z = Cx(&1))`,
  ("@binding:Complex/complexnumbers.ml:765:4:COMPLEX_MUL_LINV:0", {miz|!(z:complex).
    ~((z:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
    ==> (complex_mul:complex->complex->complex)
        ((complex_inv:complex->complex) (z:complex))
        (z:complex) =
        (Cx:real->complex) ((real_of_num:num->real)1) [1]
proof
  !(z:complex).
      ~((real_add:real->real->real)
        ((real_pow:real->num->real) ((Re:complex->real) (z:complex)) 2)
        ((real_pow:real->num->real) ((Im:complex->real) (z:complex)) 2) =
        (real_of_num:num->real)0)
      ==> (real_sub:real->real->real)
          ((real_mul:real->real->real)
           ((real_div:real->real->real)
            ((Re:complex->real) (z:complex))
           ((real_add:real->real->real)
            ((real_pow:real->num->real)
             ((Re:complex->real) (z:complex))
            2)
           ((real_pow:real->num->real) ((Im:complex->real) (z:complex))
           2)))
          ((Re:complex->real) (z:complex)))
          ((real_mul:real->real->real)
           ((real_div:real->real->real)
            ((real_neg:real->real) ((Im:complex->real) (z:complex)))
           ((real_add:real->real->real)
            ((real_pow:real->num->real)
             ((Re:complex->real) (z:complex))
            2)
           ((real_pow:real->num->real) ((Im:complex->real) (z:complex))
           2)))
          ((Im:complex->real) (z:complex))) =
          (real_of_num:num->real)1 /\
          (real_add:real->real->real)
          ((real_mul:real->real->real)
           ((real_div:real->real->real)
            ((Re:complex->real) (z:complex))
           ((real_add:real->real->real)
            ((real_pow:real->num->real)
             ((Re:complex->real) (z:complex))
            2)
           ((real_pow:real->num->real) ((Im:complex->real) (z:complex))
           2)))
          ((Im:complex->real) (z:complex)))
          ((real_mul:real->real->real)
           ((real_div:real->real->real)
            ((real_neg:real->real) ((Im:complex->real) (z:complex)))
           ((real_add:real->real->real)
            ((real_pow:real->num->real)
             ((Re:complex->real) (z:complex))
            2)
           ((real_pow:real->num->real) ((Im:complex->real) (z:complex))
           2)))
          ((Re:complex->real) (z:complex))) =
          (real_of_num:num->real)0 [2] by CONV_TAC REAL_FIELD;
  !(z:complex).
      ~((Re:complex->real) (z:complex) = (real_of_num:num->real)0 /\
        (Im:complex->real) (z:complex) = (real_of_num:num->real)0)
      ==> (real_sub:real->real->real)
          ((real_mul:real->real->real)
           ((real_div:real->real->real)
            ((Re:complex->real) (z:complex))
           ((real_add:real->real->real)
            ((real_pow:real->num->real)
             ((Re:complex->real) (z:complex))
            2)
           ((real_pow:real->num->real) ((Im:complex->real) (z:complex))
           2)))
          ((Re:complex->real) (z:complex)))
          ((real_mul:real->real->real)
           ((real_div:real->real->real)
            ((real_neg:real->real) ((Im:complex->real) (z:complex)))
           ((real_add:real->real->real)
            ((real_pow:real->num->real)
             ((Re:complex->real) (z:complex))
            2)
           ((real_pow:real->num->real) ((Im:complex->real) (z:complex))
           2)))
          ((Im:complex->real) (z:complex))) =
          (real_of_num:num->real)1 /\
          (real_add:real->real->real)
          ((real_mul:real->real->real)
           ((real_div:real->real->real)
            ((Re:complex->real) (z:complex))
           ((real_add:real->real->real)
            ((real_pow:real->num->real)
             ((Re:complex->real) (z:complex))
            2)
           ((real_pow:real->num->real) ((Im:complex->real) (z:complex))
           2)))
          ((Im:complex->real) (z:complex)))
          ((real_mul:real->real->real)
           ((real_div:real->real->real)
            ((real_neg:real->real) ((Im:complex->real) (z:complex)))
           ((real_add:real->real->real)
            ((real_pow:real->num->real)
             ((Re:complex->real) (z:complex))
            2)
           ((real_pow:real->num->real) ((Im:complex->real) (z:complex))
           2)))
          ((Re:complex->real) (z:complex))) =
          (real_of_num:num->real)0 [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM REAL_SOS_EQ_0]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [complex_mul; complex_inv; RE; IM; COMPLEX_EQ; CX_DEF]),3;
|miz}));;

let COMPLEX_MUL_RINV = Miz3_inline.prove
 (`!z. ~(z = Cx(&0)) ==> (z * inv(z) = Cx(&1))`,
  ("@binding:Complex/complexnumbers.ml:770:4:COMPLEX_MUL_RINV:0", {miz|!(z:complex).
    ~((z:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
    ==> (complex_mul:complex->complex->complex) (z:complex)
        ((complex_inv:complex->complex) (z:complex)) =
        (Cx:real->complex) ((real_of_num:num->real)1) [1]
proof
  !(z:complex).
      ~((z:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
      ==> (complex_mul:complex->complex->complex)
          ((complex_inv:complex->complex) (z:complex))
          (z:complex) =
          (Cx:real->complex) ((real_of_num:num->real)1) [2]
    by REWRITE_TAC [COMPLEX_MUL_LINV];
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [COMPLEX_MUL_SYM]),2;
|miz}));;

let COMPLEX_RING,complex_ideal_cofactors =
  let ring_pow_tm = `(pow):complex->num->complex`
  and COMPLEX_INTEGRAL = Miz3_inline.prove
   (`(!x. Cx(&0) * x = Cx(&0)) /\
     (!x y z. (x + y = x + z) <=> (y = z)) /\
     (!w x y z. (w * y + x * z = w * z + x * y) <=> (w = x) \/ (y = z))`,
    ("@binding:Complex/complexnumbers.ml:776:25:__miz3_local_26522:0", {miz|(forall x. Cx (&0) * x = Cx (&0)) /\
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
    ("@binding:Complex/complexnumbers.ml:784:29:__miz3_local_26876:0", {miz|forall x y. ~(x = y) <=> (exists z. (x - y) * z = Cx (&1))
proof
  let x y be complex;
  ~(x - y = Cx (&0)) <=> (exists z. (x - y) * z = Cx (&1)) [sufficient] by MESON_TAC
    [COMPLEX_MUL_RINV;
    COMPLEX_MUL_LZERO;
    SIMPLE_COMPLEX_ARITH `~(Cx(&1) = Cx(&0))`];
qed by GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV) [GSYM COMPLEX_SUB_0], sufficient;
|miz}))
  and init = ALL_CONV in
  let pure,ideal =
    RING_AND_IDEAL_CONV
        (dest_complex_const,mk_complex_const,COMPLEX_RAT_EQ_CONV,
         `(--):complex->complex`,`(+):complex->complex->complex`,
         `(-):complex->complex->complex`,`(inv):complex->complex`,
         `(*):complex->complex->complex`,`(/):complex->complex->complex`,
         `(pow):complex->num->complex`,
         COMPLEX_INTEGRAL,COMPLEX_RABINOWITSCH,COMPLEX_POLY_CONV) in
  (fun tm -> let th = init tm in EQ_MP (SYM th) (pure(rand(concl th)))),
  ideal;;

(* ------------------------------------------------------------------------- *)
(* Most basic properties of inverses.                                        *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_INV_0 = Miz3_inline.prove
 (`inv(Cx(&0)) = Cx(&0)`,
  ("@binding:Complex/complexnumbers.ml:806:4:COMPLEX_INV_0:0", {miz|(complex_inv:complex->complex)
((Cx:real->complex) ((real_of_num:num->real)0)) =
(Cx:real->complex) ((real_of_num:num->real)0) [1] by REWRITE_TAC
  [complex_inv; CX_DEF; RE; IM; real_div; REAL_MUL_LZERO; REAL_NEG_0];
|miz}));;

let COMPLEX_INV_MUL = Miz3_inline.prove
 (`!w z. inv(w * z) = inv(w) * inv(z)`,
  ("@binding:Complex/complexnumbers.ml:811:4:COMPLEX_INV_MUL:0", {miz|!(w:complex) (z:complex).
    (complex_inv:complex->complex)
    ((complex_mul:complex->complex->complex) (w:complex) (z:complex)) =
    (complex_mul:complex->complex->complex)
    ((complex_inv:complex->complex) (w:complex))
    ((complex_inv:complex->complex) (z:complex)) [1]
proof
  let w z be complex;
  (z:complex) = (Cx:real->complex) ((real_of_num:num->real)0)
  ==> (w:complex) = (Cx:real->complex) ((real_of_num:num->real)0)
  ==> (complex_inv:complex->complex)
      ((complex_mul:complex->complex->complex) (w:complex) (z:complex)) =
      (complex_mul:complex->complex->complex)
      ((complex_inv:complex->complex) (w:complex))
      ((complex_inv:complex->complex) (z:complex)) [2]
  proof
    assume (z:complex) = (Cx:real->complex) ((real_of_num:num->real)0) [3];
    assume (w:complex) = (Cx:real->complex) ((real_of_num:num->real)0) [4];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [COMPLEX_INV_0; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO]),4,3;
  ~((z:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
  ==> (w:complex) = (Cx:real->complex) ((real_of_num:num->real)0)
  ==> (complex_inv:complex->complex)
      ((complex_mul:complex->complex->complex) (w:complex) (z:complex)) =
      (complex_mul:complex->complex->complex)
      ((complex_inv:complex->complex) (w:complex))
      ((complex_inv:complex->complex) (z:complex)) [5]
  proof
    assume ~((z:complex) =
             (Cx:real->complex) ((real_of_num:num->real)0)) [6];
    assume (w:complex) = (Cx:real->complex) ((real_of_num:num->real)0) [7];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [COMPLEX_INV_0; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO]),7,6;
  (z:complex) = (Cx:real->complex) ((real_of_num:num->real)0)
  ==> ~((w:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
  ==> (complex_inv:complex->complex)
      ((complex_mul:complex->complex->complex) (w:complex) (z:complex)) =
      (complex_mul:complex->complex->complex)
      ((complex_inv:complex->complex) (w:complex))
      ((complex_inv:complex->complex) (z:complex)) [8]
  proof
    assume (z:complex) = (Cx:real->complex) ((real_of_num:num->real)0) [9];
    assume ~((w:complex) =
             (Cx:real->complex) ((real_of_num:num->real)0)) [10];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [COMPLEX_INV_0; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO]),10,9;
  ~((z:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
  ==> ~((w:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
  ==> (complex_inv:complex->complex)
      ((complex_mul:complex->complex->complex) (w:complex) (z:complex)) =
      (complex_mul:complex->complex->complex)
      ((complex_inv:complex->complex) (w:complex))
      ((complex_inv:complex->complex) (z:complex)) [11]
  proof
    assume ~((z:complex) =
             (Cx:real->complex) ((real_of_num:num->real)0)) [12];
    assume ~((w:complex) =
             (Cx:real->complex) ((real_of_num:num->real)0)) [13];
    ~((real_add:real->real->real)
      ((real_pow:real->num->real) ((Re:complex->real) (w:complex)) 2)
      ((real_pow:real->num->real) ((Im:complex->real) (w:complex)) 2) =
      (real_of_num:num->real)0)
    ==> ~((real_add:real->real->real)
          ((real_pow:real->num->real) ((Re:complex->real) (z:complex))
          2)
          ((real_pow:real->num->real) ((Im:complex->real) (z:complex))
          2) =
          (real_of_num:num->real)0)
    ==> (real_div:real->real->real)
        ((real_sub:real->real->real)
         ((real_mul:real->real->real) ((Re:complex->real) (w:complex))
         ((Re:complex->real) (z:complex)))
        ((real_mul:real->real->real) ((Im:complex->real) (w:complex))
        ((Im:complex->real) (z:complex))))
        ((real_add:real->real->real)
         ((real_pow:real->num->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real)
            ((Re:complex->real) (w:complex))
           ((Re:complex->real) (z:complex)))
          ((real_mul:real->real->real) ((Im:complex->real) (w:complex))
          ((Im:complex->real) (z:complex))))
         2)
        ((real_pow:real->num->real)
         ((real_add:real->real->real)
          ((real_mul:real->real->real) ((Re:complex->real) (w:complex))
          ((Im:complex->real) (z:complex)))
         ((real_mul:real->real->real) ((Im:complex->real) (w:complex))
         ((Re:complex->real) (z:complex))))
        2)) =
        (real_sub:real->real->real)
        ((real_mul:real->real->real)
         ((real_div:real->real->real) ((Re:complex->real) (w:complex))
         ((real_add:real->real->real)
          ((real_pow:real->num->real) ((Re:complex->real) (w:complex))
          2)
         ((real_pow:real->num->real) ((Im:complex->real) (w:complex))
         2)))
        ((real_div:real->real->real) ((Re:complex->real) (z:complex))
        ((real_add:real->real->real)
         ((real_pow:real->num->real) ((Re:complex->real) (z:complex))
         2)
        ((real_pow:real->num->real) ((Im:complex->real) (z:complex)) 2))))
        ((real_mul:real->real->real)
         ((real_div:real->real->real)
          ((real_neg:real->real) ((Im:complex->real) (w:complex)))
         ((real_add:real->real->real)
          ((real_pow:real->num->real) ((Re:complex->real) (w:complex))
          2)
         ((real_pow:real->num->real) ((Im:complex->real) (w:complex))
         2)))
        ((real_div:real->real->real)
         ((real_neg:real->real) ((Im:complex->real) (z:complex)))
        ((real_add:real->real->real)
         ((real_pow:real->num->real) ((Re:complex->real) (z:complex))
         2)
        ((real_pow:real->num->real) ((Im:complex->real) (z:complex)) 2)))) /\
        (real_div:real->real->real)
        ((real_neg:real->real)
        ((real_add:real->real->real)
         ((real_mul:real->real->real) ((Re:complex->real) (w:complex))
         ((Im:complex->real) (z:complex)))
        ((real_mul:real->real->real) ((Im:complex->real) (w:complex))
        ((Re:complex->real) (z:complex)))))
        ((real_add:real->real->real)
         ((real_pow:real->num->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real)
            ((Re:complex->real) (w:complex))
           ((Re:complex->real) (z:complex)))
          ((real_mul:real->real->real) ((Im:complex->real) (w:complex))
          ((Im:complex->real) (z:complex))))
         2)
        ((real_pow:real->num->real)
         ((real_add:real->real->real)
          ((real_mul:real->real->real) ((Re:complex->real) (w:complex))
          ((Im:complex->real) (z:complex)))
         ((real_mul:real->real->real) ((Im:complex->real) (w:complex))
         ((Re:complex->real) (z:complex))))
        2)) =
        (real_add:real->real->real)
        ((real_mul:real->real->real)
         ((real_div:real->real->real) ((Re:complex->real) (w:complex))
         ((real_add:real->real->real)
          ((real_pow:real->num->real) ((Re:complex->real) (w:complex))
          2)
         ((real_pow:real->num->real) ((Im:complex->real) (w:complex))
         2)))
        ((real_div:real->real->real)
         ((real_neg:real->real) ((Im:complex->real) (z:complex)))
        ((real_add:real->real->real)
         ((real_pow:real->num->real) ((Re:complex->real) (z:complex))
         2)
        ((real_pow:real->num->real) ((Im:complex->real) (z:complex)) 2))))
        ((real_mul:real->real->real)
         ((real_div:real->real->real)
          ((real_neg:real->real) ((Im:complex->real) (w:complex)))
         ((real_add:real->real->real)
          ((real_pow:real->num->real) ((Re:complex->real) (w:complex))
          2)
         ((real_pow:real->num->real) ((Im:complex->real) (w:complex))
         2)))
        ((real_div:real->real->real) ((Re:complex->real) (z:complex))
        ((real_add:real->real->real)
         ((real_pow:real->num->real) ((Re:complex->real) (z:complex))
         2)
        ((real_pow:real->num->real) ((Im:complex->real) (z:complex)) 2)))) [14]
      from CONV_TAC REAL_FIELD;
    ~((Re:complex->real) (w:complex) = (real_of_num:num->real)0 /\
      (Im:complex->real) (w:complex) = (real_of_num:num->real)0)
    ==> ~((Re:complex->real) (z:complex) = (real_of_num:num->real)0 /\
          (Im:complex->real) (z:complex) = (real_of_num:num->real)0)
    ==> (real_div:real->real->real)
        ((real_sub:real->real->real)
         ((real_mul:real->real->real) ((Re:complex->real) (w:complex))
         ((Re:complex->real) (z:complex)))
        ((real_mul:real->real->real) ((Im:complex->real) (w:complex))
        ((Im:complex->real) (z:complex))))
        ((real_add:real->real->real)
         ((real_pow:real->num->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real)
            ((Re:complex->real) (w:complex))
           ((Re:complex->real) (z:complex)))
          ((real_mul:real->real->real) ((Im:complex->real) (w:complex))
          ((Im:complex->real) (z:complex))))
         2)
        ((real_pow:real->num->real)
         ((real_add:real->real->real)
          ((real_mul:real->real->real) ((Re:complex->real) (w:complex))
          ((Im:complex->real) (z:complex)))
         ((real_mul:real->real->real) ((Im:complex->real) (w:complex))
         ((Re:complex->real) (z:complex))))
        2)) =
        (real_sub:real->real->real)
        ((real_mul:real->real->real)
         ((real_div:real->real->real) ((Re:complex->real) (w:complex))
         ((real_add:real->real->real)
          ((real_pow:real->num->real) ((Re:complex->real) (w:complex))
          2)
         ((real_pow:real->num->real) ((Im:complex->real) (w:complex))
         2)))
        ((real_div:real->real->real) ((Re:complex->real) (z:complex))
        ((real_add:real->real->real)
         ((real_pow:real->num->real) ((Re:complex->real) (z:complex))
         2)
        ((real_pow:real->num->real) ((Im:complex->real) (z:complex)) 2))))
        ((real_mul:real->real->real)
         ((real_div:real->real->real)
          ((real_neg:real->real) ((Im:complex->real) (w:complex)))
         ((real_add:real->real->real)
          ((real_pow:real->num->real) ((Re:complex->real) (w:complex))
          2)
         ((real_pow:real->num->real) ((Im:complex->real) (w:complex))
         2)))
        ((real_div:real->real->real)
         ((real_neg:real->real) ((Im:complex->real) (z:complex)))
        ((real_add:real->real->real)
         ((real_pow:real->num->real) ((Re:complex->real) (z:complex))
         2)
        ((real_pow:real->num->real) ((Im:complex->real) (z:complex)) 2)))) /\
        (real_div:real->real->real)
        ((real_neg:real->real)
        ((real_add:real->real->real)
         ((real_mul:real->real->real) ((Re:complex->real) (w:complex))
         ((Im:complex->real) (z:complex)))
        ((real_mul:real->real->real) ((Im:complex->real) (w:complex))
        ((Re:complex->real) (z:complex)))))
        ((real_add:real->real->real)
         ((real_pow:real->num->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real)
            ((Re:complex->real) (w:complex))
           ((Re:complex->real) (z:complex)))
          ((real_mul:real->real->real) ((Im:complex->real) (w:complex))
          ((Im:complex->real) (z:complex))))
         2)
        ((real_pow:real->num->real)
         ((real_add:real->real->real)
          ((real_mul:real->real->real) ((Re:complex->real) (w:complex))
          ((Im:complex->real) (z:complex)))
         ((real_mul:real->real->real) ((Im:complex->real) (w:complex))
         ((Re:complex->real) (z:complex))))
        2)) =
        (real_add:real->real->real)
        ((real_mul:real->real->real)
         ((real_div:real->real->real) ((Re:complex->real) (w:complex))
         ((real_add:real->real->real)
          ((real_pow:real->num->real) ((Re:complex->real) (w:complex))
          2)
         ((real_pow:real->num->real) ((Im:complex->real) (w:complex))
         2)))
        ((real_div:real->real->real)
         ((real_neg:real->real) ((Im:complex->real) (z:complex)))
        ((real_add:real->real->real)
         ((real_pow:real->num->real) ((Re:complex->real) (z:complex))
         2)
        ((real_pow:real->num->real) ((Im:complex->real) (z:complex)) 2))))
        ((real_mul:real->real->real)
         ((real_div:real->real->real)
          ((real_neg:real->real) ((Im:complex->real) (w:complex)))
         ((real_add:real->real->real)
          ((real_pow:real->num->real) ((Re:complex->real) (w:complex))
          2)
         ((real_pow:real->num->real) ((Im:complex->real) (w:complex))
         2)))
        ((real_div:real->real->real) ((Re:complex->real) (z:complex))
        ((real_add:real->real->real)
         ((real_pow:real->num->real) ((Re:complex->real) (z:complex))
         2)
        ((real_pow:real->num->real) ((Im:complex->real) (z:complex)) 2)))) [15]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM REAL_SOS_EQ_0]),14;
    ~((w:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
    ==> ~((z:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
    ==> (complex_inv:complex->complex)
        ((complex_mul:complex->complex->complex) (w:complex)
        (z:complex)) =
        (complex_mul:complex->complex->complex)
        ((complex_inv:complex->complex) (w:complex))
        ((complex_inv:complex->complex) (z:complex)) [16]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [complex_mul; complex_inv; RE; IM; COMPLEX_EQ; CX_DEF]),15;
    (complex_inv:complex->complex)
    ((complex_mul:complex->complex->complex) (w:complex) (z:complex)) =
    (complex_mul:complex->complex->complex)
    ((complex_inv:complex->complex) (w:complex))
    ((complex_inv:complex->complex) (z:complex)) [17]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),13,12,16;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [COMPLEX_INV_0; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO]),13,12,17;
qed
  by MIZ3_HOL_BRANCHES [] 4 (MAP_EVERY ASM_CASES_TAC [parse_term "w = Cx(&0)"; parse_term "z = Cx(&0)"]),2,5,8,11;
|miz}));;

let COMPLEX_INV_1 = Miz3_inline.prove
 (`inv(Cx(&1)) = Cx(&1)`,
  ("@binding:Complex/complexnumbers.ml:820:4:COMPLEX_INV_1:0", {miz|(complex_inv:complex->complex)
((Cx:real->complex) ((real_of_num:num->real)1)) =
(Cx:real->complex) ((real_of_num:num->real)1) [1]
proof
  (complex:real#real->complex)
  ((real_div:real->real->real) ((real_of_num:num->real)1)
   ((real_add:real->real->real)
    ((real_pow:real->num->real) ((real_of_num:num->real)1) 2)
   ((real_pow:real->num->real) ((real_of_num:num->real)0) 2)),
   (real_div:real->real->real)
   ((real_neg:real->real) ((real_of_num:num->real)0))
   ((real_add:real->real->real)
    ((real_pow:real->num->real) ((real_of_num:num->real)1) 2)
   ((real_pow:real->num->real) ((real_of_num:num->real)0) 2))) =
  (complex:real#real->complex)
  ((real_of_num:num->real)1,(real_of_num:num->real)0) [2]
    by CONV_TAC REAL_RAT_REDUCE_CONV;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [complex_inv; CX_DEF; RE; IM]),2;
|miz}));;

let COMPLEX_POW_INV = Miz3_inline.prove
 (`!x n. (inv x) pow n = inv(x pow n)`,
  ("@binding:Complex/complexnumbers.ml:825:4:COMPLEX_POW_INV:0", {miz|!(x:complex) (n:num).
    (complex_pow:complex->num->complex)
    ((complex_inv:complex->complex) (x:complex))
    (n:num) =
    (complex_inv:complex->complex)
    ((complex_pow:complex->num->complex) (x:complex) (n:num)) [1]
proof
  let x be complex;
  (complex_pow:complex->num->complex)
  ((complex_inv:complex->complex) (x:complex))
  0 =
  (complex_inv:complex->complex)
  ((complex_pow:complex->num->complex) (x:complex) 0) [2]
    by ASM_REWRITE_TAC [complex_pow; COMPLEX_INV_1; COMPLEX_INV_MUL];
  !(n:num).
      (complex_pow:complex->num->complex)
      ((complex_inv:complex->complex) (x:complex))
      (n:num) =
      (complex_inv:complex->complex)
      ((complex_pow:complex->num->complex) (x:complex) (n:num))
      ==> (complex_pow:complex->num->complex)
          ((complex_inv:complex->complex) (x:complex))
          ((SUC:num->num) (n:num)) =
          (complex_inv:complex->complex)
          ((complex_pow:complex->num->complex) (x:complex)
          ((SUC:num->num) (n:num))) [3]
  proof
    let n be num;
    assume (complex_pow:complex->num->complex)
           ((complex_inv:complex->complex) (x:complex))
           (n:num) =
           (complex_inv:complex->complex)
           ((complex_pow:complex->num->complex) (x:complex) (n:num)) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [complex_pow; COMPLEX_INV_1; COMPLEX_INV_MUL]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let COMPLEX_INV_INV = Miz3_inline.prove
 (`!x:complex. inv(inv x) = x`,
  ("@binding:Complex/complexnumbers.ml:830:4:COMPLEX_INV_INV:0", {miz|!(x:complex).
    (complex_inv:complex->complex)
    ((complex_inv:complex->complex) (x:complex)) =
    (x:complex) [1]
proof
  let x be complex;
  (x:complex) = (Cx:real->complex) ((real_of_num:num->real)0)
  ==> (complex_inv:complex->complex)
      ((complex_inv:complex->complex) (x:complex)) =
      (x:complex) [2]
  proof
    assume (x:complex) = (Cx:real->complex) ((real_of_num:num->real)0) [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [COMPLEX_INV_0]),3;
  ~((x:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
  ==> (complex_inv:complex->complex)
      ((complex_inv:complex->complex) (x:complex)) =
      (x:complex) [4]
  proof
    assume ~((x:complex) =
             (Cx:real->complex) ((real_of_num:num->real)0)) [5];
    (~((complex_inv:complex->complex) (x:complex) =
       (Cx:real->complex) ((real_of_num:num->real)0))
     ==> (complex_mul:complex->complex->complex)
         ((complex_inv:complex->complex) (x:complex))
         ((complex_inv:complex->complex)
         ((complex_inv:complex->complex) (x:complex))) =
         (Cx:real->complex) ((real_of_num:num->real)1))
    ==> (~((x:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
         ==> (complex_mul:complex->complex->complex) (x:complex)
             ((complex_inv:complex->complex) (x:complex)) =
             (Cx:real->complex) ((real_of_num:num->real)1))
    ==> ~((x:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
    ==> (complex_inv:complex->complex)
        ((complex_inv:complex->complex) (x:complex)) =
        (x:complex) [6] from CONV_TAC COMPLEX_RING;
    ~((x:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
    ==> (complex_inv:complex->complex)
        ((complex_inv:complex->complex) (x:complex)) =
        (x:complex) [7] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY (fun t -> MP_TAC (SPEC t COMPLEX_MUL_RINV))
  [parse_term "x:complex";
  parse_term "(complex_inv:complex->complex) (x:complex)"]),6;
    (complex_inv:complex->complex)
    ((complex_inv:complex->complex) (x:complex)) =
    (x:complex) [8] by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),5,7;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [COMPLEX_INV_0]),5,8;
qed
  by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "x = Cx(&0)")),2,4;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* And also field procedure.                                                 *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_FIELD =
  let prenex_conv =
    TOP_DEPTH_CONV BETA_CONV THENC
    PURE_REWRITE_CONV[FORALL_SIMP; EXISTS_SIMP; complex_div;
                      COMPLEX_INV_INV; COMPLEX_INV_MUL; GSYM REAL_POW_INV] THENC
    NNFC_CONV THENC DEPTH_BINOP_CONV `(/\)` CONDS_CELIM_CONV THENC
    PRENEX_CONV
  and setup_conv = NNF_CONV THENC WEAK_CNF_CONV THENC CONJ_CANON_CONV
  and is_inv =
    let inv_tm = `inv:complex->complex`
    and is_div = is_binop `(/):complex->complex->complex` in
    fun tm -> (is_div tm || (is_comb tm && rator tm = inv_tm)) &&
              not(is_complex_const(rand tm))
  and lemma_inv = MESON[COMPLEX_MUL_RINV]
    `!x. x = Cx(&0) \/ x * inv(x) = Cx(&1)`
  and dcases = MATCH_MP(TAUT `(p \/ q) /\ (r \/ s) ==> (p \/ r) \/ q /\ s`) in
  let cases_rule th1 th2 = dcases (CONJ th1 th2) in
  let BASIC_COMPLEX_FIELD tm =
    let is_freeinv t = is_inv t && free_in t tm in
    let itms = setify(map rand (find_terms is_freeinv tm)) in
    let dth = if itms = [] then TRUTH
              else end_itlist cases_rule (map (C SPEC lemma_inv) itms) in
    let tm' = mk_imp(concl dth,tm) in
    let th1 = setup_conv tm' in
    let ths = map COMPLEX_RING (conjuncts(rand(concl th1))) in
    let th2 = EQ_MP (SYM th1) (end_itlist CONJ ths) in
    MP (EQ_MP (SYM th1) (end_itlist CONJ ths)) dth in
  fun tm ->
    let th0 = prenex_conv tm in
    let tm0 = rand(concl th0) in
    let avs,bod = strip_forall tm0 in
    let th1 = setup_conv bod in
    let ths = map BASIC_COMPLEX_FIELD (conjuncts(rand(concl th1))) in
    EQ_MP (SYM th0) (GENL avs (EQ_MP (SYM th1) (end_itlist CONJ ths)));;

(* ------------------------------------------------------------------------- *)
(* Properties of inverses, divisions are now mostly automatic.               *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_POW_DIV = Miz3_inline.prove
 (`!x y n. (x / y) pow n = (x pow n) / (y pow n)`,
  ("@binding:Complex/complexnumbers.ml:882:4:COMPLEX_POW_DIV:0", {miz|!(x:complex) (y:complex) (n:num).
    (complex_pow:complex->num->complex)
    ((complex_div:complex->complex->complex) (x:complex) (y:complex))
    (n:num) =
    (complex_div:complex->complex->complex)
    ((complex_pow:complex->num->complex) (x:complex) (n:num))
    ((complex_pow:complex->num->complex) (y:complex) (n:num)) [1] by REWRITE_TAC [complex_div; COMPLEX_POW_MUL; COMPLEX_POW_INV];
|miz}));;

let COMPLEX_DIV_REFL = Miz3_inline.prove
 (`!x. ~(x = Cx(&0)) ==> (x / x = Cx(&1))`,
  ("@binding:Complex/complexnumbers.ml:886:4:COMPLEX_DIV_REFL:0", {miz|!(x:complex).
    ~((x:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
    ==> (complex_div:complex->complex->complex) (x:complex) (x:complex) =
        (Cx:real->complex) ((real_of_num:num->real)1) [1] by CONV_TAC COMPLEX_FIELD;
|miz}));;

let COMPLEX_EQ_MUL_LCANCEL = Miz3_inline.prove
 (`!x y z. (x * y = x * z) <=> (x = Cx(&0)) \/ (y = z)`,
  ("@binding:Complex/complexnumbers.ml:890:4:COMPLEX_EQ_MUL_LCANCEL:0", {miz|!(x:complex) (y:complex) (z:complex).
    ((complex_mul:complex->complex->complex) (x:complex) (y:complex) =
     (complex_mul:complex->complex->complex) (x:complex) (z:complex)) =
    ((x:complex) = (Cx:real->complex) ((real_of_num:num->real)0) \/
     (y:complex) = (z:complex)) [1] by CONV_TAC COMPLEX_FIELD;
|miz}));;

let COMPLEX_EQ_MUL_RCANCEL = Miz3_inline.prove
 (`!x y z. (x * z = y * z) <=> (x = y) \/ (z = Cx(&0))`,
  ("@binding:Complex/complexnumbers.ml:894:4:COMPLEX_EQ_MUL_RCANCEL:0", {miz|!(x:complex) (y:complex) (z:complex).
    ((complex_mul:complex->complex->complex) (x:complex) (z:complex) =
     (complex_mul:complex->complex->complex) (y:complex) (z:complex)) =
    ((x:complex) = (y:complex) \/
     (z:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) [1] by CONV_TAC COMPLEX_FIELD;
|miz}));;

let COMPLEX_MUL_RINV_UNIQ = Miz3_inline.prove
 (`!w z. w * z = Cx(&1) ==> inv w = z`,
  ("@binding:Complex/complexnumbers.ml:898:4:COMPLEX_MUL_RINV_UNIQ:0", {miz|!(w:complex) (z:complex).
    (complex_mul:complex->complex->complex) (w:complex) (z:complex) =
    (Cx:real->complex) ((real_of_num:num->real)1)
    ==> (complex_inv:complex->complex) (w:complex) = (z:complex) [1] by CONV_TAC COMPLEX_FIELD;
|miz}));;

let COMPLEX_MUL_LINV_UNIQ = Miz3_inline.prove
 (`!w z. w * z = Cx(&1) ==> inv z = w`,
  ("@binding:Complex/complexnumbers.ml:902:4:COMPLEX_MUL_LINV_UNIQ:0", {miz|!(w:complex) (z:complex).
    (complex_mul:complex->complex->complex) (w:complex) (z:complex) =
    (Cx:real->complex) ((real_of_num:num->real)1)
    ==> (complex_inv:complex->complex) (z:complex) = (w:complex) [1] by CONV_TAC COMPLEX_FIELD;
|miz}));;

let COMPLEX_DIV_LMUL = Miz3_inline.prove
 (`!w z. ~(z = Cx(&0)) ==> z * w / z = w`,
  ("@binding:Complex/complexnumbers.ml:906:4:COMPLEX_DIV_LMUL:0", {miz|!(w:complex) (z:complex).
    ~((z:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
    ==> (complex_mul:complex->complex->complex) (z:complex)
        ((complex_div:complex->complex->complex) (w:complex)
        (z:complex)) =
        (w:complex) [1] by CONV_TAC COMPLEX_FIELD;
|miz}));;

let COMPLEX_DIV_RMUL = Miz3_inline.prove
 (`!w z. ~(z = Cx(&0)) ==> w / z * z = w`,
  ("@binding:Complex/complexnumbers.ml:910:4:COMPLEX_DIV_RMUL:0", {miz|!(w:complex) (z:complex).
    ~((z:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
    ==> (complex_mul:complex->complex->complex)
        ((complex_div:complex->complex->complex) (w:complex)
        (z:complex))
        (z:complex) =
        (w:complex) [1] by CONV_TAC COMPLEX_FIELD;
|miz}));;

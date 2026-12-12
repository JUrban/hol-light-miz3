



(* ------------------------------------------------------------------ *)
(*   Theorems that construct and propagate equality and inequality    *)
(* ------------------------------------------------------------------ *)

(* ------------------------------------------------------------------ *)
(* Propagation of =EQUAL=  *)
(* ------------------------------------------------------------------ *)

unambiguous_interface();;
prioritize_num();;

let REAL_MUL_LTIMES = Miz3_inline.prove (`!x a b. (x*.a = x*.b) ==> (~(x=(&.0))) ==> (a =b)`,
   ("@binding:Jordan/real_ext.ml:16:4:REAL_MUL_LTIMES:0", {miz|forall x a b. x *. a = x *. b ==> ~(x = &.0) ==> a = b by MESON_TAC [REAL_EQ_MUL_LCANCEL];
|miz}));;

let REAL_MUL_RTIMES = Miz3_inline.prove (`!x a b. (a*.x = b*.x) ==> (~(x=(&.0))) ==> (a =b)`,
   ("@binding:Jordan/real_ext.ml:19:4:REAL_MUL_RTIMES:0", {miz|forall x a b. a *. x = b *. x ==> ~(x = &.0) ==> a = b by MESON_TAC [REAL_EQ_MUL_RCANCEL];
|miz}));;

let REAL_PROP_EQ_LMUL = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:22:4:REAL_PROP_EQ_LMUL:0" {miz|!(x:real) (a:real) (b:real).
    (real_mul:real->real->real) (x:real) (a:real) =
    (real_mul:real->real->real) (x:real) (b:real)
    ==> ~((x:real) = (real_of_num:num->real)0)
    ==> (a:real) = (b:real) [1] by ACCEPT_TAC (REAL_MUL_LTIMES);
|miz});;
let REAL_PROP_EQ_RMUL = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:23:4:REAL_PROP_EQ_RMUL:0" {miz|!(x:real) (a:real) (b:real).
    (real_mul:real->real->real) (a:real) (x:real) =
    (real_mul:real->real->real) (b:real) (x:real)
    ==> ~((x:real) = (real_of_num:num->real)0)
    ==> (a:real) = (b:real) [1] by ACCEPT_TAC (REAL_MUL_RTIMES);
|miz});;

let REAL_PROP_EQ_LMUL_' = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:25:4:REAL_PROP_EQ_LMUL_':0" {miz|!(x:real) (y:real) (z:real).
    ((real_mul:real->real->real) (x:real) (y:real) =
     (real_mul:real->real->real) (x:real) (z:real)) =
    ((x:real) = (real_of_num:num->real)0 \/ (y:real) = (z:real)) [1] by ACCEPT_TAC (REAL_EQ_MUL_LCANCEL);
|miz}) (* |- !x y z. (x * y = x * z) = (x = &0) \/ (y = z) *);;
let REAL_PROP_EQ_RMUL_' = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:26:4:REAL_PROP_EQ_RMUL_':0" {miz|!(x:real) (y:real) (z:real).
    ((real_mul:real->real->real) (x:real) (y:real) =
     (real_mul:real->real->real) (x:real) (z:real)) =
    ((x:real) = (real_of_num:num->real)0 \/ (y:real) = (z:real)) [1] by ACCEPT_TAC (REAL_EQ_MUL_LCANCEL);
|miz}) (* |- !x y z. (x * z = y * z) = (x = y) \/ (z = &0) *);;
(* see also minor variations REAL_LT_LMUL_EQ, REAL_LT_RMUL_EQ *)

let REAL_PROP_EQ_SQRT = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:29:4:REAL_PROP_EQ_SQRT:0" {miz|!(x:real) (y:real).
    ((sqrt:real->real) (x:real) = (sqrt:real->real) (y:real)) =
    (x:real) =
    (y:real) [1] by ACCEPT_TAC (SQRT_INJ);
|miz});; (* |- !x y. &0 <= x /\ &0 <= y ==> ((sqrt x = sqrt y) = x = y) *)

(* ------------------------------------------------------------------ *)
(* Construction of <=. *)
(* ------------------------------------------------------------------ *)
let REAL_MK_LE_SQUARE = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:34:4:REAL_MK_LE_SQUARE:0" {miz|!(x:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_pow:real->num->real) (x:real) 2) [1] by ACCEPT_TAC (REAL_LE_SQUARE_POW);
|miz}) ;; (*  |- !x. &0 <= x pow 2 *)

(* ------------------------------------------------------------------ *)
(* Propagation of <=. *)
(* ------------------------------------------------------------------ *)

let REAL_MUL_LTIMES_LE = Miz3_inline.prove (`!x a b. (x*.a <=. x*.b) ==> (&.0 < x) ==> (a <=. b)`,
   ("@binding:Jordan/real_ext.ml:40:4:REAL_MUL_LTIMES_LE:0", {miz|forall x a b. x *. a <=. x *. b ==> &.0 <. x ==> a <=. b by MESON_TAC [REAL_LE_LMUL_EQ];
|miz}));;
  (* virtually identical to REAL_LE_LCANCEL_IMP, REAL_LE_LMUL_EQ *)

let REAL_MUL_RTIMES_LE = Miz3_inline.prove (`!x a b. (a*.x <=. b*.x) ==> (&.0 < x) ==> (a <=. b)`,
   ("@binding:Jordan/real_ext.ml:44:4:REAL_MUL_RTIMES_LE:0", {miz|forall x a b. a *. x <=. b *. x ==> &.0 <. x ==> a <=. b by MESON_TAC [REAL_LE_RMUL_EQ];
|miz}));;
  (* virtually identical to REAL_LE_RCANCEL_IMP, REAL_LE_RMUL_EQ *)

let REAL_PROP_LE_LCANCEL = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:48:4:REAL_PROP_LE_LCANCEL:0" {miz|!(x:real) (a:real) (b:real).
    (real_le:real->real->bool)
    ((real_mul:real->real->real) (x:real) (a:real))
    ((real_mul:real->real->real) (x:real) (b:real))
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (real_le:real->real->bool) (a:real) (b:real) [1] by ACCEPT_TAC (REAL_MUL_LTIMES_LE);
|miz});;
let REAL_PROP_LE_RCANCEL = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:49:4:REAL_PROP_LE_RCANCEL:0" {miz|!(x:real) (a:real) (b:real).
    (real_le:real->real->bool)
    ((real_mul:real->real->real) (a:real) (x:real))
    ((real_mul:real->real->real) (b:real) (x:real))
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (real_le:real->real->bool) (a:real) (b:real) [1] by ACCEPT_TAC (REAL_MUL_RTIMES_LE);
|miz});;
let REAL_PROP_LE_LMUL = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:50:4:REAL_PROP_LE_LMUL:0" {miz|!(x:real) (y:real) (z:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_le:real->real->bool) (y:real) (z:real)
    ==> (real_le:real->real->bool)
        ((real_mul:real->real->real) (x:real) (y:real))
        ((real_mul:real->real->real) (x:real) (z:real)) [1] by ACCEPT_TAC (REAL_LE_LMUL);
|miz}) (* |- !x y z. &0 <= x /\ y <= z ==> x * y <= x * z *);;
let REAL_PROP_LE_RMUL = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:51:4:REAL_PROP_LE_RMUL:0" {miz|!(x:real) (y:real) (z:real).
    (real_le:real->real->bool) (x:real) (y:real) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0) (z:real)
    ==> (real_le:real->real->bool)
        ((real_mul:real->real->real) (x:real) (z:real))
        ((real_mul:real->real->real) (y:real) (z:real)) [1] by ACCEPT_TAC (REAL_LE_RMUL);
|miz}) (* |- !x y z. x <= y /\ &0 <= z ==> x * z <= y * z *);;
let REAL_PROP_LE_LRMUL = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:52:4:REAL_PROP_LE_LRMUL:0" {miz|!(w:real) (x:real) (y:real) (z:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (w:real) /\
    (real_le:real->real->bool) (w:real) (x:real) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real) /\
    (real_le:real->real->bool) (y:real) (z:real)
    ==> (real_le:real->real->bool)
        ((real_mul:real->real->real) (w:real) (y:real))
        ((real_mul:real->real->real) (x:real) (z:real)) [1] by ACCEPT_TAC (REAL_LE_MUL2);
|miz});; (* |- !w x y z. &0 <= w /\ w <= x /\ &0 <= y /\ y <= z ==> w * y <= x * z *)
let REAL_PROP_LE_POW = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:53:4:REAL_PROP_LE_POW:0" {miz|!(n:num) (x:real) (y:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_le:real->real->bool) (x:real) (y:real)
    ==> (real_le:real->real->bool)
        ((real_pow:real->num->real) (x:real) (n:num))
        ((real_pow:real->num->real) (y:real) (n:num)) [1] by ACCEPT_TAC (POW_LE);
|miz});; (* |- !n x y. &0 <= x /\ x <= y ==> x pow n <= y pow n *)
let REAL_PROP_LE_SQRT = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:54:4:REAL_PROP_LE_SQRT:0" {miz|!(x:real) (y:real).
    (real_le:real->real->bool) ((sqrt:real->real) (x:real))
    ((sqrt:real->real) (y:real)) =
    (real_le:real->real->bool) (x:real) (y:real) [1] by ACCEPT_TAC (SQRT_MONO_LE_EQ);
|miz});; (* |- !x y. &0 <= x /\ &0 <= y ==> (sqrt x <= sqrt y = x <= y) *)

(* ------------------------------------------------------------------ *)
(* Construction of LT *)
(* ------------------------------------------------------------------ *)

let REAL_MK_LT_SQUARE  = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:60:4:REAL_MK_LT_SQUARE:0" {miz|!(x:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_mul:real->real->real) (x:real) (x:real)) =
    ~((x:real) = (real_of_num:num->real)0) [1] by ACCEPT_TAC (REAL_LT_SQUARE);
|miz});; (* |- !x. &0 < x * x = ~(x = &0) *)

(* ------------------------------------------------------------------ *)
(* Propagation of LT *)
(* ------------------------------------------------------------------ *)

let REAL_PROP_LT_LCANCEL = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:66:4:REAL_PROP_LT_LCANCEL:0" {miz|!(x:real) (y:real) (z:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_lt:real->real->bool)
    ((real_mul:real->real->real) (x:real) (y:real))
    ((real_mul:real->real->real) (x:real) (z:real))
    ==> (real_lt:real->real->bool) (y:real) (z:real) [1] by ACCEPT_TAC (REAL_LT_LCANCEL_IMP);
|miz}) (* |- !x y z. &0 < x /\ x * y < x * z ==> y < z *);;
let REAL_PROP_LT_RCANCEL = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:67:4:REAL_PROP_LT_RCANCEL:0" {miz|!(x:real) (y:real) (z:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (z:real) /\
    (real_lt:real->real->bool)
    ((real_mul:real->real->real) (x:real) (z:real))
    ((real_mul:real->real->real) (y:real) (z:real))
    ==> (real_lt:real->real->bool) (x:real) (y:real) [1] by ACCEPT_TAC (REAL_LT_RCANCEL_IMP);
|miz}) (* |- !x y z. &0 < z /\ x * z < y * z ==> x < y *);;
let REAL_PROP_LT_LMUL = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:68:4:REAL_PROP_LT_LMUL:0" {miz|!(x:real) (y:real) (z:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_lt:real->real->bool) (y:real) (z:real)
    ==> (real_lt:real->real->bool)
        ((real_mul:real->real->real) (x:real) (y:real))
        ((real_mul:real->real->real) (x:real) (z:real)) [1] by ACCEPT_TAC (REAL_LT_LMUL);
|miz}) (* |- !x y z. &0 < x /\ y < z ==> x * y < x * z *);;
let REAL_PROP_LT_RMUL = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:69:4:REAL_PROP_LT_RMUL:0" {miz|!(x:real) (y:real) (z:real).
    (real_lt:real->real->bool) (x:real) (y:real) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (z:real)
    ==> (real_lt:real->real->bool)
        ((real_mul:real->real->real) (x:real) (z:real))
        ((real_mul:real->real->real) (y:real) (z:real)) [1] by ACCEPT_TAC (REAL_LT_RMUL);
|miz}) (* |- !x y z. x < y /\ &0 < z ==> x * z < y * z *);;
(* minor variation REAL_LT_LMUL_IMP, REAL_LT_RMUL_IMP *)

let REAL_PROP_LT_LRMUL= (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:72:4:REAL_PROP_LT_LRMUL:0" {miz|!(w:real) (x:real) (y:real) (z:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (w:real) /\
    (real_lt:real->real->bool) (w:real) (x:real) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real) /\
    (real_lt:real->real->bool) (y:real) (z:real)
    ==> (real_lt:real->real->bool)
        ((real_mul:real->real->real) (w:real) (y:real))
        ((real_mul:real->real->real) (x:real) (z:real)) [1] by ACCEPT_TAC (REAL_LT_MUL2);
|miz});; (* |- !w x y z. &0 <= w /\ w < x /\ &0 <= y /\ y < z ==> w * y < x * z *)
let REAL_PROP_LT_SQRT = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:73:4:REAL_PROP_LT_SQRT:0" {miz|!(x:real) (y:real).
    (real_lt:real->real->bool) ((sqrt:real->real) (x:real))
    ((sqrt:real->real) (y:real)) =
    (real_lt:real->real->bool) (x:real) (y:real) [1] by ACCEPT_TAC (SQRT_MONO_LT_EQ);
|miz});; (* |- !x y. &0 <= x /\ &0 <= y ==> (sqrt x < sqrt y = x < y) *)

(* ------------------------------------------------------------------ *)
(* Constructors of Non-negative *)
(* ------------------------------------------------------------------ *)

let REAL_MK_NN_SQUARE = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:79:4:REAL_MK_NN_SQUARE:0" {miz|!(x:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_mul:real->real->real) (x:real) (x:real)) [1] by ACCEPT_TAC (REAL_LE_SQUARE);
|miz});; (* |- !x. &0 <= x * x *)
let REAL_MK_NN_ABS = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:80:4:REAL_MK_NN_ABS:0" {miz|!(x:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_abs:real->real) (x:real)) [1] by ACCEPT_TAC (ABS_POS);
|miz});; (* |- !x. &0 <= abs x *)

(* ------------------------------------------------------------------ *)
(* Propagation of Non-negative *)
(* ------------------------------------------------------------------ *)

let REAL_PROP_NN_POS = Miz3_inline.prove(`! x y. x<. y ==> x <= y`,("@binding:Jordan/real_ext.ml:86:4:REAL_PROP_NN_POS:0", {miz|forall x y. x <. y ==> x <=. y by MESON_TAC [REAL_LT_LE];
|miz}));;
let REAL_PROP_NN_ADD2 = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:87:4:REAL_PROP_NN_ADD2:0" {miz|!(x:real) (y:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real)
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_add:real->real->real) (x:real) (y:real)) [1] by ACCEPT_TAC (REAL_LE_ADD);
|miz}) (* |- !x y. &0 <= x /\ &0 <= y ==> &0 <= x + y *);;
let REAL_PROP_NN_DOUBLE = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:88:4:REAL_PROP_NN_DOUBLE:0" {miz|!(x:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_add:real->real->real) (x:real) (x:real)) =
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) [1] by ACCEPT_TAC (REAL_LE_DOUBLE);
|miz}) (* |- !x. &0 <= x + x <=> &0 <= x *);;
let REAL_PROP_NN_RCANCEL= Miz3_inline.prove(`!x y. &.0 <. x /\ (&.0) <=. y*.x ==> ((&.0) <=. y)`,
  ("@binding:Jordan/real_ext.ml:89:4:REAL_PROP_NN_RCANCEL:0", {miz|forall x y. &.0 <. x /\ &.0 <=. y *. x ==> &.0 <=. y by MESON_TAC [REAL_PROP_LE_RCANCEL; REAL_MUL_LZERO];
|miz}));;
let REAL_PROP_NN_LCANCEL= Miz3_inline.prove(`!x y. &.0 <. x /\ (&.0) <=. x*.y ==> ((&.0) <=. y)`,
  ("@binding:Jordan/real_ext.ml:91:4:REAL_PROP_NN_LCANCEL:0", {miz|forall x y. &.0 <. x /\ &.0 <=. x *. y ==> &.0 <=. y by MESON_TAC [REAL_PROP_LE_LCANCEL; REAL_MUL_RZERO];
|miz}));;
let REAL_PROP_NN_MUL2 = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:93:4:REAL_PROP_NN_MUL2:0" {miz|!(x:real) (y:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real)
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_mul:real->real->real) (x:real) (y:real)) [1] by ACCEPT_TAC (REAL_LE_MUL);
|miz}) (* |- !x y. &0 <= x /\ &0 <= y ==> &0 <= x * y *);;
let REAL_PROP_NN_POW = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:94:4:REAL_PROP_NN_POW:0" {miz|!(x:real) (n:num).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_pow:real->num->real) (x:real) (n:num)) [1] by ACCEPT_TAC (REAL_POW_LE);
|miz}) (* |- !x n. &0 <= x ==> &0 <= x pow n *);;
let REAL_PROP_NN_SQUARE = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:95:4:REAL_PROP_NN_SQUARE:0" {miz|!(x:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_pow:real->num->real) (x:real) 2) [1] by ACCEPT_TAC (REAL_LE_POW_2);
|miz});; (* |- !x. &0 <= x pow 2 *)
let REAL_PROP_NN_SQRT = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:96:4:REAL_PROP_NN_SQRT:0" {miz|!(x:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((sqrt:real->real) (x:real)) [1] by ACCEPT_TAC (SQRT_POS_LE);
|miz});; (* |- !x. &0 <= x ==> &0 <= sqrt x *)
let REAL_PROP_NN_INV = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:97:4:REAL_PROP_NN_INV:0" {miz|!(x:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_inv:real->real) (x:real)) =
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) [1] by ACCEPT_TAC (REAL_LE_INV_EQ);
|miz}) (* |- !x. &0 <= inv x = &0 <= x *);;
let REAL_PROP_NN_SIN = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:98:4:REAL_PROP_NN_SIN:0" {miz|!(x:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_le:real->real->bool) (x:real) (pi:real)
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((sin:real->real) (x:real)) [1] by ACCEPT_TAC (SIN_POS_PI_LE);
|miz});; (* |- !x. &0 <= x /\ x <= pi ==> &0 <= sin x *)
let REAL_PROP_NN_ATN = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:99:4:REAL_PROP_NN_ATN:0" {miz|parameter x be real;
(real_le:real->real->bool) ((real_of_num:num->real)0)
((atn:real->real) (x:real)) =
(real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) [1] by ACCEPT_TAC (ATN_POS_LE);
|miz});; (* |- &0 <= atn x = &0 <= x *)


(* ------------------------------------------------------------------ *)
(* Constructor of POS *)
(* ------------------------------------------------------------------ *)

let REAL_MK_POS_ABS = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:106:4:REAL_MK_POS_ABS:0" {miz|!(x:real).
    ~((x:real) = (real_of_num:num->real)0) =
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_abs:real->real) (x:real)) [1] by ACCEPT_TAC (REAL_ABS_NZ);
|miz}) (* |- !x. ~(x = &0) = &0 < abs x *);;
let REAL_MK_POS_EXP = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:107:4:REAL_MK_POS_EXP:0" {miz|!(x:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((exp:real->real) (x:real)) [1] by ACCEPT_TAC (REAL_EXP_POS_LT);
|miz});; (* |- !x. &0 < exp x *)
let REAL_MK_POS_LN = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:108:4:REAL_MK_POS_LN:0" {miz|!(x:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)1) (x:real)
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((ln:real->real) (x:real)) [1] by ACCEPT_TAC (LN_POS_LT);
|miz});; (* |- !x. &1 < x ==> &0 < ln x *)
let REAL_MK_POS_PI = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:109:4:REAL_MK_POS_PI:0" {miz|(real_lt:real->real->bool) ((real_of_num:num->real)0) (pi:real) [1] by ACCEPT_TAC (PI_POS);
|miz});; (* |- &0 < pi *)


(* ------------------------------------------------------------------ *)
(* Propagation of POS *)
(* ------------------------------------------------------------------ *)

let REAL_PROP_POS_ADD2 = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:116:4:REAL_PROP_POS_ADD2:0" {miz|!(x:real) (y:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real)
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_add:real->real->real) (x:real) (y:real)) [1] by ACCEPT_TAC (REAL_LT_ADD);
|miz}) (* |- !x y. &0 < x /\ &0 < y ==> &0 < x + y *);;
let REAL_PROP_POS_LADD = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:117:4:REAL_PROP_POS_LADD:0" {miz|!(x:real) (y:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real)
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_add:real->real->real) (x:real) (y:real)) [1] by ACCEPT_TAC (REAL_LET_ADD);
|miz}) (* |- !x y. &0 <= x /\ &0 < y ==> &0 < x + y *);;
let REAL_PROP_POS_RADD = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:118:4:REAL_PROP_POS_RADD:0" {miz|!(x:real) (y:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real)
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_add:real->real->real) (x:real) (y:real)) [1] by ACCEPT_TAC (REAL_LTE_ADD);
|miz}) (* |- !x y. &0 < x /\ &0 <= y ==> &0 < x + y *);;
let REAL_PROP_POS_LMUL = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:119:4:REAL_PROP_POS_LMUL:0" {miz|!(x:real) (y:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_mul:real->real->real) (x:real) (y:real)) =
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) [1] by ACCEPT_TAC (REAL_LT_LMUL_0);
|miz});; (* |- !x y. &0 < x ==> (&0 < x * y = &0 < y) *)
let REAL_PROP_POS_RMUL = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:120:4:REAL_PROP_POS_RMUL:0" {miz|!(x:real) (y:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real)
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_mul:real->real->real) (x:real) (y:real)) =
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) [1] by ACCEPT_TAC (REAL_LT_RMUL_0);
|miz});; (* |- !x y. &0 < y ==> (&0 < x * y = &0 < x) *)
let REAL_PROP_POS_MUL2 = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:121:4:REAL_PROP_POS_MUL2:0" {miz|!(x:real) (y:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real)
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_mul:real->real->real) (x:real) (y:real)) [1] by ACCEPT_TAC (REAL_LT_MUL);
|miz}) (* |- !x y. &0 < x /\ &0 < y ==> &0 < x * y *);;
let REAL_PROP_POS_SQRT = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:122:4:REAL_PROP_POS_SQRT:0" {miz|!(x:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((sqrt:real->real) (x:real)) [1] by ACCEPT_TAC (SQRT_POS_LT);
|miz});; (* |- !x. &0 < x ==> &0 < sqrt x *)
let REAL_PROP_POS_POW =  (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:123:4:REAL_PROP_POS_POW:0" {miz|!(x:real) (n:num).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_pow:real->num->real) (x:real) (n:num)) [1] by ACCEPT_TAC (REAL_POW_LT);
|miz}) (*  |- !x n. &0 < x ==> &0 < x pow n *);;
let REAL_PROP_POS_INV = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:124:4:REAL_PROP_POS_INV:0" {miz|!(x:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_inv:real->real) (x:real)) [1] by ACCEPT_TAC (REAL_LT_INV);
|miz}) (* |- !x. &0 < x ==> &0 < inv x *);;
let REAL_PROP_POS_SIN = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:125:4:REAL_PROP_POS_SIN:0" {miz|!(x:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_lt:real->real->bool) (x:real) (pi:real)
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((sin:real->real) (x:real)) [1] by ACCEPT_TAC (SIN_POS_PI);
|miz});; (*  |- !x. &0 < x /\ x < pi ==> &0 < sin x *)
let REAL_PROP_POS_TAN = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:126:4:REAL_PROP_POS_TAN:0" {miz|!(x:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_lt:real->real->bool) (x:real)
    ((real_div:real->real->real) (pi:real) ((real_of_num:num->real)2))
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((tan:real->real) (x:real)) [1] by ACCEPT_TAC (TAN_POS_PI2);
|miz});; (* |- !x. &0 < x /\ x < pi / &2 ==> &0 < tan x *)
let REAL_PROP_POS_ATN = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:127:4:REAL_PROP_POS_ATN:0" {miz|parameter x be real;
(real_lt:real->real->bool) ((real_of_num:num->real)0)
((atn:real->real) (x:real)) =
(real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) [1] by ACCEPT_TAC (ATN_POS_LT);
|miz});; (* |- &0 < atn x = &0 < x *)

(* ------------------------------------------------------------------ *)
(* Construction of NZ *)
(* ------------------------------------------------------------------ *)

(* renamed from REAL_MK_NZ_OF_POS *)
let REAL_MK_NZ_POS = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:134:4:REAL_MK_NZ_POS:0" {miz|!(x:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> ~((x:real) = (real_of_num:num->real)0) [1] by ACCEPT_TAC (REAL_LT_IMP_NZ);
|miz}) (* |- !x. &0 < x ==> ~(x = &0) *);;
let REAL_MK_NZ_EXP = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:135:4:REAL_MK_NZ_EXP:0" {miz|!(x:real). ~((exp:real->real) (x:real) = (real_of_num:num->real)0) [1] by ACCEPT_TAC (REAL_EXP_NZ);
|miz});; (*  |- !x. ~(exp x = &0) *)

(* ------------------------------------------------------------------ *)
(* Propagation of NZ *)
(* ------------------------------------------------------------------ *)

(* renamed from REAL_ABS_NZ, moved from float.ml *)
let REAL_PROP_NZ_ABS =  Miz3_inline.prove(`!x. (~(x = (&.0))) ==> (~(abs(x) = (&.0)))`,
    ("@binding:Jordan/real_ext.ml:142:4:REAL_PROP_NZ_ABS:0", {miz|forall x. ~(x = &.0) ==> ~(||. x = &.0) by REWRITE_TAC [ABS_ZERO];
|miz}));;
let REAL_PROP_NZ_POW = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:144:4:REAL_PROP_NZ_POW:0" {miz|!(x:real) (n:num).
    ~((x:real) = (real_of_num:num->real)0)
    ==> ~((real_pow:real->num->real) (x:real) (n:num) =
          (real_of_num:num->real)0) [1] by ACCEPT_TAC (REAL_POW_NZ);
|miz}) (*  |- !x n. ~(x = &0) ==> ~(x pow n = &0) *);;
let REAL_PROP_NZ_INV = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:145:4:REAL_PROP_NZ_INV:0" {miz|!(x:real).
    ~((x:real) = (real_of_num:num->real)0)
    ==> ~((real_inv:real->real) (x:real) = (real_of_num:num->real)0) [1] by ACCEPT_TAC (REAL_INV_NZ);
|miz});; (* |- !x. ~(x = &0) ==> ~(inv x = &0) *)


(* ------------------------------------------------------------------ *)
(* Propagation of ZERO *)
(* ------------------------------------------------------------------ *)

let REAL_PROP_ZERO_ABS = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:152:4:REAL_PROP_ZERO_ABS:0" {miz|!(x:real).
    ((real_abs:real->real) (x:real) = (real_of_num:num->real)0) =
    (x:real) =
    (real_of_num:num->real)0 [1] by ACCEPT_TAC (REAL_ABS_ZERO);
|miz}) (* |- !x. (abs x = &0) = x = &0); *);;
let REAL_PROP_ZERO_NEG = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:153:4:REAL_PROP_ZERO_NEG:0" {miz|!(x:real).
    ((real_neg:real->real) (x:real) = (real_of_num:num->real)0) =
    (x:real) =
    (real_of_num:num->real)0 [1] by ACCEPT_TAC (REAL_NEG_EQ_0);
|miz}) ;; (*  |- !x. (--x = &0) = x = &0 *)
let REAL_PROP_ZERO_INV = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:154:4:REAL_PROP_ZERO_INV:0" {miz|!(x:real).
    ((real_inv:real->real) (x:real) = (real_of_num:num->real)0) =
    (x:real) =
    (real_of_num:num->real)0 [1] by ACCEPT_TAC (REAL_INV_EQ_0);
|miz}) (* |- !x. (inv x = &0) = x = &0 *);;
let REAL_PROP_ZERO_NEG = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:155:4:REAL_PROP_ZERO_NEG:0" {miz|!(x:real).
    ((real_neg:real->real) (x:real) = (real_of_num:num->real)0) =
    (x:real) =
    (real_of_num:num->real)0 [1] by ACCEPT_TAC (REAL_NEG_EQ0);
|miz});; (* |- !x. (--x = &0) = x = &0 *)
let REAL_PROP_ZERO_SUMSQ = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:156:4:REAL_PROP_ZERO_SUMSQ:0" {miz|!(x:real) (y:real).
    ((real_add:real->real->real)
     ((real_mul:real->real->real) (x:real) (x:real))
     ((real_mul:real->real->real) (y:real) (y:real)) =
     (real_of_num:num->real)0) =
    ((x:real) = (real_of_num:num->real)0 /\
     (y:real) = (real_of_num:num->real)0) [1] by ACCEPT_TAC (REAL_SUMSQ);
|miz});; (* |- !x y. (x * x + y * y = &0) = (x = &0) /\ (y = &0) *)
let REAL_PROP_ZERO_POW = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:157:4:REAL_PROP_ZERO_POW:0" {miz|!(x:real) (n:num).
    ((real_pow:real->num->real) (x:real) (n:num) =
     (real_of_num:num->real)0) =
    ((x:real) = (real_of_num:num->real)0 /\ ~((n:num) = 0)) [1] by ACCEPT_TAC (REAL_POW_EQ_0);
|miz});; (* |- !x n. (x pow n = &0) = (x = &0) /\ ~(n = 0) *)
let REAL_PROP_ZERO_SQRT = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:158:4:REAL_PROP_ZERO_SQRT:0" {miz|!(x:real).
    ((sqrt:real->real) (x:real) = (real_of_num:num->real)0) =
    (x:real) =
    (real_of_num:num->real)0 [1] by ACCEPT_TAC (SQRT_EQ_0);
|miz});; (* |- !x. &0 <= x ==> (x / sqrt x = sqrt x) *)

(* ------------------------------------------------------------------ *)
(* Special values of functions *)
(* ------------------------------------------------------------------ *)

let REAL_SV_LADD_0 = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:164:4:REAL_SV_LADD_0:0" {miz|!(x:real).
    (real_add:real->real->real) ((real_of_num:num->real)0) (x:real) =
    (x:real) [1] by ACCEPT_TAC (REAL_ADD_LID);
|miz}) (* |- !x. &0 + x = x); *);;
let REAL_SV_INV_0 = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:165:4:REAL_SV_INV_0:0" {miz|(real_inv:real->real) ((real_of_num:num->real)0) =
(real_of_num:num->real)0 [1] by ACCEPT_TAC (REAL_INV_0);
|miz}) (*  |- inv (&0) = &0 *);;
let REAL_SV_RMUL_0 = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:166:4:REAL_SV_RMUL_0:0" {miz|!(x:real).
    (real_mul:real->real->real) (x:real) ((real_of_num:num->real)0) =
    (real_of_num:num->real)0 [1] by ACCEPT_TAC (REAL_MUL_RZERO);
|miz}) (* |- !x. x * &0 = &0 *);;
let REAL_SV_LMUL_0 = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:167:4:REAL_SV_LMUL_0:0" {miz|!(x:real).
    (real_mul:real->real->real) ((real_of_num:num->real)0) (x:real) =
    (real_of_num:num->real)0 [1] by ACCEPT_TAC (REAL_MUL_LZERO);
|miz}) (* |- !x. &0 * x = &0 *);;
let REAL_SV_NEG_0 = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:168:4:REAL_SV_NEG_0:0" {miz|(real_neg:real->real) ((real_of_num:num->real)0) =
(real_of_num:num->real)0 [1] by ACCEPT_TAC (REAL_NEG_0);
|miz}) (*  |- -- &0 = &0 *);;
let REAL_SV_ABS_0 = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:169:4:REAL_SV_ABS_0:0" {miz|(real_abs:real->real) ((real_of_num:num->real)0) =
(real_of_num:num->real)0 [1] by ACCEPT_TAC (REAL_ABS_0);
|miz}) (* |- abs (&0) = &0 *);;
let REAL_SV_EXP_0 = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:170:4:REAL_SV_EXP_0:0" {miz|(exp:real->real) ((real_of_num:num->real)0) = (real_of_num:num->real)1 [1] by ACCEPT_TAC (REAL_EXP_0);
|miz});; (* |- exp (&0) = &1 *)
let REAL_SV_LN_1 = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:171:4:REAL_SV_LN_1:0" {miz|(ln:real->real) ((real_of_num:num->real)1) = (real_of_num:num->real)0 [1] by ACCEPT_TAC (LN_1);
|miz});; (* |- ln (&1) = &0 *)
let REAL_SV_SQRT_0 = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:172:4:REAL_SV_SQRT_0:0" {miz|(sqrt:real->real) ((real_of_num:num->real)0) = (real_of_num:num->real)0 [1] by ACCEPT_TAC (SQRT_0);
|miz});; (* |- sqrt (&0) = &0 *)
let REAL_SV_TAN_0 = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:173:4:REAL_SV_TAN_0:0" {miz|(tan:real->real) ((real_of_num:num->real)0) = (real_of_num:num->real)0 [1] by ACCEPT_TAC (TAN_0);
|miz});; (*  |- tan (&0) = &0 *)
let REAL_SV_TAN_PI = (Miz3_inline.theorem "@binding:Jordan/real_ext.ml:174:4:REAL_SV_TAN_PI:0" {miz|(tan:real->real) (pi:real) = (real_of_num:num->real)0 [1] by ACCEPT_TAC (TAN_PI);
|miz});; (* |- tan pi = &0 *)

(* ------------------------------------------------------------------ *)
(* A tactic that multiplies a real on the left *)
(* ------------------------------------------------------------------ *)

(**
#g `a:real = b:real`;;
#e (REAL_LMUL_TAC `c:real`);;
it : goalstack = 2 subgoals (2 total)
`~(c = &0)`

`c * a = c * b`

 0 [`~(c = &0)`]
#
**)
(* ------------------------------------------------------------------ *)



let REAL_LMUL_TAC t =
  let REAL_MUL_LTIMES =
        Miz3_inline.prove ((`!x a b.
        (((~(x=(&0)) ==> (x*a = x*b)) /\ ~(x=(&0))) ==>  (a = b))`),
                ("@binding:Jordan/real_ext.ml:197:8:__miz3_local_9626:0", {miz|forall x a b. (~(x = &.0) ==> x *. a = x *. b) /\ ~(x = &.0) ==> a = b by MESON_TAC [REAL_EQ_MUL_LCANCEL];
|miz})) in
   (MATCH_MP_TAC (SPEC t REAL_MUL_LTIMES))
   THEN CONJ_TAC
   THENL [DISCH_TAC; ALL_TAC];;

(* ------------------------------------------------------------------ *)
(* Right multiply by a real *)
(* ------------------------------------------------------------------ *)

let REAL_RMUL_TAC t =
  let REAL_MUL_RTIMES =
        Miz3_inline.prove (`!x a b.
                ((~(x=(&0))==>(a*x = b*x)) /\ ~(x=(&0))) ==>  (a = b)`,
                ("@binding:Jordan/real_ext.ml:210:8:__miz3_local_10088:0", {miz|forall x a b. (~(x = &.0) ==> a *. x = b *. x) /\ ~(x = &.0) ==> a = b by MESON_TAC [REAL_EQ_MUL_RCANCEL];
|miz})) in
   (MATCH_MP_TAC (SPEC t REAL_MUL_RTIMES))
   THEN CONJ_TAC
   THENL [DISCH_TAC; ALL_TAC];;


pop_priority();;

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* First the R = 0 case.                                                     *)
(* ------------------------------------------------------------------------- *)

let QUARTIC_1 = Miz3_inline.prove
 (`y pow 3 - b * y pow 2 + (a * c - &4 * d) * y -
   a pow 2 * d + &4 * b * d - c pow 2 = &0 /\
   R pow 2 = a pow 2 / &4 - b + y /\
   R = &0 /\
   s pow 2 = y pow 2 - &4 * d /\
   D pow 2 = &3 * a pow 2 / &4 - &2 * b + &2 * s /\
   x = --a / &4 + R / &2 + D / &2
   ==> x pow 4 + a * x pow 3 + b * x pow 2 + c * x + d = &0`,
  ("@binding:100/quartic.ml:7:4:QUARTIC_1:0", {miz|parameter y s R D a b c x d be real;
(real_add:real->real->real)
((real_sub:real->real->real) ((real_pow:real->num->real) (y:real) 3)
((real_mul:real->real->real) (b:real)
((real_pow:real->num->real) (y:real) 2)))
((real_add:real->real->real)
 ((real_sub:real->real->real)
  ((real_mul:real->real->real)
   ((real_sub:real->real->real)
    ((real_mul:real->real->real) (a:real) (c:real))
   ((real_mul:real->real->real) ((real_of_num:num->real)4) (d:real)))
  (y:real))
 ((real_mul:real->real->real) ((real_pow:real->num->real) (a:real) 2)
 (d:real)))
((real_sub:real->real->real)
 ((real_mul:real->real->real) ((real_of_num:num->real)4)
 ((real_mul:real->real->real) (b:real) (d:real)))
((real_pow:real->num->real) (c:real) 2))) =
(real_of_num:num->real)0 /\
(real_pow:real->num->real) (R:real) 2 =
(real_add:real->real->real)
((real_sub:real->real->real)
 ((real_div:real->real->real) ((real_pow:real->num->real) (a:real) 2)
 ((real_of_num:num->real)4))
(b:real))
(y:real) /\
(R:real) = (real_of_num:num->real)0 /\
(real_pow:real->num->real) (s:real) 2 =
(real_sub:real->real->real) ((real_pow:real->num->real) (y:real) 2)
((real_mul:real->real->real) ((real_of_num:num->real)4) (d:real)) /\
(real_pow:real->num->real) (D:real) 2 =
(real_add:real->real->real)
((real_sub:real->real->real)
 ((real_mul:real->real->real) ((real_of_num:num->real)3)
 ((real_div:real->real->real) ((real_pow:real->num->real) (a:real) 2)
 ((real_of_num:num->real)4)))
((real_mul:real->real->real) ((real_of_num:num->real)2) (b:real)))
((real_mul:real->real->real) ((real_of_num:num->real)2) (s:real)) /\
(x:real) =
(real_add:real->real->real)
((real_div:real->real->real) ((real_neg:real->real) (a:real))
((real_of_num:num->real)4))
((real_add:real->real->real)
 ((real_div:real->real->real) (R:real) ((real_of_num:num->real)2))
((real_div:real->real->real) (D:real) ((real_of_num:num->real)2)))
==> (real_add:real->real->real) ((real_pow:real->num->real) (x:real) 4)
    ((real_add:real->real->real)
     ((real_mul:real->real->real) (a:real)
     ((real_pow:real->num->real) (x:real) 3))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) (b:real)
     ((real_pow:real->num->real) (x:real) 2))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) (c:real) (x:real))
    (d:real)))) =
    (real_of_num:num->real)0 [1] by CONV_TAC REAL_RING;
|miz}));;

let QUARTIC_2 = Miz3_inline.prove
 (`y pow 3 - b * y pow 2 + (a * c - &4 * d) * y -
   a pow 2 * d + &4 * b * d - c pow 2 = &0 /\
   R pow 2 = a pow 2 / &4 - b + y /\
   R = &0 /\
   s pow 2 = y pow 2 - &4 * d /\
   D pow 2 = &3 * a pow 2 / &4 - &2 * b + &2 * s /\
   x = --a / &4 + R / &2 - D / &2
   ==> x pow 4 + a * x pow 3 + b * x pow 2 + c * x + d = &0`,
  ("@binding:100/quartic.ml:18:4:QUARTIC_2:0", {miz|parameter y s R D a b c x d be real;
(real_add:real->real->real)
((real_sub:real->real->real) ((real_pow:real->num->real) (y:real) 3)
((real_mul:real->real->real) (b:real)
((real_pow:real->num->real) (y:real) 2)))
((real_add:real->real->real)
 ((real_sub:real->real->real)
  ((real_mul:real->real->real)
   ((real_sub:real->real->real)
    ((real_mul:real->real->real) (a:real) (c:real))
   ((real_mul:real->real->real) ((real_of_num:num->real)4) (d:real)))
  (y:real))
 ((real_mul:real->real->real) ((real_pow:real->num->real) (a:real) 2)
 (d:real)))
((real_sub:real->real->real)
 ((real_mul:real->real->real) ((real_of_num:num->real)4)
 ((real_mul:real->real->real) (b:real) (d:real)))
((real_pow:real->num->real) (c:real) 2))) =
(real_of_num:num->real)0 /\
(real_pow:real->num->real) (R:real) 2 =
(real_add:real->real->real)
((real_sub:real->real->real)
 ((real_div:real->real->real) ((real_pow:real->num->real) (a:real) 2)
 ((real_of_num:num->real)4))
(b:real))
(y:real) /\
(R:real) = (real_of_num:num->real)0 /\
(real_pow:real->num->real) (s:real) 2 =
(real_sub:real->real->real) ((real_pow:real->num->real) (y:real) 2)
((real_mul:real->real->real) ((real_of_num:num->real)4) (d:real)) /\
(real_pow:real->num->real) (D:real) 2 =
(real_add:real->real->real)
((real_sub:real->real->real)
 ((real_mul:real->real->real) ((real_of_num:num->real)3)
 ((real_div:real->real->real) ((real_pow:real->num->real) (a:real) 2)
 ((real_of_num:num->real)4)))
((real_mul:real->real->real) ((real_of_num:num->real)2) (b:real)))
((real_mul:real->real->real) ((real_of_num:num->real)2) (s:real)) /\
(x:real) =
(real_add:real->real->real)
((real_div:real->real->real) ((real_neg:real->real) (a:real))
((real_of_num:num->real)4))
((real_sub:real->real->real)
 ((real_div:real->real->real) (R:real) ((real_of_num:num->real)2))
((real_div:real->real->real) (D:real) ((real_of_num:num->real)2)))
==> (real_add:real->real->real) ((real_pow:real->num->real) (x:real) 4)
    ((real_add:real->real->real)
     ((real_mul:real->real->real) (a:real)
     ((real_pow:real->num->real) (x:real) 3))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) (b:real)
     ((real_pow:real->num->real) (x:real) 2))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) (c:real) (x:real))
    (d:real)))) =
    (real_of_num:num->real)0 [1] by CONV_TAC REAL_RING;
|miz}));;

let QUARTIC_3 = Miz3_inline.prove
 (`y pow 3 - b * y pow 2 + (a * c - &4 * d) * y -
   a pow 2 * d + &4 * b * d - c pow 2 = &0 /\
   R pow 2 = a pow 2 / &4 - b + y /\
   R = &0 /\
   s pow 2 = y pow 2 - &4 * d /\
   E pow 2 = &3 * a pow 2 / &4 - &2 * b - &2 * s /\
   x = --a / &4 - R / &2 + E / &2
   ==> x pow 4 + a * x pow 3 + b * x pow 2 + c * x + d = &0`,
  ("@binding:100/quartic.ml:29:4:QUARTIC_3:0", {miz|parameter y s R E a b c x d be real;
(real_add:real->real->real)
((real_sub:real->real->real) ((real_pow:real->num->real) (y:real) 3)
((real_mul:real->real->real) (b:real)
((real_pow:real->num->real) (y:real) 2)))
((real_add:real->real->real)
 ((real_sub:real->real->real)
  ((real_mul:real->real->real)
   ((real_sub:real->real->real)
    ((real_mul:real->real->real) (a:real) (c:real))
   ((real_mul:real->real->real) ((real_of_num:num->real)4) (d:real)))
  (y:real))
 ((real_mul:real->real->real) ((real_pow:real->num->real) (a:real) 2)
 (d:real)))
((real_sub:real->real->real)
 ((real_mul:real->real->real) ((real_of_num:num->real)4)
 ((real_mul:real->real->real) (b:real) (d:real)))
((real_pow:real->num->real) (c:real) 2))) =
(real_of_num:num->real)0 /\
(real_pow:real->num->real) (R:real) 2 =
(real_add:real->real->real)
((real_sub:real->real->real)
 ((real_div:real->real->real) ((real_pow:real->num->real) (a:real) 2)
 ((real_of_num:num->real)4))
(b:real))
(y:real) /\
(R:real) = (real_of_num:num->real)0 /\
(real_pow:real->num->real) (s:real) 2 =
(real_sub:real->real->real) ((real_pow:real->num->real) (y:real) 2)
((real_mul:real->real->real) ((real_of_num:num->real)4) (d:real)) /\
(real_pow:real->num->real) (E:real) 2 =
(real_sub:real->real->real)
((real_sub:real->real->real)
 ((real_mul:real->real->real) ((real_of_num:num->real)3)
 ((real_div:real->real->real) ((real_pow:real->num->real) (a:real) 2)
 ((real_of_num:num->real)4)))
((real_mul:real->real->real) ((real_of_num:num->real)2) (b:real)))
((real_mul:real->real->real) ((real_of_num:num->real)2) (s:real)) /\
(x:real) =
(real_add:real->real->real)
((real_sub:real->real->real)
 ((real_div:real->real->real) ((real_neg:real->real) (a:real))
 ((real_of_num:num->real)4))
((real_div:real->real->real) (R:real) ((real_of_num:num->real)2)))
((real_div:real->real->real) (E:real) ((real_of_num:num->real)2))
==> (real_add:real->real->real) ((real_pow:real->num->real) (x:real) 4)
    ((real_add:real->real->real)
     ((real_mul:real->real->real) (a:real)
     ((real_pow:real->num->real) (x:real) 3))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) (b:real)
     ((real_pow:real->num->real) (x:real) 2))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) (c:real) (x:real))
    (d:real)))) =
    (real_of_num:num->real)0 [1] by CONV_TAC REAL_RING;
|miz}));;

let QUARTIC_4 = Miz3_inline.prove
 (`y pow 3 - b * y pow 2 + (a * c - &4 * d) * y -
   a pow 2 * d + &4 * b * d - c pow 2 = &0 /\
   R pow 2 = a pow 2 / &4 - b + y /\
   R = &0 /\
   s pow 2 = y pow 2 - &4 * d /\
   E pow 2 = &3 * a pow 2 / &4 - &2 * b - &2 * s /\
   x = --a / &4 - R / &2 - E / &2
   ==> x pow 4 + a * x pow 3 + b * x pow 2 + c * x + d = &0`,
  ("@binding:100/quartic.ml:40:4:QUARTIC_4:0", {miz|parameter y s R E a b c x d be real;
(real_add:real->real->real)
((real_sub:real->real->real) ((real_pow:real->num->real) (y:real) 3)
((real_mul:real->real->real) (b:real)
((real_pow:real->num->real) (y:real) 2)))
((real_add:real->real->real)
 ((real_sub:real->real->real)
  ((real_mul:real->real->real)
   ((real_sub:real->real->real)
    ((real_mul:real->real->real) (a:real) (c:real))
   ((real_mul:real->real->real) ((real_of_num:num->real)4) (d:real)))
  (y:real))
 ((real_mul:real->real->real) ((real_pow:real->num->real) (a:real) 2)
 (d:real)))
((real_sub:real->real->real)
 ((real_mul:real->real->real) ((real_of_num:num->real)4)
 ((real_mul:real->real->real) (b:real) (d:real)))
((real_pow:real->num->real) (c:real) 2))) =
(real_of_num:num->real)0 /\
(real_pow:real->num->real) (R:real) 2 =
(real_add:real->real->real)
((real_sub:real->real->real)
 ((real_div:real->real->real) ((real_pow:real->num->real) (a:real) 2)
 ((real_of_num:num->real)4))
(b:real))
(y:real) /\
(R:real) = (real_of_num:num->real)0 /\
(real_pow:real->num->real) (s:real) 2 =
(real_sub:real->real->real) ((real_pow:real->num->real) (y:real) 2)
((real_mul:real->real->real) ((real_of_num:num->real)4) (d:real)) /\
(real_pow:real->num->real) (E:real) 2 =
(real_sub:real->real->real)
((real_sub:real->real->real)
 ((real_mul:real->real->real) ((real_of_num:num->real)3)
 ((real_div:real->real->real) ((real_pow:real->num->real) (a:real) 2)
 ((real_of_num:num->real)4)))
((real_mul:real->real->real) ((real_of_num:num->real)2) (b:real)))
((real_mul:real->real->real) ((real_of_num:num->real)2) (s:real)) /\
(x:real) =
(real_sub:real->real->real)
((real_sub:real->real->real)
 ((real_div:real->real->real) ((real_neg:real->real) (a:real))
 ((real_of_num:num->real)4))
((real_div:real->real->real) (R:real) ((real_of_num:num->real)2)))
((real_div:real->real->real) (E:real) ((real_of_num:num->real)2))
==> (real_add:real->real->real) ((real_pow:real->num->real) (x:real) 4)
    ((real_add:real->real->real)
     ((real_mul:real->real->real) (a:real)
     ((real_pow:real->num->real) (x:real) 3))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) (b:real)
     ((real_pow:real->num->real) (x:real) 2))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) (c:real) (x:real))
    (d:real)))) =
    (real_of_num:num->real)0 [1] by CONV_TAC REAL_RING;
|miz}));;


(* ------------------------------------------------------------------------- *)
(* The R nonzero case.                                                       *)
(* ------------------------------------------------------------------------- *)

let QUARTIC_1' = Miz3_inline.prove
 (`y pow 3 - b * y pow 2 + (a * c - &4 * d) * y -
   a pow 2 * d + &4 * b * d - c pow 2 = &0 /\
   R pow 2 = a pow 2 / &4 - b + y /\
   ~(R = &0) /\
   D pow 2 = &3 * a pow 2 / &4 - R pow 2 - &2 * b +
             (&4 * a * b - &8 * c - a pow 3) / (&4 * R) /\
   x = --a / &4 + R / &2 + D / &2
   ==> x pow 4 + a * x pow 3 + b * x pow 2 + c * x + d = &0`,
  ("@binding:100/quartic.ml:56:4:QUARTIC_1':0", {miz|parameter y R D a b c x d be real;
(real_add:real->real->real)
((real_sub:real->real->real) ((real_pow:real->num->real) (y:real) 3)
((real_mul:real->real->real) (b:real)
((real_pow:real->num->real) (y:real) 2)))
((real_add:real->real->real)
 ((real_sub:real->real->real)
  ((real_mul:real->real->real)
   ((real_sub:real->real->real)
    ((real_mul:real->real->real) (a:real) (c:real))
   ((real_mul:real->real->real) ((real_of_num:num->real)4) (d:real)))
  (y:real))
 ((real_mul:real->real->real) ((real_pow:real->num->real) (a:real) 2)
 (d:real)))
((real_sub:real->real->real)
 ((real_mul:real->real->real) ((real_of_num:num->real)4)
 ((real_mul:real->real->real) (b:real) (d:real)))
((real_pow:real->num->real) (c:real) 2))) =
(real_of_num:num->real)0 /\
(real_pow:real->num->real) (R:real) 2 =
(real_add:real->real->real)
((real_sub:real->real->real)
 ((real_div:real->real->real) ((real_pow:real->num->real) (a:real) 2)
 ((real_of_num:num->real)4))
(b:real))
(y:real) /\
~((R:real) = (real_of_num:num->real)0) /\
(real_pow:real->num->real) (D:real) 2 =
(real_add:real->real->real)
((real_sub:real->real->real)
 ((real_sub:real->real->real)
  ((real_mul:real->real->real) ((real_of_num:num->real)3)
  ((real_div:real->real->real) ((real_pow:real->num->real) (a:real) 2)
  ((real_of_num:num->real)4)))
 ((real_pow:real->num->real) (R:real) 2))
((real_mul:real->real->real) ((real_of_num:num->real)2) (b:real)))
((real_div:real->real->real)
 ((real_sub:real->real->real)
  ((real_sub:real->real->real)
   ((real_mul:real->real->real) ((real_of_num:num->real)4)
   ((real_mul:real->real->real) (a:real) (b:real)))
  ((real_mul:real->real->real) ((real_of_num:num->real)8) (c:real)))
 ((real_pow:real->num->real) (a:real) 3))
((real_mul:real->real->real) ((real_of_num:num->real)4) (R:real))) /\
(x:real) =
(real_add:real->real->real)
((real_div:real->real->real) ((real_neg:real->real) (a:real))
((real_of_num:num->real)4))
((real_add:real->real->real)
 ((real_div:real->real->real) (R:real) ((real_of_num:num->real)2))
((real_div:real->real->real) (D:real) ((real_of_num:num->real)2)))
==> (real_add:real->real->real) ((real_pow:real->num->real) (x:real) 4)
    ((real_add:real->real->real)
     ((real_mul:real->real->real) (a:real)
     ((real_pow:real->num->real) (x:real) 3))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) (b:real)
     ((real_pow:real->num->real) (x:real) 2))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) (c:real) (x:real))
    (d:real)))) =
    (real_of_num:num->real)0 [1] by CONV_TAC REAL_FIELD;
|miz}));;

let QUARTIC_2' = Miz3_inline.prove
 (`y pow 3 - b * y pow 2 + (a * c - &4 * d) * y -
   a pow 2 * d + &4 * b * d - c pow 2 = &0 /\
   R pow 2 = a pow 2 / &4 - b + y /\
   ~(R = &0) /\
   D pow 2 = &3 * a pow 2 / &4 - R pow 2 - &2 * b +
             (&4 * a * b - &8 * c - a pow 3) / (&4 * R) /\
   x = --a / &4 + R / &2 - D / &2
   ==> x pow 4 + a * x pow 3 + b * x pow 2 + c * x + d = &0`,
  ("@binding:100/quartic.ml:67:4:QUARTIC_2':0", {miz|parameter y R D a b c x d be real;
(real_add:real->real->real)
((real_sub:real->real->real) ((real_pow:real->num->real) (y:real) 3)
((real_mul:real->real->real) (b:real)
((real_pow:real->num->real) (y:real) 2)))
((real_add:real->real->real)
 ((real_sub:real->real->real)
  ((real_mul:real->real->real)
   ((real_sub:real->real->real)
    ((real_mul:real->real->real) (a:real) (c:real))
   ((real_mul:real->real->real) ((real_of_num:num->real)4) (d:real)))
  (y:real))
 ((real_mul:real->real->real) ((real_pow:real->num->real) (a:real) 2)
 (d:real)))
((real_sub:real->real->real)
 ((real_mul:real->real->real) ((real_of_num:num->real)4)
 ((real_mul:real->real->real) (b:real) (d:real)))
((real_pow:real->num->real) (c:real) 2))) =
(real_of_num:num->real)0 /\
(real_pow:real->num->real) (R:real) 2 =
(real_add:real->real->real)
((real_sub:real->real->real)
 ((real_div:real->real->real) ((real_pow:real->num->real) (a:real) 2)
 ((real_of_num:num->real)4))
(b:real))
(y:real) /\
~((R:real) = (real_of_num:num->real)0) /\
(real_pow:real->num->real) (D:real) 2 =
(real_add:real->real->real)
((real_sub:real->real->real)
 ((real_sub:real->real->real)
  ((real_mul:real->real->real) ((real_of_num:num->real)3)
  ((real_div:real->real->real) ((real_pow:real->num->real) (a:real) 2)
  ((real_of_num:num->real)4)))
 ((real_pow:real->num->real) (R:real) 2))
((real_mul:real->real->real) ((real_of_num:num->real)2) (b:real)))
((real_div:real->real->real)
 ((real_sub:real->real->real)
  ((real_sub:real->real->real)
   ((real_mul:real->real->real) ((real_of_num:num->real)4)
   ((real_mul:real->real->real) (a:real) (b:real)))
  ((real_mul:real->real->real) ((real_of_num:num->real)8) (c:real)))
 ((real_pow:real->num->real) (a:real) 3))
((real_mul:real->real->real) ((real_of_num:num->real)4) (R:real))) /\
(x:real) =
(real_add:real->real->real)
((real_div:real->real->real) ((real_neg:real->real) (a:real))
((real_of_num:num->real)4))
((real_sub:real->real->real)
 ((real_div:real->real->real) (R:real) ((real_of_num:num->real)2))
((real_div:real->real->real) (D:real) ((real_of_num:num->real)2)))
==> (real_add:real->real->real) ((real_pow:real->num->real) (x:real) 4)
    ((real_add:real->real->real)
     ((real_mul:real->real->real) (a:real)
     ((real_pow:real->num->real) (x:real) 3))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) (b:real)
     ((real_pow:real->num->real) (x:real) 2))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) (c:real) (x:real))
    (d:real)))) =
    (real_of_num:num->real)0 [1] by CONV_TAC REAL_FIELD;
|miz}));;

let QUARTIC_3' = Miz3_inline.prove
 (`y pow 3 - b * y pow 2 + (a * c - &4 * d) * y -
   a pow 2 * d + &4 * b * d - c pow 2 = &0 /\
   R pow 2 = a pow 2 / &4 - b + y /\
   ~(R = &0) /\
   E pow 2 = &3 * a pow 2 / &4 - R pow 2 - &2 * b -
             (&4 * a * b - &8 * c - a pow 3) / (&4 * R) /\
   x = --a / &4 - R / &2 + E / &2
   ==> x pow 4 + a * x pow 3 + b * x pow 2 + c * x + d = &0`,
  ("@binding:100/quartic.ml:78:4:QUARTIC_3':0", {miz|parameter y R E a b c x d be real;
(real_add:real->real->real)
((real_sub:real->real->real) ((real_pow:real->num->real) (y:real) 3)
((real_mul:real->real->real) (b:real)
((real_pow:real->num->real) (y:real) 2)))
((real_add:real->real->real)
 ((real_sub:real->real->real)
  ((real_mul:real->real->real)
   ((real_sub:real->real->real)
    ((real_mul:real->real->real) (a:real) (c:real))
   ((real_mul:real->real->real) ((real_of_num:num->real)4) (d:real)))
  (y:real))
 ((real_mul:real->real->real) ((real_pow:real->num->real) (a:real) 2)
 (d:real)))
((real_sub:real->real->real)
 ((real_mul:real->real->real) ((real_of_num:num->real)4)
 ((real_mul:real->real->real) (b:real) (d:real)))
((real_pow:real->num->real) (c:real) 2))) =
(real_of_num:num->real)0 /\
(real_pow:real->num->real) (R:real) 2 =
(real_add:real->real->real)
((real_sub:real->real->real)
 ((real_div:real->real->real) ((real_pow:real->num->real) (a:real) 2)
 ((real_of_num:num->real)4))
(b:real))
(y:real) /\
~((R:real) = (real_of_num:num->real)0) /\
(real_pow:real->num->real) (E:real) 2 =
(real_sub:real->real->real)
((real_sub:real->real->real)
 ((real_sub:real->real->real)
  ((real_mul:real->real->real) ((real_of_num:num->real)3)
  ((real_div:real->real->real) ((real_pow:real->num->real) (a:real) 2)
  ((real_of_num:num->real)4)))
 ((real_pow:real->num->real) (R:real) 2))
((real_mul:real->real->real) ((real_of_num:num->real)2) (b:real)))
((real_div:real->real->real)
 ((real_sub:real->real->real)
  ((real_sub:real->real->real)
   ((real_mul:real->real->real) ((real_of_num:num->real)4)
   ((real_mul:real->real->real) (a:real) (b:real)))
  ((real_mul:real->real->real) ((real_of_num:num->real)8) (c:real)))
 ((real_pow:real->num->real) (a:real) 3))
((real_mul:real->real->real) ((real_of_num:num->real)4) (R:real))) /\
(x:real) =
(real_add:real->real->real)
((real_sub:real->real->real)
 ((real_div:real->real->real) ((real_neg:real->real) (a:real))
 ((real_of_num:num->real)4))
((real_div:real->real->real) (R:real) ((real_of_num:num->real)2)))
((real_div:real->real->real) (E:real) ((real_of_num:num->real)2))
==> (real_add:real->real->real) ((real_pow:real->num->real) (x:real) 4)
    ((real_add:real->real->real)
     ((real_mul:real->real->real) (a:real)
     ((real_pow:real->num->real) (x:real) 3))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) (b:real)
     ((real_pow:real->num->real) (x:real) 2))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) (c:real) (x:real))
    (d:real)))) =
    (real_of_num:num->real)0 [1] by CONV_TAC REAL_FIELD;
|miz}));;

let QUARTIC_4' = Miz3_inline.prove
 (`y pow 3 - b * y pow 2 + (a * c - &4 * d) * y -
   a pow 2 * d + &4 * b * d - c pow 2 = &0 /\
   R pow 2 = a pow 2 / &4 - b + y /\
   ~(R = &0) /\
   E pow 2 = &3 * a pow 2 / &4 - R pow 2 - &2 * b -
             (&4 * a * b - &8 * c - a pow 3) / (&4 * R) /\
   x = --a / &4 - R / &2 - E / &2
   ==> x pow 4 + a * x pow 3 + b * x pow 2 + c * x + d = &0`,
  ("@binding:100/quartic.ml:89:4:QUARTIC_4':0", {miz|parameter y R E a b c x d be real;
(real_add:real->real->real)
((real_sub:real->real->real) ((real_pow:real->num->real) (y:real) 3)
((real_mul:real->real->real) (b:real)
((real_pow:real->num->real) (y:real) 2)))
((real_add:real->real->real)
 ((real_sub:real->real->real)
  ((real_mul:real->real->real)
   ((real_sub:real->real->real)
    ((real_mul:real->real->real) (a:real) (c:real))
   ((real_mul:real->real->real) ((real_of_num:num->real)4) (d:real)))
  (y:real))
 ((real_mul:real->real->real) ((real_pow:real->num->real) (a:real) 2)
 (d:real)))
((real_sub:real->real->real)
 ((real_mul:real->real->real) ((real_of_num:num->real)4)
 ((real_mul:real->real->real) (b:real) (d:real)))
((real_pow:real->num->real) (c:real) 2))) =
(real_of_num:num->real)0 /\
(real_pow:real->num->real) (R:real) 2 =
(real_add:real->real->real)
((real_sub:real->real->real)
 ((real_div:real->real->real) ((real_pow:real->num->real) (a:real) 2)
 ((real_of_num:num->real)4))
(b:real))
(y:real) /\
~((R:real) = (real_of_num:num->real)0) /\
(real_pow:real->num->real) (E:real) 2 =
(real_sub:real->real->real)
((real_sub:real->real->real)
 ((real_sub:real->real->real)
  ((real_mul:real->real->real) ((real_of_num:num->real)3)
  ((real_div:real->real->real) ((real_pow:real->num->real) (a:real) 2)
  ((real_of_num:num->real)4)))
 ((real_pow:real->num->real) (R:real) 2))
((real_mul:real->real->real) ((real_of_num:num->real)2) (b:real)))
((real_div:real->real->real)
 ((real_sub:real->real->real)
  ((real_sub:real->real->real)
   ((real_mul:real->real->real) ((real_of_num:num->real)4)
   ((real_mul:real->real->real) (a:real) (b:real)))
  ((real_mul:real->real->real) ((real_of_num:num->real)8) (c:real)))
 ((real_pow:real->num->real) (a:real) 3))
((real_mul:real->real->real) ((real_of_num:num->real)4) (R:real))) /\
(x:real) =
(real_sub:real->real->real)
((real_sub:real->real->real)
 ((real_div:real->real->real) ((real_neg:real->real) (a:real))
 ((real_of_num:num->real)4))
((real_div:real->real->real) (R:real) ((real_of_num:num->real)2)))
((real_div:real->real->real) (E:real) ((real_of_num:num->real)2))
==> (real_add:real->real->real) ((real_pow:real->num->real) (x:real) 4)
    ((real_add:real->real->real)
     ((real_mul:real->real->real) (a:real)
     ((real_pow:real->num->real) (x:real) 3))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) (b:real)
     ((real_pow:real->num->real) (x:real) 2))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) (c:real) (x:real))
    (d:real)))) =
    (real_of_num:num->real)0 [1] by CONV_TAC REAL_FIELD;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Combine them.                                                             *)
(* ------------------------------------------------------------------------- *)

let QUARTIC_1 = Miz3_inline.prove
 (`y pow 3 - b * y pow 2 + (a * c - &4 * d) * y -
   a pow 2 * d + &4 * b * d - c pow 2 = &0 /\
   R pow 2 = a pow 2 / &4 - b + y /\
   s pow 2 = y pow 2 - &4 * d /\
   (D pow 2 = if R = &0 then &3 * a pow 2 / &4 - &2 * b + &2 * s
              else &3 * a pow 2 / &4 - R pow 2 - &2 * b +
                   (&4 * a * b - &8 * c - a pow 3) / (&4 * R)) /\
   x = --a / &4 + R / &2 + D / &2
   ==> x pow 4 + a * x pow 3 + b * x pow 2 + c * x + d = &0`,
  ("@binding:100/quartic.ml:104:4:QUARTIC_1:0", {miz|parameter y s R D a b c x d be real;
(real_add:real->real->real)
((real_sub:real->real->real) ((real_pow:real->num->real) (y:real) 3)
((real_mul:real->real->real) (b:real)
((real_pow:real->num->real) (y:real) 2)))
((real_add:real->real->real)
 ((real_sub:real->real->real)
  ((real_mul:real->real->real)
   ((real_sub:real->real->real)
    ((real_mul:real->real->real) (a:real) (c:real))
   ((real_mul:real->real->real) ((real_of_num:num->real)4) (d:real)))
  (y:real))
 ((real_mul:real->real->real) ((real_pow:real->num->real) (a:real) 2)
 (d:real)))
((real_sub:real->real->real)
 ((real_mul:real->real->real) ((real_of_num:num->real)4)
 ((real_mul:real->real->real) (b:real) (d:real)))
((real_pow:real->num->real) (c:real) 2))) =
(real_of_num:num->real)0 /\
(real_pow:real->num->real) (R:real) 2 =
(real_add:real->real->real)
((real_sub:real->real->real)
 ((real_div:real->real->real) ((real_pow:real->num->real) (a:real) 2)
 ((real_of_num:num->real)4))
(b:real))
(y:real) /\
(real_pow:real->num->real) (s:real) 2 =
(real_sub:real->real->real) ((real_pow:real->num->real) (y:real) 2)
((real_mul:real->real->real) ((real_of_num:num->real)4) (d:real)) /\
(real_pow:real->num->real) (D:real) 2 =
(if (R:real) = (real_of_num:num->real)0
 then (real_add:real->real->real)
      ((real_sub:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)3)
       ((real_div:real->real->real)
        ((real_pow:real->num->real) (a:real) 2)
       ((real_of_num:num->real)4)))
      ((real_mul:real->real->real) ((real_of_num:num->real)2) (b:real)))
      ((real_mul:real->real->real) ((real_of_num:num->real)2) (s:real))
 else (real_add:real->real->real)
      ((real_sub:real->real->real)
       ((real_sub:real->real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)3)
        ((real_div:real->real->real)
         ((real_pow:real->num->real) (a:real) 2)
        ((real_of_num:num->real)4)))
       ((real_pow:real->num->real) (R:real) 2))
      ((real_mul:real->real->real) ((real_of_num:num->real)2) (b:real)))
      ((real_div:real->real->real)
       ((real_sub:real->real->real)
        ((real_sub:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((real_mul:real->real->real) (a:real) (b:real)))
        ((real_mul:real->real->real) ((real_of_num:num->real)8)
        (c:real)))
       ((real_pow:real->num->real) (a:real) 3))
      ((real_mul:real->real->real) ((real_of_num:num->real)4) (R:real)))) /\
(x:real) =
(real_add:real->real->real)
((real_div:real->real->real) ((real_neg:real->real) (a:real))
((real_of_num:num->real)4))
((real_add:real->real->real)
 ((real_div:real->real->real) (R:real) ((real_of_num:num->real)2))
((real_div:real->real->real) (D:real) ((real_of_num:num->real)2)))
==> (real_add:real->real->real) ((real_pow:real->num->real) (x:real) 4)
    ((real_add:real->real->real)
     ((real_mul:real->real->real) (a:real)
     ((real_pow:real->num->real) (x:real) 3))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) (b:real)
     ((real_pow:real->num->real) (x:real) 2))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) (c:real) (x:real))
    (d:real)))) =
    (real_of_num:num->real)0 [1] by CONV_TAC REAL_FIELD;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A case split.                                                             *)
(* ------------------------------------------------------------------------- *)

let QUARTIC_1 = Miz3_inline.prove
 (`y pow 3 - b * y pow 2 + (a * c - &4 * d) * y -
   a pow 2 * d + &4 * b * d - c pow 2 = &0 /\
   R pow 2 = a pow 2 / &4 - b + y /\
   s pow 2 = y pow 2 - &4 * d /\
   (D pow 2 = if R = &0 then &3 * a pow 2 / &4 - &2 * b + &2 * s
              else &3 * a pow 2 / &4 - R pow 2 - &2 * b +
                   (&4 * a * b - &8 * c - a pow 3) / (&4 * R)) /\
   (E pow 2 = if R = &0 then &3 * a pow 2 / &4 - &2 * b - &2 * s
              else &3 * a pow 2 / &4 - R pow 2 - &2 * b -
             (&4 * a * b - &8 * c - a pow 3) / (&4 * R)) /\
   (x = --a / &4 + R / &2 + D / &2 \/
    x = --a / &4 - R / &2 + E / &2)
   ==> x pow 4 + a * x pow 3 + b * x pow 2 + c * x + d = &0`,
  ("@binding:100/quartic.ml:120:4:QUARTIC_1:0", {miz|parameter y s D R E a b c x d be real;
(real_add:real->real->real)
((real_sub:real->real->real) ((real_pow:real->num->real) (y:real) 3)
((real_mul:real->real->real) (b:real)
((real_pow:real->num->real) (y:real) 2)))
((real_add:real->real->real)
 ((real_sub:real->real->real)
  ((real_mul:real->real->real)
   ((real_sub:real->real->real)
    ((real_mul:real->real->real) (a:real) (c:real))
   ((real_mul:real->real->real) ((real_of_num:num->real)4) (d:real)))
  (y:real))
 ((real_mul:real->real->real) ((real_pow:real->num->real) (a:real) 2)
 (d:real)))
((real_sub:real->real->real)
 ((real_mul:real->real->real) ((real_of_num:num->real)4)
 ((real_mul:real->real->real) (b:real) (d:real)))
((real_pow:real->num->real) (c:real) 2))) =
(real_of_num:num->real)0 /\
(real_pow:real->num->real) (R:real) 2 =
(real_add:real->real->real)
((real_sub:real->real->real)
 ((real_div:real->real->real) ((real_pow:real->num->real) (a:real) 2)
 ((real_of_num:num->real)4))
(b:real))
(y:real) /\
(real_pow:real->num->real) (s:real) 2 =
(real_sub:real->real->real) ((real_pow:real->num->real) (y:real) 2)
((real_mul:real->real->real) ((real_of_num:num->real)4) (d:real)) /\
(real_pow:real->num->real) (D:real) 2 =
(if (R:real) = (real_of_num:num->real)0
 then (real_add:real->real->real)
      ((real_sub:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)3)
       ((real_div:real->real->real)
        ((real_pow:real->num->real) (a:real) 2)
       ((real_of_num:num->real)4)))
      ((real_mul:real->real->real) ((real_of_num:num->real)2) (b:real)))
      ((real_mul:real->real->real) ((real_of_num:num->real)2) (s:real))
 else (real_add:real->real->real)
      ((real_sub:real->real->real)
       ((real_sub:real->real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)3)
        ((real_div:real->real->real)
         ((real_pow:real->num->real) (a:real) 2)
        ((real_of_num:num->real)4)))
       ((real_pow:real->num->real) (R:real) 2))
      ((real_mul:real->real->real) ((real_of_num:num->real)2) (b:real)))
      ((real_div:real->real->real)
       ((real_sub:real->real->real)
        ((real_sub:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((real_mul:real->real->real) (a:real) (b:real)))
        ((real_mul:real->real->real) ((real_of_num:num->real)8)
        (c:real)))
       ((real_pow:real->num->real) (a:real) 3))
      ((real_mul:real->real->real) ((real_of_num:num->real)4) (R:real)))) /\
(real_pow:real->num->real) (E:real) 2 =
(if (R:real) = (real_of_num:num->real)0
 then (real_sub:real->real->real)
      ((real_sub:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)3)
       ((real_div:real->real->real)
        ((real_pow:real->num->real) (a:real) 2)
       ((real_of_num:num->real)4)))
      ((real_mul:real->real->real) ((real_of_num:num->real)2) (b:real)))
      ((real_mul:real->real->real) ((real_of_num:num->real)2) (s:real))
 else (real_sub:real->real->real)
      ((real_sub:real->real->real)
       ((real_sub:real->real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)3)
        ((real_div:real->real->real)
         ((real_pow:real->num->real) (a:real) 2)
        ((real_of_num:num->real)4)))
       ((real_pow:real->num->real) (R:real) 2))
      ((real_mul:real->real->real) ((real_of_num:num->real)2) (b:real)))
      ((real_div:real->real->real)
       ((real_sub:real->real->real)
        ((real_sub:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((real_mul:real->real->real) (a:real) (b:real)))
        ((real_mul:real->real->real) ((real_of_num:num->real)8)
        (c:real)))
       ((real_pow:real->num->real) (a:real) 3))
      ((real_mul:real->real->real) ((real_of_num:num->real)4) (R:real)))) /\
((x:real) =
 (real_add:real->real->real)
 ((real_div:real->real->real) ((real_neg:real->real) (a:real))
 ((real_of_num:num->real)4))
 ((real_add:real->real->real)
  ((real_div:real->real->real) (R:real) ((real_of_num:num->real)2))
 ((real_div:real->real->real) (D:real) ((real_of_num:num->real)2))) \/
 (x:real) =
 (real_add:real->real->real)
 ((real_sub:real->real->real)
  ((real_div:real->real->real) ((real_neg:real->real) (a:real))
  ((real_of_num:num->real)4))
 ((real_div:real->real->real) (R:real) ((real_of_num:num->real)2)))
 ((real_div:real->real->real) (E:real) ((real_of_num:num->real)2)))
==> (real_add:real->real->real) ((real_pow:real->num->real) (x:real) 4)
    ((real_add:real->real->real)
     ((real_mul:real->real->real) (a:real)
     ((real_pow:real->num->real) (x:real) 3))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) (b:real)
     ((real_pow:real->num->real) (x:real) 2))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) (c:real) (x:real))
    (d:real)))) =
    (real_of_num:num->real)0 [1] by CONV_TAC REAL_FIELD;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* More general case split.                                                  *)
(* ------------------------------------------------------------------------- *)

let QUARTIC_CASES = Miz3_inline.prove
 (`y pow 3 - b * y pow 2 + (a * c - &4 * d) * y -
   a pow 2 * d + &4 * b * d - c pow 2 = &0 /\
   R pow 2 = a pow 2 / &4 - b + y /\
   s pow 2 = y pow 2 - &4 * d /\
   (D pow 2 = if R = &0 then &3 * a pow 2 / &4 - &2 * b + &2 * s
              else &3 * a pow 2 / &4 - R pow 2 - &2 * b +
                   (&4 * a * b - &8 * c - a pow 3) / (&4 * R)) /\
   (E pow 2 = if R = &0 then &3 * a pow 2 / &4 - &2 * b - &2 * s
              else &3 * a pow 2 / &4 - R pow 2 - &2 * b -
             (&4 * a * b - &8 * c - a pow 3) / (&4 * R)) /\
   (x = --a / &4 + R / &2 + D / &2 \/
    x = --a / &4 + R / &2 - D / &2 \/
    x = --a / &4 - R / &2 + E / &2 \/
    x = --a / &4 - R / &2 - E / &2)
   ==> x pow 4 + a * x pow 3 + b * x pow 2 + c * x + d = &0`,
  ("@binding:100/quartic.ml:140:4:QUARTIC_CASES:0", {miz|parameter y s D R E a b c x d be real;
(real_add:real->real->real)
((real_sub:real->real->real) ((real_pow:real->num->real) (y:real) 3)
((real_mul:real->real->real) (b:real)
((real_pow:real->num->real) (y:real) 2)))
((real_add:real->real->real)
 ((real_sub:real->real->real)
  ((real_mul:real->real->real)
   ((real_sub:real->real->real)
    ((real_mul:real->real->real) (a:real) (c:real))
   ((real_mul:real->real->real) ((real_of_num:num->real)4) (d:real)))
  (y:real))
 ((real_mul:real->real->real) ((real_pow:real->num->real) (a:real) 2)
 (d:real)))
((real_sub:real->real->real)
 ((real_mul:real->real->real) ((real_of_num:num->real)4)
 ((real_mul:real->real->real) (b:real) (d:real)))
((real_pow:real->num->real) (c:real) 2))) =
(real_of_num:num->real)0 /\
(real_pow:real->num->real) (R:real) 2 =
(real_add:real->real->real)
((real_sub:real->real->real)
 ((real_div:real->real->real) ((real_pow:real->num->real) (a:real) 2)
 ((real_of_num:num->real)4))
(b:real))
(y:real) /\
(real_pow:real->num->real) (s:real) 2 =
(real_sub:real->real->real) ((real_pow:real->num->real) (y:real) 2)
((real_mul:real->real->real) ((real_of_num:num->real)4) (d:real)) /\
(real_pow:real->num->real) (D:real) 2 =
(if (R:real) = (real_of_num:num->real)0
 then (real_add:real->real->real)
      ((real_sub:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)3)
       ((real_div:real->real->real)
        ((real_pow:real->num->real) (a:real) 2)
       ((real_of_num:num->real)4)))
      ((real_mul:real->real->real) ((real_of_num:num->real)2) (b:real)))
      ((real_mul:real->real->real) ((real_of_num:num->real)2) (s:real))
 else (real_add:real->real->real)
      ((real_sub:real->real->real)
       ((real_sub:real->real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)3)
        ((real_div:real->real->real)
         ((real_pow:real->num->real) (a:real) 2)
        ((real_of_num:num->real)4)))
       ((real_pow:real->num->real) (R:real) 2))
      ((real_mul:real->real->real) ((real_of_num:num->real)2) (b:real)))
      ((real_div:real->real->real)
       ((real_sub:real->real->real)
        ((real_sub:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((real_mul:real->real->real) (a:real) (b:real)))
        ((real_mul:real->real->real) ((real_of_num:num->real)8)
        (c:real)))
       ((real_pow:real->num->real) (a:real) 3))
      ((real_mul:real->real->real) ((real_of_num:num->real)4) (R:real)))) /\
(real_pow:real->num->real) (E:real) 2 =
(if (R:real) = (real_of_num:num->real)0
 then (real_sub:real->real->real)
      ((real_sub:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)3)
       ((real_div:real->real->real)
        ((real_pow:real->num->real) (a:real) 2)
       ((real_of_num:num->real)4)))
      ((real_mul:real->real->real) ((real_of_num:num->real)2) (b:real)))
      ((real_mul:real->real->real) ((real_of_num:num->real)2) (s:real))
 else (real_sub:real->real->real)
      ((real_sub:real->real->real)
       ((real_sub:real->real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)3)
        ((real_div:real->real->real)
         ((real_pow:real->num->real) (a:real) 2)
        ((real_of_num:num->real)4)))
       ((real_pow:real->num->real) (R:real) 2))
      ((real_mul:real->real->real) ((real_of_num:num->real)2) (b:real)))
      ((real_div:real->real->real)
       ((real_sub:real->real->real)
        ((real_sub:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((real_mul:real->real->real) (a:real) (b:real)))
        ((real_mul:real->real->real) ((real_of_num:num->real)8)
        (c:real)))
       ((real_pow:real->num->real) (a:real) 3))
      ((real_mul:real->real->real) ((real_of_num:num->real)4) (R:real)))) /\
((x:real) =
 (real_add:real->real->real)
 ((real_div:real->real->real) ((real_neg:real->real) (a:real))
 ((real_of_num:num->real)4))
 ((real_add:real->real->real)
  ((real_div:real->real->real) (R:real) ((real_of_num:num->real)2))
 ((real_div:real->real->real) (D:real) ((real_of_num:num->real)2))) \/
 (x:real) =
 (real_add:real->real->real)
 ((real_div:real->real->real) ((real_neg:real->real) (a:real))
 ((real_of_num:num->real)4))
 ((real_sub:real->real->real)
  ((real_div:real->real->real) (R:real) ((real_of_num:num->real)2))
 ((real_div:real->real->real) (D:real) ((real_of_num:num->real)2))) \/
 (x:real) =
 (real_add:real->real->real)
 ((real_sub:real->real->real)
  ((real_div:real->real->real) ((real_neg:real->real) (a:real))
  ((real_of_num:num->real)4))
 ((real_div:real->real->real) (R:real) ((real_of_num:num->real)2)))
 ((real_div:real->real->real) (E:real) ((real_of_num:num->real)2)) \/
 (x:real) =
 (real_sub:real->real->real)
 ((real_sub:real->real->real)
  ((real_div:real->real->real) ((real_neg:real->real) (a:real))
  ((real_of_num:num->real)4))
 ((real_div:real->real->real) (R:real) ((real_of_num:num->real)2)))
 ((real_div:real->real->real) (E:real) ((real_of_num:num->real)2)))
==> (real_add:real->real->real) ((real_pow:real->num->real) (x:real) 4)
    ((real_add:real->real->real)
     ((real_mul:real->real->real) (a:real)
     ((real_pow:real->num->real) (x:real) 3))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) (b:real)
     ((real_pow:real->num->real) (x:real) 2))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) (c:real) (x:real))
    (d:real)))) =
    (real_of_num:num->real)0 [1]
proof
  (R:real) = (real_of_num:num->real)0
  ==> (real_add:real->real->real)
      ((real_sub:real->real->real)
       ((real_pow:real->num->real) (y:real) 3)
      ((real_mul:real->real->real) (b:real)
      ((real_pow:real->num->real) (y:real) 2)))
      ((real_add:real->real->real)
       ((real_sub:real->real->real)
        ((real_mul:real->real->real)
         ((real_sub:real->real->real)
          ((real_mul:real->real->real) (a:real) (c:real))
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         (d:real)))
        (y:real))
       ((real_mul:real->real->real)
        ((real_pow:real->num->real) (a:real) 2)
       (d:real)))
      ((real_sub:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)4)
       ((real_mul:real->real->real) (b:real) (d:real)))
      ((real_pow:real->num->real) (c:real) 2))) =
      (real_of_num:num->real)0 /\
      (real_pow:real->num->real) (R:real) 2 =
      (real_add:real->real->real)
      ((real_sub:real->real->real)
       ((real_div:real->real->real)
        ((real_pow:real->num->real) (a:real) 2)
       ((real_of_num:num->real)4))
      (b:real))
      (y:real) /\
      (real_pow:real->num->real) (s:real) 2 =
      (real_sub:real->real->real)
      ((real_pow:real->num->real) (y:real) 2)
      ((real_mul:real->real->real) ((real_of_num:num->real)4) (d:real)) /\
      (real_pow:real->num->real) (D:real) 2 =
      (real_add:real->real->real)
      ((real_sub:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)3)
       ((real_div:real->real->real)
        ((real_pow:real->num->real) (a:real) 2)
       ((real_of_num:num->real)4)))
      ((real_mul:real->real->real) ((real_of_num:num->real)2) (b:real)))
      ((real_mul:real->real->real) ((real_of_num:num->real)2) (s:real)) /\
      (real_pow:real->num->real) (E:real) 2 =
      (if (T:bool)
       then (real_sub:real->real->real)
            ((real_sub:real->real->real)
             ((real_mul:real->real->real) ((real_of_num:num->real)3)
             ((real_div:real->real->real)
              ((real_pow:real->num->real) (a:real) 2)
             ((real_of_num:num->real)4)))
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            (b:real)))
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            (s:real))
       else (real_sub:real->real->real)
            ((real_sub:real->real->real)
             ((real_sub:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)3)
              ((real_div:real->real->real)
               ((real_pow:real->num->real) (a:real) 2)
              ((real_of_num:num->real)4)))
             ((real_pow:real->num->real) (R:real) 2))
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            (b:real)))
            ((real_div:real->real->real)
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_mul:real->real->real) ((real_of_num:num->real)4)
               ((real_mul:real->real->real) (a:real) (b:real)))
              ((real_mul:real->real->real) ((real_of_num:num->real)8)
              (c:real)))
             ((real_pow:real->num->real) (a:real) 3))
            ((real_mul:real->real->real) ((real_of_num:num->real)4)
            (R:real)))) /\
      ((x:real) =
       (real_add:real->real->real)
       ((real_div:real->real->real) ((real_neg:real->real) (a:real))
       ((real_of_num:num->real)4))
       ((real_add:real->real->real)
        ((real_div:real->real->real) (R:real)
        ((real_of_num:num->real)2))
       ((real_div:real->real->real) (D:real)
       ((real_of_num:num->real)2))) \/
       (x:real) =
       (real_add:real->real->real)
       ((real_div:real->real->real) ((real_neg:real->real) (a:real))
       ((real_of_num:num->real)4))
       ((real_sub:real->real->real)
        ((real_div:real->real->real) (R:real)
        ((real_of_num:num->real)2))
       ((real_div:real->real->real) (D:real)
       ((real_of_num:num->real)2))) \/
       (x:real) =
       (real_add:real->real->real)
       ((real_sub:real->real->real)
        ((real_div:real->real->real) ((real_neg:real->real) (a:real))
        ((real_of_num:num->real)4))
       ((real_div:real->real->real) (R:real)
       ((real_of_num:num->real)2)))
       ((real_div:real->real->real) (E:real)
       ((real_of_num:num->real)2)) \/
       (x:real) =
       (real_sub:real->real->real)
       ((real_sub:real->real->real)
        ((real_div:real->real->real) ((real_neg:real->real) (a:real))
        ((real_of_num:num->real)4))
       ((real_div:real->real->real) (R:real)
       ((real_of_num:num->real)2)))
       ((real_div:real->real->real) (E:real)
       ((real_of_num:num->real)2)))
  ==> (real_add:real->real->real)
      ((real_pow:real->num->real) (x:real) 4)
      ((real_add:real->real->real)
       ((real_mul:real->real->real) (a:real)
       ((real_pow:real->num->real) (x:real) 3))
      ((real_add:real->real->real)
       ((real_mul:real->real->real) (b:real)
       ((real_pow:real->num->real) (x:real) 2))
      ((real_add:real->real->real)
       ((real_mul:real->real->real) (c:real) (x:real))
      (d:real)))) =
      (real_of_num:num->real)0 [2]
  proof
    assume (R:real) = (real_of_num:num->real)0 [3];
    (R:real) = (real_of_num:num->real)0
    ==> (real_add:real->real->real)
        ((real_sub:real->real->real)
         ((real_pow:real->num->real) (y:real) 3)
        ((real_mul:real->real->real) (b:real)
        ((real_pow:real->num->real) (y:real) 2)))
        ((real_add:real->real->real)
         ((real_sub:real->real->real)
          ((real_mul:real->real->real)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real) (a:real) (c:real))
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           (d:real)))
          (y:real))
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) (a:real) 2)
         (d:real)))
        ((real_sub:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((real_mul:real->real->real) (b:real) (d:real)))
        ((real_pow:real->num->real) (c:real) 2))) =
        (real_of_num:num->real)0 /\
        (real_pow:real->num->real) ((real_of_num:num->real)0) 2 =
        (real_add:real->real->real)
        ((real_sub:real->real->real)
         ((real_div:real->real->real)
          ((real_pow:real->num->real) (a:real) 2)
         ((real_of_num:num->real)4))
        (b:real))
        (y:real) /\
        (real_pow:real->num->real) (s:real) 2 =
        (real_sub:real->real->real)
        ((real_pow:real->num->real) (y:real) 2)
        ((real_mul:real->real->real) ((real_of_num:num->real)4)
        (d:real)) /\
        (real_pow:real->num->real) (D:real) 2 =
        (real_add:real->real->real)
        ((real_sub:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)3)
         ((real_div:real->real->real)
          ((real_pow:real->num->real) (a:real) 2)
         ((real_of_num:num->real)4)))
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        (b:real)))
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        (s:real)) /\
        (real_pow:real->num->real) (E:real) 2 =
        (real_sub:real->real->real)
        ((real_sub:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)3)
         ((real_div:real->real->real)
          ((real_pow:real->num->real) (a:real) 2)
         ((real_of_num:num->real)4)))
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        (b:real)))
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        (s:real)) /\
        ((x:real) =
         (real_add:real->real->real)
         ((real_div:real->real->real) ((real_neg:real->real) (a:real))
         ((real_of_num:num->real)4))
         ((real_add:real->real->real)
          ((real_div:real->real->real) ((real_of_num:num->real)0)
          ((real_of_num:num->real)2))
         ((real_div:real->real->real) (D:real)
         ((real_of_num:num->real)2))) \/
         (x:real) =
         (real_add:real->real->real)
         ((real_div:real->real->real) ((real_neg:real->real) (a:real))
         ((real_of_num:num->real)4))
         ((real_sub:real->real->real)
          ((real_div:real->real->real) ((real_of_num:num->real)0)
          ((real_of_num:num->real)2))
         ((real_div:real->real->real) (D:real)
         ((real_of_num:num->real)2))) \/
         (x:real) =
         (real_add:real->real->real)
         ((real_sub:real->real->real)
          ((real_div:real->real->real) ((real_neg:real->real) (a:real))
          ((real_of_num:num->real)4))
         ((real_div:real->real->real) ((real_of_num:num->real)0)
         ((real_of_num:num->real)2)))
         ((real_div:real->real->real) (E:real)
         ((real_of_num:num->real)2)) \/
         (x:real) =
         (real_sub:real->real->real)
         ((real_sub:real->real->real)
          ((real_div:real->real->real) ((real_neg:real->real) (a:real))
          ((real_of_num:num->real)4))
         ((real_div:real->real->real) ((real_of_num:num->real)0)
         ((real_of_num:num->real)2)))
         ((real_div:real->real->real) (E:real)
         ((real_of_num:num->real)2)))
    ==> (real_add:real->real->real)
        ((real_pow:real->num->real) (x:real) 4)
        ((real_add:real->real->real)
         ((real_mul:real->real->real) (a:real)
         ((real_pow:real->num->real) (x:real) 3))
        ((real_add:real->real->real)
         ((real_mul:real->real->real) (b:real)
         ((real_pow:real->num->real) (x:real) 2))
        ((real_add:real->real->real)
         ((real_mul:real->real->real) (c:real) (x:real))
        (d:real)))) =
        (real_of_num:num->real)0 [4] by CONV_TAC REAL_FIELD;
    (real_add:real->real->real)
    ((real_sub:real->real->real)
     ((real_pow:real->num->real) (y:real) 3)
    ((real_mul:real->real->real) (b:real)
    ((real_pow:real->num->real) (y:real) 2)))
    ((real_add:real->real->real)
     ((real_sub:real->real->real)
      ((real_mul:real->real->real)
       ((real_sub:real->real->real)
        ((real_mul:real->real->real) (a:real) (c:real))
       ((real_mul:real->real->real) ((real_of_num:num->real)4)
       (d:real)))
      (y:real))
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) (a:real) 2)
     (d:real)))
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)4)
     ((real_mul:real->real->real) (b:real) (d:real)))
    ((real_pow:real->num->real) (c:real) 2))) =
    (real_of_num:num->real)0 /\
    (real_pow:real->num->real) ((real_of_num:num->real)0) 2 =
    (real_add:real->real->real)
    ((real_sub:real->real->real)
     ((real_div:real->real->real)
      ((real_pow:real->num->real) (a:real) 2)
     ((real_of_num:num->real)4))
    (b:real))
    (y:real) /\
    (real_pow:real->num->real) (s:real) 2 =
    (real_sub:real->real->real) ((real_pow:real->num->real) (y:real) 2)
    ((real_mul:real->real->real) ((real_of_num:num->real)4) (d:real)) /\
    (real_pow:real->num->real) (D:real) 2 =
    (real_add:real->real->real)
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)3)
     ((real_div:real->real->real)
      ((real_pow:real->num->real) (a:real) 2)
     ((real_of_num:num->real)4)))
    ((real_mul:real->real->real) ((real_of_num:num->real)2) (b:real)))
    ((real_mul:real->real->real) ((real_of_num:num->real)2) (s:real)) /\
    (real_pow:real->num->real) (E:real) 2 =
    (real_sub:real->real->real)
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)3)
     ((real_div:real->real->real)
      ((real_pow:real->num->real) (a:real) 2)
     ((real_of_num:num->real)4)))
    ((real_mul:real->real->real) ((real_of_num:num->real)2) (b:real)))
    ((real_mul:real->real->real) ((real_of_num:num->real)2) (s:real)) /\
    ((x:real) =
     (real_add:real->real->real)
     ((real_div:real->real->real) ((real_neg:real->real) (a:real))
     ((real_of_num:num->real)4))
     ((real_add:real->real->real)
      ((real_div:real->real->real) ((real_of_num:num->real)0)
      ((real_of_num:num->real)2))
     ((real_div:real->real->real) (D:real) ((real_of_num:num->real)2))) \/
     (x:real) =
     (real_add:real->real->real)
     ((real_div:real->real->real) ((real_neg:real->real) (a:real))
     ((real_of_num:num->real)4))
     ((real_sub:real->real->real)
      ((real_div:real->real->real) ((real_of_num:num->real)0)
      ((real_of_num:num->real)2))
     ((real_div:real->real->real) (D:real) ((real_of_num:num->real)2))) \/
     (x:real) =
     (real_add:real->real->real)
     ((real_sub:real->real->real)
      ((real_div:real->real->real) ((real_neg:real->real) (a:real))
      ((real_of_num:num->real)4))
     ((real_div:real->real->real) ((real_of_num:num->real)0)
     ((real_of_num:num->real)2)))
     ((real_div:real->real->real) (E:real) ((real_of_num:num->real)2)) \/
     (x:real) =
     (real_sub:real->real->real)
     ((real_sub:real->real->real)
      ((real_div:real->real->real) ((real_neg:real->real) (a:real))
      ((real_of_num:num->real)4))
     ((real_div:real->real->real) ((real_of_num:num->real)0)
     ((real_of_num:num->real)2)))
     ((real_div:real->real->real) (E:real) ((real_of_num:num->real)2)))
    ==> (real_add:real->real->real)
        ((real_pow:real->num->real) (x:real) 4)
        ((real_add:real->real->real)
         ((real_mul:real->real->real) (a:real)
         ((real_pow:real->num->real) (x:real) 3))
        ((real_add:real->real->real)
         ((real_mul:real->real->real) (b:real)
         ((real_pow:real->num->real) (x:real) 2))
        ((real_add:real->real->real)
         ((real_mul:real->real->real) (c:real) (x:real))
        (d:real)))) =
        (real_of_num:num->real)0 [5]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),3,4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,5;
  ~((R:real) = (real_of_num:num->real)0)
  ==> (real_add:real->real->real)
      ((real_sub:real->real->real)
       ((real_pow:real->num->real) (y:real) 3)
      ((real_mul:real->real->real) (b:real)
      ((real_pow:real->num->real) (y:real) 2)))
      ((real_add:real->real->real)
       ((real_sub:real->real->real)
        ((real_mul:real->real->real)
         ((real_sub:real->real->real)
          ((real_mul:real->real->real) (a:real) (c:real))
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         (d:real)))
        (y:real))
       ((real_mul:real->real->real)
        ((real_pow:real->num->real) (a:real) 2)
       (d:real)))
      ((real_sub:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)4)
       ((real_mul:real->real->real) (b:real) (d:real)))
      ((real_pow:real->num->real) (c:real) 2))) =
      (real_of_num:num->real)0 /\
      (real_pow:real->num->real) (R:real) 2 =
      (real_add:real->real->real)
      ((real_sub:real->real->real)
       ((real_div:real->real->real)
        ((real_pow:real->num->real) (a:real) 2)
       ((real_of_num:num->real)4))
      (b:real))
      (y:real) /\
      (real_pow:real->num->real) (s:real) 2 =
      (real_sub:real->real->real)
      ((real_pow:real->num->real) (y:real) 2)
      ((real_mul:real->real->real) ((real_of_num:num->real)4) (d:real)) /\
      (real_pow:real->num->real) (D:real) 2 =
      (real_add:real->real->real)
      ((real_sub:real->real->real)
       ((real_sub:real->real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)3)
        ((real_div:real->real->real)
         ((real_pow:real->num->real) (a:real) 2)
        ((real_of_num:num->real)4)))
       ((real_pow:real->num->real) (R:real) 2))
      ((real_mul:real->real->real) ((real_of_num:num->real)2) (b:real)))
      ((real_div:real->real->real)
       ((real_sub:real->real->real)
        ((real_sub:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((real_mul:real->real->real) (a:real) (b:real)))
        ((real_mul:real->real->real) ((real_of_num:num->real)8)
        (c:real)))
       ((real_pow:real->num->real) (a:real) 3))
      ((real_mul:real->real->real) ((real_of_num:num->real)4) (R:real))) /\
      (real_pow:real->num->real) (E:real) 2 =
      (if (F:bool)
       then (real_sub:real->real->real)
            ((real_sub:real->real->real)
             ((real_mul:real->real->real) ((real_of_num:num->real)3)
             ((real_div:real->real->real)
              ((real_pow:real->num->real) (a:real) 2)
             ((real_of_num:num->real)4)))
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            (b:real)))
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            (s:real))
       else (real_sub:real->real->real)
            ((real_sub:real->real->real)
             ((real_sub:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)3)
              ((real_div:real->real->real)
               ((real_pow:real->num->real) (a:real) 2)
              ((real_of_num:num->real)4)))
             ((real_pow:real->num->real) (R:real) 2))
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            (b:real)))
            ((real_div:real->real->real)
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_mul:real->real->real) ((real_of_num:num->real)4)
               ((real_mul:real->real->real) (a:real) (b:real)))
              ((real_mul:real->real->real) ((real_of_num:num->real)8)
              (c:real)))
             ((real_pow:real->num->real) (a:real) 3))
            ((real_mul:real->real->real) ((real_of_num:num->real)4)
            (R:real)))) /\
      ((x:real) =
       (real_add:real->real->real)
       ((real_div:real->real->real) ((real_neg:real->real) (a:real))
       ((real_of_num:num->real)4))
       ((real_add:real->real->real)
        ((real_div:real->real->real) (R:real)
        ((real_of_num:num->real)2))
       ((real_div:real->real->real) (D:real)
       ((real_of_num:num->real)2))) \/
       (x:real) =
       (real_add:real->real->real)
       ((real_div:real->real->real) ((real_neg:real->real) (a:real))
       ((real_of_num:num->real)4))
       ((real_sub:real->real->real)
        ((real_div:real->real->real) (R:real)
        ((real_of_num:num->real)2))
       ((real_div:real->real->real) (D:real)
       ((real_of_num:num->real)2))) \/
       (x:real) =
       (real_add:real->real->real)
       ((real_sub:real->real->real)
        ((real_div:real->real->real) ((real_neg:real->real) (a:real))
        ((real_of_num:num->real)4))
       ((real_div:real->real->real) (R:real)
       ((real_of_num:num->real)2)))
       ((real_div:real->real->real) (E:real)
       ((real_of_num:num->real)2)) \/
       (x:real) =
       (real_sub:real->real->real)
       ((real_sub:real->real->real)
        ((real_div:real->real->real) ((real_neg:real->real) (a:real))
        ((real_of_num:num->real)4))
       ((real_div:real->real->real) (R:real)
       ((real_of_num:num->real)2)))
       ((real_div:real->real->real) (E:real)
       ((real_of_num:num->real)2)))
  ==> (real_add:real->real->real)
      ((real_pow:real->num->real) (x:real) 4)
      ((real_add:real->real->real)
       ((real_mul:real->real->real) (a:real)
       ((real_pow:real->num->real) (x:real) 3))
      ((real_add:real->real->real)
       ((real_mul:real->real->real) (b:real)
       ((real_pow:real->num->real) (x:real) 2))
      ((real_add:real->real->real)
       ((real_mul:real->real->real) (c:real) (x:real))
      (d:real)))) =
      (real_of_num:num->real)0 [6]
  proof
    assume ~((R:real) = (real_of_num:num->real)0) [7];
    ~((R:real) = (real_of_num:num->real)0)
    ==> (real_add:real->real->real)
        ((real_sub:real->real->real)
         ((real_pow:real->num->real) (y:real) 3)
        ((real_mul:real->real->real) (b:real)
        ((real_pow:real->num->real) (y:real) 2)))
        ((real_add:real->real->real)
         ((real_sub:real->real->real)
          ((real_mul:real->real->real)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real) (a:real) (c:real))
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           (d:real)))
          (y:real))
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) (a:real) 2)
         (d:real)))
        ((real_sub:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((real_mul:real->real->real) (b:real) (d:real)))
        ((real_pow:real->num->real) (c:real) 2))) =
        (real_of_num:num->real)0 /\
        (real_pow:real->num->real) (R:real) 2 =
        (real_add:real->real->real)
        ((real_sub:real->real->real)
         ((real_div:real->real->real)
          ((real_pow:real->num->real) (a:real) 2)
         ((real_of_num:num->real)4))
        (b:real))
        (y:real) /\
        (real_pow:real->num->real) (s:real) 2 =
        (real_sub:real->real->real)
        ((real_pow:real->num->real) (y:real) 2)
        ((real_mul:real->real->real) ((real_of_num:num->real)4)
        (d:real)) /\
        (real_pow:real->num->real) (D:real) 2 =
        (real_add:real->real->real)
        ((real_sub:real->real->real)
         ((real_sub:real->real->real)
          ((real_mul:real->real->real) ((real_of_num:num->real)3)
          ((real_div:real->real->real)
           ((real_pow:real->num->real) (a:real) 2)
          ((real_of_num:num->real)4)))
         ((real_pow:real->num->real) (R:real) 2))
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        (b:real)))
        ((real_div:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           ((real_mul:real->real->real) (a:real) (b:real)))
          ((real_mul:real->real->real) ((real_of_num:num->real)8)
          (c:real)))
         ((real_pow:real->num->real) (a:real) 3))
        ((real_mul:real->real->real) ((real_of_num:num->real)4)
        (R:real))) /\
        (real_pow:real->num->real) (E:real) 2 =
        (real_sub:real->real->real)
        ((real_sub:real->real->real)
         ((real_sub:real->real->real)
          ((real_mul:real->real->real) ((real_of_num:num->real)3)
          ((real_div:real->real->real)
           ((real_pow:real->num->real) (a:real) 2)
          ((real_of_num:num->real)4)))
         ((real_pow:real->num->real) (R:real) 2))
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        (b:real)))
        ((real_div:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           ((real_mul:real->real->real) (a:real) (b:real)))
          ((real_mul:real->real->real) ((real_of_num:num->real)8)
          (c:real)))
         ((real_pow:real->num->real) (a:real) 3))
        ((real_mul:real->real->real) ((real_of_num:num->real)4)
        (R:real))) /\
        ((x:real) =
         (real_add:real->real->real)
         ((real_div:real->real->real) ((real_neg:real->real) (a:real))
         ((real_of_num:num->real)4))
         ((real_add:real->real->real)
          ((real_div:real->real->real) (R:real)
          ((real_of_num:num->real)2))
         ((real_div:real->real->real) (D:real)
         ((real_of_num:num->real)2))) \/
         (x:real) =
         (real_add:real->real->real)
         ((real_div:real->real->real) ((real_neg:real->real) (a:real))
         ((real_of_num:num->real)4))
         ((real_sub:real->real->real)
          ((real_div:real->real->real) (R:real)
          ((real_of_num:num->real)2))
         ((real_div:real->real->real) (D:real)
         ((real_of_num:num->real)2))) \/
         (x:real) =
         (real_add:real->real->real)
         ((real_sub:real->real->real)
          ((real_div:real->real->real) ((real_neg:real->real) (a:real))
          ((real_of_num:num->real)4))
         ((real_div:real->real->real) (R:real)
         ((real_of_num:num->real)2)))
         ((real_div:real->real->real) (E:real)
         ((real_of_num:num->real)2)) \/
         (x:real) =
         (real_sub:real->real->real)
         ((real_sub:real->real->real)
          ((real_div:real->real->real) ((real_neg:real->real) (a:real))
          ((real_of_num:num->real)4))
         ((real_div:real->real->real) (R:real)
         ((real_of_num:num->real)2)))
         ((real_div:real->real->real) (E:real)
         ((real_of_num:num->real)2)))
    ==> (real_add:real->real->real)
        ((real_pow:real->num->real) (x:real) 4)
        ((real_add:real->real->real)
         ((real_mul:real->real->real) (a:real)
         ((real_pow:real->num->real) (x:real) 3))
        ((real_add:real->real->real)
         ((real_mul:real->real->real) (b:real)
         ((real_pow:real->num->real) (x:real) 2))
        ((real_add:real->real->real)
         ((real_mul:real->real->real) (c:real) (x:real))
        (d:real)))) =
        (real_of_num:num->real)0 [8] by CONV_TAC REAL_FIELD;
    (real_add:real->real->real)
    ((real_sub:real->real->real)
     ((real_pow:real->num->real) (y:real) 3)
    ((real_mul:real->real->real) (b:real)
    ((real_pow:real->num->real) (y:real) 2)))
    ((real_add:real->real->real)
     ((real_sub:real->real->real)
      ((real_mul:real->real->real)
       ((real_sub:real->real->real)
        ((real_mul:real->real->real) (a:real) (c:real))
       ((real_mul:real->real->real) ((real_of_num:num->real)4)
       (d:real)))
      (y:real))
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) (a:real) 2)
     (d:real)))
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)4)
     ((real_mul:real->real->real) (b:real) (d:real)))
    ((real_pow:real->num->real) (c:real) 2))) =
    (real_of_num:num->real)0 /\
    (real_pow:real->num->real) (R:real) 2 =
    (real_add:real->real->real)
    ((real_sub:real->real->real)
     ((real_div:real->real->real)
      ((real_pow:real->num->real) (a:real) 2)
     ((real_of_num:num->real)4))
    (b:real))
    (y:real) /\
    (real_pow:real->num->real) (s:real) 2 =
    (real_sub:real->real->real) ((real_pow:real->num->real) (y:real) 2)
    ((real_mul:real->real->real) ((real_of_num:num->real)4) (d:real)) /\
    (real_pow:real->num->real) (D:real) 2 =
    (real_add:real->real->real)
    ((real_sub:real->real->real)
     ((real_sub:real->real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)3)
      ((real_div:real->real->real)
       ((real_pow:real->num->real) (a:real) 2)
      ((real_of_num:num->real)4)))
     ((real_pow:real->num->real) (R:real) 2))
    ((real_mul:real->real->real) ((real_of_num:num->real)2) (b:real)))
    ((real_div:real->real->real)
     ((real_sub:real->real->real)
      ((real_sub:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)4)
       ((real_mul:real->real->real) (a:real) (b:real)))
      ((real_mul:real->real->real) ((real_of_num:num->real)8) (c:real)))
     ((real_pow:real->num->real) (a:real) 3))
    ((real_mul:real->real->real) ((real_of_num:num->real)4) (R:real))) /\
    (real_pow:real->num->real) (E:real) 2 =
    (real_sub:real->real->real)
    ((real_sub:real->real->real)
     ((real_sub:real->real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)3)
      ((real_div:real->real->real)
       ((real_pow:real->num->real) (a:real) 2)
      ((real_of_num:num->real)4)))
     ((real_pow:real->num->real) (R:real) 2))
    ((real_mul:real->real->real) ((real_of_num:num->real)2) (b:real)))
    ((real_div:real->real->real)
     ((real_sub:real->real->real)
      ((real_sub:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)4)
       ((real_mul:real->real->real) (a:real) (b:real)))
      ((real_mul:real->real->real) ((real_of_num:num->real)8) (c:real)))
     ((real_pow:real->num->real) (a:real) 3))
    ((real_mul:real->real->real) ((real_of_num:num->real)4) (R:real))) /\
    ((x:real) =
     (real_add:real->real->real)
     ((real_div:real->real->real) ((real_neg:real->real) (a:real))
     ((real_of_num:num->real)4))
     ((real_add:real->real->real)
      ((real_div:real->real->real) (R:real) ((real_of_num:num->real)2))
     ((real_div:real->real->real) (D:real) ((real_of_num:num->real)2))) \/
     (x:real) =
     (real_add:real->real->real)
     ((real_div:real->real->real) ((real_neg:real->real) (a:real))
     ((real_of_num:num->real)4))
     ((real_sub:real->real->real)
      ((real_div:real->real->real) (R:real) ((real_of_num:num->real)2))
     ((real_div:real->real->real) (D:real) ((real_of_num:num->real)2))) \/
     (x:real) =
     (real_add:real->real->real)
     ((real_sub:real->real->real)
      ((real_div:real->real->real) ((real_neg:real->real) (a:real))
      ((real_of_num:num->real)4))
     ((real_div:real->real->real) (R:real) ((real_of_num:num->real)2)))
     ((real_div:real->real->real) (E:real) ((real_of_num:num->real)2)) \/
     (x:real) =
     (real_sub:real->real->real)
     ((real_sub:real->real->real)
      ((real_div:real->real->real) ((real_neg:real->real) (a:real))
      ((real_of_num:num->real)4))
     ((real_div:real->real->real) (R:real) ((real_of_num:num->real)2)))
     ((real_div:real->real->real) (E:real) ((real_of_num:num->real)2)))
    ==> (real_add:real->real->real)
        ((real_pow:real->num->real) (x:real) 4)
        ((real_add:real->real->real)
         ((real_mul:real->real->real) (a:real)
         ((real_pow:real->num->real) (x:real) 3))
        ((real_add:real->real->real)
         ((real_mul:real->real->real) (b:real)
         ((real_pow:real->num->real) (x:real) 2))
        ((real_add:real->real->real)
         ((real_mul:real->real->real) (c:real) (x:real))
        (d:real)))) =
        (real_of_num:num->real)0 [9]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),7,8;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),7,9;
qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,6;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Even this works --- great, that's nearly what we wanted.                  *)
(* ------------------------------------------------------------------------- *)

let QUARTIC_CASES = Miz3_inline.prove
 (`y pow 3 - b * y pow 2 + (a * c - &4 * d) * y -
   a pow 2 * d + &4 * b * d - c pow 2 = &0 /\
   R pow 2 = a pow 2 / &4 - b + y /\
   s pow 2 = y pow 2 - &4 * d /\
   (D pow 2 = if R = &0 then &3 * a pow 2 / &4 - &2 * b + &2 * s
              else &3 * a pow 2 / &4 - R pow 2 - &2 * b +
                   (&4 * a * b - &8 * c - a pow 3) / (&4 * R)) /\
   (E pow 2 = if R = &0 then &3 * a pow 2 / &4 - &2 * b - &2 * s
              else &3 * a pow 2 / &4 - R pow 2 - &2 * b -
             (&4 * a * b - &8 * c - a pow 3) / (&4 * R))
   ==> (x pow 4 + a * x pow 3 + b * x pow 2 + c * x + d = &0 <=>
        x = --a / &4 + R / &2 + D / &2 \/
        x = --a / &4 + R / &2 - D / &2 \/
        x = --a / &4 - R / &2 + E / &2 \/
        x = --a / &4 - R / &2 - E / &2)`,
  ("@binding:100/quartic.ml:163:4:QUARTIC_CASES:0", {miz|parameter y s b c d D x a R E be real;
(real_add:real->real->real)
((real_sub:real->real->real) ((real_pow:real->num->real) (y:real) 3)
((real_mul:real->real->real) (b:real)
((real_pow:real->num->real) (y:real) 2)))
((real_add:real->real->real)
 ((real_sub:real->real->real)
  ((real_mul:real->real->real)
   ((real_sub:real->real->real)
    ((real_mul:real->real->real) (a:real) (c:real))
   ((real_mul:real->real->real) ((real_of_num:num->real)4) (d:real)))
  (y:real))
 ((real_mul:real->real->real) ((real_pow:real->num->real) (a:real) 2)
 (d:real)))
((real_sub:real->real->real)
 ((real_mul:real->real->real) ((real_of_num:num->real)4)
 ((real_mul:real->real->real) (b:real) (d:real)))
((real_pow:real->num->real) (c:real) 2))) =
(real_of_num:num->real)0 /\
(real_pow:real->num->real) (R:real) 2 =
(real_add:real->real->real)
((real_sub:real->real->real)
 ((real_div:real->real->real) ((real_pow:real->num->real) (a:real) 2)
 ((real_of_num:num->real)4))
(b:real))
(y:real) /\
(real_pow:real->num->real) (s:real) 2 =
(real_sub:real->real->real) ((real_pow:real->num->real) (y:real) 2)
((real_mul:real->real->real) ((real_of_num:num->real)4) (d:real)) /\
(real_pow:real->num->real) (D:real) 2 =
(if (R:real) = (real_of_num:num->real)0
 then (real_add:real->real->real)
      ((real_sub:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)3)
       ((real_div:real->real->real)
        ((real_pow:real->num->real) (a:real) 2)
       ((real_of_num:num->real)4)))
      ((real_mul:real->real->real) ((real_of_num:num->real)2) (b:real)))
      ((real_mul:real->real->real) ((real_of_num:num->real)2) (s:real))
 else (real_add:real->real->real)
      ((real_sub:real->real->real)
       ((real_sub:real->real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)3)
        ((real_div:real->real->real)
         ((real_pow:real->num->real) (a:real) 2)
        ((real_of_num:num->real)4)))
       ((real_pow:real->num->real) (R:real) 2))
      ((real_mul:real->real->real) ((real_of_num:num->real)2) (b:real)))
      ((real_div:real->real->real)
       ((real_sub:real->real->real)
        ((real_sub:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((real_mul:real->real->real) (a:real) (b:real)))
        ((real_mul:real->real->real) ((real_of_num:num->real)8)
        (c:real)))
       ((real_pow:real->num->real) (a:real) 3))
      ((real_mul:real->real->real) ((real_of_num:num->real)4) (R:real)))) /\
(real_pow:real->num->real) (E:real) 2 =
(if (R:real) = (real_of_num:num->real)0
 then (real_sub:real->real->real)
      ((real_sub:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)3)
       ((real_div:real->real->real)
        ((real_pow:real->num->real) (a:real) 2)
       ((real_of_num:num->real)4)))
      ((real_mul:real->real->real) ((real_of_num:num->real)2) (b:real)))
      ((real_mul:real->real->real) ((real_of_num:num->real)2) (s:real))
 else (real_sub:real->real->real)
      ((real_sub:real->real->real)
       ((real_sub:real->real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)3)
        ((real_div:real->real->real)
         ((real_pow:real->num->real) (a:real) 2)
        ((real_of_num:num->real)4)))
       ((real_pow:real->num->real) (R:real) 2))
      ((real_mul:real->real->real) ((real_of_num:num->real)2) (b:real)))
      ((real_div:real->real->real)
       ((real_sub:real->real->real)
        ((real_sub:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((real_mul:real->real->real) (a:real) (b:real)))
        ((real_mul:real->real->real) ((real_of_num:num->real)8)
        (c:real)))
       ((real_pow:real->num->real) (a:real) 3))
      ((real_mul:real->real->real) ((real_of_num:num->real)4) (R:real))))
==> ((real_add:real->real->real)
     ((real_pow:real->num->real) (x:real) 4)
     ((real_add:real->real->real)
      ((real_mul:real->real->real) (a:real)
      ((real_pow:real->num->real) (x:real) 3))
     ((real_add:real->real->real)
      ((real_mul:real->real->real) (b:real)
      ((real_pow:real->num->real) (x:real) 2))
     ((real_add:real->real->real)
      ((real_mul:real->real->real) (c:real) (x:real))
     (d:real)))) =
     (real_of_num:num->real)0) =
    ((x:real) =
     (real_add:real->real->real)
     ((real_div:real->real->real) ((real_neg:real->real) (a:real))
     ((real_of_num:num->real)4))
     ((real_add:real->real->real)
      ((real_div:real->real->real) (R:real) ((real_of_num:num->real)2))
     ((real_div:real->real->real) (D:real) ((real_of_num:num->real)2))) \/
     (x:real) =
     (real_add:real->real->real)
     ((real_div:real->real->real) ((real_neg:real->real) (a:real))
     ((real_of_num:num->real)4))
     ((real_sub:real->real->real)
      ((real_div:real->real->real) (R:real) ((real_of_num:num->real)2))
     ((real_div:real->real->real) (D:real) ((real_of_num:num->real)2))) \/
     (x:real) =
     (real_add:real->real->real)
     ((real_sub:real->real->real)
      ((real_div:real->real->real) ((real_neg:real->real) (a:real))
      ((real_of_num:num->real)4))
     ((real_div:real->real->real) (R:real) ((real_of_num:num->real)2)))
     ((real_div:real->real->real) (E:real) ((real_of_num:num->real)2)) \/
     (x:real) =
     (real_sub:real->real->real)
     ((real_sub:real->real->real)
      ((real_div:real->real->real) ((real_neg:real->real) (a:real))
      ((real_of_num:num->real)4))
     ((real_div:real->real->real) (R:real) ((real_of_num:num->real)2)))
     ((real_div:real->real->real) (E:real) ((real_of_num:num->real)2))) [1]
proof
  (R:real) = (real_of_num:num->real)0
  ==> (real_add:real->real->real)
      ((real_sub:real->real->real)
       ((real_pow:real->num->real) (y:real) 3)
      ((real_mul:real->real->real) (b:real)
      ((real_pow:real->num->real) (y:real) 2)))
      ((real_add:real->real->real)
       ((real_sub:real->real->real)
        ((real_mul:real->real->real)
         ((real_sub:real->real->real)
          ((real_mul:real->real->real) (a:real) (c:real))
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         (d:real)))
        (y:real))
       ((real_mul:real->real->real)
        ((real_pow:real->num->real) (a:real) 2)
       (d:real)))
      ((real_sub:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)4)
       ((real_mul:real->real->real) (b:real) (d:real)))
      ((real_pow:real->num->real) (c:real) 2))) =
      (real_of_num:num->real)0 /\
      (real_pow:real->num->real) (R:real) 2 =
      (real_add:real->real->real)
      ((real_sub:real->real->real)
       ((real_div:real->real->real)
        ((real_pow:real->num->real) (a:real) 2)
       ((real_of_num:num->real)4))
      (b:real))
      (y:real) /\
      (real_pow:real->num->real) (s:real) 2 =
      (real_sub:real->real->real)
      ((real_pow:real->num->real) (y:real) 2)
      ((real_mul:real->real->real) ((real_of_num:num->real)4) (d:real)) /\
      (real_pow:real->num->real) (D:real) 2 =
      (real_add:real->real->real)
      ((real_sub:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)3)
       ((real_div:real->real->real)
        ((real_pow:real->num->real) (a:real) 2)
       ((real_of_num:num->real)4)))
      ((real_mul:real->real->real) ((real_of_num:num->real)2) (b:real)))
      ((real_mul:real->real->real) ((real_of_num:num->real)2) (s:real)) /\
      (real_pow:real->num->real) (E:real) 2 =
      (if (T:bool)
       then (real_sub:real->real->real)
            ((real_sub:real->real->real)
             ((real_mul:real->real->real) ((real_of_num:num->real)3)
             ((real_div:real->real->real)
              ((real_pow:real->num->real) (a:real) 2)
             ((real_of_num:num->real)4)))
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            (b:real)))
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            (s:real))
       else (real_sub:real->real->real)
            ((real_sub:real->real->real)
             ((real_sub:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)3)
              ((real_div:real->real->real)
               ((real_pow:real->num->real) (a:real) 2)
              ((real_of_num:num->real)4)))
             ((real_pow:real->num->real) (R:real) 2))
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            (b:real)))
            ((real_div:real->real->real)
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_mul:real->real->real) ((real_of_num:num->real)4)
               ((real_mul:real->real->real) (a:real) (b:real)))
              ((real_mul:real->real->real) ((real_of_num:num->real)8)
              (c:real)))
             ((real_pow:real->num->real) (a:real) 3))
            ((real_mul:real->real->real) ((real_of_num:num->real)4)
            (R:real))))
  ==> ((real_add:real->real->real)
       ((real_pow:real->num->real) (x:real) 4)
       ((real_add:real->real->real)
        ((real_mul:real->real->real) (a:real)
        ((real_pow:real->num->real) (x:real) 3))
       ((real_add:real->real->real)
        ((real_mul:real->real->real) (b:real)
        ((real_pow:real->num->real) (x:real) 2))
       ((real_add:real->real->real)
        ((real_mul:real->real->real) (c:real) (x:real))
       (d:real)))) =
       (real_of_num:num->real)0) =
      ((x:real) =
       (real_add:real->real->real)
       ((real_div:real->real->real) ((real_neg:real->real) (a:real))
       ((real_of_num:num->real)4))
       ((real_add:real->real->real)
        ((real_div:real->real->real) (R:real)
        ((real_of_num:num->real)2))
       ((real_div:real->real->real) (D:real)
       ((real_of_num:num->real)2))) \/
       (x:real) =
       (real_add:real->real->real)
       ((real_div:real->real->real) ((real_neg:real->real) (a:real))
       ((real_of_num:num->real)4))
       ((real_sub:real->real->real)
        ((real_div:real->real->real) (R:real)
        ((real_of_num:num->real)2))
       ((real_div:real->real->real) (D:real)
       ((real_of_num:num->real)2))) \/
       (x:real) =
       (real_add:real->real->real)
       ((real_sub:real->real->real)
        ((real_div:real->real->real) ((real_neg:real->real) (a:real))
        ((real_of_num:num->real)4))
       ((real_div:real->real->real) (R:real)
       ((real_of_num:num->real)2)))
       ((real_div:real->real->real) (E:real)
       ((real_of_num:num->real)2)) \/
       (x:real) =
       (real_sub:real->real->real)
       ((real_sub:real->real->real)
        ((real_div:real->real->real) ((real_neg:real->real) (a:real))
        ((real_of_num:num->real)4))
       ((real_div:real->real->real) (R:real)
       ((real_of_num:num->real)2)))
       ((real_div:real->real->real) (E:real)
       ((real_of_num:num->real)2))) [2]
  proof
    assume (R:real) = (real_of_num:num->real)0 [3];
    (R:real) = (real_of_num:num->real)0
    ==> (real_add:real->real->real)
        ((real_sub:real->real->real)
         ((real_pow:real->num->real) (y:real) 3)
        ((real_mul:real->real->real) (b:real)
        ((real_pow:real->num->real) (y:real) 2)))
        ((real_add:real->real->real)
         ((real_sub:real->real->real)
          ((real_mul:real->real->real)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real) (a:real) (c:real))
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           (d:real)))
          (y:real))
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) (a:real) 2)
         (d:real)))
        ((real_sub:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((real_mul:real->real->real) (b:real) (d:real)))
        ((real_pow:real->num->real) (c:real) 2))) =
        (real_of_num:num->real)0 /\
        (real_pow:real->num->real) ((real_of_num:num->real)0) 2 =
        (real_add:real->real->real)
        ((real_sub:real->real->real)
         ((real_div:real->real->real)
          ((real_pow:real->num->real) (a:real) 2)
         ((real_of_num:num->real)4))
        (b:real))
        (y:real) /\
        (real_pow:real->num->real) (s:real) 2 =
        (real_sub:real->real->real)
        ((real_pow:real->num->real) (y:real) 2)
        ((real_mul:real->real->real) ((real_of_num:num->real)4)
        (d:real)) /\
        (real_pow:real->num->real) (D:real) 2 =
        (real_add:real->real->real)
        ((real_sub:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)3)
         ((real_div:real->real->real)
          ((real_pow:real->num->real) (a:real) 2)
         ((real_of_num:num->real)4)))
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        (b:real)))
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        (s:real)) /\
        (real_pow:real->num->real) (E:real) 2 =
        (real_sub:real->real->real)
        ((real_sub:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)3)
         ((real_div:real->real->real)
          ((real_pow:real->num->real) (a:real) 2)
         ((real_of_num:num->real)4)))
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        (b:real)))
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        (s:real))
    ==> ((real_add:real->real->real)
         ((real_pow:real->num->real) (x:real) 4)
         ((real_add:real->real->real)
          ((real_mul:real->real->real) (a:real)
          ((real_pow:real->num->real) (x:real) 3))
         ((real_add:real->real->real)
          ((real_mul:real->real->real) (b:real)
          ((real_pow:real->num->real) (x:real) 2))
         ((real_add:real->real->real)
          ((real_mul:real->real->real) (c:real) (x:real))
         (d:real)))) =
         (real_of_num:num->real)0) =
        ((x:real) =
         (real_add:real->real->real)
         ((real_div:real->real->real) ((real_neg:real->real) (a:real))
         ((real_of_num:num->real)4))
         ((real_add:real->real->real)
          ((real_div:real->real->real) ((real_of_num:num->real)0)
          ((real_of_num:num->real)2))
         ((real_div:real->real->real) (D:real)
         ((real_of_num:num->real)2))) \/
         (x:real) =
         (real_add:real->real->real)
         ((real_div:real->real->real) ((real_neg:real->real) (a:real))
         ((real_of_num:num->real)4))
         ((real_sub:real->real->real)
          ((real_div:real->real->real) ((real_of_num:num->real)0)
          ((real_of_num:num->real)2))
         ((real_div:real->real->real) (D:real)
         ((real_of_num:num->real)2))) \/
         (x:real) =
         (real_add:real->real->real)
         ((real_sub:real->real->real)
          ((real_div:real->real->real) ((real_neg:real->real) (a:real))
          ((real_of_num:num->real)4))
         ((real_div:real->real->real) ((real_of_num:num->real)0)
         ((real_of_num:num->real)2)))
         ((real_div:real->real->real) (E:real)
         ((real_of_num:num->real)2)) \/
         (x:real) =
         (real_sub:real->real->real)
         ((real_sub:real->real->real)
          ((real_div:real->real->real) ((real_neg:real->real) (a:real))
          ((real_of_num:num->real)4))
         ((real_div:real->real->real) ((real_of_num:num->real)0)
         ((real_of_num:num->real)2)))
         ((real_div:real->real->real) (E:real)
         ((real_of_num:num->real)2))) [4] from CONV_TAC REAL_FIELD;
    (real_add:real->real->real)
    ((real_sub:real->real->real)
     ((real_pow:real->num->real) (y:real) 3)
    ((real_mul:real->real->real) (b:real)
    ((real_pow:real->num->real) (y:real) 2)))
    ((real_add:real->real->real)
     ((real_sub:real->real->real)
      ((real_mul:real->real->real)
       ((real_sub:real->real->real)
        ((real_mul:real->real->real) (a:real) (c:real))
       ((real_mul:real->real->real) ((real_of_num:num->real)4)
       (d:real)))
      (y:real))
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) (a:real) 2)
     (d:real)))
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)4)
     ((real_mul:real->real->real) (b:real) (d:real)))
    ((real_pow:real->num->real) (c:real) 2))) =
    (real_of_num:num->real)0 /\
    (real_pow:real->num->real) ((real_of_num:num->real)0) 2 =
    (real_add:real->real->real)
    ((real_sub:real->real->real)
     ((real_div:real->real->real)
      ((real_pow:real->num->real) (a:real) 2)
     ((real_of_num:num->real)4))
    (b:real))
    (y:real) /\
    (real_pow:real->num->real) (s:real) 2 =
    (real_sub:real->real->real) ((real_pow:real->num->real) (y:real) 2)
    ((real_mul:real->real->real) ((real_of_num:num->real)4) (d:real)) /\
    (real_pow:real->num->real) (D:real) 2 =
    (real_add:real->real->real)
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)3)
     ((real_div:real->real->real)
      ((real_pow:real->num->real) (a:real) 2)
     ((real_of_num:num->real)4)))
    ((real_mul:real->real->real) ((real_of_num:num->real)2) (b:real)))
    ((real_mul:real->real->real) ((real_of_num:num->real)2) (s:real)) /\
    (real_pow:real->num->real) (E:real) 2 =
    (real_sub:real->real->real)
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)3)
     ((real_div:real->real->real)
      ((real_pow:real->num->real) (a:real) 2)
     ((real_of_num:num->real)4)))
    ((real_mul:real->real->real) ((real_of_num:num->real)2) (b:real)))
    ((real_mul:real->real->real) ((real_of_num:num->real)2) (s:real))
    ==> ((real_add:real->real->real)
         ((real_pow:real->num->real) (x:real) 4)
         ((real_add:real->real->real)
          ((real_mul:real->real->real) (a:real)
          ((real_pow:real->num->real) (x:real) 3))
         ((real_add:real->real->real)
          ((real_mul:real->real->real) (b:real)
          ((real_pow:real->num->real) (x:real) 2))
         ((real_add:real->real->real)
          ((real_mul:real->real->real) (c:real) (x:real))
         (d:real)))) =
         (real_of_num:num->real)0) =
        ((x:real) =
         (real_add:real->real->real)
         ((real_div:real->real->real) ((real_neg:real->real) (a:real))
         ((real_of_num:num->real)4))
         ((real_add:real->real->real)
          ((real_div:real->real->real) ((real_of_num:num->real)0)
          ((real_of_num:num->real)2))
         ((real_div:real->real->real) (D:real)
         ((real_of_num:num->real)2))) \/
         (x:real) =
         (real_add:real->real->real)
         ((real_div:real->real->real) ((real_neg:real->real) (a:real))
         ((real_of_num:num->real)4))
         ((real_sub:real->real->real)
          ((real_div:real->real->real) ((real_of_num:num->real)0)
          ((real_of_num:num->real)2))
         ((real_div:real->real->real) (D:real)
         ((real_of_num:num->real)2))) \/
         (x:real) =
         (real_add:real->real->real)
         ((real_sub:real->real->real)
          ((real_div:real->real->real) ((real_neg:real->real) (a:real))
          ((real_of_num:num->real)4))
         ((real_div:real->real->real) ((real_of_num:num->real)0)
         ((real_of_num:num->real)2)))
         ((real_div:real->real->real) (E:real)
         ((real_of_num:num->real)2)) \/
         (x:real) =
         (real_sub:real->real->real)
         ((real_sub:real->real->real)
          ((real_div:real->real->real) ((real_neg:real->real) (a:real))
          ((real_of_num:num->real)4))
         ((real_div:real->real->real) ((real_of_num:num->real)0)
         ((real_of_num:num->real)2)))
         ((real_div:real->real->real) (E:real)
         ((real_of_num:num->real)2))) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),3,4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,5;
  ~((R:real) = (real_of_num:num->real)0)
  ==> (real_add:real->real->real)
      ((real_sub:real->real->real)
       ((real_pow:real->num->real) (y:real) 3)
      ((real_mul:real->real->real) (b:real)
      ((real_pow:real->num->real) (y:real) 2)))
      ((real_add:real->real->real)
       ((real_sub:real->real->real)
        ((real_mul:real->real->real)
         ((real_sub:real->real->real)
          ((real_mul:real->real->real) (a:real) (c:real))
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         (d:real)))
        (y:real))
       ((real_mul:real->real->real)
        ((real_pow:real->num->real) (a:real) 2)
       (d:real)))
      ((real_sub:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)4)
       ((real_mul:real->real->real) (b:real) (d:real)))
      ((real_pow:real->num->real) (c:real) 2))) =
      (real_of_num:num->real)0 /\
      (real_pow:real->num->real) (R:real) 2 =
      (real_add:real->real->real)
      ((real_sub:real->real->real)
       ((real_div:real->real->real)
        ((real_pow:real->num->real) (a:real) 2)
       ((real_of_num:num->real)4))
      (b:real))
      (y:real) /\
      (real_pow:real->num->real) (s:real) 2 =
      (real_sub:real->real->real)
      ((real_pow:real->num->real) (y:real) 2)
      ((real_mul:real->real->real) ((real_of_num:num->real)4) (d:real)) /\
      (real_pow:real->num->real) (D:real) 2 =
      (real_add:real->real->real)
      ((real_sub:real->real->real)
       ((real_sub:real->real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)3)
        ((real_div:real->real->real)
         ((real_pow:real->num->real) (a:real) 2)
        ((real_of_num:num->real)4)))
       ((real_pow:real->num->real) (R:real) 2))
      ((real_mul:real->real->real) ((real_of_num:num->real)2) (b:real)))
      ((real_div:real->real->real)
       ((real_sub:real->real->real)
        ((real_sub:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((real_mul:real->real->real) (a:real) (b:real)))
        ((real_mul:real->real->real) ((real_of_num:num->real)8)
        (c:real)))
       ((real_pow:real->num->real) (a:real) 3))
      ((real_mul:real->real->real) ((real_of_num:num->real)4) (R:real))) /\
      (real_pow:real->num->real) (E:real) 2 =
      (if (F:bool)
       then (real_sub:real->real->real)
            ((real_sub:real->real->real)
             ((real_mul:real->real->real) ((real_of_num:num->real)3)
             ((real_div:real->real->real)
              ((real_pow:real->num->real) (a:real) 2)
             ((real_of_num:num->real)4)))
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            (b:real)))
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            (s:real))
       else (real_sub:real->real->real)
            ((real_sub:real->real->real)
             ((real_sub:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)3)
              ((real_div:real->real->real)
               ((real_pow:real->num->real) (a:real) 2)
              ((real_of_num:num->real)4)))
             ((real_pow:real->num->real) (R:real) 2))
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            (b:real)))
            ((real_div:real->real->real)
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_mul:real->real->real) ((real_of_num:num->real)4)
               ((real_mul:real->real->real) (a:real) (b:real)))
              ((real_mul:real->real->real) ((real_of_num:num->real)8)
              (c:real)))
             ((real_pow:real->num->real) (a:real) 3))
            ((real_mul:real->real->real) ((real_of_num:num->real)4)
            (R:real))))
  ==> ((real_add:real->real->real)
       ((real_pow:real->num->real) (x:real) 4)
       ((real_add:real->real->real)
        ((real_mul:real->real->real) (a:real)
        ((real_pow:real->num->real) (x:real) 3))
       ((real_add:real->real->real)
        ((real_mul:real->real->real) (b:real)
        ((real_pow:real->num->real) (x:real) 2))
       ((real_add:real->real->real)
        ((real_mul:real->real->real) (c:real) (x:real))
       (d:real)))) =
       (real_of_num:num->real)0) =
      ((x:real) =
       (real_add:real->real->real)
       ((real_div:real->real->real) ((real_neg:real->real) (a:real))
       ((real_of_num:num->real)4))
       ((real_add:real->real->real)
        ((real_div:real->real->real) (R:real)
        ((real_of_num:num->real)2))
       ((real_div:real->real->real) (D:real)
       ((real_of_num:num->real)2))) \/
       (x:real) =
       (real_add:real->real->real)
       ((real_div:real->real->real) ((real_neg:real->real) (a:real))
       ((real_of_num:num->real)4))
       ((real_sub:real->real->real)
        ((real_div:real->real->real) (R:real)
        ((real_of_num:num->real)2))
       ((real_div:real->real->real) (D:real)
       ((real_of_num:num->real)2))) \/
       (x:real) =
       (real_add:real->real->real)
       ((real_sub:real->real->real)
        ((real_div:real->real->real) ((real_neg:real->real) (a:real))
        ((real_of_num:num->real)4))
       ((real_div:real->real->real) (R:real)
       ((real_of_num:num->real)2)))
       ((real_div:real->real->real) (E:real)
       ((real_of_num:num->real)2)) \/
       (x:real) =
       (real_sub:real->real->real)
       ((real_sub:real->real->real)
        ((real_div:real->real->real) ((real_neg:real->real) (a:real))
        ((real_of_num:num->real)4))
       ((real_div:real->real->real) (R:real)
       ((real_of_num:num->real)2)))
       ((real_div:real->real->real) (E:real)
       ((real_of_num:num->real)2))) [6]
  proof
    assume ~((R:real) = (real_of_num:num->real)0) [7];
    ~((R:real) = (real_of_num:num->real)0)
    ==> (real_add:real->real->real)
        ((real_sub:real->real->real)
         ((real_pow:real->num->real) (y:real) 3)
        ((real_mul:real->real->real) (b:real)
        ((real_pow:real->num->real) (y:real) 2)))
        ((real_add:real->real->real)
         ((real_sub:real->real->real)
          ((real_mul:real->real->real)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real) (a:real) (c:real))
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           (d:real)))
          (y:real))
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) (a:real) 2)
         (d:real)))
        ((real_sub:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((real_mul:real->real->real) (b:real) (d:real)))
        ((real_pow:real->num->real) (c:real) 2))) =
        (real_of_num:num->real)0 /\
        (real_pow:real->num->real) (R:real) 2 =
        (real_add:real->real->real)
        ((real_sub:real->real->real)
         ((real_div:real->real->real)
          ((real_pow:real->num->real) (a:real) 2)
         ((real_of_num:num->real)4))
        (b:real))
        (y:real) /\
        (real_pow:real->num->real) (s:real) 2 =
        (real_sub:real->real->real)
        ((real_pow:real->num->real) (y:real) 2)
        ((real_mul:real->real->real) ((real_of_num:num->real)4)
        (d:real)) /\
        (real_pow:real->num->real) (D:real) 2 =
        (real_add:real->real->real)
        ((real_sub:real->real->real)
         ((real_sub:real->real->real)
          ((real_mul:real->real->real) ((real_of_num:num->real)3)
          ((real_div:real->real->real)
           ((real_pow:real->num->real) (a:real) 2)
          ((real_of_num:num->real)4)))
         ((real_pow:real->num->real) (R:real) 2))
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        (b:real)))
        ((real_div:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           ((real_mul:real->real->real) (a:real) (b:real)))
          ((real_mul:real->real->real) ((real_of_num:num->real)8)
          (c:real)))
         ((real_pow:real->num->real) (a:real) 3))
        ((real_mul:real->real->real) ((real_of_num:num->real)4)
        (R:real))) /\
        (real_pow:real->num->real) (E:real) 2 =
        (real_sub:real->real->real)
        ((real_sub:real->real->real)
         ((real_sub:real->real->real)
          ((real_mul:real->real->real) ((real_of_num:num->real)3)
          ((real_div:real->real->real)
           ((real_pow:real->num->real) (a:real) 2)
          ((real_of_num:num->real)4)))
         ((real_pow:real->num->real) (R:real) 2))
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        (b:real)))
        ((real_div:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           ((real_mul:real->real->real) (a:real) (b:real)))
          ((real_mul:real->real->real) ((real_of_num:num->real)8)
          (c:real)))
         ((real_pow:real->num->real) (a:real) 3))
        ((real_mul:real->real->real) ((real_of_num:num->real)4)
        (R:real)))
    ==> ((real_add:real->real->real)
         ((real_pow:real->num->real) (x:real) 4)
         ((real_add:real->real->real)
          ((real_mul:real->real->real) (a:real)
          ((real_pow:real->num->real) (x:real) 3))
         ((real_add:real->real->real)
          ((real_mul:real->real->real) (b:real)
          ((real_pow:real->num->real) (x:real) 2))
         ((real_add:real->real->real)
          ((real_mul:real->real->real) (c:real) (x:real))
         (d:real)))) =
         (real_of_num:num->real)0) =
        ((x:real) =
         (real_add:real->real->real)
         ((real_div:real->real->real) ((real_neg:real->real) (a:real))
         ((real_of_num:num->real)4))
         ((real_add:real->real->real)
          ((real_div:real->real->real) (R:real)
          ((real_of_num:num->real)2))
         ((real_div:real->real->real) (D:real)
         ((real_of_num:num->real)2))) \/
         (x:real) =
         (real_add:real->real->real)
         ((real_div:real->real->real) ((real_neg:real->real) (a:real))
         ((real_of_num:num->real)4))
         ((real_sub:real->real->real)
          ((real_div:real->real->real) (R:real)
          ((real_of_num:num->real)2))
         ((real_div:real->real->real) (D:real)
         ((real_of_num:num->real)2))) \/
         (x:real) =
         (real_add:real->real->real)
         ((real_sub:real->real->real)
          ((real_div:real->real->real) ((real_neg:real->real) (a:real))
          ((real_of_num:num->real)4))
         ((real_div:real->real->real) (R:real)
         ((real_of_num:num->real)2)))
         ((real_div:real->real->real) (E:real)
         ((real_of_num:num->real)2)) \/
         (x:real) =
         (real_sub:real->real->real)
         ((real_sub:real->real->real)
          ((real_div:real->real->real) ((real_neg:real->real) (a:real))
          ((real_of_num:num->real)4))
         ((real_div:real->real->real) (R:real)
         ((real_of_num:num->real)2)))
         ((real_div:real->real->real) (E:real)
         ((real_of_num:num->real)2))) [8] from CONV_TAC REAL_FIELD;
    (real_add:real->real->real)
    ((real_sub:real->real->real)
     ((real_pow:real->num->real) (y:real) 3)
    ((real_mul:real->real->real) (b:real)
    ((real_pow:real->num->real) (y:real) 2)))
    ((real_add:real->real->real)
     ((real_sub:real->real->real)
      ((real_mul:real->real->real)
       ((real_sub:real->real->real)
        ((real_mul:real->real->real) (a:real) (c:real))
       ((real_mul:real->real->real) ((real_of_num:num->real)4)
       (d:real)))
      (y:real))
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) (a:real) 2)
     (d:real)))
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)4)
     ((real_mul:real->real->real) (b:real) (d:real)))
    ((real_pow:real->num->real) (c:real) 2))) =
    (real_of_num:num->real)0 /\
    (real_pow:real->num->real) (R:real) 2 =
    (real_add:real->real->real)
    ((real_sub:real->real->real)
     ((real_div:real->real->real)
      ((real_pow:real->num->real) (a:real) 2)
     ((real_of_num:num->real)4))
    (b:real))
    (y:real) /\
    (real_pow:real->num->real) (s:real) 2 =
    (real_sub:real->real->real) ((real_pow:real->num->real) (y:real) 2)
    ((real_mul:real->real->real) ((real_of_num:num->real)4) (d:real)) /\
    (real_pow:real->num->real) (D:real) 2 =
    (real_add:real->real->real)
    ((real_sub:real->real->real)
     ((real_sub:real->real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)3)
      ((real_div:real->real->real)
       ((real_pow:real->num->real) (a:real) 2)
      ((real_of_num:num->real)4)))
     ((real_pow:real->num->real) (R:real) 2))
    ((real_mul:real->real->real) ((real_of_num:num->real)2) (b:real)))
    ((real_div:real->real->real)
     ((real_sub:real->real->real)
      ((real_sub:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)4)
       ((real_mul:real->real->real) (a:real) (b:real)))
      ((real_mul:real->real->real) ((real_of_num:num->real)8) (c:real)))
     ((real_pow:real->num->real) (a:real) 3))
    ((real_mul:real->real->real) ((real_of_num:num->real)4) (R:real))) /\
    (real_pow:real->num->real) (E:real) 2 =
    (real_sub:real->real->real)
    ((real_sub:real->real->real)
     ((real_sub:real->real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)3)
      ((real_div:real->real->real)
       ((real_pow:real->num->real) (a:real) 2)
      ((real_of_num:num->real)4)))
     ((real_pow:real->num->real) (R:real) 2))
    ((real_mul:real->real->real) ((real_of_num:num->real)2) (b:real)))
    ((real_div:real->real->real)
     ((real_sub:real->real->real)
      ((real_sub:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)4)
       ((real_mul:real->real->real) (a:real) (b:real)))
      ((real_mul:real->real->real) ((real_of_num:num->real)8) (c:real)))
     ((real_pow:real->num->real) (a:real) 3))
    ((real_mul:real->real->real) ((real_of_num:num->real)4) (R:real)))
    ==> ((real_add:real->real->real)
         ((real_pow:real->num->real) (x:real) 4)
         ((real_add:real->real->real)
          ((real_mul:real->real->real) (a:real)
          ((real_pow:real->num->real) (x:real) 3))
         ((real_add:real->real->real)
          ((real_mul:real->real->real) (b:real)
          ((real_pow:real->num->real) (x:real) 2))
         ((real_add:real->real->real)
          ((real_mul:real->real->real) (c:real) (x:real))
         (d:real)))) =
         (real_of_num:num->real)0) =
        ((x:real) =
         (real_add:real->real->real)
         ((real_div:real->real->real) ((real_neg:real->real) (a:real))
         ((real_of_num:num->real)4))
         ((real_add:real->real->real)
          ((real_div:real->real->real) (R:real)
          ((real_of_num:num->real)2))
         ((real_div:real->real->real) (D:real)
         ((real_of_num:num->real)2))) \/
         (x:real) =
         (real_add:real->real->real)
         ((real_div:real->real->real) ((real_neg:real->real) (a:real))
         ((real_of_num:num->real)4))
         ((real_sub:real->real->real)
          ((real_div:real->real->real) (R:real)
          ((real_of_num:num->real)2))
         ((real_div:real->real->real) (D:real)
         ((real_of_num:num->real)2))) \/
         (x:real) =
         (real_add:real->real->real)
         ((real_sub:real->real->real)
          ((real_div:real->real->real) ((real_neg:real->real) (a:real))
          ((real_of_num:num->real)4))
         ((real_div:real->real->real) (R:real)
         ((real_of_num:num->real)2)))
         ((real_div:real->real->real) (E:real)
         ((real_of_num:num->real)2)) \/
         (x:real) =
         (real_sub:real->real->real)
         ((real_sub:real->real->real)
          ((real_div:real->real->real) ((real_neg:real->real) (a:real))
          ((real_of_num:num->real)4))
         ((real_div:real->real->real) (R:real)
         ((real_of_num:num->real)2)))
         ((real_div:real->real->real) (E:real)
         ((real_of_num:num->real)2))) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),7,8;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),7,9;
qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,6;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* This is the automatic proof.                                              *)
(* ------------------------------------------------------------------------- *)

let QUARTIC_CASES = Miz3_inline.prove
 (`y pow 3 - b * y pow 2 + (a * c - &4 * d) * y -
   a pow 2 * d + &4 * b * d - c pow 2 = &0 /\
   R pow 2 = a pow 2 / &4 - b + y /\
   s pow 2 = y pow 2 - &4 * d /\
   (D pow 2 = if R = &0 then &3 * a pow 2 / &4 - &2 * b + &2 * s
              else &3 * a pow 2 / &4 - R pow 2 - &2 * b +
                   (&4 * a * b - &8 * c - a pow 3) / (&4 * R)) /\
   (E pow 2 = if R = &0 then &3 * a pow 2 / &4 - &2 * b - &2 * s
              else &3 * a pow 2 / &4 - R pow 2 - &2 * b -
             (&4 * a * b - &8 * c - a pow 3) / (&4 * R))
   ==> (x pow 4 + a * x pow 3 + b * x pow 2 + c * x + d = &0 <=>
        x = --a / &4 + R / &2 + D / &2 \/
        x = --a / &4 + R / &2 - D / &2 \/
        x = --a / &4 - R / &2 + E / &2 \/
        x = --a / &4 - R / &2 - E / &2)`,
  ("@binding:100/quartic.ml:186:4:QUARTIC_CASES:0", {miz|parameter y s b c d D x a R E be real;
(real_add:real->real->real)
((real_sub:real->real->real) ((real_pow:real->num->real) (y:real) 3)
((real_mul:real->real->real) (b:real)
((real_pow:real->num->real) (y:real) 2)))
((real_add:real->real->real)
 ((real_sub:real->real->real)
  ((real_mul:real->real->real)
   ((real_sub:real->real->real)
    ((real_mul:real->real->real) (a:real) (c:real))
   ((real_mul:real->real->real) ((real_of_num:num->real)4) (d:real)))
  (y:real))
 ((real_mul:real->real->real) ((real_pow:real->num->real) (a:real) 2)
 (d:real)))
((real_sub:real->real->real)
 ((real_mul:real->real->real) ((real_of_num:num->real)4)
 ((real_mul:real->real->real) (b:real) (d:real)))
((real_pow:real->num->real) (c:real) 2))) =
(real_of_num:num->real)0 /\
(real_pow:real->num->real) (R:real) 2 =
(real_add:real->real->real)
((real_sub:real->real->real)
 ((real_div:real->real->real) ((real_pow:real->num->real) (a:real) 2)
 ((real_of_num:num->real)4))
(b:real))
(y:real) /\
(real_pow:real->num->real) (s:real) 2 =
(real_sub:real->real->real) ((real_pow:real->num->real) (y:real) 2)
((real_mul:real->real->real) ((real_of_num:num->real)4) (d:real)) /\
(real_pow:real->num->real) (D:real) 2 =
(if (R:real) = (real_of_num:num->real)0
 then (real_add:real->real->real)
      ((real_sub:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)3)
       ((real_div:real->real->real)
        ((real_pow:real->num->real) (a:real) 2)
       ((real_of_num:num->real)4)))
      ((real_mul:real->real->real) ((real_of_num:num->real)2) (b:real)))
      ((real_mul:real->real->real) ((real_of_num:num->real)2) (s:real))
 else (real_add:real->real->real)
      ((real_sub:real->real->real)
       ((real_sub:real->real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)3)
        ((real_div:real->real->real)
         ((real_pow:real->num->real) (a:real) 2)
        ((real_of_num:num->real)4)))
       ((real_pow:real->num->real) (R:real) 2))
      ((real_mul:real->real->real) ((real_of_num:num->real)2) (b:real)))
      ((real_div:real->real->real)
       ((real_sub:real->real->real)
        ((real_sub:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((real_mul:real->real->real) (a:real) (b:real)))
        ((real_mul:real->real->real) ((real_of_num:num->real)8)
        (c:real)))
       ((real_pow:real->num->real) (a:real) 3))
      ((real_mul:real->real->real) ((real_of_num:num->real)4) (R:real)))) /\
(real_pow:real->num->real) (E:real) 2 =
(if (R:real) = (real_of_num:num->real)0
 then (real_sub:real->real->real)
      ((real_sub:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)3)
       ((real_div:real->real->real)
        ((real_pow:real->num->real) (a:real) 2)
       ((real_of_num:num->real)4)))
      ((real_mul:real->real->real) ((real_of_num:num->real)2) (b:real)))
      ((real_mul:real->real->real) ((real_of_num:num->real)2) (s:real))
 else (real_sub:real->real->real)
      ((real_sub:real->real->real)
       ((real_sub:real->real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)3)
        ((real_div:real->real->real)
         ((real_pow:real->num->real) (a:real) 2)
        ((real_of_num:num->real)4)))
       ((real_pow:real->num->real) (R:real) 2))
      ((real_mul:real->real->real) ((real_of_num:num->real)2) (b:real)))
      ((real_div:real->real->real)
       ((real_sub:real->real->real)
        ((real_sub:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((real_mul:real->real->real) (a:real) (b:real)))
        ((real_mul:real->real->real) ((real_of_num:num->real)8)
        (c:real)))
       ((real_pow:real->num->real) (a:real) 3))
      ((real_mul:real->real->real) ((real_of_num:num->real)4) (R:real))))
==> ((real_add:real->real->real)
     ((real_pow:real->num->real) (x:real) 4)
     ((real_add:real->real->real)
      ((real_mul:real->real->real) (a:real)
      ((real_pow:real->num->real) (x:real) 3))
     ((real_add:real->real->real)
      ((real_mul:real->real->real) (b:real)
      ((real_pow:real->num->real) (x:real) 2))
     ((real_add:real->real->real)
      ((real_mul:real->real->real) (c:real) (x:real))
     (d:real)))) =
     (real_of_num:num->real)0) =
    ((x:real) =
     (real_add:real->real->real)
     ((real_div:real->real->real) ((real_neg:real->real) (a:real))
     ((real_of_num:num->real)4))
     ((real_add:real->real->real)
      ((real_div:real->real->real) (R:real) ((real_of_num:num->real)2))
     ((real_div:real->real->real) (D:real) ((real_of_num:num->real)2))) \/
     (x:real) =
     (real_add:real->real->real)
     ((real_div:real->real->real) ((real_neg:real->real) (a:real))
     ((real_of_num:num->real)4))
     ((real_sub:real->real->real)
      ((real_div:real->real->real) (R:real) ((real_of_num:num->real)2))
     ((real_div:real->real->real) (D:real) ((real_of_num:num->real)2))) \/
     (x:real) =
     (real_add:real->real->real)
     ((real_sub:real->real->real)
      ((real_div:real->real->real) ((real_neg:real->real) (a:real))
      ((real_of_num:num->real)4))
     ((real_div:real->real->real) (R:real) ((real_of_num:num->real)2)))
     ((real_div:real->real->real) (E:real) ((real_of_num:num->real)2)) \/
     (x:real) =
     (real_sub:real->real->real)
     ((real_sub:real->real->real)
      ((real_div:real->real->real) ((real_neg:real->real) (a:real))
      ((real_of_num:num->real)4))
     ((real_div:real->real->real) (R:real) ((real_of_num:num->real)2)))
     ((real_div:real->real->real) (E:real) ((real_of_num:num->real)2))) [1] by CONV_TAC REAL_FIELD;
|miz}));;

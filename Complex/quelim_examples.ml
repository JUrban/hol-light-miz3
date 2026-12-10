(* ========================================================================= *)
(* Some examples of full complex quantifier elimination.                     *)
(* ========================================================================= *)

let th = time Miz3_inline.prove
 (`!x y. (x pow 2 = Cx(&2)) /\ (y pow 2 = Cx(&3))
         ==> ((x * y) pow 2 = Cx(&6))`,
  ("@binding:Complex/quelim_examples.ml:5:4:th:0", {miz|!(x:complex) (y:complex).
    (complex_pow:complex->num->complex) (x:complex) 2 =
    (Cx:real->complex) ((real_of_num:num->real)2) /\
    (complex_pow:complex->num->complex) (y:complex) 2 =
    (Cx:real->complex) ((real_of_num:num->real)3)
    ==> (complex_pow:complex->num->complex)
        ((complex_mul:complex->complex->complex) (x:complex)
        (y:complex))
        2 =
        (Cx:real->complex) ((real_of_num:num->real)6) [1] by CONV_TAC FULL_COMPLEX_QUELIM_CONV;
|miz}));;

let th = time Miz3_inline.prove
 (`!x a. (a pow 2 = Cx(&2)) /\ (x pow 2 + a * x + Cx(&1) = Cx(&0))
         ==> (x pow 4 + Cx(&1) = Cx(&0))`,
  ("@binding:Complex/quelim_examples.ml:10:4:th:0", {miz|!(x:complex) (a:complex).
    (complex_pow:complex->num->complex) (a:complex) 2 =
    (Cx:real->complex) ((real_of_num:num->real)2) /\
    (complex_add:complex->complex->complex)
    ((complex_pow:complex->num->complex) (x:complex) 2)
    ((complex_add:complex->complex->complex)
     ((complex_mul:complex->complex->complex) (a:complex) (x:complex))
    ((Cx:real->complex) ((real_of_num:num->real)1))) =
    (Cx:real->complex) ((real_of_num:num->real)0)
    ==> (complex_add:complex->complex->complex)
        ((complex_pow:complex->num->complex) (x:complex) 4)
        ((Cx:real->complex) ((real_of_num:num->real)1)) =
        (Cx:real->complex) ((real_of_num:num->real)0) [1] by CONV_TAC FULL_COMPLEX_QUELIM_CONV;
|miz}));;

let th = time Miz3_inline.prove
 (`!a x. (a pow 2 = Cx(&2)) /\ (x pow 2 + a * x + Cx(&1) = Cx(&0))
         ==> (x pow 4 + Cx(&1) = Cx(&0))`,
  ("@binding:Complex/quelim_examples.ml:15:4:th:0", {miz|!(a:complex) (x:complex).
    (complex_pow:complex->num->complex) (a:complex) 2 =
    (Cx:real->complex) ((real_of_num:num->real)2) /\
    (complex_add:complex->complex->complex)
    ((complex_pow:complex->num->complex) (x:complex) 2)
    ((complex_add:complex->complex->complex)
     ((complex_mul:complex->complex->complex) (a:complex) (x:complex))
    ((Cx:real->complex) ((real_of_num:num->real)1))) =
    (Cx:real->complex) ((real_of_num:num->real)0)
    ==> (complex_add:complex->complex->complex)
        ((complex_pow:complex->num->complex) (x:complex) 4)
        ((Cx:real->complex) ((real_of_num:num->real)1)) =
        (Cx:real->complex) ((real_of_num:num->real)0) [1] by CONV_TAC FULL_COMPLEX_QUELIM_CONV;
|miz}));;

let th = time Miz3_inline.prove
 (`~(?a x y. (a pow 2 = Cx(&2)) /\
             (x pow 2 + a * x + Cx(&1) = Cx(&0)) /\
             (y * (x pow 4 + Cx(&1)) + Cx(&1) = Cx(&0)))`,
  ("@binding:Complex/quelim_examples.ml:20:4:th:0", {miz|~(?(a:complex) (x:complex) (y:complex).
      (complex_pow:complex->num->complex) (a:complex) 2 =
      (Cx:real->complex) ((real_of_num:num->real)2) /\
      (complex_add:complex->complex->complex)
      ((complex_pow:complex->num->complex) (x:complex) 2)
      ((complex_add:complex->complex->complex)
       ((complex_mul:complex->complex->complex) (a:complex)
       (x:complex))
      ((Cx:real->complex) ((real_of_num:num->real)1))) =
      (Cx:real->complex) ((real_of_num:num->real)0) /\
      (complex_add:complex->complex->complex)
      ((complex_mul:complex->complex->complex) (y:complex)
      ((complex_add:complex->complex->complex)
       ((complex_pow:complex->num->complex) (x:complex) 4)
      ((Cx:real->complex) ((real_of_num:num->real)1))))
      ((Cx:real->complex) ((real_of_num:num->real)1)) =
      (Cx:real->complex) ((real_of_num:num->real)0)) [1] by CONV_TAC FULL_COMPLEX_QUELIM_CONV;
|miz}));;

let th = time Miz3_inline.prove
 (`!x. ?y. x pow 2 = y pow 3`,
  ("@binding:Complex/quelim_examples.ml:26:4:th:0", {miz|!(x:complex).
    ?(y:complex).
        (complex_pow:complex->num->complex) (x:complex) 2 =
        (complex_pow:complex->num->complex) (y:complex) 3 [1] by CONV_TAC FULL_COMPLEX_QUELIM_CONV;
|miz}));;

let th = time Miz3_inline.prove
 (`!x y z a b. (a + b) * (x - y + z) - (a - b) * (x + y + z) =
               Cx(&2) * (b * x + b * z - a * y)`,
  ("@binding:Complex/quelim_examples.ml:30:4:th:0", {miz|!(x:complex) (y:complex) (z:complex) (a:complex) (b:complex).
    (complex_sub:complex->complex->complex)
    ((complex_mul:complex->complex->complex)
     ((complex_add:complex->complex->complex) (a:complex) (b:complex))
    ((complex_add:complex->complex->complex)
     ((complex_sub:complex->complex->complex) (x:complex) (y:complex))
    (z:complex)))
    ((complex_mul:complex->complex->complex)
     ((complex_sub:complex->complex->complex) (a:complex) (b:complex))
    ((complex_add:complex->complex->complex) (x:complex)
    ((complex_add:complex->complex->complex) (y:complex) (z:complex)))) =
    (complex_mul:complex->complex->complex)
    ((Cx:real->complex) ((real_of_num:num->real)2))
    ((complex_add:complex->complex->complex)
     ((complex_mul:complex->complex->complex) (b:complex) (x:complex))
    ((complex_sub:complex->complex->complex)
     ((complex_mul:complex->complex->complex) (b:complex) (z:complex))
    ((complex_mul:complex->complex->complex) (a:complex) (y:complex)))) [1] by CONV_TAC FULL_COMPLEX_QUELIM_CONV;
|miz}));;

let th = time Miz3_inline.prove
 (`!a b. ~(a = b) ==> ?x y. (y * x pow 2 = a) /\ (y * x pow 2 + x = b)`,
  ("@binding:Complex/quelim_examples.ml:35:4:th:0", {miz|!(a:complex) (b:complex).
    ~((a:complex) = (b:complex))
    ==> (?(x:complex) (y:complex).
             (complex_mul:complex->complex->complex) (y:complex)
             ((complex_pow:complex->num->complex) (x:complex) 2) =
             (a:complex) /\
             (complex_add:complex->complex->complex)
             ((complex_mul:complex->complex->complex) (y:complex)
             ((complex_pow:complex->num->complex) (x:complex) 2))
             (x:complex) =
             (b:complex)) [1] by CONV_TAC FULL_COMPLEX_QUELIM_CONV;
|miz}));;

let th = time Miz3_inline.prove
 (`!a b c x y. (a * x pow 2 + b * x + c = Cx(&0)) /\
               (a * y pow 2 + b * y + c = Cx(&0)) /\
               ~(x = y)
               ==> (a * x * y = c) /\ (a * (x + y) + b = Cx(&0))`,
  ("@binding:Complex/quelim_examples.ml:39:4:th:0", {miz|!(a:complex) (b:complex) (c:complex) (x:complex) (y:complex).
    (complex_add:complex->complex->complex)
    ((complex_mul:complex->complex->complex) (a:complex)
    ((complex_pow:complex->num->complex) (x:complex) 2))
    ((complex_add:complex->complex->complex)
     ((complex_mul:complex->complex->complex) (b:complex) (x:complex))
    (c:complex)) =
    (Cx:real->complex) ((real_of_num:num->real)0) /\
    (complex_add:complex->complex->complex)
    ((complex_mul:complex->complex->complex) (a:complex)
    ((complex_pow:complex->num->complex) (y:complex) 2))
    ((complex_add:complex->complex->complex)
     ((complex_mul:complex->complex->complex) (b:complex) (y:complex))
    (c:complex)) =
    (Cx:real->complex) ((real_of_num:num->real)0) /\
    ~((x:complex) = (y:complex))
    ==> (complex_mul:complex->complex->complex) (a:complex)
        ((complex_mul:complex->complex->complex) (x:complex)
        (y:complex)) =
        (c:complex) /\
        (complex_add:complex->complex->complex)
        ((complex_mul:complex->complex->complex) (a:complex)
        ((complex_add:complex->complex->complex) (x:complex)
        (y:complex)))
        (b:complex) =
        (Cx:real->complex) ((real_of_num:num->real)0) [1] by CONV_TAC FULL_COMPLEX_QUELIM_CONV;
|miz}));;

let th = time Miz3_inline.prove
 (`~(!a b c x y. (a * x pow 2 + b * x + c = Cx(&0)) /\
                 (a * y pow 2 + b * y + c = Cx(&0))
                 ==> (a * x * y = c) /\ (a * (x + y) + b = Cx(&0)))`,
  ("@binding:Complex/quelim_examples.ml:46:4:th:0", {miz|~(!(a:complex) (b:complex) (c:complex) (x:complex) (y:complex).
      (complex_add:complex->complex->complex)
      ((complex_mul:complex->complex->complex) (a:complex)
      ((complex_pow:complex->num->complex) (x:complex) 2))
      ((complex_add:complex->complex->complex)
       ((complex_mul:complex->complex->complex) (b:complex)
       (x:complex))
      (c:complex)) =
      (Cx:real->complex) ((real_of_num:num->real)0) /\
      (complex_add:complex->complex->complex)
      ((complex_mul:complex->complex->complex) (a:complex)
      ((complex_pow:complex->num->complex) (y:complex) 2))
      ((complex_add:complex->complex->complex)
       ((complex_mul:complex->complex->complex) (b:complex)
       (y:complex))
      (c:complex)) =
      (Cx:real->complex) ((real_of_num:num->real)0)
      ==> (complex_mul:complex->complex->complex) (a:complex)
          ((complex_mul:complex->complex->complex) (x:complex)
          (y:complex)) =
          (c:complex) /\
          (complex_add:complex->complex->complex)
          ((complex_mul:complex->complex->complex) (a:complex)
          ((complex_add:complex->complex->complex) (x:complex)
          (y:complex)))
          (b:complex) =
          (Cx:real->complex) ((real_of_num:num->real)0)) [1] by CONV_TAC FULL_COMPLEX_QUELIM_CONV;
|miz}));;

(** geometric example from ``Algorithms for Computer Algebra'':
    right triangle where perp. bisector of hypotenuse passes through the
    right angle is isoseles.
 **)

let th = time Miz3_inline.prove
 (`!y_1 y_2 y_3 y_4.
     (y_1 = Cx(&2) * y_3) /\
     (y_2 = Cx(&2) * y_4) /\
     (y_1 * y_3 = y_2 * y_4)
     ==> (y_1 pow 2 = y_2 pow 2)`,
  ("@binding:Complex/quelim_examples.ml:57:4:th:0", {miz|!(y_1:complex) (y_2:complex) (y_3:complex) (y_4:complex).
    (y_1:complex) =
    (complex_mul:complex->complex->complex)
    ((Cx:real->complex) ((real_of_num:num->real)2))
    (y_3:complex) /\
    (y_2:complex) =
    (complex_mul:complex->complex->complex)
    ((Cx:real->complex) ((real_of_num:num->real)2))
    (y_4:complex) /\
    (complex_mul:complex->complex->complex) (y_1:complex) (y_3:complex) =
    (complex_mul:complex->complex->complex) (y_2:complex) (y_4:complex)
    ==> (complex_pow:complex->num->complex) (y_1:complex) 2 =
        (complex_pow:complex->num->complex) (y_2:complex) 2 [1] by CONV_TAC FULL_COMPLEX_QUELIM_CONV;
|miz}));;

(** geometric example: gradient condition for two lines to be non-parallel.
 **)

let th = time Miz3_inline.prove
 (`!a1 b1 c1 a2 b2 c2.
        ~(a1 * b2 = a2 * b1)
        ==> ?x y. (a1 * x + b1 * y = c1) /\ (a2 * x + b2 * y = c2)`,
  ("@binding:Complex/quelim_examples.ml:68:4:th:0", {miz|!(a1:complex) (b1:complex) (c1:complex) (a2:complex) (b2:complex) (c2:complex).
    ~((complex_mul:complex->complex->complex) (a1:complex) (b2:complex) =
      (complex_mul:complex->complex->complex) (a2:complex) (b1:complex))
    ==> (?(x:complex) (y:complex).
             (complex_add:complex->complex->complex)
             ((complex_mul:complex->complex->complex) (a1:complex)
             (x:complex))
             ((complex_mul:complex->complex->complex) (b1:complex)
             (y:complex)) =
             (c1:complex) /\
             (complex_add:complex->complex->complex)
             ((complex_mul:complex->complex->complex) (a2:complex)
             (x:complex))
             ((complex_mul:complex->complex->complex) (b2:complex)
             (y:complex)) =
             (c2:complex)) [1] by CONV_TAC FULL_COMPLEX_QUELIM_CONV;
|miz}));;

(*********** Apparently takes too long

let th = time prove
 (`!a b c x y. (a * x pow 2 + b * x + c = Cx(&0)) /\
               (a * y pow 2 + b * y + c = Cx(&0)) /\
               (!z. (a * z pow 2 + b * z + c = Cx(&0))
                    ==> (z = x) \/ (z = y))
               ==> (a * x * y = c) /\ (a * (x + y) + b = Cx(&0))`,
  CONV_TAC FULL_COMPLEX_QUELIM_CONV);;

*************)

(* ------------------------------------------------------------------------- *)
(* Any three points determine a circle. Not true in complex number version!  *)
(* ------------------------------------------------------------------------- *)

(******** And it takes a lot of memory!

let th = time prove
 (`~(!x1 y1 x2 y2 x3 y3.
        ?x0 y0. ((x1 - x0) pow 2 + (y1 - y0) pow 2 =
                 (x2 - x0) pow 2 + (y2 - y0) pow 2) /\
                ((x2 - x0) pow 2 + (y2 - y0) pow 2 =
                 (x3 - x0) pow 2 + (y3 - y0) pow 2))`,
  CONV_TAC FULL_COMPLEX_QUELIM_CONV);;

 **************)

(* ------------------------------------------------------------------------- *)
(* To show we don't need to consider only closed formulas.                   *)
(* Can eliminate some, then deal with the rest manually and painfully.       *)
(* ------------------------------------------------------------------------- *)

let th = time Miz3_inline.prove
 (`(?x y. (a * x pow 2 + b * x + c = Cx(&0)) /\
          (a * y pow 2 + b * y + c = Cx(&0)) /\
          ~(x = y)) <=>
   (a = Cx(&0)) /\ (b = Cx(&0)) /\ (c = Cx(&0)) \/
   ~(a = Cx(&0)) /\ ~(b pow 2 = Cx(&4) * a * c)`,
  ("@binding:Complex/quelim_examples.ml:107:4:th:0", {miz|parameter b a c be complex;
(?(x:complex) (y:complex).
     (complex_add:complex->complex->complex)
     ((complex_mul:complex->complex->complex) (a:complex)
     ((complex_pow:complex->num->complex) (x:complex) 2))
     ((complex_add:complex->complex->complex)
      ((complex_mul:complex->complex->complex) (b:complex) (x:complex))
     (c:complex)) =
     (Cx:real->complex) ((real_of_num:num->real)0) /\
     (complex_add:complex->complex->complex)
     ((complex_mul:complex->complex->complex) (a:complex)
     ((complex_pow:complex->num->complex) (y:complex) 2))
     ((complex_add:complex->complex->complex)
      ((complex_mul:complex->complex->complex) (b:complex) (y:complex))
     (c:complex)) =
     (Cx:real->complex) ((real_of_num:num->real)0) /\
     ~((x:complex) = (y:complex))) =
((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
 (b:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
 (c:complex) = (Cx:real->complex) ((real_of_num:num->real)0) \/
 ~((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) /\
 ~((complex_pow:complex->num->complex) (b:complex) 2 =
   (complex_mul:complex->complex->complex)
   ((Cx:real->complex) ((real_of_num:num->real)4))
   ((complex_mul:complex->complex->complex) (a:complex) (c:complex)))) [1]
proof
  (a:complex) = (Cx:real->complex) ((real_of_num:num->real)0)
  ==> (~((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) /\
       ((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
        ((b:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
         (c:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
         (~((b:complex) = (Cx:real->complex) ((real_of_num:num->real)0) \/
            (real_neg:real->real) ((real_of_num:num->real)1) =
            (real_of_num:num->real)0) \/
          ~((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0) \/
            (real_neg:real->real) ((real_of_num:num->real)2) =
            (real_of_num:num->real)0)) \/
         ~((b:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) /\
         ~((complex_add:complex->complex->complex)
           ((complex_mul:complex->complex->complex) (b:complex)
           ((complex_mul:complex->complex->complex) (b:complex)
           ((Cx:real->complex)
           ((real_neg:real->real) ((real_of_num:num->real)1)))))
           ((complex_mul:complex->complex->complex) (a:complex)
           ((complex_mul:complex->complex->complex) (c:complex)
           ((Cx:real->complex) ((real_of_num:num->real)2)))) =
           (Cx:real->complex) ((real_of_num:num->real)0))) \/
        ~((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) /\
        ~((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0) \/
          (complex_add:complex->complex->complex)
          ((complex_mul:complex->complex->complex) (b:complex)
          ((complex_mul:complex->complex->complex) (b:complex)
          ((Cx:real->complex) ((real_of_num:num->real)1))))
          ((complex_mul:complex->complex->complex) (a:complex)
          ((complex_mul:complex->complex->complex) (c:complex)
          ((Cx:real->complex)
          ((real_neg:real->real) ((real_of_num:num->real)4))))) =
          (Cx:real->complex) ((real_of_num:num->real)0))) \/
       ~((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) /\
       ((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
        ((b:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
         (c:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
         ~((c:complex) = (Cx:real->complex) ((real_of_num:num->real)0) \/
           (real_neg:real->real) ((real_of_num:num->real)1) =
           (real_of_num:num->real)0) \/
         ~((b:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) /\
         ~((complex_add:complex->complex->complex)
           ((complex_mul:complex->complex->complex) (b:complex)
           ((complex_mul:complex->complex->complex) (b:complex)
           ((complex_mul:complex->complex->complex) (c:complex)
           ((Cx:real->complex)
           ((real_neg:real->real) ((real_of_num:num->real)1))))))
           ((complex_mul:complex->complex->complex) (a:complex)
           ((complex_mul:complex->complex->complex) (c:complex)
           ((complex_mul:complex->complex->complex) (c:complex)
           ((Cx:real->complex) ((real_of_num:num->real)1))))) =
           (Cx:real->complex) ((real_of_num:num->real)0))) \/
        ~((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) /\
        (~((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0) \/
           (a:complex) = (Cx:real->complex) ((real_of_num:num->real)0) \/
           (complex_add:complex->complex->complex)
           ((complex_mul:complex->complex->complex) (b:complex)
           ((complex_mul:complex->complex->complex) (b:complex)
           ((complex_mul:complex->complex->complex) (c:complex)
           ((Cx:real->complex)
           ((real_neg:real->real) ((real_of_num:num->real)1))))))
           ((complex_mul:complex->complex->complex) (a:complex)
           ((complex_mul:complex->complex->complex) (c:complex)
           ((complex_mul:complex->complex->complex) (c:complex)
           ((Cx:real->complex) ((real_of_num:num->real)4))))) =
           (Cx:real->complex) ((real_of_num:num->real)0)) \/
         ~((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0) \/
           (a:complex) = (Cx:real->complex) ((real_of_num:num->real)0) \/
           (complex_add:complex->complex->complex)
           ((complex_mul:complex->complex->complex) (b:complex)
           ((complex_mul:complex->complex->complex) (b:complex)
           ((complex_mul:complex->complex->complex) (b:complex)
           ((Cx:real->complex)
           ((real_neg:real->real) ((real_of_num:num->real)1))))))
           ((complex_mul:complex->complex->complex) (a:complex)
           ((complex_mul:complex->complex->complex) (b:complex)
           ((complex_mul:complex->complex->complex) (c:complex)
           ((Cx:real->complex) ((real_of_num:num->real)4))))) =
           (Cx:real->complex) ((real_of_num:num->real)0)))) \/
       ((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
        ~((b:complex) = (Cx:real->complex) ((real_of_num:num->real)0))) /\
       ((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
        (b:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
        ~((c:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) /\
        (c:complex) = (Cx:real->complex) ((real_of_num:num->real)0) \/
        ~((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) /\
        (~((complex_add:complex->complex->complex)
           ((complex_mul:complex->complex->complex) (b:complex)
           ((complex_mul:complex->complex->complex) (b:complex)
           ((complex_mul:complex->complex->complex) (c:complex)
           ((Cx:real->complex)
           ((real_neg:real->real) ((real_of_num:num->real)1))))))
           ((complex_mul:complex->complex->complex) (a:complex)
           ((complex_mul:complex->complex->complex) (c:complex)
           ((complex_mul:complex->complex->complex) (c:complex)
           ((Cx:real->complex) ((real_of_num:num->real)1))))) =
           (Cx:real->complex) ((real_of_num:num->real)0)) \/
         ~((complex_add:complex->complex->complex)
           ((complex_mul:complex->complex->complex) (b:complex)
           ((complex_mul:complex->complex->complex) (b:complex)
           ((complex_mul:complex->complex->complex) (b:complex)
           ((Cx:real->complex)
           ((real_neg:real->real) ((real_of_num:num->real)1))))))
           ((complex_mul:complex->complex->complex) (a:complex)
           ((complex_mul:complex->complex->complex) (b:complex)
           ((complex_mul:complex->complex->complex) (c:complex)
           ((Cx:real->complex) ((real_of_num:num->real)2))))) =
           (Cx:real->complex) ((real_of_num:num->real)0)))) \/
       ((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
        (b:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
        (c:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) /\
       ((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
        ((b:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
         (c:complex) = (Cx:real->complex) ((real_of_num:num->real)0) \/
         ~((b:complex) = (Cx:real->complex) ((real_of_num:num->real)0))) \/
        ~((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0)))) =
      ((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
       (b:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
       (c:complex) = (Cx:real->complex) ((real_of_num:num->real)0) \/
       ~((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) /\
       ~((complex_pow:complex->num->complex) (b:complex) 2 =
         (complex_mul:complex->complex->complex)
         ((Cx:real->complex) ((real_of_num:num->real)4))
         ((complex_mul:complex->complex->complex) (a:complex)
         (c:complex)))) [2]
  proof
    assume (a:complex) = (Cx:real->complex) ((real_of_num:num->real)0) [3];
    (b:complex) = (Cx:real->complex) ((real_of_num:num->real)0)
    ==> (~((b:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) /\
         (b:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
         ~((c:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) /\
         (c:complex) = (Cx:real->complex) ((real_of_num:num->real)0) \/
         ((b:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
          (c:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) /\
         ((b:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
          (c:complex) = (Cx:real->complex) ((real_of_num:num->real)0) \/
          ~((b:complex) =
            (Cx:real->complex) ((real_of_num:num->real)0)))) =
        ((b:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
         (c:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) [4]
    proof
      assume (b:complex) = (Cx:real->complex) ((real_of_num:num->real)0) [5];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO]),3,5;
    ~((b:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
    ==> (~((b:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) /\
         (b:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
         ~((c:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) /\
         (c:complex) = (Cx:real->complex) ((real_of_num:num->real)0) \/
         ((b:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
          (c:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) /\
         ((b:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
          (c:complex) = (Cx:real->complex) ((real_of_num:num->real)0) \/
          ~((b:complex) =
            (Cx:real->complex) ((real_of_num:num->real)0)))) =
        ((b:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
         (c:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) [6]
    proof
      assume ~((b:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0)) [7];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO]),3,7;
    (~((b:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) /\
     (b:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
     ~((c:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) /\
     (c:complex) = (Cx:real->complex) ((real_of_num:num->real)0) \/
     ((b:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
      (c:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) /\
     ((b:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
      (c:complex) = (Cx:real->complex) ((real_of_num:num->real)0) \/
      ~((b:complex) = (Cx:real->complex) ((real_of_num:num->real)0)))) =
    ((b:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
     (c:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) [8]
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "b = Cx(&0)")),3,4,6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO]),3,8;
  ~((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
  ==> (~((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) /\
       ((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
        ((b:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
         (c:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
         (~((b:complex) = (Cx:real->complex) ((real_of_num:num->real)0) \/
            (real_neg:real->real) ((real_of_num:num->real)1) =
            (real_of_num:num->real)0) \/
          ~((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0) \/
            (real_neg:real->real) ((real_of_num:num->real)2) =
            (real_of_num:num->real)0)) \/
         ~((b:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) /\
         ~((complex_add:complex->complex->complex)
           ((complex_mul:complex->complex->complex) (b:complex)
           ((complex_mul:complex->complex->complex) (b:complex)
           ((Cx:real->complex)
           ((real_neg:real->real) ((real_of_num:num->real)1)))))
           ((complex_mul:complex->complex->complex) (a:complex)
           ((complex_mul:complex->complex->complex) (c:complex)
           ((Cx:real->complex) ((real_of_num:num->real)2)))) =
           (Cx:real->complex) ((real_of_num:num->real)0))) \/
        ~((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) /\
        ~((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0) \/
          (complex_add:complex->complex->complex)
          ((complex_mul:complex->complex->complex) (b:complex)
          ((complex_mul:complex->complex->complex) (b:complex)
          ((Cx:real->complex) ((real_of_num:num->real)1))))
          ((complex_mul:complex->complex->complex) (a:complex)
          ((complex_mul:complex->complex->complex) (c:complex)
          ((Cx:real->complex)
          ((real_neg:real->real) ((real_of_num:num->real)4))))) =
          (Cx:real->complex) ((real_of_num:num->real)0))) \/
       ~((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) /\
       ((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
        ((b:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
         (c:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
         ~((c:complex) = (Cx:real->complex) ((real_of_num:num->real)0) \/
           (real_neg:real->real) ((real_of_num:num->real)1) =
           (real_of_num:num->real)0) \/
         ~((b:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) /\
         ~((complex_add:complex->complex->complex)
           ((complex_mul:complex->complex->complex) (b:complex)
           ((complex_mul:complex->complex->complex) (b:complex)
           ((complex_mul:complex->complex->complex) (c:complex)
           ((Cx:real->complex)
           ((real_neg:real->real) ((real_of_num:num->real)1))))))
           ((complex_mul:complex->complex->complex) (a:complex)
           ((complex_mul:complex->complex->complex) (c:complex)
           ((complex_mul:complex->complex->complex) (c:complex)
           ((Cx:real->complex) ((real_of_num:num->real)1))))) =
           (Cx:real->complex) ((real_of_num:num->real)0))) \/
        ~((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) /\
        (~((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0) \/
           (a:complex) = (Cx:real->complex) ((real_of_num:num->real)0) \/
           (complex_add:complex->complex->complex)
           ((complex_mul:complex->complex->complex) (b:complex)
           ((complex_mul:complex->complex->complex) (b:complex)
           ((complex_mul:complex->complex->complex) (c:complex)
           ((Cx:real->complex)
           ((real_neg:real->real) ((real_of_num:num->real)1))))))
           ((complex_mul:complex->complex->complex) (a:complex)
           ((complex_mul:complex->complex->complex) (c:complex)
           ((complex_mul:complex->complex->complex) (c:complex)
           ((Cx:real->complex) ((real_of_num:num->real)4))))) =
           (Cx:real->complex) ((real_of_num:num->real)0)) \/
         ~((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0) \/
           (a:complex) = (Cx:real->complex) ((real_of_num:num->real)0) \/
           (complex_add:complex->complex->complex)
           ((complex_mul:complex->complex->complex) (b:complex)
           ((complex_mul:complex->complex->complex) (b:complex)
           ((complex_mul:complex->complex->complex) (b:complex)
           ((Cx:real->complex)
           ((real_neg:real->real) ((real_of_num:num->real)1))))))
           ((complex_mul:complex->complex->complex) (a:complex)
           ((complex_mul:complex->complex->complex) (b:complex)
           ((complex_mul:complex->complex->complex) (c:complex)
           ((Cx:real->complex) ((real_of_num:num->real)4))))) =
           (Cx:real->complex) ((real_of_num:num->real)0)))) \/
       ((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
        ~((b:complex) = (Cx:real->complex) ((real_of_num:num->real)0))) /\
       ((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
        (b:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
        ~((c:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) /\
        (c:complex) = (Cx:real->complex) ((real_of_num:num->real)0) \/
        ~((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) /\
        (~((complex_add:complex->complex->complex)
           ((complex_mul:complex->complex->complex) (b:complex)
           ((complex_mul:complex->complex->complex) (b:complex)
           ((complex_mul:complex->complex->complex) (c:complex)
           ((Cx:real->complex)
           ((real_neg:real->real) ((real_of_num:num->real)1))))))
           ((complex_mul:complex->complex->complex) (a:complex)
           ((complex_mul:complex->complex->complex) (c:complex)
           ((complex_mul:complex->complex->complex) (c:complex)
           ((Cx:real->complex) ((real_of_num:num->real)1))))) =
           (Cx:real->complex) ((real_of_num:num->real)0)) \/
         ~((complex_add:complex->complex->complex)
           ((complex_mul:complex->complex->complex) (b:complex)
           ((complex_mul:complex->complex->complex) (b:complex)
           ((complex_mul:complex->complex->complex) (b:complex)
           ((Cx:real->complex)
           ((real_neg:real->real) ((real_of_num:num->real)1))))))
           ((complex_mul:complex->complex->complex) (a:complex)
           ((complex_mul:complex->complex->complex) (b:complex)
           ((complex_mul:complex->complex->complex) (c:complex)
           ((Cx:real->complex) ((real_of_num:num->real)2))))) =
           (Cx:real->complex) ((real_of_num:num->real)0)))) \/
       ((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
        (b:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
        (c:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) /\
       ((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
        ((b:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
         (c:complex) = (Cx:real->complex) ((real_of_num:num->real)0) \/
         ~((b:complex) = (Cx:real->complex) ((real_of_num:num->real)0))) \/
        ~((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0)))) =
      ((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
       (b:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
       (c:complex) = (Cx:real->complex) ((real_of_num:num->real)0) \/
       ~((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) /\
       ~((complex_pow:complex->num->complex) (b:complex) 2 =
         (complex_mul:complex->complex->complex)
         ((Cx:real->complex) ((real_of_num:num->real)4))
         ((complex_mul:complex->complex->complex) (a:complex)
         (c:complex)))) [9]
  proof
    assume ~((a:complex) =
             (Cx:real->complex) ((real_of_num:num->real)0)) [10];
    (b:complex) = (Cx:real->complex) ((real_of_num:num->real)0)
    ==> (~((complex_mul:complex->complex->complex)
           ((Cx:real->complex) ((real_of_num:num->real)4))
           ((complex_mul:complex->complex->complex) (a:complex)
           (c:complex)) =
           (complex_mul:complex->complex->complex) (b:complex)
           (b:complex)) \/
         ~((c:complex) = (Cx:real->complex) ((real_of_num:num->real)0) \/
           (complex_mul:complex->complex->complex)
           ((Cx:real->complex) ((real_of_num:num->real)4))
           ((complex_mul:complex->complex->complex) (a:complex)
           (c:complex)) =
           (complex_mul:complex->complex->complex) (b:complex)
           (b:complex)) \/
         ~((b:complex) = (Cx:real->complex) ((real_of_num:num->real)0) \/
           (complex_mul:complex->complex->complex)
           ((Cx:real->complex) ((real_of_num:num->real)4))
           ((complex_mul:complex->complex->complex) (a:complex)
           (c:complex)) =
           (complex_mul:complex->complex->complex) (b:complex)
           (b:complex))) =
        ~((complex_pow:complex->num->complex) (b:complex) 2 =
          (complex_mul:complex->complex->complex)
          ((Cx:real->complex) ((real_of_num:num->real)4))
          ((complex_mul:complex->complex->complex) (a:complex)
          (c:complex))) [11]
    proof
      assume (b:complex) = (Cx:real->complex) ((real_of_num:num->real)0) [12];
      (c:complex) = (Cx:real->complex) ((real_of_num:num->real)0)
      ==> (~((complex_mul:complex->complex->complex)
             ((Cx:real->complex) ((real_of_num:num->real)4))
             ((complex_mul:complex->complex->complex) (a:complex)
             (c:complex)) =
             (complex_mul:complex->complex->complex)
             ((Cx:real->complex) ((real_of_num:num->real)0))
             ((Cx:real->complex) ((real_of_num:num->real)0))) \/
           ~((c:complex) =
             (Cx:real->complex) ((real_of_num:num->real)0) \/
             (complex_mul:complex->complex->complex)
             ((Cx:real->complex) ((real_of_num:num->real)4))
             ((complex_mul:complex->complex->complex) (a:complex)
             (c:complex)) =
             (complex_mul:complex->complex->complex)
             ((Cx:real->complex) ((real_of_num:num->real)0))
             ((Cx:real->complex) ((real_of_num:num->real)0)))) =
          ~((complex_pow:complex->num->complex)
            ((Cx:real->complex) ((real_of_num:num->real)0))
            2 =
            (complex_mul:complex->complex->complex)
            ((Cx:real->complex) ((real_of_num:num->real)4))
            ((complex_mul:complex->complex->complex) (a:complex)
            (c:complex))) [13]
      proof
        assume (c:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0) [14];
        ~((complex_mul:complex->complex->complex)
          ((Cx:real->complex) ((real_of_num:num->real)4))
          ((complex_mul:complex->complex->complex) (a:complex)
          ((Cx:real->complex) ((real_of_num:num->real)0))) =
          (complex_mul:complex->complex->complex)
          ((Cx:real->complex) ((real_of_num:num->real)0))
          ((Cx:real->complex) ((real_of_num:num->real)0))) =
        ~((complex_pow:complex->num->complex)
          ((Cx:real->complex) ((real_of_num:num->real)0))
          2 =
          (complex_mul:complex->complex->complex)
          ((Cx:real->complex) ((real_of_num:num->real)4))
          ((complex_mul:complex->complex->complex) (a:complex)
          ((Cx:real->complex) ((real_of_num:num->real)0)))) [15]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [COMPLEX_POW_2; COMPLEX_MUL_RZERO; COMPLEX_MUL_LZERO]),10,12,14;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),10,12,14,15;
      ~((c:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
      ==> (~((complex_mul:complex->complex->complex)
             ((Cx:real->complex) ((real_of_num:num->real)4))
             ((complex_mul:complex->complex->complex) (a:complex)
             (c:complex)) =
             (complex_mul:complex->complex->complex)
             ((Cx:real->complex) ((real_of_num:num->real)0))
             ((Cx:real->complex) ((real_of_num:num->real)0))) \/
           ~((c:complex) =
             (Cx:real->complex) ((real_of_num:num->real)0) \/
             (complex_mul:complex->complex->complex)
             ((Cx:real->complex) ((real_of_num:num->real)4))
             ((complex_mul:complex->complex->complex) (a:complex)
             (c:complex)) =
             (complex_mul:complex->complex->complex)
             ((Cx:real->complex) ((real_of_num:num->real)0))
             ((Cx:real->complex) ((real_of_num:num->real)0)))) =
          ~((complex_pow:complex->num->complex)
            ((Cx:real->complex) ((real_of_num:num->real)0))
            2 =
            (complex_mul:complex->complex->complex)
            ((Cx:real->complex) ((real_of_num:num->real)4))
            ((complex_mul:complex->complex->complex) (a:complex)
            (c:complex))) [16]
      proof
        assume ~((c:complex) =
                 (Cx:real->complex) ((real_of_num:num->real)0)) [17];
        ~((complex_mul:complex->complex->complex)
          ((Cx:real->complex) ((real_of_num:num->real)4))
          ((complex_mul:complex->complex->complex) (a:complex)
          (c:complex)) =
          (Cx:real->complex) ((real_of_num:num->real)0)) =
        ~((Cx:real->complex) ((real_of_num:num->real)0) =
          (complex_mul:complex->complex->complex)
          ((Cx:real->complex) ((real_of_num:num->real)4))
          ((complex_mul:complex->complex->complex) (a:complex)
          (c:complex))) [18]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [EQ_SYM_EQ]),10,12,17;
        ~((complex_mul:complex->complex->complex)
          ((Cx:real->complex) ((real_of_num:num->real)4))
          ((complex_mul:complex->complex->complex) (a:complex)
          (c:complex)) =
          (complex_mul:complex->complex->complex)
          ((Cx:real->complex) ((real_of_num:num->real)0))
          ((Cx:real->complex) ((real_of_num:num->real)0))) =
        ~((complex_pow:complex->num->complex)
          ((Cx:real->complex) ((real_of_num:num->real)0))
          2 =
          (complex_mul:complex->complex->complex)
          ((Cx:real->complex) ((real_of_num:num->real)4))
          ((complex_mul:complex->complex->complex) (a:complex)
          (c:complex))) [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [COMPLEX_POW_2; COMPLEX_MUL_RZERO; COMPLEX_MUL_LZERO]),10,12,17,18;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),10,12,17,19;
      (~((complex_mul:complex->complex->complex)
         ((Cx:real->complex) ((real_of_num:num->real)4))
         ((complex_mul:complex->complex->complex) (a:complex)
         (c:complex)) =
         (complex_mul:complex->complex->complex)
         ((Cx:real->complex) ((real_of_num:num->real)0))
         ((Cx:real->complex) ((real_of_num:num->real)0))) \/
       ~((c:complex) = (Cx:real->complex) ((real_of_num:num->real)0) \/
         (complex_mul:complex->complex->complex)
         ((Cx:real->complex) ((real_of_num:num->real)4))
         ((complex_mul:complex->complex->complex) (a:complex)
         (c:complex)) =
         (complex_mul:complex->complex->complex)
         ((Cx:real->complex) ((real_of_num:num->real)0))
         ((Cx:real->complex) ((real_of_num:num->real)0)))) =
      ~((complex_pow:complex->num->complex)
        ((Cx:real->complex) ((real_of_num:num->real)0))
        2 =
        (complex_mul:complex->complex->complex)
        ((Cx:real->complex) ((real_of_num:num->real)4))
        ((complex_mul:complex->complex->complex) (a:complex)
        (c:complex))) [20]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "c = Cx(&0)")),10,12,13,16;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),10,12,20;
    ~((b:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
    ==> (~((complex_mul:complex->complex->complex)
           ((Cx:real->complex) ((real_of_num:num->real)4))
           ((complex_mul:complex->complex->complex) (a:complex)
           (c:complex)) =
           (complex_mul:complex->complex->complex) (b:complex)
           (b:complex)) \/
         ~((c:complex) = (Cx:real->complex) ((real_of_num:num->real)0) \/
           (complex_mul:complex->complex->complex)
           ((Cx:real->complex) ((real_of_num:num->real)4))
           ((complex_mul:complex->complex->complex) (a:complex)
           (c:complex)) =
           (complex_mul:complex->complex->complex) (b:complex)
           (b:complex)) \/
         ~((b:complex) = (Cx:real->complex) ((real_of_num:num->real)0) \/
           (complex_mul:complex->complex->complex)
           ((Cx:real->complex) ((real_of_num:num->real)4))
           ((complex_mul:complex->complex->complex) (a:complex)
           (c:complex)) =
           (complex_mul:complex->complex->complex) (b:complex)
           (b:complex))) =
        ~((complex_pow:complex->num->complex) (b:complex) 2 =
          (complex_mul:complex->complex->complex)
          ((Cx:real->complex) ((real_of_num:num->real)4))
          ((complex_mul:complex->complex->complex) (a:complex)
          (c:complex))) [21]
    proof
      assume ~((b:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0)) [22];
      (c:complex) = (Cx:real->complex) ((real_of_num:num->real)0)
      ==> (~((complex_mul:complex->complex->complex)
             ((Cx:real->complex) ((real_of_num:num->real)4))
             ((complex_mul:complex->complex->complex) (a:complex)
             (c:complex)) =
             (complex_mul:complex->complex->complex) (b:complex)
             (b:complex)) \/
           ~((c:complex) =
             (Cx:real->complex) ((real_of_num:num->real)0) \/
             (complex_mul:complex->complex->complex)
             ((Cx:real->complex) ((real_of_num:num->real)4))
             ((complex_mul:complex->complex->complex) (a:complex)
             (c:complex)) =
             (complex_mul:complex->complex->complex) (b:complex)
             (b:complex)) \/
           ~((complex_mul:complex->complex->complex)
             ((Cx:real->complex) ((real_of_num:num->real)4))
             ((complex_mul:complex->complex->complex) (a:complex)
             (c:complex)) =
             (complex_mul:complex->complex->complex) (b:complex)
             (b:complex))) =
          ~((complex_pow:complex->num->complex) (b:complex) 2 =
            (complex_mul:complex->complex->complex)
            ((Cx:real->complex) ((real_of_num:num->real)4))
            ((complex_mul:complex->complex->complex) (a:complex)
            (c:complex))) [23]
      proof
        assume (c:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0) [24];
        ~((Cx:real->complex) ((real_of_num:num->real)0) =
          (complex_mul:complex->complex->complex) (b:complex)
          (b:complex)) =
        ~((complex_mul:complex->complex->complex) (b:complex)
          (b:complex) =
          (Cx:real->complex) ((real_of_num:num->real)0)) [25]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [EQ_SYM_EQ]),10,22,24;
        ~((complex_mul:complex->complex->complex)
          ((Cx:real->complex) ((real_of_num:num->real)4))
          ((complex_mul:complex->complex->complex) (a:complex)
          ((Cx:real->complex) ((real_of_num:num->real)0))) =
          (complex_mul:complex->complex->complex) (b:complex)
          (b:complex)) =
        ~((complex_pow:complex->num->complex) (b:complex) 2 =
          (complex_mul:complex->complex->complex)
          ((Cx:real->complex) ((real_of_num:num->real)4))
          ((complex_mul:complex->complex->complex) (a:complex)
          ((Cx:real->complex) ((real_of_num:num->real)0)))) [26]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [COMPLEX_POW_2; COMPLEX_MUL_RZERO; COMPLEX_MUL_LZERO]),10,22,24,25;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),10,22,24,26;
      ~((c:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
      ==> (~((complex_mul:complex->complex->complex)
             ((Cx:real->complex) ((real_of_num:num->real)4))
             ((complex_mul:complex->complex->complex) (a:complex)
             (c:complex)) =
             (complex_mul:complex->complex->complex) (b:complex)
             (b:complex)) \/
           ~((c:complex) =
             (Cx:real->complex) ((real_of_num:num->real)0) \/
             (complex_mul:complex->complex->complex)
             ((Cx:real->complex) ((real_of_num:num->real)4))
             ((complex_mul:complex->complex->complex) (a:complex)
             (c:complex)) =
             (complex_mul:complex->complex->complex) (b:complex)
             (b:complex)) \/
           ~((complex_mul:complex->complex->complex)
             ((Cx:real->complex) ((real_of_num:num->real)4))
             ((complex_mul:complex->complex->complex) (a:complex)
             (c:complex)) =
             (complex_mul:complex->complex->complex) (b:complex)
             (b:complex))) =
          ~((complex_pow:complex->num->complex) (b:complex) 2 =
            (complex_mul:complex->complex->complex)
            ((Cx:real->complex) ((real_of_num:num->real)4))
            ((complex_mul:complex->complex->complex) (a:complex)
            (c:complex))) [27]
      proof
        assume ~((c:complex) =
                 (Cx:real->complex) ((real_of_num:num->real)0)) [28];
        ~((complex_mul:complex->complex->complex)
          ((Cx:real->complex) ((real_of_num:num->real)4))
          ((complex_mul:complex->complex->complex) (a:complex)
          (c:complex)) =
          (complex_mul:complex->complex->complex) (b:complex)
          (b:complex)) =
        ~((complex_mul:complex->complex->complex) (b:complex)
          (b:complex) =
          (complex_mul:complex->complex->complex)
          ((Cx:real->complex) ((real_of_num:num->real)4))
          ((complex_mul:complex->complex->complex) (a:complex)
          (c:complex))) [29]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [EQ_SYM_EQ]),10,22,28;
        ~((complex_mul:complex->complex->complex)
          ((Cx:real->complex) ((real_of_num:num->real)4))
          ((complex_mul:complex->complex->complex) (a:complex)
          (c:complex)) =
          (complex_mul:complex->complex->complex) (b:complex)
          (b:complex)) =
        ~((complex_pow:complex->num->complex) (b:complex) 2 =
          (complex_mul:complex->complex->complex)
          ((Cx:real->complex) ((real_of_num:num->real)4))
          ((complex_mul:complex->complex->complex) (a:complex)
          (c:complex))) [30]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [COMPLEX_POW_2; COMPLEX_MUL_RZERO; COMPLEX_MUL_LZERO]),10,22,28,29;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),10,22,28,30;
      (~((complex_mul:complex->complex->complex)
         ((Cx:real->complex) ((real_of_num:num->real)4))
         ((complex_mul:complex->complex->complex) (a:complex)
         (c:complex)) =
         (complex_mul:complex->complex->complex) (b:complex)
         (b:complex)) \/
       ~((c:complex) = (Cx:real->complex) ((real_of_num:num->real)0) \/
         (complex_mul:complex->complex->complex)
         ((Cx:real->complex) ((real_of_num:num->real)4))
         ((complex_mul:complex->complex->complex) (a:complex)
         (c:complex)) =
         (complex_mul:complex->complex->complex) (b:complex)
         (b:complex)) \/
       ~((complex_mul:complex->complex->complex)
         ((Cx:real->complex) ((real_of_num:num->real)4))
         ((complex_mul:complex->complex->complex) (a:complex)
         (c:complex)) =
         (complex_mul:complex->complex->complex) (b:complex)
         (b:complex))) =
      ~((complex_pow:complex->num->complex) (b:complex) 2 =
        (complex_mul:complex->complex->complex)
        ((Cx:real->complex) ((real_of_num:num->real)4))
        ((complex_mul:complex->complex->complex) (a:complex)
        (c:complex))) [31]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "c = Cx(&0)")),10,22,23,27;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),10,22,31;
    (~((complex_mul:complex->complex->complex)
       ((Cx:real->complex) ((real_of_num:num->real)4))
       ((complex_mul:complex->complex->complex) (a:complex)
       (c:complex)) =
       (complex_mul:complex->complex->complex) (b:complex) (b:complex)) \/
     ~((c:complex) = (Cx:real->complex) ((real_of_num:num->real)0) \/
       (complex_mul:complex->complex->complex)
       ((Cx:real->complex) ((real_of_num:num->real)4))
       ((complex_mul:complex->complex->complex) (a:complex)
       (c:complex)) =
       (complex_mul:complex->complex->complex) (b:complex) (b:complex)) \/
     ~((b:complex) = (Cx:real->complex) ((real_of_num:num->real)0) \/
       (complex_mul:complex->complex->complex)
       ((Cx:real->complex) ((real_of_num:num->real)4))
       ((complex_mul:complex->complex->complex) (a:complex)
       (c:complex)) =
       (complex_mul:complex->complex->complex) (b:complex) (b:complex))) =
    ~((complex_pow:complex->num->complex) (b:complex) 2 =
      (complex_mul:complex->complex->complex)
      ((Cx:real->complex) ((real_of_num:num->real)4))
      ((complex_mul:complex->complex->complex) (a:complex) (c:complex))) [32]
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "b = Cx(&0)")),10,11,21;
    (~((real_neg:real->real) ((real_of_num:num->real)1) =
       (real_of_num:num->real)0 \/
       (complex_mul:complex->complex->complex)
       ((Cx:real->complex) ((real_of_num:num->real)4))
       ((complex_mul:complex->complex->complex) (a:complex)
       (c:complex)) =
       (complex_mul:complex->complex->complex) (b:complex) (b:complex)) \/
     ~((c:complex) = (Cx:real->complex) ((real_of_num:num->real)0) \/
       (complex_mul:complex->complex->complex)
       ((Cx:real->complex) ((real_of_num:num->real)4))
       ((complex_mul:complex->complex->complex) (a:complex)
       (c:complex)) =
       (complex_mul:complex->complex->complex) (b:complex) (b:complex)) \/
     ~((b:complex) = (Cx:real->complex) ((real_of_num:num->real)0) \/
       (complex_mul:complex->complex->complex)
       ((Cx:real->complex) ((real_of_num:num->real)4))
       ((complex_mul:complex->complex->complex) (a:complex)
       (c:complex)) =
       (complex_mul:complex->complex->complex) (b:complex) (b:complex))) =
    ~((complex_pow:complex->num->complex) (b:complex) 2 =
      (complex_mul:complex->complex->complex)
      ((Cx:real->complex) ((real_of_num:num->real)4))
      ((complex_mul:complex->complex->complex) (a:complex) (c:complex))) [33]
      by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),10,32;
    (~((complex_mul:complex->complex->complex)
       ((Cx:real->complex)
       ((real_neg:real->real) ((real_of_num:num->real)1)))
       ((complex_sub:complex->complex->complex)
        ((complex_mul:complex->complex->complex)
         ((Cx:real->complex) ((real_of_num:num->real)4))
        ((complex_mul:complex->complex->complex) (a:complex)
        (c:complex)))
       ((complex_mul:complex->complex->complex) (b:complex)
       (b:complex))) =
       (Cx:real->complex) ((real_of_num:num->real)0)) \/
     ~((complex_mul:complex->complex->complex) (c:complex)
       ((complex_sub:complex->complex->complex)
        ((complex_mul:complex->complex->complex)
         ((Cx:real->complex) ((real_of_num:num->real)4))
        ((complex_mul:complex->complex->complex) (a:complex)
        (c:complex)))
       ((complex_mul:complex->complex->complex) (b:complex)
       (b:complex))) =
       (Cx:real->complex) ((real_of_num:num->real)0)) \/
     ~((complex_mul:complex->complex->complex) (b:complex)
       ((complex_sub:complex->complex->complex)
        ((complex_mul:complex->complex->complex)
         ((Cx:real->complex) ((real_of_num:num->real)4))
        ((complex_mul:complex->complex->complex) (a:complex)
        (c:complex)))
       ((complex_mul:complex->complex->complex) (b:complex)
       (b:complex))) =
       (Cx:real->complex) ((real_of_num:num->real)0))) =
    ~((complex_pow:complex->num->complex) (b:complex) 2 =
      (complex_mul:complex->complex->complex)
      ((Cx:real->complex) ((real_of_num:num->real)4))
      ((complex_mul:complex->complex->complex) (a:complex) (c:complex))) [34]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [COMPLEX_ENTIRE; COMPLEX_SUB_0; CX_INJ]),10,33;
    (~((complex_add:complex->complex->complex)
       ((complex_mul:complex->complex->complex) (b:complex)
       ((complex_mul:complex->complex->complex) (b:complex)
       ((Cx:real->complex) ((real_of_num:num->real)1))))
       ((complex_mul:complex->complex->complex) (a:complex)
       ((complex_mul:complex->complex->complex) (c:complex)
       ((Cx:real->complex)
       ((real_neg:real->real) ((real_of_num:num->real)4))))) =
       (Cx:real->complex) ((real_of_num:num->real)0)) \/
     ~((complex_mul:complex->complex->complex) (c:complex)
       ((complex_sub:complex->complex->complex)
        ((complex_mul:complex->complex->complex)
         ((Cx:real->complex) ((real_of_num:num->real)4))
        ((complex_mul:complex->complex->complex) (a:complex)
        (c:complex)))
       ((complex_mul:complex->complex->complex) (b:complex)
       (b:complex))) =
       (Cx:real->complex) ((real_of_num:num->real)0)) \/
     ~((complex_mul:complex->complex->complex) (b:complex)
       ((complex_sub:complex->complex->complex)
        ((complex_mul:complex->complex->complex)
         ((Cx:real->complex) ((real_of_num:num->real)4))
        ((complex_mul:complex->complex->complex) (a:complex)
        (c:complex)))
       ((complex_mul:complex->complex->complex) (b:complex)
       (b:complex))) =
       (Cx:real->complex) ((real_of_num:num->real)0))) =
    ~((complex_pow:complex->num->complex) (b:complex) 2 =
      (complex_mul:complex->complex->complex)
      ((Cx:real->complex) ((real_of_num:num->real)4))
      ((complex_mul:complex->complex->complex) (a:complex) (c:complex))) [35]
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC
  [SIMPLE_COMPLEX_ARITH
     (parse_term
        "(complex_add:complex->complex->complex)\n((complex_mul:complex->complex->complex) (b:complex)\n((complex_mul:complex->complex->complex) (b:complex)\n((Cx:real->complex) ((real_of_num:num->real)1))))\n((complex_mul:complex->complex->complex) (a:complex)\n((complex_mul:complex->complex->complex) (c:complex)\n((Cx:real->complex) ((real_neg:real->real) ((real_of_num:num->real)4))))) =\n(complex_mul:complex->complex->complex)\n((Cx:real->complex) ((real_neg:real->real) ((real_of_num:num->real)1)))\n((complex_sub:complex->complex->complex)\n ((complex_mul:complex->complex->complex)\n  ((Cx:real->complex) ((real_of_num:num->real)4))\n ((complex_mul:complex->complex->complex) (a:complex) (c:complex)))\n((complex_mul:complex->complex->complex) (b:complex) (b:complex)))")]),10,34;
    (~((complex_add:complex->complex->complex)
       ((complex_mul:complex->complex->complex) (b:complex)
       ((complex_mul:complex->complex->complex) (b:complex)
       ((Cx:real->complex) ((real_of_num:num->real)1))))
       ((complex_mul:complex->complex->complex) (a:complex)
       ((complex_mul:complex->complex->complex) (c:complex)
       ((Cx:real->complex)
       ((real_neg:real->real) ((real_of_num:num->real)4))))) =
       (Cx:real->complex) ((real_of_num:num->real)0)) \/
     ~((complex_mul:complex->complex->complex) (c:complex)
       ((complex_sub:complex->complex->complex)
        ((complex_mul:complex->complex->complex)
         ((Cx:real->complex) ((real_of_num:num->real)4))
        ((complex_mul:complex->complex->complex) (a:complex)
        (c:complex)))
       ((complex_mul:complex->complex->complex) (b:complex)
       (b:complex))) =
       (Cx:real->complex) ((real_of_num:num->real)0)) \/
     ~((complex_add:complex->complex->complex)
       ((complex_mul:complex->complex->complex) (b:complex)
       ((complex_mul:complex->complex->complex) (b:complex)
       ((complex_mul:complex->complex->complex) (b:complex)
       ((Cx:real->complex)
       ((real_neg:real->real) ((real_of_num:num->real)1))))))
       ((complex_mul:complex->complex->complex) (a:complex)
       ((complex_mul:complex->complex->complex) (b:complex)
       ((complex_mul:complex->complex->complex) (c:complex)
       ((Cx:real->complex) ((real_of_num:num->real)4))))) =
       (Cx:real->complex) ((real_of_num:num->real)0))) =
    ~((complex_pow:complex->num->complex) (b:complex) 2 =
      (complex_mul:complex->complex->complex)
      ((Cx:real->complex) ((real_of_num:num->real)4))
      ((complex_mul:complex->complex->complex) (a:complex) (c:complex))) [36]
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC
  [SIMPLE_COMPLEX_ARITH
     (parse_term
        "(complex_add:complex->complex->complex)\n((complex_mul:complex->complex->complex) (b:complex)\n((complex_mul:complex->complex->complex) (b:complex)\n((complex_mul:complex->complex->complex) (b:complex)\n((Cx:real->complex) ((real_neg:real->real) ((real_of_num:num->real)1))))))\n((complex_mul:complex->complex->complex) (a:complex)\n((complex_mul:complex->complex->complex) (b:complex)\n((complex_mul:complex->complex->complex) (c:complex)\n((Cx:real->complex) ((real_of_num:num->real)4))))) =\n(complex_mul:complex->complex->complex) (b:complex)\n((complex_sub:complex->complex->complex)\n ((complex_mul:complex->complex->complex)\n  ((Cx:real->complex) ((real_of_num:num->real)4))\n ((complex_mul:complex->complex->complex) (a:complex) (c:complex)))\n((complex_mul:complex->complex->complex) (b:complex) (b:complex)))")]),10,35;
    (~((complex_add:complex->complex->complex)
       ((complex_mul:complex->complex->complex) (b:complex)
       ((complex_mul:complex->complex->complex) (b:complex)
       ((Cx:real->complex) ((real_of_num:num->real)1))))
       ((complex_mul:complex->complex->complex) (a:complex)
       ((complex_mul:complex->complex->complex) (c:complex)
       ((Cx:real->complex)
       ((real_neg:real->real) ((real_of_num:num->real)4))))) =
       (Cx:real->complex) ((real_of_num:num->real)0)) \/
     ~((complex_add:complex->complex->complex)
       ((complex_mul:complex->complex->complex) (b:complex)
       ((complex_mul:complex->complex->complex) (b:complex)
       ((complex_mul:complex->complex->complex) (c:complex)
       ((Cx:real->complex)
       ((real_neg:real->real) ((real_of_num:num->real)1))))))
       ((complex_mul:complex->complex->complex) (a:complex)
       ((complex_mul:complex->complex->complex) (c:complex)
       ((complex_mul:complex->complex->complex) (c:complex)
       ((Cx:real->complex) ((real_of_num:num->real)4))))) =
       (Cx:real->complex) ((real_of_num:num->real)0)) \/
     ~((complex_add:complex->complex->complex)
       ((complex_mul:complex->complex->complex) (b:complex)
       ((complex_mul:complex->complex->complex) (b:complex)
       ((complex_mul:complex->complex->complex) (b:complex)
       ((Cx:real->complex)
       ((real_neg:real->real) ((real_of_num:num->real)1))))))
       ((complex_mul:complex->complex->complex) (a:complex)
       ((complex_mul:complex->complex->complex) (b:complex)
       ((complex_mul:complex->complex->complex) (c:complex)
       ((Cx:real->complex) ((real_of_num:num->real)4))))) =
       (Cx:real->complex) ((real_of_num:num->real)0))) =
    ~((complex_pow:complex->num->complex) (b:complex) 2 =
      (complex_mul:complex->complex->complex)
      ((Cx:real->complex) ((real_of_num:num->real)4))
      ((complex_mul:complex->complex->complex) (a:complex) (c:complex))) [37]
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC
  [SIMPLE_COMPLEX_ARITH
     (parse_term
        "(complex_add:complex->complex->complex)\n((complex_mul:complex->complex->complex) (b:complex)\n((complex_mul:complex->complex->complex) (b:complex)\n((complex_mul:complex->complex->complex) (c:complex)\n((Cx:real->complex) ((real_neg:real->real) ((real_of_num:num->real)1))))))\n((complex_mul:complex->complex->complex) (a:complex)\n((complex_mul:complex->complex->complex) (c:complex)\n((complex_mul:complex->complex->complex) (c:complex)\n((Cx:real->complex) ((real_of_num:num->real)4))))) =\n(complex_mul:complex->complex->complex) (c:complex)\n((complex_sub:complex->complex->complex)\n ((complex_mul:complex->complex->complex)\n  ((Cx:real->complex) ((real_of_num:num->real)4))\n ((complex_mul:complex->complex->complex) (a:complex) (c:complex)))\n((complex_mul:complex->complex->complex) (b:complex) (b:complex)))")]),10,36;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO]),10,37;
  (~((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) /\
   ((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
    ((b:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
     (c:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
     (~((b:complex) = (Cx:real->complex) ((real_of_num:num->real)0) \/
        (real_neg:real->real) ((real_of_num:num->real)1) =
        (real_of_num:num->real)0) \/
      ~((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0) \/
        (real_neg:real->real) ((real_of_num:num->real)2) =
        (real_of_num:num->real)0)) \/
     ~((b:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) /\
     ~((complex_add:complex->complex->complex)
       ((complex_mul:complex->complex->complex) (b:complex)
       ((complex_mul:complex->complex->complex) (b:complex)
       ((Cx:real->complex)
       ((real_neg:real->real) ((real_of_num:num->real)1)))))
       ((complex_mul:complex->complex->complex) (a:complex)
       ((complex_mul:complex->complex->complex) (c:complex)
       ((Cx:real->complex) ((real_of_num:num->real)2)))) =
       (Cx:real->complex) ((real_of_num:num->real)0))) \/
    ~((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) /\
    ~((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0) \/
      (complex_add:complex->complex->complex)
      ((complex_mul:complex->complex->complex) (b:complex)
      ((complex_mul:complex->complex->complex) (b:complex)
      ((Cx:real->complex) ((real_of_num:num->real)1))))
      ((complex_mul:complex->complex->complex) (a:complex)
      ((complex_mul:complex->complex->complex) (c:complex)
      ((Cx:real->complex)
      ((real_neg:real->real) ((real_of_num:num->real)4))))) =
      (Cx:real->complex) ((real_of_num:num->real)0))) \/
   ~((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) /\
   ((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
    ((b:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
     (c:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
     ~((c:complex) = (Cx:real->complex) ((real_of_num:num->real)0) \/
       (real_neg:real->real) ((real_of_num:num->real)1) =
       (real_of_num:num->real)0) \/
     ~((b:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) /\
     ~((complex_add:complex->complex->complex)
       ((complex_mul:complex->complex->complex) (b:complex)
       ((complex_mul:complex->complex->complex) (b:complex)
       ((complex_mul:complex->complex->complex) (c:complex)
       ((Cx:real->complex)
       ((real_neg:real->real) ((real_of_num:num->real)1))))))
       ((complex_mul:complex->complex->complex) (a:complex)
       ((complex_mul:complex->complex->complex) (c:complex)
       ((complex_mul:complex->complex->complex) (c:complex)
       ((Cx:real->complex) ((real_of_num:num->real)1))))) =
       (Cx:real->complex) ((real_of_num:num->real)0))) \/
    ~((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) /\
    (~((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0) \/
       (a:complex) = (Cx:real->complex) ((real_of_num:num->real)0) \/
       (complex_add:complex->complex->complex)
       ((complex_mul:complex->complex->complex) (b:complex)
       ((complex_mul:complex->complex->complex) (b:complex)
       ((complex_mul:complex->complex->complex) (c:complex)
       ((Cx:real->complex)
       ((real_neg:real->real) ((real_of_num:num->real)1))))))
       ((complex_mul:complex->complex->complex) (a:complex)
       ((complex_mul:complex->complex->complex) (c:complex)
       ((complex_mul:complex->complex->complex) (c:complex)
       ((Cx:real->complex) ((real_of_num:num->real)4))))) =
       (Cx:real->complex) ((real_of_num:num->real)0)) \/
     ~((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0) \/
       (a:complex) = (Cx:real->complex) ((real_of_num:num->real)0) \/
       (complex_add:complex->complex->complex)
       ((complex_mul:complex->complex->complex) (b:complex)
       ((complex_mul:complex->complex->complex) (b:complex)
       ((complex_mul:complex->complex->complex) (b:complex)
       ((Cx:real->complex)
       ((real_neg:real->real) ((real_of_num:num->real)1))))))
       ((complex_mul:complex->complex->complex) (a:complex)
       ((complex_mul:complex->complex->complex) (b:complex)
       ((complex_mul:complex->complex->complex) (c:complex)
       ((Cx:real->complex) ((real_of_num:num->real)4))))) =
       (Cx:real->complex) ((real_of_num:num->real)0)))) \/
   ((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
    ~((b:complex) = (Cx:real->complex) ((real_of_num:num->real)0))) /\
   ((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
    (b:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
    ~((c:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) /\
    (c:complex) = (Cx:real->complex) ((real_of_num:num->real)0) \/
    ~((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) /\
    (~((complex_add:complex->complex->complex)
       ((complex_mul:complex->complex->complex) (b:complex)
       ((complex_mul:complex->complex->complex) (b:complex)
       ((complex_mul:complex->complex->complex) (c:complex)
       ((Cx:real->complex)
       ((real_neg:real->real) ((real_of_num:num->real)1))))))
       ((complex_mul:complex->complex->complex) (a:complex)
       ((complex_mul:complex->complex->complex) (c:complex)
       ((complex_mul:complex->complex->complex) (c:complex)
       ((Cx:real->complex) ((real_of_num:num->real)1))))) =
       (Cx:real->complex) ((real_of_num:num->real)0)) \/
     ~((complex_add:complex->complex->complex)
       ((complex_mul:complex->complex->complex) (b:complex)
       ((complex_mul:complex->complex->complex) (b:complex)
       ((complex_mul:complex->complex->complex) (b:complex)
       ((Cx:real->complex)
       ((real_neg:real->real) ((real_of_num:num->real)1))))))
       ((complex_mul:complex->complex->complex) (a:complex)
       ((complex_mul:complex->complex->complex) (b:complex)
       ((complex_mul:complex->complex->complex) (c:complex)
       ((Cx:real->complex) ((real_of_num:num->real)2))))) =
       (Cx:real->complex) ((real_of_num:num->real)0)))) \/
   ((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
    (b:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
    (c:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) /\
   ((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
    ((b:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
     (c:complex) = (Cx:real->complex) ((real_of_num:num->real)0) \/
     ~((b:complex) = (Cx:real->complex) ((real_of_num:num->real)0))) \/
    ~((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0)))) =
  ((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
   (b:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
   (c:complex) = (Cx:real->complex) ((real_of_num:num->real)0) \/
   ~((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) /\
   ~((complex_pow:complex->num->complex) (b:complex) 2 =
     (complex_mul:complex->complex->complex)
     ((Cx:real->complex) ((real_of_num:num->real)4))
     ((complex_mul:complex->complex->complex) (a:complex) (c:complex)))) [38]
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "a = Cx(&0)")),2,9;
  (~((complex_mul:complex->complex->complex) (a:complex)
     ((Cx:real->complex) ((real_of_num:num->real)1)) =
     (Cx:real->complex) ((real_of_num:num->real)0)) /\
   ((complex_mul:complex->complex->complex) (a:complex)
    ((Cx:real->complex) ((real_of_num:num->real)1)) =
    (Cx:real->complex) ((real_of_num:num->real)0) /\
    ((complex_mul:complex->complex->complex) (b:complex)
     ((Cx:real->complex) ((real_of_num:num->real)1)) =
     (Cx:real->complex) ((real_of_num:num->real)0) /\
     (complex_mul:complex->complex->complex) (c:complex)
     ((Cx:real->complex) ((real_of_num:num->real)1)) =
     (Cx:real->complex) ((real_of_num:num->real)0) /\
     (~((complex_mul:complex->complex->complex) (b:complex)
        ((Cx:real->complex)
        ((real_neg:real->real) ((real_of_num:num->real)1))) =
        (Cx:real->complex) ((real_of_num:num->real)0)) \/
      ~((complex_mul:complex->complex->complex) (a:complex)
        ((Cx:real->complex)
        ((real_neg:real->real) ((real_of_num:num->real)2))) =
        (Cx:real->complex) ((real_of_num:num->real)0))) \/
     ~((complex_mul:complex->complex->complex) (b:complex)
       ((Cx:real->complex) ((real_of_num:num->real)1)) =
       (Cx:real->complex) ((real_of_num:num->real)0)) /\
     ~((complex_add:complex->complex->complex)
       ((complex_mul:complex->complex->complex) (b:complex)
       ((complex_mul:complex->complex->complex) (b:complex)
       ((Cx:real->complex)
       ((real_neg:real->real) ((real_of_num:num->real)1)))))
       ((complex_mul:complex->complex->complex) (a:complex)
       ((complex_mul:complex->complex->complex) (c:complex)
       ((Cx:real->complex) ((real_of_num:num->real)2)))) =
       (Cx:real->complex) ((real_of_num:num->real)0))) \/
    ~((complex_mul:complex->complex->complex) (a:complex)
      ((Cx:real->complex) ((real_of_num:num->real)1)) =
      (Cx:real->complex) ((real_of_num:num->real)0)) /\
    ~((complex_mul:complex->complex->complex) (a:complex)
      ((complex_add:complex->complex->complex)
       ((complex_mul:complex->complex->complex) (b:complex)
       ((complex_mul:complex->complex->complex) (b:complex)
       ((Cx:real->complex) ((real_of_num:num->real)1))))
      ((complex_mul:complex->complex->complex) (a:complex)
      ((complex_mul:complex->complex->complex) (c:complex)
      ((Cx:real->complex)
      ((real_neg:real->real) ((real_of_num:num->real)4)))))) =
      (Cx:real->complex) ((real_of_num:num->real)0))) \/
   ~((complex_mul:complex->complex->complex) (a:complex)
     ((Cx:real->complex) ((real_of_num:num->real)1)) =
     (Cx:real->complex) ((real_of_num:num->real)0)) /\
   ((complex_mul:complex->complex->complex) (a:complex)
    ((Cx:real->complex) ((real_of_num:num->real)1)) =
    (Cx:real->complex) ((real_of_num:num->real)0) /\
    ((complex_mul:complex->complex->complex) (b:complex)
     ((Cx:real->complex) ((real_of_num:num->real)1)) =
     (Cx:real->complex) ((real_of_num:num->real)0) /\
     (complex_mul:complex->complex->complex) (c:complex)
     ((Cx:real->complex) ((real_of_num:num->real)1)) =
     (Cx:real->complex) ((real_of_num:num->real)0) /\
     ~((complex_mul:complex->complex->complex) (c:complex)
       ((Cx:real->complex)
       ((real_neg:real->real) ((real_of_num:num->real)1))) =
       (Cx:real->complex) ((real_of_num:num->real)0)) \/
     ~((complex_mul:complex->complex->complex) (b:complex)
       ((Cx:real->complex) ((real_of_num:num->real)1)) =
       (Cx:real->complex) ((real_of_num:num->real)0)) /\
     ~((complex_add:complex->complex->complex)
       ((complex_mul:complex->complex->complex) (b:complex)
       ((complex_mul:complex->complex->complex) (b:complex)
       ((complex_mul:complex->complex->complex) (c:complex)
       ((Cx:real->complex)
       ((real_neg:real->real) ((real_of_num:num->real)1))))))
       ((complex_mul:complex->complex->complex) (a:complex)
       ((complex_mul:complex->complex->complex) (c:complex)
       ((complex_mul:complex->complex->complex) (c:complex)
       ((Cx:real->complex) ((real_of_num:num->real)1))))) =
       (Cx:real->complex) ((real_of_num:num->real)0))) \/
    ~((complex_mul:complex->complex->complex) (a:complex)
      ((Cx:real->complex) ((real_of_num:num->real)1)) =
      (Cx:real->complex) ((real_of_num:num->real)0)) /\
    (~((complex_mul:complex->complex->complex) (a:complex)
       ((complex_mul:complex->complex->complex) (a:complex)
       ((complex_add:complex->complex->complex)
        ((complex_mul:complex->complex->complex) (b:complex)
        ((complex_mul:complex->complex->complex) (b:complex)
        ((complex_mul:complex->complex->complex) (c:complex)
        ((Cx:real->complex)
        ((real_neg:real->real) ((real_of_num:num->real)1))))))
       ((complex_mul:complex->complex->complex) (a:complex)
       ((complex_mul:complex->complex->complex) (c:complex)
       ((complex_mul:complex->complex->complex) (c:complex)
       ((Cx:real->complex) ((real_of_num:num->real)4))))))) =
       (Cx:real->complex) ((real_of_num:num->real)0)) \/
     ~((complex_mul:complex->complex->complex) (a:complex)
       ((complex_mul:complex->complex->complex) (a:complex)
       ((complex_add:complex->complex->complex)
        ((complex_mul:complex->complex->complex) (b:complex)
        ((complex_mul:complex->complex->complex) (b:complex)
        ((complex_mul:complex->complex->complex) (b:complex)
        ((Cx:real->complex)
        ((real_neg:real->real) ((real_of_num:num->real)1))))))
       ((complex_mul:complex->complex->complex) (a:complex)
       ((complex_mul:complex->complex->complex) (b:complex)
       ((complex_mul:complex->complex->complex) (c:complex)
       ((Cx:real->complex) ((real_of_num:num->real)4))))))) =
       (Cx:real->complex) ((real_of_num:num->real)0)))) \/
   ((complex_mul:complex->complex->complex) (a:complex)
    ((Cx:real->complex) ((real_of_num:num->real)1)) =
    (Cx:real->complex) ((real_of_num:num->real)0) /\
    ~((complex_mul:complex->complex->complex) (b:complex)
      ((Cx:real->complex) ((real_of_num:num->real)1)) =
      (Cx:real->complex) ((real_of_num:num->real)0))) /\
   ((complex_mul:complex->complex->complex) (a:complex)
    ((Cx:real->complex) ((real_of_num:num->real)1)) =
    (Cx:real->complex) ((real_of_num:num->real)0) /\
    (complex_mul:complex->complex->complex) (b:complex)
    ((Cx:real->complex) ((real_of_num:num->real)1)) =
    (Cx:real->complex) ((real_of_num:num->real)0) /\
    ~((complex_mul:complex->complex->complex) (c:complex)
      ((Cx:real->complex) ((real_of_num:num->real)1)) =
      (Cx:real->complex) ((real_of_num:num->real)0)) /\
    (complex_mul:complex->complex->complex) (c:complex)
    ((Cx:real->complex) ((real_of_num:num->real)1)) =
    (Cx:real->complex) ((real_of_num:num->real)0) \/
    ~((complex_mul:complex->complex->complex) (a:complex)
      ((Cx:real->complex) ((real_of_num:num->real)1)) =
      (Cx:real->complex) ((real_of_num:num->real)0)) /\
    (~((complex_add:complex->complex->complex)
       ((complex_mul:complex->complex->complex) (b:complex)
       ((complex_mul:complex->complex->complex) (b:complex)
       ((complex_mul:complex->complex->complex) (c:complex)
       ((Cx:real->complex)
       ((real_neg:real->real) ((real_of_num:num->real)1))))))
       ((complex_mul:complex->complex->complex) (a:complex)
       ((complex_mul:complex->complex->complex) (c:complex)
       ((complex_mul:complex->complex->complex) (c:complex)
       ((Cx:real->complex) ((real_of_num:num->real)1))))) =
       (Cx:real->complex) ((real_of_num:num->real)0)) \/
     ~((complex_add:complex->complex->complex)
       ((complex_mul:complex->complex->complex) (b:complex)
       ((complex_mul:complex->complex->complex) (b:complex)
       ((complex_mul:complex->complex->complex) (b:complex)
       ((Cx:real->complex)
       ((real_neg:real->real) ((real_of_num:num->real)1))))))
       ((complex_mul:complex->complex->complex) (a:complex)
       ((complex_mul:complex->complex->complex) (b:complex)
       ((complex_mul:complex->complex->complex) (c:complex)
       ((Cx:real->complex) ((real_of_num:num->real)2))))) =
       (Cx:real->complex) ((real_of_num:num->real)0)))) \/
   ((complex_mul:complex->complex->complex) (a:complex)
    ((Cx:real->complex) ((real_of_num:num->real)1)) =
    (Cx:real->complex) ((real_of_num:num->real)0) /\
    (complex_mul:complex->complex->complex) (b:complex)
    ((Cx:real->complex) ((real_of_num:num->real)1)) =
    (Cx:real->complex) ((real_of_num:num->real)0) /\
    (complex_mul:complex->complex->complex) (c:complex)
    ((Cx:real->complex) ((real_of_num:num->real)1)) =
    (Cx:real->complex) ((real_of_num:num->real)0)) /\
   ((complex_mul:complex->complex->complex) (a:complex)
    ((Cx:real->complex) ((real_of_num:num->real)1)) =
    (Cx:real->complex) ((real_of_num:num->real)0) /\
    ((complex_mul:complex->complex->complex) (b:complex)
     ((Cx:real->complex) ((real_of_num:num->real)1)) =
     (Cx:real->complex) ((real_of_num:num->real)0) /\
     (complex_mul:complex->complex->complex) (c:complex)
     ((Cx:real->complex) ((real_of_num:num->real)1)) =
     (Cx:real->complex) ((real_of_num:num->real)0) \/
     ~((complex_mul:complex->complex->complex) (b:complex)
       ((Cx:real->complex) ((real_of_num:num->real)1)) =
       (Cx:real->complex) ((real_of_num:num->real)0))) \/
    ~((complex_mul:complex->complex->complex) (a:complex)
      ((Cx:real->complex) ((real_of_num:num->real)1)) =
      (Cx:real->complex) ((real_of_num:num->real)0)))) =
  ((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
   (b:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
   (c:complex) = (Cx:real->complex) ((real_of_num:num->real)0) \/
   ~((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) /\
   ~((complex_pow:complex->num->complex) (b:complex) 2 =
     (complex_mul:complex->complex->complex)
     ((Cx:real->complex) ((real_of_num:num->real)4))
     ((complex_mul:complex->complex->complex) (a:complex) (c:complex)))) [39]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [COMPLEX_ENTIRE; CX_INJ; REAL_OF_NUM_EQ; ARITH]),38;
  (~((poly:(complex)list->complex->complex)
     [(poly:(complex)list->complex->complex) [] (b:complex);
      (poly:(complex)list->complex->complex)
      [(poly:(complex)list->complex->complex)
       [(Cx:real->complex) ((real_of_num:num->real)1)]
       (c:complex)]
      (b:complex)]
     (a:complex) =
     (Cx:real->complex) ((real_of_num:num->real)0)) /\
   ((poly:(complex)list->complex->complex)
    [(poly:(complex)list->complex->complex) [] (b:complex);
     (poly:(complex)list->complex->complex)
     [(poly:(complex)list->complex->complex)
      [(Cx:real->complex) ((real_of_num:num->real)1)]
      (c:complex)]
     (b:complex)]
    (a:complex) =
    (Cx:real->complex) ((real_of_num:num->real)0) /\
    ((poly:(complex)list->complex->complex)
     [(poly:(complex)list->complex->complex)
      [(poly:(complex)list->complex->complex) [] (c:complex);
       (poly:(complex)list->complex->complex)
       [(Cx:real->complex) ((real_of_num:num->real)1)]
       (c:complex)]
      (b:complex)]
     (a:complex) =
     (Cx:real->complex) ((real_of_num:num->real)0) /\
     (poly:(complex)list->complex->complex)
     [(poly:(complex)list->complex->complex)
      [(poly:(complex)list->complex->complex)
       [(Cx:real->complex) ((real_of_num:num->real)0);
        (Cx:real->complex) ((real_of_num:num->real)1)]
       (c:complex)]
      (b:complex)]
     (a:complex) =
     (Cx:real->complex) ((real_of_num:num->real)0) /\
     (~((poly:(complex)list->complex->complex)
        [(poly:(complex)list->complex->complex)
         [(poly:(complex)list->complex->complex) [] (c:complex);
          (poly:(complex)list->complex->complex)
          [(Cx:real->complex)
           ((real_neg:real->real) ((real_of_num:num->real)1))]
          (c:complex)]
         (b:complex)]
        (a:complex) =
        (Cx:real->complex) ((real_of_num:num->real)0)) \/
      ~((poly:(complex)list->complex->complex)
        [(poly:(complex)list->complex->complex) [] (b:complex);
         (poly:(complex)list->complex->complex)
         [(poly:(complex)list->complex->complex)
          [(Cx:real->complex)
           ((real_neg:real->real) ((real_of_num:num->real)2))]
          (c:complex)]
         (b:complex)]
        (a:complex) =
        (Cx:real->complex) ((real_of_num:num->real)0))) \/
     ~((poly:(complex)list->complex->complex)
       [(poly:(complex)list->complex->complex)
        [(poly:(complex)list->complex->complex) [] (c:complex);
         (poly:(complex)list->complex->complex)
         [(Cx:real->complex) ((real_of_num:num->real)1)]
         (c:complex)]
        (b:complex)]
       (a:complex) =
       (Cx:real->complex) ((real_of_num:num->real)0)) /\
     ~((poly:(complex)list->complex->complex)
       [(poly:(complex)list->complex->complex)
        [(poly:(complex)list->complex->complex) [] (c:complex);
         (poly:(complex)list->complex->complex) [] (c:complex);
         (poly:(complex)list->complex->complex)
         [(Cx:real->complex)
          ((real_neg:real->real) ((real_of_num:num->real)1))]
         (c:complex)]
        (b:complex);
        (poly:(complex)list->complex->complex)
        [(poly:(complex)list->complex->complex)
         [(Cx:real->complex) ((real_of_num:num->real)0);
          (Cx:real->complex) ((real_of_num:num->real)2)]
         (c:complex)]
        (b:complex)]
       (a:complex) =
       (Cx:real->complex) ((real_of_num:num->real)0))) \/
    ~((poly:(complex)list->complex->complex)
      [(poly:(complex)list->complex->complex) [] (b:complex);
       (poly:(complex)list->complex->complex)
       [(poly:(complex)list->complex->complex)
        [(Cx:real->complex) ((real_of_num:num->real)1)]
        (c:complex)]
       (b:complex)]
      (a:complex) =
      (Cx:real->complex) ((real_of_num:num->real)0)) /\
    ~((poly:(complex)list->complex->complex)
      [(poly:(complex)list->complex->complex) [] (b:complex);
       (poly:(complex)list->complex->complex)
       [(poly:(complex)list->complex->complex) [] (c:complex);
        (poly:(complex)list->complex->complex) [] (c:complex);
        (poly:(complex)list->complex->complex)
        [(Cx:real->complex) ((real_of_num:num->real)1)]
        (c:complex)]
       (b:complex);
       (poly:(complex)list->complex->complex)
       [(poly:(complex)list->complex->complex)
        [(Cx:real->complex) ((real_of_num:num->real)0);
         (Cx:real->complex)
         ((real_neg:real->real) ((real_of_num:num->real)4))]
        (c:complex)]
       (b:complex)]
      (a:complex) =
      (Cx:real->complex) ((real_of_num:num->real)0))) \/
   ~((poly:(complex)list->complex->complex)
     [(poly:(complex)list->complex->complex) [] (b:complex);
      (poly:(complex)list->complex->complex)
      [(poly:(complex)list->complex->complex)
       [(Cx:real->complex) ((real_of_num:num->real)1)]
       (c:complex)]
      (b:complex)]
     (a:complex) =
     (Cx:real->complex) ((real_of_num:num->real)0)) /\
   ((poly:(complex)list->complex->complex)
    [(poly:(complex)list->complex->complex) [] (b:complex);
     (poly:(complex)list->complex->complex)
     [(poly:(complex)list->complex->complex)
      [(Cx:real->complex) ((real_of_num:num->real)1)]
      (c:complex)]
     (b:complex)]
    (a:complex) =
    (Cx:real->complex) ((real_of_num:num->real)0) /\
    ((poly:(complex)list->complex->complex)
     [(poly:(complex)list->complex->complex)
      [(poly:(complex)list->complex->complex) [] (c:complex);
       (poly:(complex)list->complex->complex)
       [(Cx:real->complex) ((real_of_num:num->real)1)]
       (c:complex)]
      (b:complex)]
     (a:complex) =
     (Cx:real->complex) ((real_of_num:num->real)0) /\
     (poly:(complex)list->complex->complex)
     [(poly:(complex)list->complex->complex)
      [(poly:(complex)list->complex->complex)
       [(Cx:real->complex) ((real_of_num:num->real)0);
        (Cx:real->complex) ((real_of_num:num->real)1)]
       (c:complex)]
      (b:complex)]
     (a:complex) =
     (Cx:real->complex) ((real_of_num:num->real)0) /\
     ~((poly:(complex)list->complex->complex)
       [(poly:(complex)list->complex->complex)
        [(poly:(complex)list->complex->complex)
         [(Cx:real->complex) ((real_of_num:num->real)0);
          (Cx:real->complex)
          ((real_neg:real->real) ((real_of_num:num->real)1))]
         (c:complex)]
        (b:complex)]
       (a:complex) =
       (Cx:real->complex) ((real_of_num:num->real)0)) \/
     ~((poly:(complex)list->complex->complex)
       [(poly:(complex)list->complex->complex)
        [(poly:(complex)list->complex->complex) [] (c:complex);
         (poly:(complex)list->complex->complex)
         [(Cx:real->complex) ((real_of_num:num->real)1)]
         (c:complex)]
        (b:complex)]
       (a:complex) =
       (Cx:real->complex) ((real_of_num:num->real)0)) /\
     ~((poly:(complex)list->complex->complex)
       [(poly:(complex)list->complex->complex)
        [(poly:(complex)list->complex->complex) [] (c:complex);
         (poly:(complex)list->complex->complex) [] (c:complex);
         (poly:(complex)list->complex->complex)
         [(Cx:real->complex) ((real_of_num:num->real)0);
          (Cx:real->complex)
          ((real_neg:real->real) ((real_of_num:num->real)1))]
         (c:complex)]
        (b:complex);
        (poly:(complex)list->complex->complex)
        [(poly:(complex)list->complex->complex)
         [(Cx:real->complex) ((real_of_num:num->real)0);
          (Cx:real->complex) ((real_of_num:num->real)0);
          (Cx:real->complex) ((real_of_num:num->real)1)]
         (c:complex)]
        (b:complex)]
       (a:complex) =
       (Cx:real->complex) ((real_of_num:num->real)0))) \/
    ~((poly:(complex)list->complex->complex)
      [(poly:(complex)list->complex->complex) [] (b:complex);
       (poly:(complex)list->complex->complex)
       [(poly:(complex)list->complex->complex)
        [(Cx:real->complex) ((real_of_num:num->real)1)]
        (c:complex)]
       (b:complex)]
      (a:complex) =
      (Cx:real->complex) ((real_of_num:num->real)0)) /\
    (~((poly:(complex)list->complex->complex)
       [(poly:(complex)list->complex->complex) [] (b:complex);
        (poly:(complex)list->complex->complex) [] (b:complex);
        (poly:(complex)list->complex->complex)
        [(poly:(complex)list->complex->complex) [] (c:complex);
         (poly:(complex)list->complex->complex) [] (c:complex);
         (poly:(complex)list->complex->complex)
         [(Cx:real->complex) ((real_of_num:num->real)0);
          (Cx:real->complex)
          ((real_neg:real->real) ((real_of_num:num->real)1))]
         (c:complex)]
        (b:complex);
        (poly:(complex)list->complex->complex)
        [(poly:(complex)list->complex->complex)
         [(Cx:real->complex) ((real_of_num:num->real)0);
          (Cx:real->complex) ((real_of_num:num->real)0);
          (Cx:real->complex) ((real_of_num:num->real)4)]
         (c:complex)]
        (b:complex)]
       (a:complex) =
       (Cx:real->complex) ((real_of_num:num->real)0)) \/
     ~((poly:(complex)list->complex->complex)
       [(poly:(complex)list->complex->complex) [] (b:complex);
        (poly:(complex)list->complex->complex) [] (b:complex);
        (poly:(complex)list->complex->complex)
        [(poly:(complex)list->complex->complex) [] (c:complex);
         (poly:(complex)list->complex->complex) [] (c:complex);
         (poly:(complex)list->complex->complex) [] (c:complex);
         (poly:(complex)list->complex->complex)
         [(Cx:real->complex)
          ((real_neg:real->real) ((real_of_num:num->real)1))]
         (c:complex)]
        (b:complex);
        (poly:(complex)list->complex->complex)
        [(poly:(complex)list->complex->complex) [] (c:complex);
         (poly:(complex)list->complex->complex)
         [(Cx:real->complex) ((real_of_num:num->real)0);
          (Cx:real->complex) ((real_of_num:num->real)4)]
         (c:complex)]
        (b:complex)]
       (a:complex) =
       (Cx:real->complex) ((real_of_num:num->real)0)))) \/
   ((poly:(complex)list->complex->complex)
    [(poly:(complex)list->complex->complex) [] (b:complex);
     (poly:(complex)list->complex->complex)
     [(poly:(complex)list->complex->complex)
      [(Cx:real->complex) ((real_of_num:num->real)1)]
      (c:complex)]
     (b:complex)]
    (a:complex) =
    (Cx:real->complex) ((real_of_num:num->real)0) /\
    ~((poly:(complex)list->complex->complex)
      [(poly:(complex)list->complex->complex)
       [(poly:(complex)list->complex->complex) [] (c:complex);
        (poly:(complex)list->complex->complex)
        [(Cx:real->complex) ((real_of_num:num->real)1)]
        (c:complex)]
       (b:complex)]
      (a:complex) =
      (Cx:real->complex) ((real_of_num:num->real)0))) /\
   ((poly:(complex)list->complex->complex)
    [(poly:(complex)list->complex->complex) [] (b:complex);
     (poly:(complex)list->complex->complex)
     [(poly:(complex)list->complex->complex)
      [(Cx:real->complex) ((real_of_num:num->real)1)]
      (c:complex)]
     (b:complex)]
    (a:complex) =
    (Cx:real->complex) ((real_of_num:num->real)0) /\
    (poly:(complex)list->complex->complex)
    [(poly:(complex)list->complex->complex)
     [(poly:(complex)list->complex->complex) [] (c:complex);
      (poly:(complex)list->complex->complex)
      [(Cx:real->complex) ((real_of_num:num->real)1)]
      (c:complex)]
     (b:complex)]
    (a:complex) =
    (Cx:real->complex) ((real_of_num:num->real)0) /\
    ~((poly:(complex)list->complex->complex)
      [(poly:(complex)list->complex->complex)
       [(poly:(complex)list->complex->complex)
        [(Cx:real->complex) ((real_of_num:num->real)0);
         (Cx:real->complex) ((real_of_num:num->real)1)]
        (c:complex)]
       (b:complex)]
      (a:complex) =
      (Cx:real->complex) ((real_of_num:num->real)0)) /\
    (poly:(complex)list->complex->complex)
    [(poly:(complex)list->complex->complex)
     [(poly:(complex)list->complex->complex)
      [(Cx:real->complex) ((real_of_num:num->real)0);
       (Cx:real->complex) ((real_of_num:num->real)1)]
      (c:complex)]
     (b:complex)]
    (a:complex) =
    (Cx:real->complex) ((real_of_num:num->real)0) \/
    ~((poly:(complex)list->complex->complex)
      [(poly:(complex)list->complex->complex) [] (b:complex);
       (poly:(complex)list->complex->complex)
       [(poly:(complex)list->complex->complex)
        [(Cx:real->complex) ((real_of_num:num->real)1)]
        (c:complex)]
       (b:complex)]
      (a:complex) =
      (Cx:real->complex) ((real_of_num:num->real)0)) /\
    (~((poly:(complex)list->complex->complex)
       [(poly:(complex)list->complex->complex)
        [(poly:(complex)list->complex->complex) [] (c:complex);
         (poly:(complex)list->complex->complex) [] (c:complex);
         (poly:(complex)list->complex->complex)
         [(Cx:real->complex) ((real_of_num:num->real)0);
          (Cx:real->complex)
          ((real_neg:real->real) ((real_of_num:num->real)1))]
         (c:complex)]
        (b:complex);
        (poly:(complex)list->complex->complex)
        [(poly:(complex)list->complex->complex)
         [(Cx:real->complex) ((real_of_num:num->real)0);
          (Cx:real->complex) ((real_of_num:num->real)0);
          (Cx:real->complex) ((real_of_num:num->real)1)]
         (c:complex)]
        (b:complex)]
       (a:complex) =
       (Cx:real->complex) ((real_of_num:num->real)0)) \/
     ~((poly:(complex)list->complex->complex)
       [(poly:(complex)list->complex->complex)
        [(poly:(complex)list->complex->complex) [] (c:complex);
         (poly:(complex)list->complex->complex) [] (c:complex);
         (poly:(complex)list->complex->complex) [] (c:complex);
         (poly:(complex)list->complex->complex)
         [(Cx:real->complex)
          ((real_neg:real->real) ((real_of_num:num->real)1))]
         (c:complex)]
        (b:complex);
        (poly:(complex)list->complex->complex)
        [(poly:(complex)list->complex->complex) [] (c:complex);
         (poly:(complex)list->complex->complex)
         [(Cx:real->complex) ((real_of_num:num->real)0);
          (Cx:real->complex) ((real_of_num:num->real)2)]
         (c:complex)]
        (b:complex)]
       (a:complex) =
       (Cx:real->complex) ((real_of_num:num->real)0)))) \/
   ((poly:(complex)list->complex->complex)
    [(poly:(complex)list->complex->complex) [] (b:complex);
     (poly:(complex)list->complex->complex)
     [(poly:(complex)list->complex->complex)
      [(Cx:real->complex) ((real_of_num:num->real)1)]
      (c:complex)]
     (b:complex)]
    (a:complex) =
    (Cx:real->complex) ((real_of_num:num->real)0) /\
    (poly:(complex)list->complex->complex)
    [(poly:(complex)list->complex->complex)
     [(poly:(complex)list->complex->complex) [] (c:complex);
      (poly:(complex)list->complex->complex)
      [(Cx:real->complex) ((real_of_num:num->real)1)]
      (c:complex)]
     (b:complex)]
    (a:complex) =
    (Cx:real->complex) ((real_of_num:num->real)0) /\
    (poly:(complex)list->complex->complex)
    [(poly:(complex)list->complex->complex)
     [(poly:(complex)list->complex->complex)
      [(Cx:real->complex) ((real_of_num:num->real)0);
       (Cx:real->complex) ((real_of_num:num->real)1)]
      (c:complex)]
     (b:complex)]
    (a:complex) =
    (Cx:real->complex) ((real_of_num:num->real)0)) /\
   ((poly:(complex)list->complex->complex)
    [(poly:(complex)list->complex->complex) [] (b:complex);
     (poly:(complex)list->complex->complex)
     [(poly:(complex)list->complex->complex)
      [(Cx:real->complex) ((real_of_num:num->real)1)]
      (c:complex)]
     (b:complex)]
    (a:complex) =
    (Cx:real->complex) ((real_of_num:num->real)0) /\
    ((poly:(complex)list->complex->complex)
     [(poly:(complex)list->complex->complex)
      [(poly:(complex)list->complex->complex) [] (c:complex);
       (poly:(complex)list->complex->complex)
       [(Cx:real->complex) ((real_of_num:num->real)1)]
       (c:complex)]
      (b:complex)]
     (a:complex) =
     (Cx:real->complex) ((real_of_num:num->real)0) /\
     (poly:(complex)list->complex->complex)
     [(poly:(complex)list->complex->complex)
      [(poly:(complex)list->complex->complex)
       [(Cx:real->complex) ((real_of_num:num->real)0);
        (Cx:real->complex) ((real_of_num:num->real)1)]
       (c:complex)]
      (b:complex)]
     (a:complex) =
     (Cx:real->complex) ((real_of_num:num->real)0) \/
     ~((poly:(complex)list->complex->complex)
       [(poly:(complex)list->complex->complex)
        [(poly:(complex)list->complex->complex) [] (c:complex);
         (poly:(complex)list->complex->complex)
         [(Cx:real->complex) ((real_of_num:num->real)1)]
         (c:complex)]
        (b:complex)]
       (a:complex) =
       (Cx:real->complex) ((real_of_num:num->real)0))) \/
    ~((poly:(complex)list->complex->complex)
      [(poly:(complex)list->complex->complex) [] (b:complex);
       (poly:(complex)list->complex->complex)
       [(poly:(complex)list->complex->complex)
        [(Cx:real->complex) ((real_of_num:num->real)1)]
        (c:complex)]
       (b:complex)]
      (a:complex) =
      (Cx:real->complex) ((real_of_num:num->real)0)))) =
  ((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
   (b:complex) = (Cx:real->complex) ((real_of_num:num->real)0) /\
   (c:complex) = (Cx:real->complex) ((real_of_num:num->real)0) \/
   ~((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) /\
   ~((complex_pow:complex->num->complex) (b:complex) 2 =
     (complex_mul:complex->complex->complex)
     ((Cx:real->complex) ((real_of_num:num->real)4))
     ((complex_mul:complex->complex->complex) (a:complex) (c:complex)))) [40]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [poly; COMPLEX_MUL_RZERO; COMPLEX_ADD_LID; COMPLEX_ADD_RID]),39;
qed
  by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (LAND_CONV FULL_COMPLEX_QUELIM_CONV)),40;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Do the same thing directly.                                               *)
(* ------------------------------------------------------------------------- *)

(**** This seems barely feasible

let th = time prove
 (`!a b c.
      (?x y. (a * x pow 2 + b * x + c = Cx(&0)) /\
             (a * y pow 2 + b * y + c = Cx(&0)) /\
             ~(x = y)) <=>
      (a = Cx(&0)) /\ (b = Cx(&0)) /\ (c = Cx(&0)) \/
      ~(a = Cx(&0)) /\ ~(b pow 2 = Cx(&4) * a * c)`,
  CONV_TAC FULL_COMPLEX_QUELIM_CONV);;

 ****)

(* ------------------------------------------------------------------------- *)
(* More ambitious: determine a unique circle. Also not true over complexes.  *)
(* (consider the points (k, k i) where i is the imaginary unit...)           *)
(* ------------------------------------------------------------------------- *)

(********** Takes too long, I think, and too much memory too

let th = prove
 (`~(!x1 y1 x2 y2 x3 y3 x0 y0 x0' y0'.
        ((x1 - x0) pow 2 + (y1 - y0) pow 2 =
         (x2 - x0) pow 2 + (y2 - y0) pow 2) /\
        ((x2 - x0) pow 2 + (y2 - y0) pow 2 =
         (x3 - x0) pow 2 + (y3 - y0) pow 2) /\
        ((x1 - x0') pow 2 + (y1 - y0') pow 2 =
         (x2 - x0') pow 2 + (y2 - y0') pow 2) /\
        ((x2 - x0') pow 2 + (y2 - y0') pow 2 =
         (x3 - x0') pow 2 + (y3 - y0') pow 2)
        ==> (x0 = x0') /\ (y0 = y0'))`,
  CONV_TAC FULL_COMPLEX_QUELIM_CONV);;

 *************)

(* ------------------------------------------------------------------------- *)
(* Side of a triangle in terms of its bisectors; Kapur survey 5.1.           *)
(* ------------------------------------------------------------------------- *)

(*************
let th = time FULL_COMPLEX_QUELIM_CONV
 `?b c. (p1 = ai pow 2 * (b + c) pow 2 - c * b * (c + b - a) * (c + b + a)) /\
        (p2 = ae pow 2 * (c - b) pow 2 - c * b * (a + b - c) * (a - b + a)) /\
        (p3 = be pow 2 * (c - a) pow 2 - a * c * (a + b - c) * (c + b - a))`;;

 *************)

(* ========================================================================= *)
(* The three forms of curve25519 related via isomorphisms.                   *)
(* ========================================================================= *)

needs "EC/edmont.ml";;
needs "EC/montwe.ml";;
needs "EC/edwards25519.ml";;
needs "EC/curve25519.ml";;
needs "EC/wei25519.ml";;

(* ------------------------------------------------------------------------- *)
(* Extra scaling factor.                                                     *)
(* ------------------------------------------------------------------------- *)

(***
https://datatracker.ietf.org/doc/html/draft-ietf-lwig-curve-representations-23
In terms of the other parameters c_25519 = sqrt(-(A_25519+2)/B_25519)
***)

let c_25519 = define `c_25519 = 51042569399160536130206135233146329284152202253034631822681833788666877215207`;;

(* ------------------------------------------------------------------------- *)
(* Mappings between Edwards and Montgomery forms.                            *)
(* ------------------------------------------------------------------------- *)

let curve25519_of_edwards25519 = define
 `curve25519_of_edwards25519 =
        montgomery_of_edwards (integer_mod_ring p_25519) (&c_25519)`;;

let edwards25519_of_curve25519 = define
 `edwards25519_of_curve25519 =
        edwards_of_montgomery (integer_mod_ring p_25519) (&c_25519)`;;

let MCURVE_OF_ECURVE_25519 = Miz3_inline.prove
 (`mcurve_of_ecurve (integer_mod_ring p_25519,&e_25519,&d_25519) (&c_25519) =
   (integer_mod_ring p_25519,&A_25519,&1)`,
  ("@binding:EC/family25519.ml:34:4:MCURVE_OF_ECURVE_25519:0", {miz|mcurve_of_ecurve (integer_mod_ring p_25519,&e_25519,&d_25519)
(&c_25519) =
integer_mod_ring p_25519,&A_25519,&1
proof
  ring_div
  (integer_mod_ring
  57896044618658097711785492504343953926634992332820282019728792003956564819949)
  (ring_mul
   (integer_mod_ring
   57896044618658097711785492504343953926634992332820282019728792003956564819949)
   (ring_of_num
    (integer_mod_ring
    57896044618658097711785492504343953926634992332820282019728792003956564819949)
   2)
  (ring_add
   (integer_mod_ring
   57896044618658097711785492504343953926634992332820282019728792003956564819949)
   (&57896044618658097711785492504343953926634992332820282019728792003956564819948)
  (&37095705934669439343138083508754565189542113879843219016388785533085940283555)))
  (ring_sub
   (integer_mod_ring
   57896044618658097711785492504343953926634992332820282019728792003956564819949)
   (&57896044618658097711785492504343953926634992332820282019728792003956564819948)
  (&37095705934669439343138083508754565189542113879843219016388785533085940283555)) =
  &486662 /\
  ring_div
  (integer_mod_ring
  57896044618658097711785492504343953926634992332820282019728792003956564819949)
  (ring_div
   (integer_mod_ring
   57896044618658097711785492504343953926634992332820282019728792003956564819949)
   (ring_of_num
    (integer_mod_ring
    57896044618658097711785492504343953926634992332820282019728792003956564819949)
   4)
  (ring_sub
   (integer_mod_ring
   57896044618658097711785492504343953926634992332820282019728792003956564819949)
   (&57896044618658097711785492504343953926634992332820282019728792003956564819948)
  (&37095705934669439343138083508754565189542113879843219016388785533085940283555)))
  (ring_pow
   (integer_mod_ring
   57896044618658097711785492504343953926634992332820282019728792003956564819949)
   (&51042569399160536130206135233146329284152202253034631822681833788666877215207)
  2) =
  &1 [sufficient2] by (CONV_TAC (DEPTH_CONV INTEGER_MOD_RING_RED_CONV) THEN REWRITE_TAC []);
  ring_div (integer_mod_ring p_25519)
  (ring_mul (integer_mod_ring p_25519)
   (ring_of_num (integer_mod_ring p_25519) 2)
  (ring_add (integer_mod_ring p_25519) (&e_25519) (&d_25519)))
  (ring_sub (integer_mod_ring p_25519) (&e_25519) (&d_25519)) =
  &A_25519 /\
  ring_div (integer_mod_ring p_25519)
  (ring_div (integer_mod_ring p_25519)
   (ring_of_num (integer_mod_ring p_25519) 4)
  (ring_sub (integer_mod_ring p_25519) (&e_25519) (&d_25519)))
  (ring_pow (integer_mod_ring p_25519) (&c_25519) 2) =
  &1 [sufficient] by REWRITE_TAC [p_25519; A_25519; e_25519; d_25519; c_25519], sufficient2;
qed by REWRITE_TAC [mcurve_of_ecurve; PAIR_EQ], sufficient;
|miz}));;

let GROUP_ISOMORPHISMS_EDWARDS25519_CURVE25519 = Miz3_inline.prove
 (`group_isomorphisms
      (edwards25519_group,curve25519_group)
      (curve25519_of_edwards25519,edwards25519_of_curve25519)`,
  ("@binding:EC/family25519.ml:41:4:GROUP_ISOMORPHISMS_EDWARDS25519_CURVE25519:0", {miz|group_isomorphisms (edwards25519_group,curve25519_group)
(curve25519_of_edwards25519,edwards25519_of_curve25519)
proof
  ((((/\) :bool->bool->bool)
    (((~) :bool->bool)
     ((((=) :int->int->bool) ((int_of_num :num->int) (p_25519 :num)))
      ((int_of_num :num->int)
       ((NUMERAL :num->num)
        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
   ((((/\) :bool->bool->bool)
     ((((\/) :bool->bool->bool)
       ((((=) :int->int->bool) ((int_of_num :num->int) (p_25519 :num)))
        ((int_of_num :num->int) ((NUMERAL :num->num) (_0 :num)))))
      ((((/\) :bool->bool->bool)
        (((int_le :int->int->bool)
          ((int_of_num :num->int) ((NUMERAL :num->num) (_0 :num))))
         ((int_of_num :num->int) (e_25519 :num))))
       (((int_lt :int->int->bool)
         ((int_of_num :num->int) (e_25519 :num)))
        ((int_of_num :num->int) (p_25519 :num))))))
    ((((/\) :bool->bool->bool)
      ((((\/) :bool->bool->bool)
        ((((=) :int->int->bool) ((int_of_num :num->int) (p_25519 :num)))
         ((int_of_num :num->int) ((NUMERAL :num->num) (_0 :num)))))
       ((((/\) :bool->bool->bool)
         (((int_le :int->int->bool)
           ((int_of_num :num->int) ((NUMERAL :num->num) (_0 :num))))
          ((int_of_num :num->int) (d_25519 :num))))
        (((int_lt :int->int->bool)
          ((int_of_num :num->int) (d_25519 :num)))
         ((int_of_num :num->int) (p_25519 :num))))))
     ((((/\) :bool->bool->bool)
       ((((\/) :bool->bool->bool)
         ((((=) :int->int->bool) ((int_of_num :num->int) (p_25519 :num)))
          ((int_of_num :num->int) ((NUMERAL :num->num) (_0 :num)))))
        ((((/\) :bool->bool->bool)
          (((int_le :int->int->bool)
            ((int_of_num :num->int) ((NUMERAL :num->num) (_0 :num))))
           ((int_of_num :num->int) (c_25519 :num))))
         (((int_lt :int->int->bool)
           ((int_of_num :num->int) (c_25519 :num)))
          ((int_of_num :num->int) (p_25519 :num))))))
      ((((/\) :bool->bool->bool)
        (((~) :bool->bool)
         ((((=) :int->int->bool) ((int_of_num :num->int) (e_25519 :num)))
          ((int_of_num :num->int) (d_25519 :num)))))
       ((((/\) :bool->bool->bool)
         (((~) :bool->bool)
          ((((=) :int->int->bool)
            ((int_of_num :num->int) (e_25519 :num)))
           ((int_of_num :num->int) ((NUMERAL :num->num) (_0 :num))))))
        ((((/\) :bool->bool->bool)
          (((~) :bool->bool)
           ((((=) :int->int->bool)
             ((int_of_num :num->int) (d_25519 :num)))
            ((int_of_num :num->int) ((NUMERAL :num->num) (_0 :num))))))
         (((~) :bool->bool)
          ((((=) :int->int->bool)
            ((int_of_num :num->int) (c_25519 :num)))
           ((int_of_num :num->int) ((NUMERAL :num->num) (_0 :num)))))))))))) [sufficient7] by (REWRITE_TAC [p_25519; e_25519; d_25519; c_25519] THEN CONV_TAC INT_REDUCE_CONV);
  ((((/\) :bool->bool->bool)
    (((~) :bool->bool)
     ((((=) :int->int->bool) ((int_of_num :num->int) (p_25519 :num)))
      ((int_of_num :num->int)
       ((NUMERAL :num->num)
        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
   ((((/\) :bool->bool->bool)
     ((((IN) :int->(int->bool)->bool)
       ((int_of_num :num->int) (e_25519 :num)))
      ((ring_carrier :(int)ring->int->bool)
       ((integer_mod_ring :num->(int)ring) (p_25519 :num)))))
    ((((/\) :bool->bool->bool)
      ((((IN) :int->(int->bool)->bool)
        ((int_of_num :num->int) (d_25519 :num)))
       ((ring_carrier :(int)ring->int->bool)
        ((integer_mod_ring :num->(int)ring) (p_25519 :num)))))
     ((((/\) :bool->bool->bool)
       ((((IN) :int->(int->bool)->bool)
         ((int_of_num :num->int) (c_25519 :num)))
        ((ring_carrier :(int)ring->int->bool)
         ((integer_mod_ring :num->(int)ring) (p_25519 :num)))))
      ((((/\) :bool->bool->bool)
        (((~) :bool->bool)
         ((((=) :int->int->bool) ((int_of_num :num->int) (e_25519 :num)))
          ((int_of_num :num->int) (d_25519 :num)))))
       ((((/\) :bool->bool->bool)
         (((~) :bool->bool)
          ((((=) :int->int->bool)
            ((int_of_num :num->int) (e_25519 :num)))
           ((ring_0 :(int)ring->int)
            ((integer_mod_ring :num->(int)ring) (p_25519 :num))))))
        ((((/\) :bool->bool->bool)
          (((~) :bool->bool)
           ((((=) :int->int->bool)
             ((int_of_num :num->int) (d_25519 :num)))
            ((ring_0 :(int)ring->int)
             ((integer_mod_ring :num->(int)ring) (p_25519 :num))))))
         (((~) :bool->bool)
          ((((=) :int->int->bool)
            ((int_of_num :num->int) (c_25519 :num)))
           ((ring_0 :(int)ring->int)
            ((integer_mod_ring :num->(int)ring) (p_25519 :num)))))))))))) [sufficient6] by REWRITE_TAC [IN_INTEGER_MOD_RING_CARRIER; INTEGER_MOD_RING], sufficient7;
  ((((/\) :bool->bool->bool)
    (((~) :bool->bool)
     ((((=) :num->num->bool)
       ((ring_char :(int)ring->num)
        ((integer_mod_ring :num->(int)ring) (p_25519 :num))))
      ((NUMERAL :num->num)
       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
   ((((/\) :bool->bool->bool)
     ((((IN) :int->(int->bool)->bool)
       ((int_of_num :num->int) (e_25519 :num)))
      ((ring_carrier :(int)ring->int->bool)
       ((integer_mod_ring :num->(int)ring) (p_25519 :num)))))
    ((((/\) :bool->bool->bool)
      ((((IN) :int->(int->bool)->bool)
        ((int_of_num :num->int) (d_25519 :num)))
       ((ring_carrier :(int)ring->int->bool)
        ((integer_mod_ring :num->(int)ring) (p_25519 :num)))))
     ((((/\) :bool->bool->bool)
       ((((IN) :int->(int->bool)->bool)
         ((int_of_num :num->int) (c_25519 :num)))
        ((ring_carrier :(int)ring->int->bool)
         ((integer_mod_ring :num->(int)ring) (p_25519 :num)))))
      ((((/\) :bool->bool->bool)
        (((~) :bool->bool)
         ((((=) :int->int->bool) ((int_of_num :num->int) (e_25519 :num)))
          ((int_of_num :num->int) (d_25519 :num)))))
       ((((/\) :bool->bool->bool)
         (((~) :bool->bool)
          ((((=) :int->int->bool)
            ((int_of_num :num->int) (e_25519 :num)))
           ((ring_0 :(int)ring->int)
            ((integer_mod_ring :num->(int)ring) (p_25519 :num))))))
        ((((/\) :bool->bool->bool)
          (((~) :bool->bool)
           ((((=) :int->int->bool)
             ((int_of_num :num->int) (d_25519 :num)))
            ((ring_0 :(int)ring->int)
             ((integer_mod_ring :num->(int)ring) (p_25519 :num))))))
         (((~) :bool->bool)
          ((((=) :int->int->bool)
            ((int_of_num :num->int) (c_25519 :num)))
           ((ring_0 :(int)ring->int)
            ((integer_mod_ring :num->(int)ring) (p_25519 :num)))))))))))) [sufficient5] by REWRITE_TAC [INTEGER_MOD_RING_CHAR; GSYM INT_OF_NUM_EQ], sufficient6;
  ((((/\) :bool->bool->bool)
    ((field :(int)ring->bool)
     ((integer_mod_ring :num->(int)ring) (p_25519 :num))))
   ((((/\) :bool->bool->bool)
     (((~) :bool->bool)
      ((((=) :num->num->bool)
        ((ring_char :(int)ring->num)
         ((integer_mod_ring :num->(int)ring) (p_25519 :num))))
       ((NUMERAL :num->num)
        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
    ((((/\) :bool->bool->bool)
      ((((IN) :int->(int->bool)->bool)
        ((int_of_num :num->int) (e_25519 :num)))
       ((ring_carrier :(int)ring->int->bool)
        ((integer_mod_ring :num->(int)ring) (p_25519 :num)))))
     ((((/\) :bool->bool->bool)
       ((((IN) :int->(int->bool)->bool)
         ((int_of_num :num->int) (d_25519 :num)))
        ((ring_carrier :(int)ring->int->bool)
         ((integer_mod_ring :num->(int)ring) (p_25519 :num)))))
      ((((/\) :bool->bool->bool)
        ((((IN) :int->(int->bool)->bool)
          ((int_of_num :num->int) (c_25519 :num)))
         ((ring_carrier :(int)ring->int->bool)
          ((integer_mod_ring :num->(int)ring) (p_25519 :num)))))
       ((((/\) :bool->bool->bool)
         (((~) :bool->bool)
          ((((=) :int->int->bool)
            ((int_of_num :num->int) (e_25519 :num)))
           ((int_of_num :num->int) (d_25519 :num)))))
        ((((/\) :bool->bool->bool)
          (((~) :bool->bool)
           ((((=) :int->int->bool)
             ((int_of_num :num->int) (e_25519 :num)))
            ((ring_0 :(int)ring->int)
             ((integer_mod_ring :num->(int)ring) (p_25519 :num))))))
         ((((/\) :bool->bool->bool)
           (((~) :bool->bool)
            ((((=) :int->int->bool)
              ((int_of_num :num->int) (d_25519 :num)))
             ((ring_0 :(int)ring->int)
              ((integer_mod_ring :num->(int)ring) (p_25519 :num))))))
          (((~) :bool->bool)
           ((((=) :int->int->bool)
             ((int_of_num :num->int) (c_25519 :num)))
            ((ring_0 :(int)ring->int)
             ((integer_mod_ring :num->(int)ring) (p_25519 :num))))))))))))) [sufficient4] by REWRITE_TAC [FIELD_INTEGER_MOD_RING; PRIME_P25519], sufficient5;
  ((((/\) :bool->bool->bool)
    ((field :(int)ring->bool)
     ((integer_mod_ring :num->(int)ring) (p_25519 :num))))
   ((((/\) :bool->bool->bool)
     (((~) :bool->bool)
      ((((=) :num->num->bool)
        ((ring_char :(int)ring->num)
         ((integer_mod_ring :num->(int)ring) (p_25519 :num))))
       ((NUMERAL :num->num)
        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
    ((((/\) :bool->bool->bool)
      ((((IN) :int->(int->bool)->bool)
        ((int_of_num :num->int) (e_25519 :num)))
       ((ring_carrier :(int)ring->int->bool)
        ((integer_mod_ring :num->(int)ring) (p_25519 :num)))))
     ((((/\) :bool->bool->bool)
       ((((IN) :int->(int->bool)->bool)
         ((int_of_num :num->int) (d_25519 :num)))
        ((ring_carrier :(int)ring->int->bool)
         ((integer_mod_ring :num->(int)ring) (p_25519 :num)))))
      ((((/\) :bool->bool->bool)
        ((((IN) :int->(int->bool)->bool)
          ((int_of_num :num->int) (c_25519 :num)))
         ((ring_carrier :(int)ring->int->bool)
          ((integer_mod_ring :num->(int)ring) (p_25519 :num)))))
       ((((/\) :bool->bool->bool)
         (((~) :bool->bool)
          ((((=) :int->int->bool)
            ((int_of_num :num->int) (e_25519 :num)))
           ((int_of_num :num->int) (d_25519 :num)))))
        ((((/\) :bool->bool->bool)
          (((~) :bool->bool)
           ((((=) :int->int->bool)
             ((int_of_num :num->int) (e_25519 :num)))
            ((ring_0 :(int)ring->int)
             ((integer_mod_ring :num->(int)ring) (p_25519 :num))))))
         ((((/\) :bool->bool->bool)
           (((~) :bool->bool)
            ((((=) :int->int->bool)
              ((int_of_num :num->int) (d_25519 :num)))
             ((ring_0 :(int)ring->int)
              ((integer_mod_ring :num->(int)ring) (p_25519 :num))))))
          ((((/\) :bool->bool->bool)
            (((~) :bool->bool)
             ((((=) :int->int->bool)
               ((int_of_num :num->int) (c_25519 :num)))
              ((ring_0 :(int)ring->int)
               ((integer_mod_ring :num->(int)ring) (p_25519 :num))))))
           ((edwards_nonsingular :(int)ring#int#int->bool)
            ((((,) :(int)ring->int#int->(int)ring#int#int)
              ((integer_mod_ring :num->(int)ring) (p_25519 :num)))
             ((((,) :int->int->int#int)
               ((int_of_num :num->int) (e_25519 :num)))
              ((int_of_num :num->int) (d_25519 :num)))))))))))))) [sufficient3] by REWRITE_TAC [EDWARDS_NONSINGULAR_25519], sufficient4;
  ((((==>) :bool->bool->bool)
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        ((field :(int)ring->bool)
         ((integer_mod_ring :num->(int)ring) (p_25519 :num))))
       ((((/\) :bool->bool->bool)
         (((~) :bool->bool)
          ((((=) :num->num->bool)
            ((ring_char :(int)ring->num)
             ((integer_mod_ring :num->(int)ring) (p_25519 :num))))
           ((NUMERAL :num->num)
            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
        ((((/\) :bool->bool->bool)
          ((((IN) :int->(int->bool)->bool)
            ((int_of_num :num->int) (e_25519 :num)))
           ((ring_carrier :(int)ring->int->bool)
            ((integer_mod_ring :num->(int)ring) (p_25519 :num)))))
         ((((/\) :bool->bool->bool)
           ((((IN) :int->(int->bool)->bool)
             ((int_of_num :num->int) (d_25519 :num)))
            ((ring_carrier :(int)ring->int->bool)
             ((integer_mod_ring :num->(int)ring) (p_25519 :num)))))
          ((((/\) :bool->bool->bool)
            ((((IN) :int->(int->bool)->bool)
              ((int_of_num :num->int) (c_25519 :num)))
             ((ring_carrier :(int)ring->int->bool)
              ((integer_mod_ring :num->(int)ring) (p_25519 :num)))))
           ((((/\) :bool->bool->bool)
             (((~) :bool->bool)
              ((((=) :int->int->bool)
                ((int_of_num :num->int) (e_25519 :num)))
               ((int_of_num :num->int) (d_25519 :num)))))
            ((((/\) :bool->bool->bool)
              (((~) :bool->bool)
               ((((=) :int->int->bool)
                 ((int_of_num :num->int) (e_25519 :num)))
                ((ring_0 :(int)ring->int)
                 ((integer_mod_ring :num->(int)ring) (p_25519 :num))))))
             ((((/\) :bool->bool->bool)
               (((~) :bool->bool)
                ((((=) :int->int->bool)
                  ((int_of_num :num->int) (d_25519 :num)))
                 ((ring_0 :(int)ring->int)
                  ((integer_mod_ring :num->(int)ring) (p_25519 :num))))))
              ((((/\) :bool->bool->bool)
                (((~) :bool->bool)
                 ((((=) :int->int->bool)
                   ((int_of_num :num->int) (c_25519 :num)))
                  ((ring_0 :(int)ring->int)
                   ((integer_mod_ring :num->(int)ring) (p_25519 :num))))))
               ((edwards_nonsingular :(int)ring#int#int->bool)
                ((((,) :(int)ring->int#int->(int)ring#int#int)
                  ((integer_mod_ring :num->(int)ring) (p_25519 :num)))
                 ((((,) :int->int->int#int)
                   ((int_of_num :num->int) (e_25519 :num)))
                  ((int_of_num :num->int) (d_25519 :num)))))))))))))))
     (((group_isomorphisms :(int#int)group#((int#int)option)group->(int#int->(int#int)option)#((int#int)option->int#int)->bool)
       ((((,) :(int#int)group->((int#int)option)group->(int#int)group#((int#int)option)group)
         (edwards25519_group :(int#int)group))
        (curve25519_group :((int#int)option)group)))
      ((((,) :(int#int->(int#int)option)->((int#int)option->int#int)->(int#int->(int#int)option)#((int#int)option->int#int))
        (curve25519_of_edwards25519 :int#int->(int#int)option))
       (edwards25519_of_curve25519 :(int#int)option->int#int)))))
   (((group_isomorphisms :(int#int)group#((int#int)option)group->(int#int->(int#int)option)#((int#int)option->int#int)->bool)
     ((((,) :(int#int)group->((int#int)option)group->(int#int)group#((int#int)option)group)
       (edwards25519_group :(int#int)group))
      (curve25519_group :((int#int)option)group)))
    ((((,) :(int#int->(int#int)option)->((int#int)option->int#int)->(int#int->(int#int)option)#((int#int)option->int#int))
      (curve25519_of_edwards25519 :int#int->(int#int)option))
     (edwards25519_of_curve25519 :(int#int)option->int#int)))) [sufficient2] by DISCH_THEN MATCH_MP_TAC, sufficient3;
  ((((==>) :bool->bool->bool)
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        ((field :(int)ring->bool)
         ((integer_mod_ring :num->(int)ring) (p_25519 :num))))
       ((((/\) :bool->bool->bool)
         (((~) :bool->bool)
          ((((=) :num->num->bool)
            ((ring_char :(int)ring->num)
             ((integer_mod_ring :num->(int)ring) (p_25519 :num))))
           ((NUMERAL :num->num)
            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
        ((((/\) :bool->bool->bool)
          ((((IN) :int->(int->bool)->bool)
            ((int_of_num :num->int) (e_25519 :num)))
           ((ring_carrier :(int)ring->int->bool)
            ((integer_mod_ring :num->(int)ring) (p_25519 :num)))))
         ((((/\) :bool->bool->bool)
           ((((IN) :int->(int->bool)->bool)
             ((int_of_num :num->int) (d_25519 :num)))
            ((ring_carrier :(int)ring->int->bool)
             ((integer_mod_ring :num->(int)ring) (p_25519 :num)))))
          ((((/\) :bool->bool->bool)
            ((((IN) :int->(int->bool)->bool)
              ((int_of_num :num->int) (c_25519 :num)))
             ((ring_carrier :(int)ring->int->bool)
              ((integer_mod_ring :num->(int)ring) (p_25519 :num)))))
           ((((/\) :bool->bool->bool)
             (((~) :bool->bool)
              ((((=) :int->int->bool)
                ((int_of_num :num->int) (e_25519 :num)))
               ((int_of_num :num->int) (d_25519 :num)))))
            ((((/\) :bool->bool->bool)
              (((~) :bool->bool)
               ((((=) :int->int->bool)
                 ((int_of_num :num->int) (e_25519 :num)))
                ((ring_0 :(int)ring->int)
                 ((integer_mod_ring :num->(int)ring) (p_25519 :num))))))
             ((((/\) :bool->bool->bool)
               (((~) :bool->bool)
                ((((=) :int->int->bool)
                  ((int_of_num :num->int) (d_25519 :num)))
                 ((ring_0 :(int)ring->int)
                  ((integer_mod_ring :num->(int)ring) (p_25519 :num))))))
              ((((/\) :bool->bool->bool)
                (((~) :bool->bool)
                 ((((=) :int->int->bool)
                   ((int_of_num :num->int) (c_25519 :num)))
                  ((ring_0 :(int)ring->int)
                   ((integer_mod_ring :num->(int)ring) (p_25519 :num))))))
               ((edwards_nonsingular :(int)ring#int#int->bool)
                ((((,) :(int)ring->int#int->(int)ring#int#int)
                  ((integer_mod_ring :num->(int)ring) (p_25519 :num)))
                 ((((,) :int->int->int#int)
                   ((int_of_num :num->int) (e_25519 :num)))
                  ((int_of_num :num->int) (d_25519 :num)))))))))))))))
     (((group_isomorphisms :(int#int)group#((int#int)option)group->(int#int->(int#int)option)#((int#int)option->int#int)->bool)
       ((((,) :(int#int)group->((int#int)option)group->(int#int)group#((int#int)option)group)
         ((edwards_group :(int)ring#int#int->(int#int)group)
          ((((,) :(int)ring->int#int->(int)ring#int#int)
            ((integer_mod_ring :num->(int)ring) (p_25519 :num)))
           ((((,) :int->int->int#int)
             ((int_of_num :num->int) (e_25519 :num)))
            ((int_of_num :num->int) (d_25519 :num))))))
        ((montgomery_group :(int)ring#int#int->((int#int)option)group)
         (((mcurve_of_ecurve :(int)ring#int#int->int->(int)ring#int#int)
           ((((,) :(int)ring->int#int->(int)ring#int#int)
             ((integer_mod_ring :num->(int)ring) (p_25519 :num)))
            ((((,) :int->int->int#int)
              ((int_of_num :num->int) (e_25519 :num)))
             ((int_of_num :num->int) (d_25519 :num)))))
          ((int_of_num :num->int) (c_25519 :num))))))
      ((((,) :(int#int->(int#int)option)->((int#int)option->int#int)->(int#int->(int#int)option)#((int#int)option->int#int))
        (((montgomery_of_edwards :(int)ring->int->int#int->(int#int)option)
          ((integer_mod_ring :num->(int)ring) (p_25519 :num)))
         ((int_of_num :num->int) (c_25519 :num))))
       (((edwards_of_montgomery :(int)ring->int->(int#int)option->int#int)
         ((integer_mod_ring :num->(int)ring) (p_25519 :num)))
        ((int_of_num :num->int) (c_25519 :num)))))))
   (((group_isomorphisms :(int#int)group#((int#int)option)group->(int#int->(int#int)option)#((int#int)option->int#int)->bool)
     ((((,) :(int#int)group->((int#int)option)group->(int#int)group#((int#int)option)group)
       (edwards25519_group :(int#int)group))
      (curve25519_group :((int#int)option)group)))
    ((((,) :(int#int->(int#int)option)->((int#int)option->int#int)->(int#int->(int#int)option)#((int#int)option->int#int))
      (curve25519_of_edwards25519 :int#int->(int#int)option))
     (edwards25519_of_curve25519 :(int#int)option->int#int)))) [sufficient] by REWRITE_TAC
    [GSYM curve25519_of_edwards25519;
    GSYM edwards25519_of_curve25519;
    GSYM curve25519_group;
    GSYM edwards25519_group;
    MCURVE_OF_ECURVE_25519], sufficient2;
qed by MP_TAC
  (ISPECL
     [`integer_mod_ring p_25519`;
     `&e_25519:int`;
     `&d_25519:int`;
     `&c_25519:int`] GROUP_ISOMORPHISMS_EDWARDS_MONTGOMERY_GROUP), sufficient;
|miz}));;

let ISOMORPHIC_GROUPS_EDWARDS25519_CURVE25519 = Miz3_inline.prove
 (`edwards25519_group isomorphic_group curve25519_group`,
  ("@binding:EC/family25519.ml:58:4:ISOMORPHIC_GROUPS_EDWARDS25519_CURVE25519:0", {miz|edwards25519_group isomorphic_group curve25519_group by (MP_TAC GROUP_ISOMORPHISMS_EDWARDS25519_CURVE25519 THEN MESON_TAC [isomorphic_group; GROUP_ISOMORPHISMS_IMP_ISOMORPHISM]);
|miz}));;

let ISOMORPHIC_GROUPS_CURVE25519_EDWARDS25519 = Miz3_inline.prove
 (`curve25519_group isomorphic_group edwards25519_group`,
  ("@binding:EC/family25519.ml:63:4:ISOMORPHIC_GROUPS_CURVE25519_EDWARDS25519:0", {miz|curve25519_group isomorphic_group edwards25519_group by (ONCE_REWRITE_TAC [ISOMORPHIC_GROUP_SYM] THEN REWRITE_TAC [ISOMORPHIC_GROUPS_EDWARDS25519_CURVE25519]);
|miz}));;

let CURVE25519_OF_EDWARDS25519_E25519 = Miz3_inline.prove
 (`curve25519_of_edwards25519 E_25519 = C_25519`,
  ("@binding:EC/family25519.ml:68:4:CURVE25519_OF_EDWARDS25519_E25519:0", {miz|curve25519_of_edwards25519 E_25519 = C_25519
proof
  (if &15112221349535400772501151409588531511454012693041857206046113283949847762202 =
      ring_0
      (integer_mod_ring
      57896044618658097711785492504343953926634992332820282019728792003956564819949) /\
      &46316835694926478169428394003475163141307993866256225615783033603165251855960 =
      ring_1
      (integer_mod_ring
      57896044618658097711785492504343953926634992332820282019728792003956564819949)
   then NONE
   else if &15112221349535400772501151409588531511454012693041857206046113283949847762202 =
           ring_0
           (integer_mod_ring
           57896044618658097711785492504343953926634992332820282019728792003956564819949) /\
           &46316835694926478169428394003475163141307993866256225615783033603165251855960 =
           ring_neg
           (integer_mod_ring
           57896044618658097711785492504343953926634992332820282019728792003956564819949)
           (ring_1
           (integer_mod_ring
           57896044618658097711785492504343953926634992332820282019728792003956564819949))
        then SOME
             (ring_0
              (integer_mod_ring
              57896044618658097711785492504343953926634992332820282019728792003956564819949),
              ring_0
              (integer_mod_ring
              57896044618658097711785492504343953926634992332820282019728792003956564819949))
        else SOME
             (ring_div
              (integer_mod_ring
              57896044618658097711785492504343953926634992332820282019728792003956564819949)
              (ring_add
               (integer_mod_ring
               57896044618658097711785492504343953926634992332820282019728792003956564819949)
               (ring_1
               (integer_mod_ring
               57896044618658097711785492504343953926634992332820282019728792003956564819949))
              (&46316835694926478169428394003475163141307993866256225615783033603165251855960))
              (ring_sub
               (integer_mod_ring
               57896044618658097711785492504343953926634992332820282019728792003956564819949)
               (ring_1
               (integer_mod_ring
               57896044618658097711785492504343953926634992332820282019728792003956564819949))
              (&46316835694926478169428394003475163141307993866256225615783033603165251855960)),
              ring_mul
              (integer_mod_ring
              57896044618658097711785492504343953926634992332820282019728792003956564819949)
              (&51042569399160536130206135233146329284152202253034631822681833788666877215207)
              (ring_div
               (integer_mod_ring
               57896044618658097711785492504343953926634992332820282019728792003956564819949)
               (ring_add
                (integer_mod_ring
                57896044618658097711785492504343953926634992332820282019728792003956564819949)
                (ring_1
                (integer_mod_ring
                57896044618658097711785492504343953926634992332820282019728792003956564819949))
               (&46316835694926478169428394003475163141307993866256225615783033603165251855960))
              (ring_mul
               (integer_mod_ring
               57896044618658097711785492504343953926634992332820282019728792003956564819949)
               (&15112221349535400772501151409588531511454012693041857206046113283949847762202)
              (ring_sub
               (integer_mod_ring
               57896044618658097711785492504343953926634992332820282019728792003956564819949)
               (ring_1
               (integer_mod_ring
               57896044618658097711785492504343953926634992332820282019728792003956564819949))
              (&46316835694926478169428394003475163141307993866256225615783033603165251855960)))))) =
  SOME
  (&9,
   &14781619447589544791020593568409986887264606134616475288964881837755586237401) [sufficient] by (CONV_TAC (DEPTH_CONV INTEGER_MOD_RING_RED_CONV) THEN CONV_TAC INT_REDUCE_CONV);
qed by REWRITE_TAC
  [curve25519_of_edwards25519;
  montgomery_of_edwards;
  C_25519;
  E_25519;
  PAIR_EQ;
  p_25519;
  e_25519;
  d_25519;
  c_25519], sufficient;
|miz}));;

let CURVE25519_OF_EDWARDS25519_EE25519 = Miz3_inline.prove
 (`curve25519_of_edwards25519 EE_25519 = CC_25519`,
  ("@binding:EC/family25519.ml:75:4:CURVE25519_OF_EDWARDS25519_EE25519:0", {miz|curve25519_of_edwards25519 EE_25519 = CC_25519
proof
  (if &31673755162551823185009131889882229316567966938545344397180697279978689160235 =
      ring_0
      (integer_mod_ring
      57896044618658097711785492504343953926634992332820282019728792003956564819949) /\
      &44332021396607921014542692927380285321101622747762054416338596910403709737434 =
      ring_1
      (integer_mod_ring
      57896044618658097711785492504343953926634992332820282019728792003956564819949)
   then NONE
   else if &31673755162551823185009131889882229316567966938545344397180697279978689160235 =
           ring_0
           (integer_mod_ring
           57896044618658097711785492504343953926634992332820282019728792003956564819949) /\
           &44332021396607921014542692927380285321101622747762054416338596910403709737434 =
           ring_neg
           (integer_mod_ring
           57896044618658097711785492504343953926634992332820282019728792003956564819949)
           (ring_1
           (integer_mod_ring
           57896044618658097711785492504343953926634992332820282019728792003956564819949))
        then SOME
             (ring_0
              (integer_mod_ring
              57896044618658097711785492504343953926634992332820282019728792003956564819949),
              ring_0
              (integer_mod_ring
              57896044618658097711785492504343953926634992332820282019728792003956564819949))
        else SOME
             (ring_div
              (integer_mod_ring
              57896044618658097711785492504343953926634992332820282019728792003956564819949)
              (ring_add
               (integer_mod_ring
               57896044618658097711785492504343953926634992332820282019728792003956564819949)
               (ring_1
               (integer_mod_ring
               57896044618658097711785492504343953926634992332820282019728792003956564819949))
              (&44332021396607921014542692927380285321101622747762054416338596910403709737434))
              (ring_sub
               (integer_mod_ring
               57896044618658097711785492504343953926634992332820282019728792003956564819949)
               (ring_1
               (integer_mod_ring
               57896044618658097711785492504343953926634992332820282019728792003956564819949))
              (&44332021396607921014542692927380285321101622747762054416338596910403709737434)),
              ring_mul
              (integer_mod_ring
              57896044618658097711785492504343953926634992332820282019728792003956564819949)
              (&51042569399160536130206135233146329284152202253034631822681833788666877215207)
              (ring_div
               (integer_mod_ring
               57896044618658097711785492504343953926634992332820282019728792003956564819949)
               (ring_add
                (integer_mod_ring
                57896044618658097711785492504343953926634992332820282019728792003956564819949)
                (ring_1
                (integer_mod_ring
                57896044618658097711785492504343953926634992332820282019728792003956564819949))
               (&44332021396607921014542692927380285321101622747762054416338596910403709737434))
              (ring_mul
               (integer_mod_ring
               57896044618658097711785492504343953926634992332820282019728792003956564819949)
               (&31673755162551823185009131889882229316567966938545344397180697279978689160235)
              (ring_sub
               (integer_mod_ring
               57896044618658097711785492504343953926634992332820282019728792003956564819949)
               (ring_1
               (integer_mod_ring
               57896044618658097711785492504343953926634992332820282019728792003956564819949))
              (&44332021396607921014542692927380285321101622747762054416338596910403709737434)))))) =
  SOME
  (&6911272784993971428141625084124731891523734454433518466500745240824540625972,
   &35197529511187359173101698576797651179158701633820552795916138355302448607023) [sufficient] by (CONV_TAC (DEPTH_CONV INTEGER_MOD_RING_RED_CONV) THEN CONV_TAC INT_REDUCE_CONV);
qed by REWRITE_TAC
  [curve25519_of_edwards25519;
  montgomery_of_edwards;
  CC_25519;
  EE_25519;
  PAIR_EQ;
  p_25519;
  e_25519;
  d_25519;
  c_25519], sufficient;
|miz}));;

let EDWARDS25519_OF_CURVE25519_C25519 = Miz3_inline.prove
 (`edwards25519_of_curve25519 C_25519 = E_25519`,
  ("@binding:EC/family25519.ml:82:4:EDWARDS25519_OF_CURVE25519_C25519:0", {miz|edwards25519_of_curve25519 C_25519 = E_25519
proof
  (if &9 =
      ring_0
      (integer_mod_ring
      57896044618658097711785492504343953926634992332820282019728792003956564819949) /\
      &14781619447589544791020593568409986887264606134616475288964881837755586237401 =
      ring_0
      (integer_mod_ring
      57896044618658097711785492504343953926634992332820282019728792003956564819949)
   then ring_0
        (integer_mod_ring
        57896044618658097711785492504343953926634992332820282019728792003956564819949),
        ring_neg
        (integer_mod_ring
        57896044618658097711785492504343953926634992332820282019728792003956564819949)
        (ring_1
        (integer_mod_ring
        57896044618658097711785492504343953926634992332820282019728792003956564819949))
   else ring_mul
        (integer_mod_ring
        57896044618658097711785492504343953926634992332820282019728792003956564819949)
        (&51042569399160536130206135233146329284152202253034631822681833788666877215207)
        (ring_div
         (integer_mod_ring
         57896044618658097711785492504343953926634992332820282019728792003956564819949)
         (&9)
        (&14781619447589544791020593568409986887264606134616475288964881837755586237401)),
        ring_div
        (integer_mod_ring
        57896044618658097711785492504343953926634992332820282019728792003956564819949)
        (ring_sub
         (integer_mod_ring
         57896044618658097711785492504343953926634992332820282019728792003956564819949)
         (&9)
        (ring_of_num
         (integer_mod_ring
         57896044618658097711785492504343953926634992332820282019728792003956564819949)
        1))
        (ring_add
         (integer_mod_ring
         57896044618658097711785492504343953926634992332820282019728792003956564819949)
         (&9)
        (ring_of_num
         (integer_mod_ring
         57896044618658097711785492504343953926634992332820282019728792003956564819949)
        1))) =
  &15112221349535400772501151409588531511454012693041857206046113283949847762202,
  &46316835694926478169428394003475163141307993866256225615783033603165251855960 [sufficient] by (CONV_TAC (DEPTH_CONV INTEGER_MOD_RING_RED_CONV) THEN CONV_TAC INT_REDUCE_CONV);
qed by REWRITE_TAC
  [edwards25519_of_curve25519;
  edwards_of_montgomery;
  C_25519;
  E_25519;
  PAIR_EQ;
  p_25519;
  e_25519;
  d_25519;
  c_25519], sufficient;
|miz}));;

let EDWARDS25519_OF_CURVE25519_CC25519 = Miz3_inline.prove
 (`edwards25519_of_curve25519 CC_25519 = EE_25519`,
  ("@binding:EC/family25519.ml:89:4:EDWARDS25519_OF_CURVE25519_CC25519:0", {miz|edwards25519_of_curve25519 CC_25519 = EE_25519
proof
  (if &6911272784993971428141625084124731891523734454433518466500745240824540625972 =
      ring_0
      (integer_mod_ring
      57896044618658097711785492504343953926634992332820282019728792003956564819949) /\
      &35197529511187359173101698576797651179158701633820552795916138355302448607023 =
      ring_0
      (integer_mod_ring
      57896044618658097711785492504343953926634992332820282019728792003956564819949)
   then ring_0
        (integer_mod_ring
        57896044618658097711785492504343953926634992332820282019728792003956564819949),
        ring_neg
        (integer_mod_ring
        57896044618658097711785492504343953926634992332820282019728792003956564819949)
        (ring_1
        (integer_mod_ring
        57896044618658097711785492504343953926634992332820282019728792003956564819949))
   else ring_mul
        (integer_mod_ring
        57896044618658097711785492504343953926634992332820282019728792003956564819949)
        (&51042569399160536130206135233146329284152202253034631822681833788666877215207)
        (ring_div
         (integer_mod_ring
         57896044618658097711785492504343953926634992332820282019728792003956564819949)
         (&6911272784993971428141625084124731891523734454433518466500745240824540625972)
        (&35197529511187359173101698576797651179158701633820552795916138355302448607023)),
        ring_div
        (integer_mod_ring
        57896044618658097711785492504343953926634992332820282019728792003956564819949)
        (ring_sub
         (integer_mod_ring
         57896044618658097711785492504343953926634992332820282019728792003956564819949)
         (&6911272784993971428141625084124731891523734454433518466500745240824540625972)
        (ring_of_num
         (integer_mod_ring
         57896044618658097711785492504343953926634992332820282019728792003956564819949)
        1))
        (ring_add
         (integer_mod_ring
         57896044618658097711785492504343953926634992332820282019728792003956564819949)
         (&6911272784993971428141625084124731891523734454433518466500745240824540625972)
        (ring_of_num
         (integer_mod_ring
         57896044618658097711785492504343953926634992332820282019728792003956564819949)
        1))) =
  &31673755162551823185009131889882229316567966938545344397180697279978689160235,
  &44332021396607921014542692927380285321101622747762054416338596910403709737434 [sufficient] by (CONV_TAC (DEPTH_CONV INTEGER_MOD_RING_RED_CONV) THEN CONV_TAC INT_REDUCE_CONV);
qed by REWRITE_TAC
  [edwards25519_of_curve25519;
  edwards_of_montgomery;
  CC_25519;
  EE_25519;
  PAIR_EQ;
  p_25519;
  e_25519;
  d_25519;
  c_25519], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Mappings between Montgomery and Weierstrass forms.                        *)
(* ------------------------------------------------------------------------- *)

let wei25519_of_curve25519 = define
 `wei25519_of_curve25519 =
        weierstrass_of_montgomery (integer_mod_ring p_25519,&A_25519,&1)`;;

let curve25519_of_wei25519 = define
 `curve25519_of_wei25519 =
        montgomery_of_weierstrass (integer_mod_ring p_25519,&A_25519,&1)`;;

let WCURVE_OF_MCURVE_25519 = Miz3_inline.prove
 (`wcurve_of_mcurve(integer_mod_ring p_25519,&A_25519,&1) =
   (integer_mod_ring p_25519,&a_25519,&b_25519)`,
  ("@binding:EC/family25519.ml:108:4:WCURVE_OF_MCURVE_25519:0", {miz|wcurve_of_mcurve (integer_mod_ring p_25519,&A_25519,&1) =
integer_mod_ring p_25519,&a_25519,&b_25519
proof
  ring_div
  (integer_mod_ring
  57896044618658097711785492504343953926634992332820282019728792003956564819949)
  (ring_sub
   (integer_mod_ring
   57896044618658097711785492504343953926634992332820282019728792003956564819949)
   (ring_of_num
    (integer_mod_ring
    57896044618658097711785492504343953926634992332820282019728792003956564819949)
   1)
  (ring_div
   (integer_mod_ring
   57896044618658097711785492504343953926634992332820282019728792003956564819949)
   (ring_pow
    (integer_mod_ring
    57896044618658097711785492504343953926634992332820282019728792003956564819949)
    (&486662)
   2)
  (ring_of_num
   (integer_mod_ring
   57896044618658097711785492504343953926634992332820282019728792003956564819949)
  3)))
  (ring_pow
   (integer_mod_ring
   57896044618658097711785492504343953926634992332820282019728792003956564819949)
   (&1)
  2) =
  &19298681539552699237261830834781317975544997444273427339909597334573241639236 /\
  ring_div
  (integer_mod_ring
  57896044618658097711785492504343953926634992332820282019728792003956564819949)
  (ring_mul
   (integer_mod_ring
   57896044618658097711785492504343953926634992332820282019728792003956564819949)
   (&486662)
  (ring_sub
   (integer_mod_ring
   57896044618658097711785492504343953926634992332820282019728792003956564819949)
   (ring_mul
    (integer_mod_ring
    57896044618658097711785492504343953926634992332820282019728792003956564819949)
    (ring_of_num
     (integer_mod_ring
     57896044618658097711785492504343953926634992332820282019728792003956564819949)
    2)
   (ring_pow
    (integer_mod_ring
    57896044618658097711785492504343953926634992332820282019728792003956564819949)
    (&486662)
   2))
  (ring_of_num
   (integer_mod_ring
   57896044618658097711785492504343953926634992332820282019728792003956564819949)
  9)))
  (ring_mul
   (integer_mod_ring
   57896044618658097711785492504343953926634992332820282019728792003956564819949)
   (ring_of_num
    (integer_mod_ring
    57896044618658097711785492504343953926634992332820282019728792003956564819949)
   27)
  (ring_pow
   (integer_mod_ring
   57896044618658097711785492504343953926634992332820282019728792003956564819949)
   (&1)
  3)) =
  &55751746669818908907645289078257140818241103727901012315294400837956729358436 [sufficient] by (CONV_TAC (DEPTH_CONV INTEGER_MOD_RING_RED_CONV) THEN REWRITE_TAC []);
qed by REWRITE_TAC [wcurve_of_mcurve; p_25519; PAIR_EQ; a_25519; b_25519; A_25519], sufficient;
|miz}));;

let GROUP_ISOMORPHISMS_CURVE25519_WEI25519 = Miz3_inline.prove
 (`group_isomorphisms
      (curve25519_group,wei25519_group)
      (wei25519_of_curve25519,curve25519_of_wei25519)`,
  ("@binding:EC/family25519.ml:116:4:GROUP_ISOMORPHISMS_CURVE25519_WEI25519:0", {miz|group_isomorphisms (curve25519_group,wei25519_group)
(wei25519_of_curve25519,curve25519_of_wei25519)
proof
  ((((/\) :bool->bool->bool)
    (((~) :bool->bool)
     ((((=) :int->int->bool) ((int_of_num :num->int) (p_25519 :num)))
      ((int_of_num :num->int)
       ((NUMERAL :num->num)
        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
   ((((/\) :bool->bool->bool)
     (((~) :bool->bool)
      ((((=) :int->int->bool) ((int_of_num :num->int) (p_25519 :num)))
       ((int_of_num :num->int)
        ((NUMERAL :num->num)
         ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))
    ((((/\) :bool->bool->bool)
      ((((\/) :bool->bool->bool)
        ((((=) :int->int->bool) ((int_of_num :num->int) (p_25519 :num)))
         ((int_of_num :num->int) ((NUMERAL :num->num) (_0 :num)))))
       ((((/\) :bool->bool->bool)
         (((int_le :int->int->bool)
           ((int_of_num :num->int) ((NUMERAL :num->num) (_0 :num))))
          ((int_of_num :num->int) (A_25519 :num))))
        (((int_lt :int->int->bool)
          ((int_of_num :num->int) (A_25519 :num)))
         ((int_of_num :num->int) (p_25519 :num))))))
     ((((/\) :bool->bool->bool)
       ((((\/) :bool->bool->bool)
         ((((=) :int->int->bool) ((int_of_num :num->int) (p_25519 :num)))
          ((int_of_num :num->int) ((NUMERAL :num->num) (_0 :num)))))
        ((((/\) :bool->bool->bool)
          (((int_le :int->int->bool)
            ((int_of_num :num->int) ((NUMERAL :num->num) (_0 :num))))
           ((int_of_num :num->int)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
         (((int_lt :int->int->bool)
           ((int_of_num :num->int)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
          ((int_of_num :num->int) (p_25519 :num))))))
      ((((/\) :bool->bool->bool)
        (((~) :bool->bool)
         ((((=) :int->int->bool)
           ((int_of_num :num->int)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
          ((int_of_num :num->int) ((NUMERAL :num->num) (_0 :num))))))
       (((~) :bool->bool)
        ((((=) :int->int->bool)
          ((((rem) :int->int->int)
            (((int_pow :int->num->int)
              ((int_of_num :num->int) (A_25519 :num)))
             ((NUMERAL :num->num)
              ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
           ((int_of_num :num->int) (p_25519 :num))))
         ((((rem) :int->int->int)
           ((int_of_num :num->int)
            ((NUMERAL :num->num)
             ((BIT0 :num->num)
              ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
          ((int_of_num :num->int) (p_25519 :num)))))))))) [sufficient7] by (REWRITE_TAC [p_25519; A_25519] THEN CONV_TAC INT_REDUCE_CONV);
  ~(&p_25519 = (&2 :int)) /\
  ~(&p_25519 = (&3 :int)) /\
  &A_25519 IN ring_carrier (integer_mod_ring p_25519) /\
  &1 IN ring_carrier (integer_mod_ring p_25519) /\
  ~(&1 = ring_0 (integer_mod_ring p_25519)) /\
  ~(ring_pow (integer_mod_ring p_25519) (&A_25519) 2 =
    ring_of_num (integer_mod_ring p_25519) 4) [sufficient6] by REWRITE_TAC [IN_INTEGER_MOD_RING_CARRIER; INTEGER_MOD_RING_CLAUSES], sufficient7;
  ~(ring_char (integer_mod_ring p_25519) = 2) /\
  ~(ring_char (integer_mod_ring p_25519) = 3) /\
  &A_25519 IN ring_carrier (integer_mod_ring p_25519) /\
  &1 IN ring_carrier (integer_mod_ring p_25519) /\
  ~(&1 = ring_0 (integer_mod_ring p_25519)) /\
  ~(ring_pow (integer_mod_ring p_25519) (&A_25519) 2 =
    ring_of_num (integer_mod_ring p_25519) 4) [sufficient5] by REWRITE_TAC [INTEGER_MOD_RING_CHAR; GSYM INT_OF_NUM_EQ], sufficient6;
  field (integer_mod_ring p_25519) /\
  ~(ring_char (integer_mod_ring p_25519) = 2) /\
  ~(ring_char (integer_mod_ring p_25519) = 3) /\
  &A_25519 IN ring_carrier (integer_mod_ring p_25519) /\
  &1 IN ring_carrier (integer_mod_ring p_25519) /\
  ~(&1 = ring_0 (integer_mod_ring p_25519)) /\
  ~(ring_pow (integer_mod_ring p_25519) (&A_25519) 2 =
    ring_of_num (integer_mod_ring p_25519) 4) [sufficient4] by REWRITE_TAC [FIELD_INTEGER_MOD_RING; PRIME_P25519], sufficient5;
  field (integer_mod_ring p_25519) /\
  ~(ring_char (integer_mod_ring p_25519) = 2) /\
  ~(ring_char (integer_mod_ring p_25519) = 3) /\
  &A_25519 IN ring_carrier (integer_mod_ring p_25519) /\
  &1 IN ring_carrier (integer_mod_ring p_25519) /\
  montgomery_nonsingular (integer_mod_ring p_25519,&A_25519,&1) [sufficient3] by REWRITE_TAC [montgomery_nonsingular], sufficient4;
  (field (integer_mod_ring p_25519) /\
   ~(ring_char (integer_mod_ring p_25519) = 2) /\
   ~(ring_char (integer_mod_ring p_25519) = 3) /\
   &A_25519 IN ring_carrier (integer_mod_ring p_25519) /\
   &1 IN ring_carrier (integer_mod_ring p_25519) /\
   montgomery_nonsingular (integer_mod_ring p_25519,&A_25519,&1)
   ==> group_isomorphisms (curve25519_group,wei25519_group)
       (wei25519_of_curve25519,curve25519_of_wei25519))
  ==> group_isomorphisms (curve25519_group,wei25519_group)
      (wei25519_of_curve25519,curve25519_of_wei25519) [sufficient2] by DISCH_THEN MATCH_MP_TAC, sufficient3;
  (field (integer_mod_ring p_25519) /\
   ~(ring_char (integer_mod_ring p_25519) = 2) /\
   ~(ring_char (integer_mod_ring p_25519) = 3) /\
   &A_25519 IN ring_carrier (integer_mod_ring p_25519) /\
   &1 IN ring_carrier (integer_mod_ring p_25519) /\
   montgomery_nonsingular (integer_mod_ring p_25519,&A_25519,&1)
   ==> group_isomorphisms
       (montgomery_group (integer_mod_ring p_25519,&A_25519,&1),
        weierstrass_group
        (wcurve_of_mcurve (integer_mod_ring p_25519,&A_25519,&1)))
       (weierstrass_of_montgomery (integer_mod_ring p_25519,&A_25519,&1),
        montgomery_of_weierstrass (integer_mod_ring p_25519,&A_25519,&1)))
  ==> group_isomorphisms (curve25519_group,wei25519_group)
      (wei25519_of_curve25519,curve25519_of_wei25519) [sufficient] by REWRITE_TAC
    [GSYM wei25519_of_curve25519;
    GSYM curve25519_of_wei25519;
    GSYM wei25519_group;
    GSYM curve25519_group;
    WCURVE_OF_MCURVE_25519], sufficient2;
qed by MP_TAC
  (ISPECL
     [`integer_mod_ring p_25519`;
     `&A_25519:int`;
     `&1:int`] GROUP_ISOMORPHISMS_MONTGOMERY_WEIERSTRASS_GROUP), sufficient;
|miz}));;

let ISOMORPHIC_GROUPS_CURVE25519_WEI25519 = Miz3_inline.prove
 (`curve25519_group isomorphic_group wei25519_group`,
  ("@binding:EC/family25519.ml:132:4:ISOMORPHIC_GROUPS_CURVE25519_WEI25519:0", {miz|curve25519_group isomorphic_group wei25519_group by (MP_TAC GROUP_ISOMORPHISMS_CURVE25519_WEI25519 THEN MESON_TAC [isomorphic_group; GROUP_ISOMORPHISMS_IMP_ISOMORPHISM]);
|miz}));;

let ISOMORPHIC_GROUPS_WEI25519_CURVE25519 = Miz3_inline.prove
 (`wei25519_group isomorphic_group curve25519_group`,
  ("@binding:EC/family25519.ml:137:4:ISOMORPHIC_GROUPS_WEI25519_CURVE25519:0", {miz|wei25519_group isomorphic_group curve25519_group by (ONCE_REWRITE_TAC [ISOMORPHIC_GROUP_SYM] THEN REWRITE_TAC [ISOMORPHIC_GROUPS_CURVE25519_WEI25519]);
|miz}));;

let WEI25519_OF_CURVE25519_C25519 = Miz3_inline.prove
 (`wei25519_of_curve25519 C_25519 = G_25519`,
  ("@binding:EC/family25519.ml:142:4:WEI25519_OF_CURVE25519_C25519:0", {miz|wei25519_of_curve25519 C_25519 = G_25519
proof
  SOME
  (ring_div
   (integer_mod_ring
   57896044618658097711785492504343953926634992332820282019728792003956564819949)
   (ring_add
    (integer_mod_ring
    57896044618658097711785492504343953926634992332820282019728792003956564819949)
    (&9)
   (ring_div
    (integer_mod_ring
    57896044618658097711785492504343953926634992332820282019728792003956564819949)
    (&486662)
   (ring_of_num
    (integer_mod_ring
    57896044618658097711785492504343953926634992332820282019728792003956564819949)
   3)))
   (&1),
   ring_div
   (integer_mod_ring
   57896044618658097711785492504343953926634992332820282019728792003956564819949)
   (&14781619447589544791020593568409986887264606134616475288964881837755586237401)
   (&1)) =
  SOME
  (&19298681539552699237261830834781317975544997444273427339909597334652188435546,
   &14781619447589544791020593568409986887264606134616475288964881837755586237401) [sufficient] by (CONV_TAC (DEPTH_CONV INTEGER_MOD_RING_RED_CONV) THEN CONV_TAC INT_REDUCE_CONV);
qed by REWRITE_TAC
  [wei25519_of_curve25519;
  weierstrass_of_montgomery;
  C_25519;
  G_25519;
  PAIR_EQ;
  p_25519;
  A_25519], sufficient;
|miz}));;

let WEI25519_OF_CURVE25519_CC25519 = Miz3_inline.prove
 (`wei25519_of_curve25519 CC_25519 = GG_25519`,
  ("@binding:EC/family25519.ml:149:4:WEI25519_OF_CURVE25519_CC25519:0", {miz|wei25519_of_curve25519 CC_25519 = GG_25519
proof
  SOME
  (ring_div
   (integer_mod_ring
   57896044618658097711785492504343953926634992332820282019728792003956564819949)
   (ring_add
    (integer_mod_ring
    57896044618658097711785492504343953926634992332820282019728792003956564819949)
    (&6911272784993971428141625084124731891523734454433518466500745240824540625972)
   (ring_div
    (integer_mod_ring
    57896044618658097711785492504343953926634992332820282019728792003956564819949)
    (&486662)
   (ring_of_num
    (integer_mod_ring
    57896044618658097711785492504343953926634992332820282019728792003956564819949)
   3)))
   (&1),
   ring_div
   (integer_mod_ring
   57896044618658097711785492504343953926634992332820282019728792003956564819949)
   (&35197529511187359173101698576797651179158701633820552795916138355302448607023)
   (&1)) =
  SOME
  (&26209954324546670665403455918906049867068731898706945806410342575476729061509,
   &35197529511187359173101698576797651179158701633820552795916138355302448607023) [sufficient] by (CONV_TAC (DEPTH_CONV INTEGER_MOD_RING_RED_CONV) THEN CONV_TAC INT_REDUCE_CONV);
qed by REWRITE_TAC
  [wei25519_of_curve25519;
  weierstrass_of_montgomery;
  CC_25519;
  GG_25519;
  PAIR_EQ;
  p_25519;
  A_25519], sufficient;
|miz}));;

let CURVE25519_OF_WEI25519_G25519 = Miz3_inline.prove
 (`curve25519_of_wei25519 G_25519 = C_25519`,
  ("@binding:EC/family25519.ml:156:4:CURVE25519_OF_WEI25519_G25519:0", {miz|curve25519_of_wei25519 G_25519 = C_25519
proof
  SOME
  (ring_sub
   (integer_mod_ring
   57896044618658097711785492504343953926634992332820282019728792003956564819949)
   (ring_mul
    (integer_mod_ring
    57896044618658097711785492504343953926634992332820282019728792003956564819949)
    (&1)
   (&19298681539552699237261830834781317975544997444273427339909597334652188435546))
   (ring_div
    (integer_mod_ring
    57896044618658097711785492504343953926634992332820282019728792003956564819949)
    (&486662)
   (ring_of_num
    (integer_mod_ring
    57896044618658097711785492504343953926634992332820282019728792003956564819949)
   3)),
   ring_mul
   (integer_mod_ring
   57896044618658097711785492504343953926634992332820282019728792003956564819949)
   (&1)
   (&14781619447589544791020593568409986887264606134616475288964881837755586237401)) =
  SOME
  (&9,
   &14781619447589544791020593568409986887264606134616475288964881837755586237401) [sufficient] by (CONV_TAC (DEPTH_CONV INTEGER_MOD_RING_RED_CONV) THEN CONV_TAC INT_REDUCE_CONV);
qed by REWRITE_TAC
  [curve25519_of_wei25519;
  montgomery_of_weierstrass;
  C_25519;
  G_25519;
  PAIR_EQ;
  p_25519;
  A_25519], sufficient;
|miz}));;

let CURVE25519_OF_WEI25519_GG25519 = Miz3_inline.prove
 (`curve25519_of_wei25519 GG_25519 = CC_25519`,
  ("@binding:EC/family25519.ml:163:4:CURVE25519_OF_WEI25519_GG25519:0", {miz|curve25519_of_wei25519 GG_25519 = CC_25519
proof
  SOME
  (ring_sub
   (integer_mod_ring
   57896044618658097711785492504343953926634992332820282019728792003956564819949)
   (ring_mul
    (integer_mod_ring
    57896044618658097711785492504343953926634992332820282019728792003956564819949)
    (&1)
   (&26209954324546670665403455918906049867068731898706945806410342575476729061509))
   (ring_div
    (integer_mod_ring
    57896044618658097711785492504343953926634992332820282019728792003956564819949)
    (&486662)
   (ring_of_num
    (integer_mod_ring
    57896044618658097711785492504343953926634992332820282019728792003956564819949)
   3)),
   ring_mul
   (integer_mod_ring
   57896044618658097711785492504343953926634992332820282019728792003956564819949)
   (&1)
   (&35197529511187359173101698576797651179158701633820552795916138355302448607023)) =
  SOME
  (&6911272784993971428141625084124731891523734454433518466500745240824540625972,
   &35197529511187359173101698576797651179158701633820552795916138355302448607023) [sufficient] by (CONV_TAC (DEPTH_CONV INTEGER_MOD_RING_RED_CONV) THEN CONV_TAC INT_REDUCE_CONV);
qed by REWRITE_TAC
  [curve25519_of_wei25519;
  montgomery_of_weierstrass;
  CC_25519;
  GG_25519;
  PAIR_EQ;
  p_25519;
  A_25519], sufficient;
|miz}));;

(* ========================================================================= *)
(* The x25519 function, and curve25519 over extensions of the prime field.   *)
(* ========================================================================= *)

needs "EC/curve25519.ml";;
needs "EC/xzprojective.ml";;

(* ------------------------------------------------------------------------- *)
(* The generalization of curve25519 to any field.                            *)
(* ------------------------------------------------------------------------- *)

let curve25519x = define
 `curve25519x (f:A ring) = (f,ring_of_num f A_25519,ring_of_num f 1)`;;

let curve25519x_curve25519 = Miz3_inline.prove
 (`curve25519x (integer_mod_ring p_25519) = curve25519`,
  ("@binding:EC/x25519.ml:15:4:curve25519x_curve25519:0", {miz|curve25519x (integer_mod_ring p_25519) = curve25519
proof
  ring_of_num
  (integer_mod_ring
  57896044618658097711785492504343953926634992332820282019728792003956564819949)
  486662 =
  &486662 /\
  ring_of_num
  (integer_mod_ring
  57896044618658097711785492504343953926634992332820282019728792003956564819949)
  1 =
  &1 [sufficient] by (CONV_TAC (DEPTH_CONV INTEGER_MOD_RING_RED_CONV) THEN REWRITE_TAC []);
qed by REWRITE_TAC [curve25519; curve25519x; PAIR_EQ; p_25519; A_25519], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Nonsingularity, in particular over extensions of curve25519 prime field.  *)
(* ------------------------------------------------------------------------- *)

let MONTGOMERY_NONSINGULAR_CURVE25519X_GEN = Miz3_inline.prove
 (`!f:A ring.
        field f /\
        ~(ring_char f divides 14802493890)
        ==> montgomery_nonsingular(curve25519x f)`,
  ("@binding:EC/x25519.ml:24:4:MONTGOMERY_NONSINGULAR_CURVE25519X_GEN:0", {miz|!(f:(A)ring).
    (field:(A)ring->bool) (f:(A)ring) /\
    ~(num_divides:num->num->bool)
     ((ring_char:(A)ring->num) (f:(A)ring))
     14802493890
    ==> (montgomery_nonsingular:(A)ring#A#A->bool)
        ((curve25519x:(A)ring->(A)ring#A#A) (f:(A)ring)) [1]
proof
  !(f:(A)ring).
      ~(num_divides:num->num->bool)
       ((ring_char:(A)ring->num) (f:(A)ring))
       14802493890
      ==> (field:(A)ring->bool) (f:(A)ring)
      ==> (montgomery_nonsingular:(A)ring#A#A->bool)
          ((curve25519x:(A)ring->(A)ring#A#A) (f:(A)ring)) [2]
  proof
    let f be (A)ring;
    assume ~(num_divides:num->num->bool)
            ((ring_char:(A)ring->num) (f:(A)ring))
            14802493890 [3];
    assume (field:(A)ring->bool) (f:(A)ring) [4];
    !(p:num).
    (p:num) = 0 \/ (prime:num->bool) (p:num)
    ==> ~(num_divides:num->num->bool) (p:num) 14802493890
    ==> ~((p:num) = 1) /\
    ~((num_divides:num->num->bool) (p:num) 486660 \/
    (num_divides:num->num->bool) (p:num) 486664) [5]
    proof
      let p be num;
      (p:num) = 0
      ==> ~(num_divides:num->num->bool) (p:num) 14802493890
      ==> ~((p:num) = 1) /\
          ~((num_divides:num->num->bool) (p:num) 486660 \/
            (num_divides:num->num->bool) (p:num) 486664) [6]
      proof
        assume (p:num) = 0 [7];
        ~(F:bool) ==> ~((F:bool) \/ (F:bool)) [8]
          by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC []),7;
        ~(num_divides:num->num->bool) 0 14802493890
        ==> ~((num_divides:num->num->bool) 0 486660 \/
              (num_divides:num->num->bool) 0 486664) [9]
          by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC (DEPTH_CONV DIVIDES_CONV)),7,8;
      qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [ARITH_EQ]),7,9;
      (prime:num->bool) (p:num)
      ==> ~(num_divides:num->num->bool) (p:num) 14802493890
      ==> ~((p:num) = 1) /\
          ~((num_divides:num->num->bool) (p:num) 486660 \/
            (num_divides:num->num->bool) (p:num) 486664) [10]
      proof
        assume (prime:num->bool) (p:num) [11];
        ~((num_divides:num->num->bool) (p:num) 2 \/
          (num_divides:num->num->bool) (p:num) 3 \/
          (num_divides:num->num->bool) (p:num) 5 \/
          (num_divides:num->num->bool) (p:num) 127 \/
          (num_divides:num->num->bool) (p:num) 479 \/
          (num_divides:num->num->bool) (p:num) 8111)
        ==> ~(((num_divides:num->num->bool) (p:num) 2 /\ ~(F:bool) \/
               (num_divides:num->num->bool) (p:num) 3 \/
               (num_divides:num->num->bool) (p:num) 5 \/
               (num_divides:num->num->bool) (p:num) 8111) \/
              (num_divides:num->num->bool) (p:num) 2 /\ ~(F:bool) \/
              (num_divides:num->num->bool) (p:num) 127 \/
              (num_divides:num->num->bool) (p:num) 479) [12]
          by MIZ3_HOL_CONTEXT [""] (CONV_TAC TAUT),11;
        ~((num_divides:num->num->bool) (p:num) 2 \/
          (num_divides:num->num->bool) (p:num) 3 \/
          (num_divides:num->num->bool) (p:num) 5 \/
          (num_divides:num->num->bool) (p:num) 127 \/
          (num_divides:num->num->bool) (p:num) 479 \/
          (num_divides:num->num->bool) (p:num) 8111)
        ==> ~(((num_divides:num->num->bool) (p:num) 2 /\ ~(2 = 0) \/
               (num_divides:num->num->bool) (p:num) 3 \/
               (num_divides:num->num->bool) (p:num) 5 \/
               (num_divides:num->num->bool) (p:num) 8111) \/
              (num_divides:num->num->bool) (p:num) 2 /\ ~(3 = 0) \/
              (num_divides:num->num->bool) (p:num) 127 \/
              (num_divides:num->num->bool) (p:num) 479) [13]
          by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC (ONCE_DEPTH_CONV NUM_EQ_CONV)),11,12;
        ~(num_divides:num->num->bool) (p:num)
         (2 * 3 * 5 * 127 * 479 * 8111)
        ==> ~((num_divides:num->num->bool) (p:num)
              (2 EXP 2 * 3 * 5 * 8111) \/
              (num_divides:num->num->bool) (p:num)
              (2 EXP 3 * 127 * 479)) [14]
          by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [PRIME_DIVPROD_EQ; PRIME_DIVEXP_EQ]),11,13;
        ~(num_divides:num->num->bool) (p:num) 14802493890
        ==> ~((num_divides:num->num->bool) (p:num) 486660 \/
              (num_divides:num->num->bool) (p:num) 486664) [15] by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [ARITH_RULE (parse_term "14802493890 = 2 * 3 * 5 * 127 * 479 * 8111");
  ARITH_RULE (parse_term "486660 = 2 EXP 2 * 3 * 5 * 8111");
  ARITH_RULE (parse_term "486664 = 2 EXP 3 * 127 * 479")]),11,14;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [MESON [PRIME_1] (parse_term "prime p ==> ~(p = 1)")]),11,15;
    qed by MIZ3_HOL_BRANCHES [] 2 (STRIP_TAC),6,10;
    (ring_char:(A)ring->num) (f:(A)ring) = 0 \/
    (prime:num->bool) ((ring_char:(A)ring->num) (f:(A)ring))
    ==> ~(num_divides:num->num->bool) ((ring_char:(A)ring->num) (f:(A)ring))
    14802493890
    ==> ~((ring_char:(A)ring->num) (f:(A)ring) = 1) /\
    ~((num_divides:num->num->bool) ((ring_char:(A)ring->num) (f:(A)ring))
    486660 \/
    (num_divides:num->num->bool) ((ring_char:(A)ring->num) (f:(A)ring))
    486664) [16]
      by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "ring_char (f:A ring)"), (parse_term "p:num"))),5;
    ~(num_divides:num->num->bool) ((ring_char:(A)ring->num) (f:(A)ring))
    14802493890
    ==> ~((ring_char:(A)ring->num) (f:(A)ring) = 1) /\
    ~((num_divides:num->num->bool) ((ring_char:(A)ring->num) (f:(A)ring))
    486660 \/
    (num_divides:num->num->bool) ((ring_char:(A)ring->num) (f:(A)ring))
    486664) [17] by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM
  ((o) ((o) MP_TAC (MATCH_MP INTEGRAL_DOMAIN_CHAR))
     (MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN))),4,16;
    ~((ring_char:(A)ring->num) (f:(A)ring) = 1) /\
    ~((num_divides:num->num->bool) ((ring_char:(A)ring->num) (f:(A)ring)) 486660 \/
    (num_divides:num->num->bool) ((ring_char:(A)ring->num) (f:(A)ring)) 486664) [18]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM MP_TAC),4,3,17;
    ~(int_divides:int->int->bool)
    ((int_of_num:num->int)((ring_char:(A)ring->num) (f:(A)ring)))
    ((int_of_num:num->int)1) /\
    ~((int_divides:int->int->bool)
    ((int_of_num:num->int)((ring_char:(A)ring->num) (f:(A)ring)))
    ((int_of_num:num->int)486660) \/
    (int_divides:int->int->bool)
    ((int_of_num:num->int)((ring_char:(A)ring->num) (f:(A)ring)))
    ((int_of_num:num->int)486664)) [19]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM num_divides; DIVIDES_ONE]),4,3,18;
    ~(int_divides:int->int->bool)
    ((int_of_num:num->int)((ring_char:(A)ring->num) (f:(A)ring)))
    ((int_of_num:num->int)1) /\
    ~((int_divides:int->int->bool)
    ((int_of_num:num->int)((ring_char:(A)ring->num) (f:(A)ring)))
    ((int_sub:int->int->int) ((int_of_num:num->int)486662)
    ((int_of_num:num->int)2)) \/
    (int_divides:int->int->bool)
    ((int_of_num:num->int)((ring_char:(A)ring->num) (f:(A)ring)))
    ((int_sub:int->int->int) ((int_of_num:num->int)486662)
    ((int_neg:int->int) ((int_of_num:num->int)2)))) [20]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC INT_REDUCE_CONV),4,3,19;
    ~(int_divides:int->int->bool)
    ((int_of_num:num->int)((ring_char:(A)ring->num) (f:(A)ring)))
    ((int_of_num:num->int)1) /\
    ~((int_divides:int->int->bool)
    ((int_of_num:num->int)((ring_char:(A)ring->num) (f:(A)ring)))
    ((int_sub:int->int->int) ((int_of_num:num->int)(A_25519:num))
    ((int_of_num:num->int)2)) \/
    (int_divides:int->int->bool)
    ((int_of_num:num->int)((ring_char:(A)ring->num) (f:(A)ring)))
    ((int_sub:int->int->int) ((int_of_num:num->int)(A_25519:num))
    ((int_neg:int->int) ((int_of_num:num->int)2)))) [21]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [A_25519]),4,3,20;
    ~(int_divides:int->int->bool)
    ((int_of_num:num->int)((ring_char:(A)ring->num) (f:(A)ring)))
    ((int_of_num:num->int)1) /\
    ~(((int_of_num:num->int)(A_25519:num) == (int_of_num:num->int)2)
    ((int_mod:int->int->int->bool)
    ((int_of_num:num->int)((ring_char:(A)ring->num) (f:(A)ring)))) \/
    ((int_of_num:num->int)(A_25519:num) ==
    (int_neg:int->int) ((int_of_num:num->int)2))
    ((int_mod:int->int->int->bool)
    ((int_of_num:num->int)((ring_char:(A)ring->num) (f:(A)ring))))) [22]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [INT_CONG]),4,3,21;
    ~((ring_of_int:(A)ring->int->A) (f:(A)ring) ((int_of_num:num->int)1) =
    (ring_0:(A)ring->A) (f:(A)ring)) /\
    ~((ring_of_int:(A)ring->int->A) (f:(A)ring)
    ((int_of_num:num->int)(A_25519:num)) =
    (ring_of_int:(A)ring->int->A) (f:(A)ring) ((int_of_num:num->int)2) \/
    (ring_of_int:(A)ring->int->A) (f:(A)ring)
    ((int_of_num:num->int)(A_25519:num)) =
    (ring_of_int:(A)ring->int->A) (f:(A)ring)
    ((int_neg:int->int) ((int_of_num:num->int)2))) [23]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [RING_OF_INT_EQ; RING_OF_INT_EQ_0]),4,3,22;
    ~((ring_of_num:(A)ring->num->A) (f:(A)ring) 1 =
    (ring_0:(A)ring->A) (f:(A)ring)) /\
    ~((ring_of_num:(A)ring->num->A) (f:(A)ring) (A_25519:num) =
    (ring_of_num:(A)ring->num->A) (f:(A)ring) 2 \/
    (ring_of_num:(A)ring->num->A) (f:(A)ring) (A_25519:num) =
    (ring_neg:(A)ring->A->A) (f:(A)ring)
    ((ring_of_num:(A)ring->num->A) (f:(A)ring) 2)) [24]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM RING_OF_INT_NEG; GSYM RING_OF_INT_OF_NUM]),4,3,23;
    ~((ring_of_num:(A)ring->num->A) (f:(A)ring) 1 =
    (ring_0:(A)ring->A) (f:(A)ring)) /\
    ~((ring_pow:(A)ring->A->num->A) (f:(A)ring)
    ((ring_of_num:(A)ring->num->A) (f:(A)ring) (A_25519:num))
    2 =
    (ring_of_num:(A)ring->num->A) (f:(A)ring) 4) [25]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC
  [FIELD_IMP_INTEGRAL_DOMAIN;
  RING_OF_NUM;
  INTEGRAL_DOMAIN_RULE
    (parse_term
       "ring_pow f x 2 = ring_of_num f 4 <=>\n    x = ring_of_num f 2 \\/ x = ring_neg f (ring_of_num f 2)")]),4,3,24;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [montgomery_nonsingular; curve25519x]),4,3,25;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let MONTGOMERY_NONSINGULAR_CURVE25519X = Miz3_inline.prove
 (`!f:A ring.
        field f /\ ring_char f = p_25519
        ==> montgomery_nonsingular(curve25519x f)`,
  ("@binding:EC/x25519.ml:49:4:MONTGOMERY_NONSINGULAR_CURVE25519X:0", {miz|!(f:(A)ring). (field f /\ ring_char f = p_25519
==> montgomery_nonsingular (curve25519x f))
proof
  let f be (A)ring;
  assume field f /\ ring_char f = p_25519 [hyp];
  ~(57896044618658097711785492504343953926634992332820282019728792003956564819949 divides
    14802493890) [sufficient2] by (CONV_TAC (DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC []), hyp;
  field f /\ ~(ring_char f divides 14802493890) [sufficient] by ASM_REWRITE_TAC [p_25519], hyp, sufficient2;
qed by MATCH_MP_TAC MONTGOMERY_NONSINGULAR_CURVE25519X_GEN, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* We don't have strong nonsingularity in general but we do have this        *)
(* analogous property for an X coordinate belonging to the prime (sub)field. *)
(* ------------------------------------------------------------------------- *)

let SPECIALLY_NONSINGULAR_CURVE25519X = Miz3_inline.prove
 (`!f X y:A.
        field f /\ ring_char f = p_25519 /\
        montgomery_curve (curve25519x f) (SOME(ring_of_num f X,y))
        ==> (y = ring_0 f <=> ring_of_num f X = ring_0 f)`,
  ("@binding:EC/x25519.ml:63:4:SPECIALLY_NONSINGULAR_CURVE25519X:0", {miz|!(f:(A)ring) (X:num) (y:A).
    (field:(A)ring->bool) (f:(A)ring) /\
    (ring_char:(A)ring->num) (f:(A)ring) = (p_25519:num) /\
    (montgomery_curve:(A)ring#A#A->(A#A)option->bool)
    ((curve25519x:(A)ring->(A)ring#A#A) (f:(A)ring))
    ((SOME:A#A->(A#A)option)
    ((ring_of_num:(A)ring->num->A) (f:(A)ring) (X:num),(y:A)))
    ==> ((y:A) = (ring_0:(A)ring->A) (f:(A)ring)) =
        (ring_of_num:(A)ring->num->A) (f:(A)ring) (X:num) =
        (ring_0:(A)ring->A) (f:(A)ring) [1]
proof
  !(y:A) (X:num) (f:(A)ring).
      (field:(A)ring->bool) (f:(A)ring) /\
      (ring_char:(A)ring->num) (f:(A)ring) = (p_25519:num) /\
      (montgomery_curve:(A)ring#A#A->(A#A)option->bool)
      ((curve25519x:(A)ring->(A)ring#A#A) (f:(A)ring))
      ((SOME:A#A->(A#A)option)
      ((ring_of_num:(A)ring->num->A) (f:(A)ring) (X:num),(y:A)))
      ==> ((y:A) = (ring_0:(A)ring->A) (f:(A)ring)) =
          (ring_of_num:(A)ring->num->A) (f:(A)ring) (X:num) =
          (ring_0:(A)ring->A) (f:(A)ring) [2]
  proof
    let y be A;
    let X be num;
    let f be (A)ring;
    (y:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring)
    ==> (ring_of_num:(A)ring->num->A) (f:(A)ring) (X:num) IN
    (ring_carrier:(A)ring->A->bool) (f:(A)ring)
    ==> (ring_char:(A)ring->num) (f:(A)ring) = (p_25519:num)
    ==> (field:(A)ring->bool) (f:(A)ring)
    ==> (ring_mul:(A)ring->A->A->A) (f:(A)ring) ((ring_1:(A)ring->A) (f:(A)ring))
    ((ring_pow:(A)ring->A->num->A) (f:(A)ring) (y:A) 2) =
    (ring_add:(A)ring->A->A->A) (f:(A)ring)
    ((ring_pow:(A)ring->A->num->A) (f:(A)ring)
    ((ring_of_num:(A)ring->num->A) (f:(A)ring) (X:num))
    3)
    ((ring_add:(A)ring->A->A->A) (f:(A)ring)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
    ((ring_of_num:(A)ring->num->A) (f:(A)ring) (A_25519:num))
    ((ring_pow:(A)ring->A->num->A) (f:(A)ring)
    ((ring_of_num:(A)ring->num->A) (f:(A)ring) (X:num))
    2))
    ((ring_of_num:(A)ring->num->A) (f:(A)ring) (X:num)))
    ==> ((y:A) = (ring_0:(A)ring->A) (f:(A)ring)) =
    (ring_of_num:(A)ring->num->A) (f:(A)ring) (X:num) =
    (ring_0:(A)ring->A) (f:(A)ring) [3]
    proof
      assume (y:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) [4];
      assume (ring_of_num:(A)ring->num->A) (f:(A)ring) (X:num) IN
             (ring_carrier:(A)ring->A->bool) (f:(A)ring) [5];
      assume (ring_char:(A)ring->num) (f:(A)ring) = (p_25519:num) [6];
      assume (field:(A)ring->bool) (f:(A)ring) [7];
      ~(57896044618658097711785492504343953926634992332820282019728792003956564819948 =
        1 MOD
        57896044618658097711785492504343953926634992332820282019728792003956564819949) [8]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (CONV_TAC NUM_REDUCE_CONV),7,6,5,4;
      ~(236839902240 EXP
        28948022309329048855892746252171976963317496166410141009864396001978282409974 MOD
        57896044618658097711785492504343953926634992332820282019728792003956564819949 =
        1 MOD
        57896044618658097711785492504343953926634992332820282019728792003956564819949) [9]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV EXP_MOD_CONV)),7,6,5,4,8;
      ~((F:bool) \/
        (236839902240 EXP
         28948022309329048855892746252171976963317496166410141009864396001978282409974 ==
         1)
        ((num_mod:num->num->num->bool)
        57896044618658097711785492504343953926634992332820282019728792003956564819949)) [10]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [CONG]),7,6,5,4,9;
      ~((num_divides:num->num->bool)
        57896044618658097711785492504343953926634992332820282019728792003956564819949
        236839902240 \/
        (236839902240 EXP
         ((57896044618658097711785492504343953926634992332820282019728792003956564819949 -
           1) DIV
          2) ==
         1)
        ((num_mod:num->num->num->bool)
        57896044618658097711785492504343953926634992332820282019728792003956564819949)) [11]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (CONV_TAC
  (DEPTH_CONV (orelsec_ (orelsec_ NUM_SUB_CONV NUM_DIV_CONV) DIVIDES_CONV))),7,6,5,4,10;
      (?(x:num).
           ((x:num) EXP 2 == 236839902240)
           ((num_mod:num->num->num->bool)
           57896044618658097711785492504343953926634992332820282019728792003956564819949))
      ==> (F:bool) [12]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC [EULER_CRITERION; REWRITE_RULE [p_25519] PRIME_P25519]),7,6,5,4,11;
      ~((2 * (X:num) + 486662) EXP 2 == 236839902240)
       ((num_mod:num->num->num->bool)
       57896044618658097711785492504343953926634992332820282019728792003956564819949) [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (MATCH_MP
        (MESON []
           (parse_term
              "(z EXP 2 == a) (mod p) ==> ?x:num. (x EXP 2 == a) (mod p)"))))),7,6,5,4,12;
      ~((int_pow:int->num->int)
        ((int_add:int->int->int)
         ((int_mul:int->int->int) ((int_of_num:num->int)2)
         ((int_of_num:num->int)(X:num)))
        ((int_of_num:num->int)486662))
        2 ==
        (int_of_num:num->int)236839902240)
       ((int_mod:int->int->int->bool)
       ((int_of_num:num->int)57896044618658097711785492504343953926634992332820282019728792003956564819949)) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [GSYM num_congruent; INT_OF_NUM_CLAUSES]),7,6,5,4,13;
      ~((int_pow:int->num->int)
        ((int_add:int->int->int)
         ((int_mul:int->int->int) ((int_of_num:num->int)2)
         ((int_of_num:num->int)(X:num)))
        ((int_of_num:num->int)486662))
        2 ==
        (int_sub:int->int->int)
        ((int_pow:int->num->int) ((int_of_num:num->int)486662) 2)
        ((int_of_num:num->int)4))
       ((int_mod:int->int->int->bool)
       ((int_of_num:num->int)57896044618658097711785492504343953926634992332820282019728792003956564819949)) [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (CONV_TAC INT_REDUCE_CONV),7,6,5,4,14;
      ~((ring_of_int:(A)ring->int->A) (f:(A)ring)
        ((int_pow:int->num->int)
         ((int_add:int->int->int)
          ((int_mul:int->int->int) ((int_of_num:num->int)2)
          ((int_of_num:num->int)(X:num)))
         ((int_of_num:num->int)(A_25519:num)))
        2) =
        (ring_of_int:(A)ring->int->A) (f:(A)ring)
        ((int_sub:int->int->int)
         ((int_pow:int->num->int) ((int_of_num:num->int)(A_25519:num))
         2)
        ((int_of_num:num->int)4))) [16]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [RING_OF_INT_EQ; A_25519; p_25519]),7,6,5,4,15;
      ~((ring_pow:(A)ring->A->num->A) (f:(A)ring)
        ((ring_add:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
          ((ring_of_num:(A)ring->num->A) (f:(A)ring) 2)
         ((ring_of_num:(A)ring->num->A) (f:(A)ring) (X:num)))
        ((ring_of_num:(A)ring->num->A) (f:(A)ring) (A_25519:num)))
        2 =
        (ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_pow:(A)ring->A->num->A) (f:(A)ring)
         ((ring_of_num:(A)ring->num->A) (f:(A)ring) (A_25519:num))
        2)
        ((ring_of_num:(A)ring->num->A) (f:(A)ring) 4)) [17]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [GSYM RING_OF_INT_OF_NUM; RING_OF_INT_CLAUSES]),7,6,5,4,16;
      (field:(A)ring->bool) (f:(A)ring) /\
      (ring_of_num:(A)ring->num->A) (f:(A)ring) (A_25519:num) IN
      (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
      (ring_of_num:(A)ring->num->A) (f:(A)ring) (X:num) IN
      (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
      (y:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
      ~((ring_pow:(A)ring->A->num->A) (f:(A)ring)
        ((ring_add:(A)ring->A->A->A) (f:(A)ring)
         ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
          ((ring_of_num:(A)ring->num->A) (f:(A)ring) 2)
         ((ring_of_num:(A)ring->num->A) (f:(A)ring) (X:num)))
        ((ring_of_num:(A)ring->num->A) (f:(A)ring) (A_25519:num)))
        2 =
        (ring_sub:(A)ring->A->A->A) (f:(A)ring)
        ((ring_pow:(A)ring->A->num->A) (f:(A)ring)
         ((ring_of_num:(A)ring->num->A) (f:(A)ring) (A_25519:num))
        2)
        ((ring_of_num:(A)ring->num->A) (f:(A)ring) 4)) [18]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [RING_OF_NUM]),7,6,5,4,17;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"!f:A ring.\\n          field f /\\\\\\n          A IN ring_carrier f /\\\\\\n          x IN ring_carrier f /\\\\\\n          y IN ring_carrier f /\\\\\\n          ~(ring_pow f (ring_add f (ring_mul f (ring_of_num f 2) x) A) 2 =\\n            ring_sub f (ring_pow f A 2) (ring_of_num f 4))\\n          ==> ring_mul f (ring_1 f) (ring_pow f y 2) =\\n              ring_add f (ring_pow f x 3)\\n              (ring_add f (ring_mul f A (ring_pow f x 2)) x)\\n          ==> (y = ring_0 f <=> x = ring_0 f)\"),\n      FIELD_TAC) in\nMATCH_MP_TAC lemma"),7,6,5,4,18;
    (field:(A)ring->bool) (f:(A)ring) /\
    (ring_char:(A)ring->num) (f:(A)ring) = (p_25519:num) /\
    (ring_of_num:(A)ring->num->A) (f:(A)ring) (X:num) IN
    (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
    (y:A) IN (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
    (ring_mul:(A)ring->A->A->A) (f:(A)ring) ((ring_1:(A)ring->A) (f:(A)ring))
    ((ring_pow:(A)ring->A->num->A) (f:(A)ring) (y:A) 2) =
    (ring_add:(A)ring->A->A->A) (f:(A)ring)
    ((ring_pow:(A)ring->A->num->A) (f:(A)ring)
    ((ring_of_num:(A)ring->num->A) (f:(A)ring) (X:num))
    3)
    ((ring_add:(A)ring->A->A->A) (f:(A)ring)
    ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
    ((ring_of_num:(A)ring->num->A) (f:(A)ring) (A_25519:num))
    ((ring_pow:(A)ring->A->num->A) (f:(A)ring)
    ((ring_of_num:(A)ring->num->A) (f:(A)ring) (X:num))
    2))
    ((ring_of_num:(A)ring->num->A) (f:(A)ring) (X:num)))
    ==> ((y:A) = (ring_0:(A)ring->A) (f:(A)ring)) =
    (ring_of_num:(A)ring->num->A) (f:(A)ring) (X:num) =
    (ring_0:(A)ring->A) (f:(A)ring) [19]
      by MIZ3_HOL_BRANCHES [] 1 (REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),3;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [montgomery_curve; curve25519x; RING_OF_NUM_1]),19;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Definition of the curve group over the general field.                     *)
(* ------------------------------------------------------------------------- *)

let curve25519x_group = define
 `curve25519x_group (f:A ring) = montgomery_group(curve25519x f)`;;

let CURVE25519X_CURVE25519_GROUP = Miz3_inline.prove
 (`curve25519x_group (integer_mod_ring p_25519) = curve25519_group`,
  ("@binding:EC/x25519.ml:104:4:CURVE25519X_CURVE25519_GROUP:0", {miz|curve25519x_group (integer_mod_ring p_25519) = curve25519_group
proof
  montgomery_group
  (integer_mod_ring
   57896044618658097711785492504343953926634992332820282019728792003956564819949,
   ring_of_num
   (integer_mod_ring
   57896044618658097711785492504343953926634992332820282019728792003956564819949)
   486662,
   ring_of_num
   (integer_mod_ring
   57896044618658097711785492504343953926634992332820282019728792003956564819949)
   1) =
  montgomery_group
  (integer_mod_ring
   57896044618658097711785492504343953926634992332820282019728792003956564819949,
   &486662,
   &1) [sufficient2] by (CONV_TAC (DEPTH_CONV INTEGER_MOD_RING_RED_CONV) THEN REWRITE_TAC []);
  montgomery_group
  (integer_mod_ring p_25519,
   ring_of_num (integer_mod_ring p_25519) A_25519,
   ring_of_num (integer_mod_ring p_25519) 1) =
  montgomery_group (integer_mod_ring p_25519,&A_25519,&1) [sufficient] by REWRITE_TAC [p_25519; A_25519], sufficient2;
qed by REWRITE_TAC [curve25519_group; curve25519x_group; curve25519x], sufficient;
|miz}));;

let CURVE25519X_GROUP_GEN = Miz3_inline.prove
 (`!f:A ring.
        field f /\ ~(ring_char f divides 14802493890)
        ==> group_carrier (curve25519x_group f) =
              montgomery_curve (curve25519x f) /\
            group_id (curve25519x_group f) =
              NONE /\
            group_inv (curve25519x_group f) =
              montgomery_neg (curve25519x f) /\
            group_mul (curve25519x_group f) =
              montgomery_add (curve25519x f)`,
  ("@binding:EC/x25519.ml:110:4:CURVE25519X_GROUP_GEN:0", {miz|!(f:(A)ring). (field f /\ ~(ring_char f divides 14802493890)
==> group_carrier (curve25519x_group f) =
    montgomery_curve (curve25519x f) /\
    group_id (curve25519x_group f) = NONE /\
    group_inv (curve25519x_group f) = montgomery_neg (curve25519x f) /\
    group_mul (curve25519x_group f) = montgomery_add (curve25519x f))
proof
  let f be (A)ring;
  assume field f /\ ~(ring_char f divides 14802493890) [hyp];
  ring_char f = 2 ==> 2 divides 14802493890 [sufficient7] by (CONV_TAC (DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC []), hyp;
  ~(ring_char f divides 14802493890) ==> ~(ring_char f = 2) [sufficient6] by SIMP_TAC [CONTRAPOS_THM], hyp, sufficient7;
  ~(ring_char f = 2) [sufficient5] by MATCH_MP_TAC, sufficient6, hyp;
  ~(ring_char f = 2) /\ montgomery_nonsingular (curve25519x f) [sufficient4] by ASM_SIMP_TAC [MONTGOMERY_NONSINGULAR_CURVE25519X_GEN], hyp, sufficient5;
  ~(ring_char f = 2) /\
  montgomery_nonsingular (f,ring_of_num f A_25519,ring_of_num f 1) [sufficient3] by REWRITE_TAC [GSYM curve25519x], sufficient4;
  field f /\
  ~(ring_char f = 2) /\
  ring_of_num f A_25519 IN ring_carrier f /\
  ring_of_num f 1 IN ring_carrier f /\
  montgomery_nonsingular (f,ring_of_num f A_25519,ring_of_num f 1) [sufficient2] by ASM_REWRITE_TAC [RING_OF_NUM], hyp, sufficient3;
  group_carrier
  (montgomery_group (f,ring_of_num f A_25519,ring_of_num f 1)) =
  montgomery_curve (f,ring_of_num f A_25519,ring_of_num f 1) /\
  group_id (montgomery_group (f,ring_of_num f A_25519,ring_of_num f 1)) =
  NONE /\
  group_inv (montgomery_group (f,ring_of_num f A_25519,ring_of_num f 1)) =
  montgomery_neg (f,ring_of_num f A_25519,ring_of_num f 1) /\
  group_mul (montgomery_group (f,ring_of_num f A_25519,ring_of_num f 1)) =
  montgomery_add (f,ring_of_num f A_25519,ring_of_num f 1) [sufficient] by MATCH_MP_TAC MONTGOMERY_GROUP, sufficient2;
qed by REWRITE_TAC [curve25519x_group; curve25519x], sufficient;
|miz}));;

let CURVE25519X_GROUP = Miz3_inline.prove
 (`!f:A ring.
        field f /\ ring_char f = p_25519
        ==> group_carrier (curve25519x_group f) =
              montgomery_curve (curve25519x f) /\
            group_id (curve25519x_group f) =
              NONE /\
            group_inv (curve25519x_group f) =
              montgomery_neg (curve25519x f) /\
            group_mul (curve25519x_group f) =
              montgomery_add (curve25519x f)`,
  ("@binding:EC/x25519.ml:128:4:CURVE25519X_GROUP:0", {miz|!(f:(A)ring). (field f /\ ring_char f = p_25519
==> group_carrier (curve25519x_group f) =
    montgomery_curve (curve25519x f) /\
    group_id (curve25519x_group f) = NONE /\
    group_inv (curve25519x_group f) = montgomery_neg (curve25519x f) /\
    group_mul (curve25519x_group f) = montgomery_add (curve25519x f))
proof
  let f be (A)ring;
  assume field f /\ ring_char f = p_25519 [hyp];
  ~(57896044618658097711785492504343953926634992332820282019728792003956564819949 divides
    14802493890) [sufficient2] by (CONV_TAC (DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC []), hyp;
  field f /\ ~(ring_char f divides 14802493890) [sufficient] by ASM_REWRITE_TAC [p_25519], hyp, sufficient2;
qed by MATCH_MP_TAC CURVE25519X_GROUP_GEN, sufficient;
|miz}));;

let GROUP_POW_CURVE25519X_TORSION = Miz3_inline.prove
 (`!(f:A ring) n.
        field f /\ ring_char f = p_25519
        ==> group_pow (curve25519x_group f) (SOME(ring_0 f,ring_0 f)) n =
            if EVEN n then NONE else SOME(ring_0 f,ring_0 f)`,
  ("@binding:EC/x25519.ml:143:4:GROUP_POW_CURVE25519X_TORSION:0", {miz|!(f:(A)ring) n. (field f /\ ring_char f = p_25519
==> group_pow (curve25519x_group f) (SOME (ring_0 f,ring_0 f)) n =
    (if EVEN n then NONE else SOME (ring_0 f,ring_0 f)))
proof
  forall (f :(A)ring).
      field (f :(A)ring) /\ ring_char (f :(A)ring) = p_25519
      ==> (forall n.
               group_pow (curve25519x_group (f :(A)ring))
               (SOME (ring_0 (f :(A)ring),ring_0 (f :(A)ring)))
               n =
               (if EVEN n
                then NONE
                else SOME (ring_0 (f :(A)ring),ring_0 (f :(A)ring)))) [sufficient]
  proof
    let f be (A)ring;
    assume field f /\ ring_char f = p_25519 [hyp];
    group_pow (curve25519x_group f) (SOME (ring_0 f,ring_0 f)) 0 =
    (if EVEN 0 then NONE else SOME (ring_0 f,ring_0 f)) [base] by ASM_SIMP_TAC [group_pow; EVEN; CURVE25519X_GROUP; COND_SWAP], hyp;
    now [step]
      let n be num;
      assume group_pow (curve25519x_group f) (SOME (ring_0 f,ring_0 f)) n =
      (if EVEN n then NONE else SOME (ring_0 f,ring_0 f)) [hyp2];
      thus group_pow (curve25519x_group f) (SOME (ring_0 f,ring_0 f)) (SUC n) =
      (if EVEN (SUC n) then NONE else SOME (ring_0 f,ring_0 f))
      proof
        montgomery_add (curve25519x f) (SOME (ring_0 f,ring_0 f))
        (if EVEN n then NONE else SOME (ring_0 f,ring_0 f)) =
        (if EVEN n then SOME (ring_0 f,ring_0 f) else NONE) [sufficient2]
        proof
          cases;
          suppose EVEN n [case_hyp];
          qed by ASM_REWRITE_TAC [montgomery_add; curve25519x], case_hyp;
          suppose ~EVEN n [case_hyp2];
          qed by ASM_REWRITE_TAC [montgomery_add; curve25519x], case_hyp2;
        end;
      qed by ASM_SIMP_TAC [group_pow; EVEN; CURVE25519X_GROUP; COND_SWAP], hyp, hyp2, sufficient2;
    end;
  qed by INDUCT_TAC, base, step;
qed by REWRITE_TAC [RIGHT_FORALL_IMP_THM], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Construction of quadratic extension (Z/p_25519)/sqrt(2) as used           *)
(* in Bernstein's original https://cr.yp.to/ecdh/curve25519-20060209.pdf;    *)
(* this proceeds via a slightly more general quadratic_extension (which      *)
(* could be further subsumed by a general algebraic extension construction). *)
(* ------------------------------------------------------------------------- *)

let quadratic_extension = new_definition
 `quadratic_extension (r:A ring) a =
        ring((ring_carrier r CROSS ring_carrier r),
             (ring_0 r,ring_0 r),
             (ring_1 r,ring_0 r),
             (\(x,y). ring_neg r x,ring_neg r y),
             (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
             (\(x1,y1) (x2,y2).
                ring_add r (ring_mul r x1 x2)
                           (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1)))`;;

let QUADRATIC_EXTENSION = Miz3_inline.prove
 (`(!(r:A ring) a. ring_carrier(quadratic_extension r a) =
                   ring_carrier r CROSS ring_carrier r) /\
   (!(r:A ring) a. ring_0 (quadratic_extension r a) =
                   (ring_0 r,ring_0 r)) /\
   (!(r:A ring) a. ring_1 (quadratic_extension r a) =
                   (ring_1 r,ring_0 r)) /\
   (!(r:A ring) a. ring_neg (quadratic_extension r a) =
                   \(x,y). ring_neg r x,ring_neg r y) /\
   (!(r:A ring) a. ring_add (quadratic_extension r a) =
                   \(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2) /\
   (!(r:A ring) a. ring_mul (quadratic_extension r a) =
                   \(x1,y1) (x2,y2).
                     ring_add r (ring_mul r x1 x2)
                                (ring_mul r (ring_of_num r a)
                                            (ring_mul r y1 y2)),
                     ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1))`,
  ("@binding:EC/x25519.ml:172:4:QUADRATIC_EXTENSION:0", {miz|(forall (r :(A)ring) a.
     ring_carrier (quadratic_extension (r :(A)ring) a) =
     ring_carrier (r :(A)ring) CROSS ring_carrier (r :(A)ring)) /\
(forall (r :(A)ring) a.
     ring_0 (quadratic_extension (r :(A)ring) a) =
     ring_0 (r :(A)ring),ring_0 (r :(A)ring)) /\
(forall (r :(A)ring) a.
     ring_1 (quadratic_extension (r :(A)ring) a) =
     ring_1 (r :(A)ring),ring_0 (r :(A)ring)) /\
(forall (r :(A)ring) a.
     ring_neg (quadratic_extension (r :(A)ring) a) =
     (\(x,y). ring_neg (r :(A)ring) x,ring_neg (r :(A)ring) y)) /\
(forall (r :(A)ring) a.
     ring_add (quadratic_extension (r :(A)ring) a) =
     (\(x1,y1) (x2,y2).
          ring_add (r :(A)ring) x1 x2,ring_add (r :(A)ring) y1 y2)) /\
(forall (r :(A)ring) a.
     ring_mul (quadratic_extension (r :(A)ring) a) =
     (\(x1,y1) (x2,y2).
          ring_add (r :(A)ring) (ring_mul (r :(A)ring) x1 x2)
          (ring_mul (r :(A)ring) (ring_of_num (r :(A)ring) a)
          (ring_mul (r :(A)ring) y1 y2)),
          ring_add (r :(A)ring) (ring_mul (r :(A)ring) x1 y2)
          (ring_mul (r :(A)ring) x2 y1)))
proof
  forall (r :(A)ring) a.
      ring_carrier (quadratic_extension (r :(A)ring) a) =
      ring_carrier (r :(A)ring) CROSS ring_carrier (r :(A)ring) /\
      ring_0 (quadratic_extension (r :(A)ring) a) =
      ring_0 (r :(A)ring),ring_0 (r :(A)ring) /\
      ring_1 (quadratic_extension (r :(A)ring) a) =
      ring_1 (r :(A)ring),ring_0 (r :(A)ring) /\
      ring_neg (quadratic_extension (r :(A)ring) a) =
      (\(x,y). ring_neg (r :(A)ring) x,ring_neg (r :(A)ring) y) /\
      ring_add (quadratic_extension (r :(A)ring) a) =
      (\(x1,y1) (x2,y2).
           ring_add (r :(A)ring) x1 x2,ring_add (r :(A)ring) y1 y2) /\
      ring_mul (quadratic_extension (r :(A)ring) a) =
      (\(x1,y1) (x2,y2).
           ring_add (r :(A)ring) (ring_mul (r :(A)ring) x1 x2)
           (ring_mul (r :(A)ring) (ring_of_num (r :(A)ring) a)
           (ring_mul (r :(A)ring) y1 y2)),
           ring_add (r :(A)ring) (ring_mul (r :(A)ring) x1 y2)
           (ring_mul (r :(A)ring) x2 y1)) [sufficient]
  proof
    let r be (A)ring;
    let a be num;
    ring_0 r,ring_0 r IN ring_carrier r CROSS ring_carrier r /\
    ring_1 r,ring_0 r IN ring_carrier r CROSS ring_carrier r /\
    (forall x.
         x IN ring_carrier r CROSS ring_carrier r
         ==> (\(x,y). ring_neg r x,ring_neg r y) x IN
             ring_carrier r CROSS ring_carrier r) /\
    (forall x y.
         x IN ring_carrier r CROSS ring_carrier r /\
         y IN ring_carrier r CROSS ring_carrier r
         ==> (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2) x y IN
             ring_carrier r CROSS ring_carrier r) /\
    (forall x y.
         x IN ring_carrier r CROSS ring_carrier r /\
         y IN ring_carrier r CROSS ring_carrier r
         ==> (\(x1,y1) (x2,y2).
                  ring_add r (ring_mul r x1 x2)
                  (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                  ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1))
             x
             y IN
             ring_carrier r CROSS ring_carrier r) /\
    (forall x y.
         x IN ring_carrier r CROSS ring_carrier r /\
         y IN ring_carrier r CROSS ring_carrier r
         ==> (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2) x y =
             (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2) y x) /\
    (forall x y z.
         x IN ring_carrier r CROSS ring_carrier r /\
         y IN ring_carrier r CROSS ring_carrier r /\
         z IN ring_carrier r CROSS ring_carrier r
         ==> (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2) x
             ((\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2) y z) =
             (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2)
             ((\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2) x y)
             z) /\
    (forall x.
         x IN ring_carrier r CROSS ring_carrier r
         ==> (\(x2,y2). ring_add r (ring_0 r) x2,ring_add r (ring_0 r) y2)
             x =
             x) /\
    (forall x.
         x IN ring_carrier r CROSS ring_carrier r
         ==> (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2)
             ((\(x,y). ring_neg r x,ring_neg r y) x)
             x =
             ring_0 r,ring_0 r) /\
    (forall x y.
         x IN ring_carrier r CROSS ring_carrier r /\
         y IN ring_carrier r CROSS ring_carrier r
         ==> (\(x1,y1) (x2,y2).
                  ring_add r (ring_mul r x1 x2)
                  (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                  ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1))
             x
             y =
             (\(x1,y1) (x2,y2).
                  ring_add r (ring_mul r x1 x2)
                  (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                  ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1))
             y
             x) /\
    (forall x y z.
         x IN ring_carrier r CROSS ring_carrier r /\
         y IN ring_carrier r CROSS ring_carrier r /\
         z IN ring_carrier r CROSS ring_carrier r
         ==> (\(x1,y1) (x2,y2).
                  ring_add r (ring_mul r x1 x2)
                  (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                  ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1))
             x
             ((\(x1,y1) (x2,y2).
                   ring_add r (ring_mul r x1 x2)
                   (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                   ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1))
              y
             z) =
             (\(x1,y1) (x2,y2).
                  ring_add r (ring_mul r x1 x2)
                  (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                  ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1))
             ((\(x1,y1) (x2,y2).
                   ring_add r (ring_mul r x1 x2)
                   (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                   ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1))
              x
             y)
             z) /\
    (forall x.
         x IN ring_carrier r CROSS ring_carrier r
         ==> (\(x2,y2).
                  ring_add r (ring_mul r (ring_1 r) x2)
                  (ring_mul r (ring_of_num r a) (ring_mul r (ring_0 r) y2)),
                  ring_add r (ring_mul r (ring_1 r) y2)
                  (ring_mul r x2 (ring_0 r)))
             x =
             x) /\
    (forall x y z.
         x IN ring_carrier r CROSS ring_carrier r /\
         y IN ring_carrier r CROSS ring_carrier r /\
         z IN ring_carrier r CROSS ring_carrier r
         ==> (\(x1,y1) (x2,y2).
                  ring_add r (ring_mul r x1 x2)
                  (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                  ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1))
             x
             ((\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2) y z) =
             (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2)
             ((\(x1,y1) (x2,y2).
                   ring_add r (ring_mul r x1 x2)
                   (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                   ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1))
              x
             y)
             ((\(x1,y1) (x2,y2).
                   ring_add r (ring_mul r x1 x2)
                   (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                   ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1))
              x
             z)) [first]
    proof
      ring_0 r IN ring_carrier r [branch] by TRY RING_CARRIER_TAC;
      ring_1 r IN ring_carrier r [branch2] by TRY RING_CARRIER_TAC;
      ring_0 r IN ring_carrier r [branch3] by TRY RING_CARRIER_TAC;
      now [branch4]
        let p2 p1 be A;
        assume p1 IN ring_carrier r [hyp];
        assume p2 IN ring_carrier r [hyp2];
        thus ring_neg r p1 IN ring_carrier r by TRY RING_CARRIER_TAC, hyp, hyp2;
      end;
      now [branch5]
        let p1 p2 be A;
        assume p1 IN ring_carrier r [hyp3];
        assume p2 IN ring_carrier r [hyp4];
        thus ring_neg r p2 IN ring_carrier r by TRY RING_CARRIER_TAC, hyp3, hyp4;
      end;
      now [branch6]
        let p2' p2 p1 p1' be A;
        assume p1 IN ring_carrier r [hyp5];
        assume p2 IN ring_carrier r [hyp6];
        assume p1' IN ring_carrier r [hyp7];
        assume p2' IN ring_carrier r [hyp8];
        thus ring_add r p1 p1' IN ring_carrier r by TRY RING_CARRIER_TAC, hyp5, hyp6, hyp7, hyp8;
      end;
      now [branch7]
        let p1' p1 p2 p2' be A;
        assume p1 IN ring_carrier r [hyp9];
        assume p2 IN ring_carrier r [hyp10];
        assume p1' IN ring_carrier r [hyp11];
        assume p2' IN ring_carrier r [hyp12];
        thus ring_add r p2 p2' IN ring_carrier r by TRY RING_CARRIER_TAC, hyp9, hyp10, hyp11, hyp12;
      end;
      now [branch8]
        let p1 p1' p2 p2' be A;
        assume p1 IN ring_carrier r [hyp13];
        assume p2 IN ring_carrier r [hyp14];
        assume p1' IN ring_carrier r [hyp15];
        assume p2' IN ring_carrier r [hyp16];
        thus ring_add r (ring_mul r p1 p1')
        (ring_mul r (ring_of_num r a) (ring_mul r p2 p2')) IN
        ring_carrier r by TRY RING_CARRIER_TAC, hyp13, hyp14, hyp15, hyp16;
      end;
      now [branch9]
        let p1 p2' p1' p2 be A;
        assume p1 IN ring_carrier r [hyp17];
        assume p2 IN ring_carrier r [hyp18];
        assume p1' IN ring_carrier r [hyp19];
        assume p2' IN ring_carrier r [hyp20];
        thus ring_add r (ring_mul r p1 p2') (ring_mul r p1' p2) IN ring_carrier r by TRY RING_CARRIER_TAC, hyp17, hyp18, hyp19, hyp20;
      end;
      now [branch10]
        let p2' p2 p1' p1 be A;
        assume p1 IN ring_carrier r [hyp21];
        assume p2 IN ring_carrier r [hyp22];
        assume p1' IN ring_carrier r [hyp23];
        assume p2' IN ring_carrier r [hyp24];
        thus ring_add r p1 p1' = ring_add r p1' p1 by RING_TAC, hyp21, hyp22, hyp23, hyp24;
      end;
      now [branch11]
        let p1' p1 p2' p2 be A;
        assume p1 IN ring_carrier r [hyp25];
        assume p2 IN ring_carrier r [hyp26];
        assume p1' IN ring_carrier r [hyp27];
        assume p2' IN ring_carrier r [hyp28];
        thus ring_add r p2 p2' = ring_add r p2' p2 by RING_TAC, hyp25, hyp26, hyp27, hyp28;
      end;
      now [branch12]
        let p2'' p2' p2 p1 p1' p1'' be A;
        assume p1 IN ring_carrier r [hyp29];
        assume p2 IN ring_carrier r [hyp30];
        assume p1' IN ring_carrier r [hyp31];
        assume p2' IN ring_carrier r [hyp32];
        assume p1'' IN ring_carrier r [hyp33];
        assume p2'' IN ring_carrier r [hyp34];
        thus ring_add r p1 (ring_add r p1' p1'') =
        ring_add r (ring_add r p1 p1') p1'' by RING_TAC, hyp29, hyp30, hyp31, hyp32, hyp33, hyp34;
      end;
      now [branch13]
        let p1'' p1' p1 p2 p2' p2'' be A;
        assume p1 IN ring_carrier r [hyp35];
        assume p2 IN ring_carrier r [hyp36];
        assume p1' IN ring_carrier r [hyp37];
        assume p2' IN ring_carrier r [hyp38];
        assume p1'' IN ring_carrier r [hyp39];
        assume p2'' IN ring_carrier r [hyp40];
        thus ring_add r p2 (ring_add r p2' p2'') =
        ring_add r (ring_add r p2 p2') p2'' by RING_TAC, hyp35, hyp36, hyp37, hyp38, hyp39, hyp40;
      end;
      now [branch14]
        let p2 p1 be A;
        assume p1 IN ring_carrier r [hyp41];
        assume p2 IN ring_carrier r [hyp42];
        thus ring_add r (ring_0 r) p1 = p1 by RING_TAC, hyp41, hyp42;
      end;
      now [branch15]
        let p1 p2 be A;
        assume p1 IN ring_carrier r [hyp43];
        assume p2 IN ring_carrier r [hyp44];
        thus ring_add r (ring_0 r) p2 = p2 by RING_TAC, hyp43, hyp44;
      end;
      now [branch16]
        let p2 p1 be A;
        assume p1 IN ring_carrier r [hyp45];
        assume p2 IN ring_carrier r [hyp46];
        thus ring_add r (ring_neg r p1) p1 = ring_0 r by RING_TAC, hyp45, hyp46;
      end;
      now [branch17]
        let p1 p2 be A;
        assume p1 IN ring_carrier r [hyp47];
        assume p2 IN ring_carrier r [hyp48];
        thus ring_add r (ring_neg r p2) p2 = ring_0 r by RING_TAC, hyp47, hyp48;
      end;
      now [branch18]
        let p1' p1 p2' p2 be A;
        assume p1 IN ring_carrier r [hyp49];
        assume p2 IN ring_carrier r [hyp50];
        assume p1' IN ring_carrier r [hyp51];
        assume p2' IN ring_carrier r [hyp52];
        thus ring_add r (ring_mul r p1 p1')
        (ring_mul r (ring_of_num r a) (ring_mul r p2 p2')) =
        ring_add r (ring_mul r p1' p1)
        (ring_mul r (ring_of_num r a) (ring_mul r p2' p2)) by RING_TAC, hyp49, hyp50, hyp51, hyp52;
      end;
      now [branch19]
        let p1' p2 p1 p2' be A;
        assume p1 IN ring_carrier r [hyp53];
        assume p2 IN ring_carrier r [hyp54];
        assume p1' IN ring_carrier r [hyp55];
        assume p2' IN ring_carrier r [hyp56];
        thus ring_add r (ring_mul r p1 p2') (ring_mul r p1' p2) =
        ring_add r (ring_mul r p1' p2) (ring_mul r p1 p2') by RING_TAC, hyp53, hyp54, hyp55, hyp56;
      end;
      now [branch20]
        let p1'' p1 p2' p1' p2 p2'' be A;
        assume p1 IN ring_carrier r [hyp57];
        assume p2 IN ring_carrier r [hyp58];
        assume p1' IN ring_carrier r [hyp59];
        assume p2' IN ring_carrier r [hyp60];
        assume p1'' IN ring_carrier r [hyp61];
        assume p2'' IN ring_carrier r [hyp62];
        thus ring_add r
        (ring_mul r p1
        (ring_add r (ring_mul r p1' p1'')
        (ring_mul r (ring_of_num r a) (ring_mul r p2' p2''))))
        (ring_mul r (ring_of_num r a)
        (ring_mul r p2
        (ring_add r (ring_mul r p1' p2'') (ring_mul r p1'' p2')))) =
        ring_add r
        (ring_mul r
         (ring_add r (ring_mul r p1 p1')
         (ring_mul r (ring_of_num r a) (ring_mul r p2 p2')))
        p1'')
        (ring_mul r (ring_of_num r a)
        (ring_mul r (ring_add r (ring_mul r p1 p2') (ring_mul r p1' p2)) p2'')) by RING_TAC, hyp57, hyp58, hyp59, hyp60, hyp61, hyp62;
      end;
      now [branch21]
        let p2'' p1'' p1 p2' p1' p2 be A;
        assume p1 IN ring_carrier r [hyp63];
        assume p2 IN ring_carrier r [hyp64];
        assume p1' IN ring_carrier r [hyp65];
        assume p2' IN ring_carrier r [hyp66];
        assume p1'' IN ring_carrier r [hyp67];
        assume p2'' IN ring_carrier r [hyp68];
        thus ring_add r
        (ring_mul r p1
        (ring_add r (ring_mul r p1' p2'') (ring_mul r p1'' p2')))
        (ring_mul r
         (ring_add r (ring_mul r p1' p1'')
         (ring_mul r (ring_of_num r a) (ring_mul r p2' p2'')))
        p2) =
        ring_add r
        (ring_mul r
         (ring_add r (ring_mul r p1 p1')
         (ring_mul r (ring_of_num r a) (ring_mul r p2 p2')))
        p2'')
        (ring_mul r p1'' (ring_add r (ring_mul r p1 p2') (ring_mul r p1' p2))) by RING_TAC, hyp63, hyp64, hyp65, hyp66, hyp67, hyp68;
      end;
      now [branch22]
        let p2 p1 be A;
        assume p1 IN ring_carrier r [hyp69];
        assume p2 IN ring_carrier r [hyp70];
        thus ring_add r (ring_mul r (ring_1 r) p1)
        (ring_mul r (ring_of_num r a) (ring_mul r (ring_0 r) p2)) =
        p1 by RING_TAC, hyp69, hyp70;
      end;
      now [branch23]
        let p1 p2 be A;
        assume p1 IN ring_carrier r [hyp71];
        assume p2 IN ring_carrier r [hyp72];
        thus ring_add r (ring_mul r (ring_1 r) p2) (ring_mul r p1 (ring_0 r)) = p2 by RING_TAC, hyp71, hyp72;
      end;
      now [branch24]
        let p1' p2' p1 p1'' p2 p2'' be A;
        assume p1 IN ring_carrier r [hyp73];
        assume p2 IN ring_carrier r [hyp74];
        assume p1' IN ring_carrier r [hyp75];
        assume p2' IN ring_carrier r [hyp76];
        assume p1'' IN ring_carrier r [hyp77];
        assume p2'' IN ring_carrier r [hyp78];
        thus ring_add r (ring_mul r p1 (ring_add r p1' p1''))
        (ring_mul r (ring_of_num r a) (ring_mul r p2 (ring_add r p2' p2''))) =
        ring_add r
        (ring_add r (ring_mul r p1 p1')
        (ring_mul r (ring_of_num r a) (ring_mul r p2 p2')))
        (ring_add r (ring_mul r p1 p1'')
        (ring_mul r (ring_of_num r a) (ring_mul r p2 p2''))) by RING_TAC, hyp73, hyp74, hyp75, hyp76, hyp77, hyp78;
      end;
      now [branch25]
        let p2' p1' p1 p2'' p1'' p2 be A;
        assume p1 IN ring_carrier r [hyp79];
        assume p2 IN ring_carrier r [hyp80];
        assume p1' IN ring_carrier r [hyp81];
        assume p2' IN ring_carrier r [hyp82];
        assume p1'' IN ring_carrier r [hyp83];
        assume p2'' IN ring_carrier r [hyp84];
        thus ring_add r (ring_mul r p1 (ring_add r p2' p2''))
        (ring_mul r (ring_add r p1' p1'') p2) =
        ring_add r (ring_add r (ring_mul r p1 p2') (ring_mul r p1' p2))
        (ring_add r (ring_mul r p1 p2'') (ring_mul r p1'' p2)) by RING_TAC, hyp79, hyp80, hyp81, hyp82, hyp83, hyp84;
      end;
      ring_0 r IN ring_carrier r /\
      (ring_1 r IN ring_carrier r /\ ring_0 r IN ring_carrier r) /\
      (forall p1 p2.
           p1 IN ring_carrier r /\ p2 IN ring_carrier r
           ==> ring_neg r p1 IN ring_carrier r /\
               ring_neg r p2 IN ring_carrier r) /\
      (forall p1 p2 p1' p2'.
           (p1 IN ring_carrier r /\ p2 IN ring_carrier r) /\
           p1' IN ring_carrier r /\
           p2' IN ring_carrier r
           ==> ring_add r p1 p1' IN ring_carrier r /\
               ring_add r p2 p2' IN ring_carrier r) /\
      (forall p1 p2 p1' p2'.
           (p1 IN ring_carrier r /\ p2 IN ring_carrier r) /\
           p1' IN ring_carrier r /\
           p2' IN ring_carrier r
           ==> ring_add r (ring_mul r p1 p1')
               (ring_mul r (ring_of_num r a) (ring_mul r p2 p2')) IN
               ring_carrier r /\
               ring_add r (ring_mul r p1 p2') (ring_mul r p1' p2) IN
               ring_carrier r) /\
      (forall p1 p2 p1' p2'.
           (p1 IN ring_carrier r /\ p2 IN ring_carrier r) /\
           p1' IN ring_carrier r /\
           p2' IN ring_carrier r
           ==> ring_add r p1 p1' = ring_add r p1' p1 /\
               ring_add r p2 p2' = ring_add r p2' p2) /\
      (forall p1 p2 p1' p2' p1'' p2''.
           (p1 IN ring_carrier r /\ p2 IN ring_carrier r) /\
           (p1' IN ring_carrier r /\ p2' IN ring_carrier r) /\
           p1'' IN ring_carrier r /\
           p2'' IN ring_carrier r
           ==> ring_add r p1 (ring_add r p1' p1'') =
               ring_add r (ring_add r p1 p1') p1'' /\
               ring_add r p2 (ring_add r p2' p2'') =
               ring_add r (ring_add r p2 p2') p2'') /\
      (forall p1 p2.
           p1 IN ring_carrier r /\ p2 IN ring_carrier r
           ==> ring_add r (ring_0 r) p1 = p1 /\ ring_add r (ring_0 r) p2 = p2) /\
      (forall p1 p2.
           p1 IN ring_carrier r /\ p2 IN ring_carrier r
           ==> ring_add r (ring_neg r p1) p1 = ring_0 r /\
               ring_add r (ring_neg r p2) p2 = ring_0 r) /\
      (forall p1 p2 p1' p2'.
           (p1 IN ring_carrier r /\ p2 IN ring_carrier r) /\
           p1' IN ring_carrier r /\
           p2' IN ring_carrier r
           ==> ring_add r (ring_mul r p1 p1')
               (ring_mul r (ring_of_num r a) (ring_mul r p2 p2')) =
               ring_add r (ring_mul r p1' p1)
               (ring_mul r (ring_of_num r a) (ring_mul r p2' p2)) /\
               ring_add r (ring_mul r p1 p2') (ring_mul r p1' p2) =
               ring_add r (ring_mul r p1' p2) (ring_mul r p1 p2')) /\
      (forall p1 p2 p1' p2' p1'' p2''.
           (p1 IN ring_carrier r /\ p2 IN ring_carrier r) /\
           (p1' IN ring_carrier r /\ p2' IN ring_carrier r) /\
           p1'' IN ring_carrier r /\
           p2'' IN ring_carrier r
           ==> ring_add r
               (ring_mul r p1
               (ring_add r (ring_mul r p1' p1'')
               (ring_mul r (ring_of_num r a) (ring_mul r p2' p2''))))
               (ring_mul r (ring_of_num r a)
               (ring_mul r p2
               (ring_add r (ring_mul r p1' p2'') (ring_mul r p1'' p2')))) =
               ring_add r
               (ring_mul r
                (ring_add r (ring_mul r p1 p1')
                (ring_mul r (ring_of_num r a) (ring_mul r p2 p2')))
               p1'')
               (ring_mul r (ring_of_num r a)
               (ring_mul r
                (ring_add r (ring_mul r p1 p2') (ring_mul r p1' p2))
               p2'')) /\
               ring_add r
               (ring_mul r p1
               (ring_add r (ring_mul r p1' p2'') (ring_mul r p1'' p2')))
               (ring_mul r
                (ring_add r (ring_mul r p1' p1'')
                (ring_mul r (ring_of_num r a) (ring_mul r p2' p2'')))
               p2) =
               ring_add r
               (ring_mul r
                (ring_add r (ring_mul r p1 p1')
                (ring_mul r (ring_of_num r a) (ring_mul r p2 p2')))
               p2'')
               (ring_mul r p1''
               (ring_add r (ring_mul r p1 p2') (ring_mul r p1' p2)))) /\
      (forall p1 p2.
           p1 IN ring_carrier r /\ p2 IN ring_carrier r
           ==> ring_add r (ring_mul r (ring_1 r) p1)
               (ring_mul r (ring_of_num r a) (ring_mul r (ring_0 r) p2)) =
               p1 /\
               ring_add r (ring_mul r (ring_1 r) p2)
               (ring_mul r p1 (ring_0 r)) =
               p2) /\
      (forall p1 p2 p1' p2' p1'' p2''.
           (p1 IN ring_carrier r /\ p2 IN ring_carrier r) /\
           (p1' IN ring_carrier r /\ p2' IN ring_carrier r) /\
           p1'' IN ring_carrier r /\
           p2'' IN ring_carrier r
           ==> ring_add r (ring_mul r p1 (ring_add r p1' p1''))
               (ring_mul r (ring_of_num r a)
               (ring_mul r p2 (ring_add r p2' p2''))) =
               ring_add r
               (ring_add r (ring_mul r p1 p1')
               (ring_mul r (ring_of_num r a) (ring_mul r p2 p2')))
               (ring_add r (ring_mul r p1 p1'')
               (ring_mul r (ring_of_num r a) (ring_mul r p2 p2''))) /\
               ring_add r (ring_mul r p1 (ring_add r p2' p2''))
               (ring_mul r (ring_add r p1' p1'') p2) =
               ring_add r
               (ring_add r (ring_mul r p1 p2') (ring_mul r p1' p2))
               (ring_add r (ring_mul r p1 p2'') (ring_mul r p1'' p2))) [sufficient4] by REPEAT STRIP_TAC, branch, branch2, branch3, branch4, branch5, branch6, branch7, branch8, branch9, branch10, branch11, branch12, branch13, branch14, branch15, branch16, branch17, branch18, branch19, branch20, branch21, branch22, branch23, branch24, branch25;
    qed by REWRITE_TAC [FORALL_PAIR_THM; IN_CROSS; PAIR_EQ], sufficient4;
    ring_operations (quadratic_extension r a) =
    ring_carrier r CROSS ring_carrier r,
    (ring_0 r,ring_0 r),
    (ring_1 r,ring_0 r),
    (\(x,y). ring_neg r x,ring_neg r y),
    (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
    (\(x1,y1) (x2,y2).
         ring_add r (ring_mul r x1 x2)
         (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
         ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1))
    ==> ring_carrier (quadratic_extension r a) =
        ring_carrier r CROSS ring_carrier r /\
        ring_0 (quadratic_extension r a) = ring_0 r,ring_0 r /\
        ring_1 (quadratic_extension r a) = ring_1 r,ring_0 r /\
        ring_neg (quadratic_extension r a) =
        (\(x,y). ring_neg r x,ring_neg r y) /\
        ring_add (quadratic_extension r a) =
        (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2) /\
        ring_mul (quadratic_extension r a) =
        (\(x1,y1) (x2,y2).
             ring_add r (ring_mul r x1 x2)
             (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
             ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1)) [second]
    proof
      assume ring_operations (quadratic_extension r a) =
      ring_carrier r CROSS ring_carrier r,
      (ring_0 r,ring_0 r),
      (ring_1 r,ring_0 r),
      (\(x,y). ring_neg r x,ring_neg r y),
      (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
      (\(x1,y1) (x2,y2).
           ring_add r (ring_mul r x1 x2)
           (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
           ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1)) [hyp85];
    qed by ASM_REWRITE_TAC [ring_carrier; ring_0; ring_1; ring_neg; ring_add; ring_mul], hyp85;
    (ring_0 r,ring_0 r IN ring_carrier r CROSS ring_carrier r /\
     ring_1 r,ring_0 r IN ring_carrier r CROSS ring_carrier r /\
     (forall x.
          x IN ring_carrier r CROSS ring_carrier r
          ==> (\(x,y). ring_neg r x,ring_neg r y) x IN
              ring_carrier r CROSS ring_carrier r) /\
     (forall x y.
          x IN ring_carrier r CROSS ring_carrier r /\
          y IN ring_carrier r CROSS ring_carrier r
          ==> (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2) x y IN
              ring_carrier r CROSS ring_carrier r) /\
     (forall x y.
          x IN ring_carrier r CROSS ring_carrier r /\
          y IN ring_carrier r CROSS ring_carrier r
          ==> (\(x1,y1) (x2,y2).
                   ring_add r (ring_mul r x1 x2)
                   (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                   ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1))
              x
              y IN
              ring_carrier r CROSS ring_carrier r) /\
     (forall x y.
          x IN ring_carrier r CROSS ring_carrier r /\
          y IN ring_carrier r CROSS ring_carrier r
          ==> (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2) x y =
              (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2) y x) /\
     (forall x y z.
          x IN ring_carrier r CROSS ring_carrier r /\
          y IN ring_carrier r CROSS ring_carrier r /\
          z IN ring_carrier r CROSS ring_carrier r
          ==> (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2) x
              ((\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2) y z) =
              (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2)
              ((\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2) x y)
              z) /\
     (forall x.
          x IN ring_carrier r CROSS ring_carrier r
          ==> (\(x2,y2). ring_add r (ring_0 r) x2,ring_add r (ring_0 r) y2)
              x =
              x) /\
     (forall x.
          x IN ring_carrier r CROSS ring_carrier r
          ==> (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2)
              ((\(x,y). ring_neg r x,ring_neg r y) x)
              x =
              ring_0 r,ring_0 r) /\
     (forall x y.
          x IN ring_carrier r CROSS ring_carrier r /\
          y IN ring_carrier r CROSS ring_carrier r
          ==> (\(x1,y1) (x2,y2).
                   ring_add r (ring_mul r x1 x2)
                   (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                   ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1))
              x
              y =
              (\(x1,y1) (x2,y2).
                   ring_add r (ring_mul r x1 x2)
                   (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                   ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1))
              y
              x) /\
     (forall x y z.
          x IN ring_carrier r CROSS ring_carrier r /\
          y IN ring_carrier r CROSS ring_carrier r /\
          z IN ring_carrier r CROSS ring_carrier r
          ==> (\(x1,y1) (x2,y2).
                   ring_add r (ring_mul r x1 x2)
                   (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                   ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1))
              x
              ((\(x1,y1) (x2,y2).
                    ring_add r (ring_mul r x1 x2)
                    (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                    ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1))
               y
              z) =
              (\(x1,y1) (x2,y2).
                   ring_add r (ring_mul r x1 x2)
                   (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                   ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1))
              ((\(x1,y1) (x2,y2).
                    ring_add r (ring_mul r x1 x2)
                    (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                    ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1))
               x
              y)
              z) /\
     (forall x.
          x IN ring_carrier r CROSS ring_carrier r
          ==> (\(x2,y2).
                   ring_add r (ring_mul r (ring_1 r) x2)
                   (ring_mul r (ring_of_num r a)
                   (ring_mul r (ring_0 r) y2)),
                   ring_add r (ring_mul r (ring_1 r) y2)
                   (ring_mul r x2 (ring_0 r)))
              x =
              x) /\
     (forall x y z.
          x IN ring_carrier r CROSS ring_carrier r /\
          y IN ring_carrier r CROSS ring_carrier r /\
          z IN ring_carrier r CROSS ring_carrier r
          ==> (\(x1,y1) (x2,y2).
                   ring_add r (ring_mul r x1 x2)
                   (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                   ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1))
              x
              ((\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2) y z) =
              (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2)
              ((\(x1,y1) (x2,y2).
                    ring_add r (ring_mul r x1 x2)
                    (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                    ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1))
               x
              y)
              ((\(x1,y1) (x2,y2).
                    ring_add r (ring_mul r x1 x2)
                    (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                    ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1))
               x
              z))
     ==> ring_operations (quadratic_extension r a) =
         ring_carrier r CROSS ring_carrier r,
         (ring_0 r,ring_0 r),
         (ring_1 r,ring_0 r),
         (\(x,y). ring_neg r x,ring_neg r y),
         (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
         (\(x1,y1) (x2,y2).
              ring_add r (ring_mul r x1 x2)
              (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
              ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1)))
    ==> ring_carrier (quadratic_extension r a) =
        ring_carrier r CROSS ring_carrier r /\
        ring_0 (quadratic_extension r a) = ring_0 r,ring_0 r /\
        ring_1 (quadratic_extension r a) = ring_1 r,ring_0 r /\
        ring_neg (quadratic_extension r a) =
        (\(x,y). ring_neg r x,ring_neg r y) /\
        ring_add (quadratic_extension r a) =
        (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2) /\
        ring_mul (quadratic_extension r a) =
        (\(x1,y1) (x2,y2).
             ring_add r (ring_mul r x1 x2)
             (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
             ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1)) [sufficient3] by ANTS_TAC, first, second;
    (FST
     (SND
     (ring_carrier r CROSS ring_carrier r,
      (ring_0 r,ring_0 r),
      (ring_1 r,ring_0 r),
      (\(x,y). ring_neg r x,ring_neg r y),
      (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
      (\(x1,y1) (x2,y2).
           ring_add r (ring_mul r x1 x2)
           (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
           ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1)))) IN
     FST
     (ring_carrier r CROSS ring_carrier r,
      (ring_0 r,ring_0 r),
      (ring_1 r,ring_0 r),
      (\(x,y). ring_neg r x,ring_neg r y),
      (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
      (\(x1,y1) (x2,y2).
           ring_add r (ring_mul r x1 x2)
           (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
           ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1))) /\
     FST
     (SND
     (SND
     (ring_carrier r CROSS ring_carrier r,
      (ring_0 r,ring_0 r),
      (ring_1 r,ring_0 r),
      (\(x,y). ring_neg r x,ring_neg r y),
      (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
      (\(x1,y1) (x2,y2).
           ring_add r (ring_mul r x1 x2)
           (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
           ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1))))) IN
     FST
     (ring_carrier r CROSS ring_carrier r,
      (ring_0 r,ring_0 r),
      (ring_1 r,ring_0 r),
      (\(x,y). ring_neg r x,ring_neg r y),
      (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
      (\(x1,y1) (x2,y2).
           ring_add r (ring_mul r x1 x2)
           (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
           ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1))) /\
     (forall x.
          x IN
          FST
          (ring_carrier r CROSS ring_carrier r,
           (ring_0 r,ring_0 r),
           (ring_1 r,ring_0 r),
           (\(x,y). ring_neg r x,ring_neg r y),
           (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
           (\(x1,y1) (x2,y2).
                ring_add r (ring_mul r x1 x2)
                (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1)))
          ==> FST
              (SND
              (SND
              (SND
              (ring_carrier r CROSS ring_carrier r,
               (ring_0 r,ring_0 r),
               (ring_1 r,ring_0 r),
               (\(x,y). ring_neg r x,ring_neg r y),
               (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
               (\(x1,y1) (x2,y2).
                    ring_add r (ring_mul r x1 x2)
                    (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                    ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1))))))
              x IN
              FST
              (ring_carrier r CROSS ring_carrier r,
               (ring_0 r,ring_0 r),
               (ring_1 r,ring_0 r),
               (\(x,y). ring_neg r x,ring_neg r y),
               (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
               (\(x1,y1) (x2,y2).
                    ring_add r (ring_mul r x1 x2)
                    (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                    ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1)))) /\
     (forall x y.
          x IN
          FST
          (ring_carrier r CROSS ring_carrier r,
           (ring_0 r,ring_0 r),
           (ring_1 r,ring_0 r),
           (\(x,y). ring_neg r x,ring_neg r y),
           (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
           (\(x1,y1) (x2,y2).
                ring_add r (ring_mul r x1 x2)
                (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1))) /\
          y IN
          FST
          (ring_carrier r CROSS ring_carrier r,
           (ring_0 r,ring_0 r),
           (ring_1 r,ring_0 r),
           (\(x,y). ring_neg r x,ring_neg r y),
           (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
           (\(x1,y1) (x2,y2).
                ring_add r (ring_mul r x1 x2)
                (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1)))
          ==> FST
              (SND
              (SND
              (SND
              (SND
              (ring_carrier r CROSS ring_carrier r,
               (ring_0 r,ring_0 r),
               (ring_1 r,ring_0 r),
               (\(x,y). ring_neg r x,ring_neg r y),
               (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
               (\(x1,y1) (x2,y2).
                    ring_add r (ring_mul r x1 x2)
                    (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                    ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1)))))))
              x
              y IN
              FST
              (ring_carrier r CROSS ring_carrier r,
               (ring_0 r,ring_0 r),
               (ring_1 r,ring_0 r),
               (\(x,y). ring_neg r x,ring_neg r y),
               (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
               (\(x1,y1) (x2,y2).
                    ring_add r (ring_mul r x1 x2)
                    (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                    ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1)))) /\
     (forall x y.
          x IN
          FST
          (ring_carrier r CROSS ring_carrier r,
           (ring_0 r,ring_0 r),
           (ring_1 r,ring_0 r),
           (\(x,y). ring_neg r x,ring_neg r y),
           (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
           (\(x1,y1) (x2,y2).
                ring_add r (ring_mul r x1 x2)
                (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1))) /\
          y IN
          FST
          (ring_carrier r CROSS ring_carrier r,
           (ring_0 r,ring_0 r),
           (ring_1 r,ring_0 r),
           (\(x,y). ring_neg r x,ring_neg r y),
           (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
           (\(x1,y1) (x2,y2).
                ring_add r (ring_mul r x1 x2)
                (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1)))
          ==> SND
              (SND
              (SND
              (SND
              (SND
              (ring_carrier r CROSS ring_carrier r,
               (ring_0 r,ring_0 r),
               (ring_1 r,ring_0 r),
               (\(x,y). ring_neg r x,ring_neg r y),
               (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
               (\(x1,y1) (x2,y2).
                    ring_add r (ring_mul r x1 x2)
                    (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                    ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1)))))))
              x
              y IN
              FST
              (ring_carrier r CROSS ring_carrier r,
               (ring_0 r,ring_0 r),
               (ring_1 r,ring_0 r),
               (\(x,y). ring_neg r x,ring_neg r y),
               (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
               (\(x1,y1) (x2,y2).
                    ring_add r (ring_mul r x1 x2)
                    (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                    ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1)))) /\
     (forall x y.
          x IN
          FST
          (ring_carrier r CROSS ring_carrier r,
           (ring_0 r,ring_0 r),
           (ring_1 r,ring_0 r),
           (\(x,y). ring_neg r x,ring_neg r y),
           (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
           (\(x1,y1) (x2,y2).
                ring_add r (ring_mul r x1 x2)
                (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1))) /\
          y IN
          FST
          (ring_carrier r CROSS ring_carrier r,
           (ring_0 r,ring_0 r),
           (ring_1 r,ring_0 r),
           (\(x,y). ring_neg r x,ring_neg r y),
           (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
           (\(x1,y1) (x2,y2).
                ring_add r (ring_mul r x1 x2)
                (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1)))
          ==> FST
              (SND
              (SND
              (SND
              (SND
              (ring_carrier r CROSS ring_carrier r,
               (ring_0 r,ring_0 r),
               (ring_1 r,ring_0 r),
               (\(x,y). ring_neg r x,ring_neg r y),
               (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
               (\(x1,y1) (x2,y2).
                    ring_add r (ring_mul r x1 x2)
                    (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                    ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1)))))))
              x
              y =
              FST
              (SND
              (SND
              (SND
              (SND
              (ring_carrier r CROSS ring_carrier r,
               (ring_0 r,ring_0 r),
               (ring_1 r,ring_0 r),
               (\(x,y). ring_neg r x,ring_neg r y),
               (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
               (\(x1,y1) (x2,y2).
                    ring_add r (ring_mul r x1 x2)
                    (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                    ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1)))))))
              y
              x) /\
     (forall x y z.
          x IN
          FST
          (ring_carrier r CROSS ring_carrier r,
           (ring_0 r,ring_0 r),
           (ring_1 r,ring_0 r),
           (\(x,y). ring_neg r x,ring_neg r y),
           (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
           (\(x1,y1) (x2,y2).
                ring_add r (ring_mul r x1 x2)
                (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1))) /\
          y IN
          FST
          (ring_carrier r CROSS ring_carrier r,
           (ring_0 r,ring_0 r),
           (ring_1 r,ring_0 r),
           (\(x,y). ring_neg r x,ring_neg r y),
           (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
           (\(x1,y1) (x2,y2).
                ring_add r (ring_mul r x1 x2)
                (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1))) /\
          z IN
          FST
          (ring_carrier r CROSS ring_carrier r,
           (ring_0 r,ring_0 r),
           (ring_1 r,ring_0 r),
           (\(x,y). ring_neg r x,ring_neg r y),
           (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
           (\(x1,y1) (x2,y2).
                ring_add r (ring_mul r x1 x2)
                (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1)))
          ==> FST
              (SND
              (SND
              (SND
              (SND
              (ring_carrier r CROSS ring_carrier r,
               (ring_0 r,ring_0 r),
               (ring_1 r,ring_0 r),
               (\(x,y). ring_neg r x,ring_neg r y),
               (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
               (\(x1,y1) (x2,y2).
                    ring_add r (ring_mul r x1 x2)
                    (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                    ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1)))))))
              x
              (FST
               (SND
               (SND
               (SND
               (SND
               (ring_carrier r CROSS ring_carrier r,
                (ring_0 r,ring_0 r),
                (ring_1 r,ring_0 r),
                (\(x,y). ring_neg r x,ring_neg r y),
                (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
                (\(x1,y1) (x2,y2).
                     ring_add r (ring_mul r x1 x2)
                     (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                     ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1)))))))
               y
              z) =
              FST
              (SND
              (SND
              (SND
              (SND
              (ring_carrier r CROSS ring_carrier r,
               (ring_0 r,ring_0 r),
               (ring_1 r,ring_0 r),
               (\(x,y). ring_neg r x,ring_neg r y),
               (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
               (\(x1,y1) (x2,y2).
                    ring_add r (ring_mul r x1 x2)
                    (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                    ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1)))))))
              (FST
               (SND
               (SND
               (SND
               (SND
               (ring_carrier r CROSS ring_carrier r,
                (ring_0 r,ring_0 r),
                (ring_1 r,ring_0 r),
                (\(x,y). ring_neg r x,ring_neg r y),
                (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
                (\(x1,y1) (x2,y2).
                     ring_add r (ring_mul r x1 x2)
                     (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                     ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1)))))))
               x
              y)
              z) /\
     (forall x.
          x IN
          FST
          (ring_carrier r CROSS ring_carrier r,
           (ring_0 r,ring_0 r),
           (ring_1 r,ring_0 r),
           (\(x,y). ring_neg r x,ring_neg r y),
           (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
           (\(x1,y1) (x2,y2).
                ring_add r (ring_mul r x1 x2)
                (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1)))
          ==> FST
              (SND
              (SND
              (SND
              (SND
              (ring_carrier r CROSS ring_carrier r,
               (ring_0 r,ring_0 r),
               (ring_1 r,ring_0 r),
               (\(x,y). ring_neg r x,ring_neg r y),
               (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
               (\(x1,y1) (x2,y2).
                    ring_add r (ring_mul r x1 x2)
                    (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                    ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1)))))))
              (FST
              (SND
              (ring_carrier r CROSS ring_carrier r,
               (ring_0 r,ring_0 r),
               (ring_1 r,ring_0 r),
               (\(x,y). ring_neg r x,ring_neg r y),
               (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
               (\(x1,y1) (x2,y2).
                    ring_add r (ring_mul r x1 x2)
                    (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                    ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1)))))
              x =
              x) /\
     (forall x.
          x IN
          FST
          (ring_carrier r CROSS ring_carrier r,
           (ring_0 r,ring_0 r),
           (ring_1 r,ring_0 r),
           (\(x,y). ring_neg r x,ring_neg r y),
           (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
           (\(x1,y1) (x2,y2).
                ring_add r (ring_mul r x1 x2)
                (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1)))
          ==> FST
              (SND
              (SND
              (SND
              (SND
              (ring_carrier r CROSS ring_carrier r,
               (ring_0 r,ring_0 r),
               (ring_1 r,ring_0 r),
               (\(x,y). ring_neg r x,ring_neg r y),
               (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
               (\(x1,y1) (x2,y2).
                    ring_add r (ring_mul r x1 x2)
                    (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                    ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1)))))))
              (FST
               (SND
               (SND
               (SND
               (ring_carrier r CROSS ring_carrier r,
                (ring_0 r,ring_0 r),
                (ring_1 r,ring_0 r),
                (\(x,y). ring_neg r x,ring_neg r y),
                (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
                (\(x1,y1) (x2,y2).
                     ring_add r (ring_mul r x1 x2)
                     (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                     ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1))))))
              x)
              x =
              FST
              (SND
              (ring_carrier r CROSS ring_carrier r,
               (ring_0 r,ring_0 r),
               (ring_1 r,ring_0 r),
               (\(x,y). ring_neg r x,ring_neg r y),
               (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
               (\(x1,y1) (x2,y2).
                    ring_add r (ring_mul r x1 x2)
                    (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                    ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1))))) /\
     (forall x y.
          x IN
          FST
          (ring_carrier r CROSS ring_carrier r,
           (ring_0 r,ring_0 r),
           (ring_1 r,ring_0 r),
           (\(x,y). ring_neg r x,ring_neg r y),
           (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
           (\(x1,y1) (x2,y2).
                ring_add r (ring_mul r x1 x2)
                (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1))) /\
          y IN
          FST
          (ring_carrier r CROSS ring_carrier r,
           (ring_0 r,ring_0 r),
           (ring_1 r,ring_0 r),
           (\(x,y). ring_neg r x,ring_neg r y),
           (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
           (\(x1,y1) (x2,y2).
                ring_add r (ring_mul r x1 x2)
                (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1)))
          ==> SND
              (SND
              (SND
              (SND
              (SND
              (ring_carrier r CROSS ring_carrier r,
               (ring_0 r,ring_0 r),
               (ring_1 r,ring_0 r),
               (\(x,y). ring_neg r x,ring_neg r y),
               (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
               (\(x1,y1) (x2,y2).
                    ring_add r (ring_mul r x1 x2)
                    (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                    ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1)))))))
              x
              y =
              SND
              (SND
              (SND
              (SND
              (SND
              (ring_carrier r CROSS ring_carrier r,
               (ring_0 r,ring_0 r),
               (ring_1 r,ring_0 r),
               (\(x,y). ring_neg r x,ring_neg r y),
               (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
               (\(x1,y1) (x2,y2).
                    ring_add r (ring_mul r x1 x2)
                    (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                    ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1)))))))
              y
              x) /\
     (forall x y z.
          x IN
          FST
          (ring_carrier r CROSS ring_carrier r,
           (ring_0 r,ring_0 r),
           (ring_1 r,ring_0 r),
           (\(x,y). ring_neg r x,ring_neg r y),
           (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
           (\(x1,y1) (x2,y2).
                ring_add r (ring_mul r x1 x2)
                (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1))) /\
          y IN
          FST
          (ring_carrier r CROSS ring_carrier r,
           (ring_0 r,ring_0 r),
           (ring_1 r,ring_0 r),
           (\(x,y). ring_neg r x,ring_neg r y),
           (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
           (\(x1,y1) (x2,y2).
                ring_add r (ring_mul r x1 x2)
                (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1))) /\
          z IN
          FST
          (ring_carrier r CROSS ring_carrier r,
           (ring_0 r,ring_0 r),
           (ring_1 r,ring_0 r),
           (\(x,y). ring_neg r x,ring_neg r y),
           (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
           (\(x1,y1) (x2,y2).
                ring_add r (ring_mul r x1 x2)
                (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1)))
          ==> SND
              (SND
              (SND
              (SND
              (SND
              (ring_carrier r CROSS ring_carrier r,
               (ring_0 r,ring_0 r),
               (ring_1 r,ring_0 r),
               (\(x,y). ring_neg r x,ring_neg r y),
               (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
               (\(x1,y1) (x2,y2).
                    ring_add r (ring_mul r x1 x2)
                    (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                    ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1)))))))
              x
              (SND
               (SND
               (SND
               (SND
               (SND
               (ring_carrier r CROSS ring_carrier r,
                (ring_0 r,ring_0 r),
                (ring_1 r,ring_0 r),
                (\(x,y). ring_neg r x,ring_neg r y),
                (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
                (\(x1,y1) (x2,y2).
                     ring_add r (ring_mul r x1 x2)
                     (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                     ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1)))))))
               y
              z) =
              SND
              (SND
              (SND
              (SND
              (SND
              (ring_carrier r CROSS ring_carrier r,
               (ring_0 r,ring_0 r),
               (ring_1 r,ring_0 r),
               (\(x,y). ring_neg r x,ring_neg r y),
               (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
               (\(x1,y1) (x2,y2).
                    ring_add r (ring_mul r x1 x2)
                    (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                    ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1)))))))
              (SND
               (SND
               (SND
               (SND
               (SND
               (ring_carrier r CROSS ring_carrier r,
                (ring_0 r,ring_0 r),
                (ring_1 r,ring_0 r),
                (\(x,y). ring_neg r x,ring_neg r y),
                (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
                (\(x1,y1) (x2,y2).
                     ring_add r (ring_mul r x1 x2)
                     (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                     ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1)))))))
               x
              y)
              z) /\
     (forall x.
          x IN
          FST
          (ring_carrier r CROSS ring_carrier r,
           (ring_0 r,ring_0 r),
           (ring_1 r,ring_0 r),
           (\(x,y). ring_neg r x,ring_neg r y),
           (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
           (\(x1,y1) (x2,y2).
                ring_add r (ring_mul r x1 x2)
                (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1)))
          ==> SND
              (SND
              (SND
              (SND
              (SND
              (ring_carrier r CROSS ring_carrier r,
               (ring_0 r,ring_0 r),
               (ring_1 r,ring_0 r),
               (\(x,y). ring_neg r x,ring_neg r y),
               (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
               (\(x1,y1) (x2,y2).
                    ring_add r (ring_mul r x1 x2)
                    (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                    ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1)))))))
              (FST
              (SND
              (SND
              (ring_carrier r CROSS ring_carrier r,
               (ring_0 r,ring_0 r),
               (ring_1 r,ring_0 r),
               (\(x,y). ring_neg r x,ring_neg r y),
               (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
               (\(x1,y1) (x2,y2).
                    ring_add r (ring_mul r x1 x2)
                    (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                    ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1))))))
              x =
              x) /\
     (forall x y z.
          x IN
          FST
          (ring_carrier r CROSS ring_carrier r,
           (ring_0 r,ring_0 r),
           (ring_1 r,ring_0 r),
           (\(x,y). ring_neg r x,ring_neg r y),
           (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
           (\(x1,y1) (x2,y2).
                ring_add r (ring_mul r x1 x2)
                (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1))) /\
          y IN
          FST
          (ring_carrier r CROSS ring_carrier r,
           (ring_0 r,ring_0 r),
           (ring_1 r,ring_0 r),
           (\(x,y). ring_neg r x,ring_neg r y),
           (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
           (\(x1,y1) (x2,y2).
                ring_add r (ring_mul r x1 x2)
                (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1))) /\
          z IN
          FST
          (ring_carrier r CROSS ring_carrier r,
           (ring_0 r,ring_0 r),
           (ring_1 r,ring_0 r),
           (\(x,y). ring_neg r x,ring_neg r y),
           (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
           (\(x1,y1) (x2,y2).
                ring_add r (ring_mul r x1 x2)
                (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1)))
          ==> SND
              (SND
              (SND
              (SND
              (SND
              (ring_carrier r CROSS ring_carrier r,
               (ring_0 r,ring_0 r),
               (ring_1 r,ring_0 r),
               (\(x,y). ring_neg r x,ring_neg r y),
               (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
               (\(x1,y1) (x2,y2).
                    ring_add r (ring_mul r x1 x2)
                    (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                    ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1)))))))
              x
              (FST
               (SND
               (SND
               (SND
               (SND
               (ring_carrier r CROSS ring_carrier r,
                (ring_0 r,ring_0 r),
                (ring_1 r,ring_0 r),
                (\(x,y). ring_neg r x,ring_neg r y),
                (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
                (\(x1,y1) (x2,y2).
                     ring_add r (ring_mul r x1 x2)
                     (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                     ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1)))))))
               y
              z) =
              FST
              (SND
              (SND
              (SND
              (SND
              (ring_carrier r CROSS ring_carrier r,
               (ring_0 r,ring_0 r),
               (ring_1 r,ring_0 r),
               (\(x,y). ring_neg r x,ring_neg r y),
               (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
               (\(x1,y1) (x2,y2).
                    ring_add r (ring_mul r x1 x2)
                    (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                    ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1)))))))
              (SND
               (SND
               (SND
               (SND
               (SND
               (ring_carrier r CROSS ring_carrier r,
                (ring_0 r,ring_0 r),
                (ring_1 r,ring_0 r),
                (\(x,y). ring_neg r x,ring_neg r y),
                (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
                (\(x1,y1) (x2,y2).
                     ring_add r (ring_mul r x1 x2)
                     (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                     ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1)))))))
               x
              y)
              (SND
               (SND
               (SND
               (SND
               (SND
               (ring_carrier r CROSS ring_carrier r,
                (ring_0 r,ring_0 r),
                (ring_1 r,ring_0 r),
                (\(x,y). ring_neg r x,ring_neg r y),
                (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
                (\(x1,y1) (x2,y2).
                     ring_add r (ring_mul r x1 x2)
                     (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                     ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1)))))))
               x
              z))
     ==> ring_operations
         (ring
         (ring_carrier r CROSS ring_carrier r,
          (ring_0 r,ring_0 r),
          (ring_1 r,ring_0 r),
          (\(x,y). ring_neg r x,ring_neg r y),
          (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
          (\(x1,y1) (x2,y2).
               ring_add r (ring_mul r x1 x2)
               (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
               ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1)))) =
         ring_carrier r CROSS ring_carrier r,
         (ring_0 r,ring_0 r),
         (ring_1 r,ring_0 r),
         (\(x,y). ring_neg r x,ring_neg r y),
         (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
         (\(x1,y1) (x2,y2).
              ring_add r (ring_mul r x1 x2)
              (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
              ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1)))
    ==> ring_carrier (quadratic_extension r a) =
        ring_carrier r CROSS ring_carrier r /\
        ring_0 (quadratic_extension r a) = ring_0 r,ring_0 r /\
        ring_1 (quadratic_extension r a) = ring_1 r,ring_0 r /\
        ring_neg (quadratic_extension r a) =
        (\(x,y). ring_neg r x,ring_neg r y) /\
        ring_add (quadratic_extension r a) =
        (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2) /\
        ring_mul (quadratic_extension r a) =
        (\(x1,y1) (x2,y2).
             ring_add r (ring_mul r x1 x2)
             (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
             ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1)) [sufficient2] by REWRITE_TAC [GSYM quadratic_extension], sufficient3;
  qed by MP_TAC
    (fst
       (EQ_IMP_RULE
          (ISPEC (rand (rand (snd (strip_forall (concl quadratic_extension)))))
             (CONJUNCT2 ring_tybij)))), sufficient2;
qed by REWRITE_TAC [AND_FORALL_THM], sufficient;
|miz}));;

let RING_HOMOMORPHISM_INTO_QUADRATIC_EXTENSION = Miz3_inline.prove
 (`!(r:A ring) a.
    ring_homomorphism (r,quadratic_extension r a) (\x. (x,ring_0 r))`,
  ("@binding:EC/x25519.ml:200:4:RING_HOMOMORPHISM_INTO_QUADRATIC_EXTENSION:0", {miz|!(r:(A)ring) a. (ring_homomorphism (r,quadratic_extension r a) (\x. x,ring_0 r))
proof
  now [branch]
    let x be A;
    let r be (A)ring;
    assume x IN ring_carrier r [hyp];
    thus x IN ring_carrier r by TRY RING_CARRIER_TAC, hyp;
  end;
  now [branch2]
    let x be A;
    let r be (A)ring;
    assume x IN ring_carrier r [hyp2];
    thus ring_0 r IN ring_carrier r by TRY RING_CARRIER_TAC, hyp2;
  end;
  now [branch3]
    let y x be A;
    let r be (A)ring;
    assume x IN ring_carrier r [hyp3];
    assume y IN ring_carrier r [hyp4];
    thus ring_0 r = ring_add r (ring_0 r) (ring_0 r) by RING_TAC, hyp3, hyp4;
  end;
  now [branch4]
    let x y be A;
    let a be num;
    let r be (A)ring;
    assume x IN ring_carrier r [hyp5];
    assume y IN ring_carrier r [hyp6];
    thus ring_mul r x y =
    ring_add r (ring_mul r x y)
    (ring_mul r (ring_of_num r a) (ring_mul r (ring_0 r) (ring_0 r))) by RING_TAC, hyp5, hyp6;
  end;
  now [branch5]
    let x y be A;
    let r be (A)ring;
    assume x IN ring_carrier r [hyp7];
    assume y IN ring_carrier r [hyp8];
    thus ring_0 r =
    ring_add r (ring_mul r x (ring_0 r)) (ring_mul r y (ring_0 r)) by RING_TAC, hyp7, hyp8;
  end;
  forall r a.
      (forall (x :A).
           (x :A) IN ring_carrier r
           ==> (x :A) IN ring_carrier r /\ ring_0 r IN ring_carrier r) /\
      (forall (x :A) y.
           (x :A) IN ring_carrier r /\ y IN ring_carrier r
           ==> ring_0 r = ring_add r (ring_0 r) (ring_0 r)) /\
      (forall (x :A) y.
           (x :A) IN ring_carrier r /\ y IN ring_carrier r
           ==> ring_mul r (x :A) y =
               ring_add r (ring_mul r (x :A) y)
               (ring_mul r (ring_of_num r a)
               (ring_mul r (ring_0 r) (ring_0 r))) /\
               ring_0 r =
               ring_add r (ring_mul r (x :A) (ring_0 r))
               (ring_mul r y (ring_0 r))) [sufficient2] by REPEAT STRIP_TAC, branch, branch2, branch3, branch4, branch5;
  forall r a.
      IMAGE (\(x :A). (x :A),ring_0 r) (ring_carrier r) SUBSET
      ring_carrier r CROSS ring_carrier r /\
      (forall (x :A) y.
           (x :A) IN ring_carrier r /\ y IN ring_carrier r
           ==> ring_0 r = ring_add r (ring_0 r) (ring_0 r)) /\
      (forall (x :A) y.
           (x :A) IN ring_carrier r /\ y IN ring_carrier r
           ==> ring_mul r (x :A) y =
               ring_add r (ring_mul r (x :A) y)
               (ring_mul r (ring_of_num r a)
               (ring_mul r (ring_0 r) (ring_0 r))) /\
               ring_0 r =
               ring_add r (ring_mul r (x :A) (ring_0 r))
               (ring_mul r y (ring_0 r))) [sufficient] by REWRITE_TAC [SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS], sufficient2;
qed by REWRITE_TAC [RING_HOMOMORPHISM; QUADRATIC_EXTENSION; PAIR_EQ], sufficient;
|miz}));;

let RING_MONOMORPHISM_INTO_QUADRATIC_EXTENSION = Miz3_inline.prove
 (`!(r:A ring) a.
    ring_monomorphism (r,quadratic_extension r a) (\x. (x,ring_0 r))`,
  ("@binding:EC/x25519.ml:207:4:RING_MONOMORPHISM_INTO_QUADRATIC_EXTENSION:0", {miz|!(r:(A)ring) a. (ring_monomorphism (r,quadratic_extension r a) (\x. x,ring_0 r))
proof
  forall (r :(A)ring) a.
      ring_homomorphism ((r :(A)ring),quadratic_extension (r :(A)ring) a)
      (\x. x,ring_0 (r :(A)ring)) /\
      (forall x.
           x IN ring_carrier (r :(A)ring) /\
           x,ring_0 (r :(A)ring) =
           ring_0 (quadratic_extension (r :(A)ring) a)
           ==> x = ring_0 (r :(A)ring)) [sufficient] by (REWRITE_TAC [RING_HOMOMORPHISM_INTO_QUADRATIC_EXTENSION] THEN SIMP_TAC [QUADRATIC_EXTENSION; PAIR_EQ]);
qed by REWRITE_TAC [RING_MONOMORPHISM_ALT], sufficient;
|miz}));;

let RING_OF_NUM_QUADRATIC_EXTENSION = Miz3_inline.prove
 (`!(r:A ring) a n.
        ring_of_num (quadratic_extension r a) n = (ring_of_num r n,ring_0 r)`,
  ("@binding:EC/x25519.ml:214:4:RING_OF_NUM_QUADRATIC_EXTENSION:0", {miz|!(r:(A)ring) a n. (ring_of_num (quadratic_extension r a) n = ring_of_num r n,ring_0 r)
proof
  let r be (A)ring;
  let a be num;
  ring_of_num (quadratic_extension r a) 0 = ring_of_num r 0,ring_0 r [base] by ASM_REWRITE_TAC [ring_of_num; QUADRATIC_EXTENSION];
  now [step]
    let n be num;
    assume ring_of_num (quadratic_extension r a) n = ring_of_num r n,ring_0 r [hyp];
    thus ring_of_num (quadratic_extension r a) (SUC n) =
    ring_of_num r (SUC n),ring_0 r
    proof
      ring_add r (ring_of_num r n) (ring_1 r),
      ring_add r (ring_0 r) (ring_0 r) =
      ring_add r (ring_of_num r n) (ring_1 r),ring_0 r [sufficient] by (REWRITE_TAC [PAIR_EQ] THEN RING_TAC), hyp;
    qed by ASM_REWRITE_TAC [ring_of_num; QUADRATIC_EXTENSION], hyp, sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let RING_OF_INT_QUADRATIC_EXTENSION = Miz3_inline.prove
 (`!(r:A ring) a n.
        ring_of_int (quadratic_extension r a) n = (ring_of_int r n,ring_0 r)`,
  ("@binding:EC/x25519.ml:221:4:RING_OF_INT_QUADRATIC_EXTENSION:0", {miz|!(r:(A)ring) a n. (ring_of_int (quadratic_extension r a) n = ring_of_int r n,ring_0 r)
proof
  forall (r :(A)ring) a.
      (forall n.
           ring_of_num (quadratic_extension (r :(A)ring) a) n =
           ring_of_num (r :(A)ring) n,ring_0 (r :(A)ring)) /\
      (forall n.
           ring_neg (quadratic_extension (r :(A)ring) a)
           (ring_of_num (quadratic_extension (r :(A)ring) a) n) =
           ring_neg (r :(A)ring) (ring_of_num (r :(A)ring) n),
           ring_0 (r :(A)ring)) [sufficient] by REWRITE_TAC [RING_OF_NUM_QUADRATIC_EXTENSION; QUADRATIC_EXTENSION; RING_NEG_0];
qed by REWRITE_TAC [FORALL_INT_CASES; RING_OF_INT_NEG; RING_OF_INT_OF_NUM], sufficient;
|miz}));;

let RING_CHAR_QUADRATIC_EXTENSION = Miz3_inline.prove
 (`!(r:A ring) a. ring_char (quadratic_extension r a) = ring_char r`,
  ("@binding:EC/x25519.ml:228:4:RING_CHAR_QUADRATIC_EXTENSION:0", {miz|!(r:(A)ring) a. (ring_char (quadratic_extension r a) = ring_char r)
proof
  let r be (A)ring;
  let a be num;
  exists f. ring_monomorphism (r,quadratic_extension r a) f [sufficient2] by MESON_TAC [RING_MONOMORPHISM_INTO_QUADRATIC_EXTENSION];
  ring_char r = ring_char (quadratic_extension r a) [sufficient] by MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE, sufficient2;
qed by CONV_TAC SYM_CONV, sufficient;
|miz}));;

let FIELD_QUADRATIC_EXTENSION = Miz3_inline.prove
 (`!(r:A ring) a.
        field r /\
        (!d. d IN ring_carrier r ==> ~(ring_pow r d 2 = ring_of_num r a))
        ==> field(quadratic_extension r a)`,
  ("@binding:EC/x25519.ml:234:4:FIELD_QUADRATIC_EXTENSION:0", {miz|!(r:(A)ring) (a:num).
    (field:(A)ring->bool) (r:(A)ring) /\
    (!(d:A).
         (d:A) IN (ring_carrier:(A)ring->A->bool) (r:(A)ring)
         ==> ~((ring_pow:(A)ring->A->num->A) (r:(A)ring) (d:A) 2 =
               (ring_of_num:(A)ring->num->A) (r:(A)ring) (a:num)))
    ==> (field:(A#A)ring->bool)
        ((quadratic_extension:(A)ring->num->(A#A)ring) (r:(A)ring)
        (a:num)) [1]
proof
  !(r:(A)ring) (a:num).
      (!(d:A).
           (d:A) IN (ring_carrier:(A)ring->A->bool) (r:(A)ring)
           ==> ~((ring_pow:(A)ring->A->num->A) (r:(A)ring) (d:A) 2 =
                 (ring_of_num:(A)ring->num->A) (r:(A)ring) (a:num)))
      ==> (field:(A)ring->bool) (r:(A)ring)
      ==> (field:(A#A)ring->bool)
          ((quadratic_extension:(A)ring->num->(A#A)ring) (r:(A)ring)
          (a:num)) [2]
  proof
    let r be (A)ring;
    let a be num;
    assume !(d:A).
               (d:A) IN (ring_carrier:(A)ring->A->bool) (r:(A)ring)
               ==> ~((ring_pow:(A)ring->A->num->A) (r:(A)ring) (d:A) 2 =
                     (ring_of_num:(A)ring->num->A) (r:(A)ring) (a:num)) [3];
    assume (field:(A)ring->bool) (r:(A)ring) [4];
    !(x:A) (y:A).
    ((x:A) IN (ring_carrier:(A)ring->A->bool) (r:(A)ring) /\
    (y:A) IN (ring_carrier:(A)ring->A->bool) (r:(A)ring)) /\
    ~((x:A) = (ring_0:(A)ring->A) (r:(A)ring) /\
    (y:A) = (ring_0:(A)ring->A) (r:(A)ring))
    ==> (?(p1':A) (p2':A).
       ((p1':A) IN (ring_carrier:(A)ring->A->bool) (r:(A)ring) /\
        (p2':A) IN (ring_carrier:(A)ring->A->bool) (r:(A)ring)) /\
       (ring_add:(A)ring->A->A->A) (r:(A)ring)
       ((ring_mul:(A)ring->A->A->A) (r:(A)ring) (x:A) (p1':A))
       ((ring_mul:(A)ring->A->A->A) (r:(A)ring)
        ((ring_of_num:(A)ring->num->A) (r:(A)ring) (a:num))
       ((ring_mul:(A)ring->A->A->A) (r:(A)ring) (y:A) (p2':A))) =
       (ring_1:(A)ring->A) (r:(A)ring) /\
       (ring_add:(A)ring->A->A->A) (r:(A)ring)
       ((ring_mul:(A)ring->A->A->A) (r:(A)ring) (x:A) (p2':A))
       ((ring_mul:(A)ring->A->A->A) (r:(A)ring) (p1':A) (y:A)) =
       (ring_0:(A)ring->A) (r:(A)ring)) [5]
    proof
      let x y be A;
      ~((x:A) = (ring_0:(A)ring->A) (r:(A)ring) /\
        (y:A) = (ring_0:(A)ring->A) (r:(A)ring))
      ==> (y:A) IN (ring_carrier:(A)ring->A->bool) (r:(A)ring)
      ==> (x:A) IN (ring_carrier:(A)ring->A->bool) (r:(A)ring)
      ==> (?(p1':A) (p2':A).
               ((p1':A) IN (ring_carrier:(A)ring->A->bool) (r:(A)ring) /\
                (p2':A) IN (ring_carrier:(A)ring->A->bool) (r:(A)ring)) /\
               (ring_add:(A)ring->A->A->A) (r:(A)ring)
               ((ring_mul:(A)ring->A->A->A) (r:(A)ring) (x:A) (p1':A))
               ((ring_mul:(A)ring->A->A->A) (r:(A)ring)
                ((ring_of_num:(A)ring->num->A) (r:(A)ring) (a:num))
               ((ring_mul:(A)ring->A->A->A) (r:(A)ring) (y:A) (p2':A))) =
               (ring_1:(A)ring->A) (r:(A)ring) /\
               (ring_add:(A)ring->A->A->A) (r:(A)ring)
               ((ring_mul:(A)ring->A->A->A) (r:(A)ring) (x:A) (p2':A))
               ((ring_mul:(A)ring->A->A->A) (r:(A)ring) (p1':A) (y:A)) =
               (ring_0:(A)ring->A) (r:(A)ring)) [6]
      proof
        assume ~((x:A) = (ring_0:(A)ring->A) (r:(A)ring) /\
                 (y:A) = (ring_0:(A)ring->A) (r:(A)ring)) [7];
        assume (y:A) IN (ring_carrier:(A)ring->A->bool) (r:(A)ring) [8];
        assume (x:A) IN (ring_carrier:(A)ring->A->bool) (r:(A)ring) [9];
        !(d:A).
            (ring_sub:(A)ring->A->A->A) (r:(A)ring)
            ((ring_pow:(A)ring->A->num->A) (r:(A)ring) (x:A) 2)
            ((ring_mul:(A)ring->A->A->A) (r:(A)ring)
             ((ring_of_num:(A)ring->num->A) (r:(A)ring) (a:num))
            ((ring_pow:(A)ring->A->num->A) (r:(A)ring) (y:A) 2)) =
            (d:A)
            ==> (?(p1':A) (p2':A).
                     ((p1':A) IN
                      (ring_carrier:(A)ring->A->bool) (r:(A)ring) /\
                      (p2':A) IN
                      (ring_carrier:(A)ring->A->bool) (r:(A)ring)) /\
                     (ring_add:(A)ring->A->A->A) (r:(A)ring)
                     ((ring_mul:(A)ring->A->A->A) (r:(A)ring) (x:A)
                     (p1':A))
                     ((ring_mul:(A)ring->A->A->A) (r:(A)ring)
                      ((ring_of_num:(A)ring->num->A) (r:(A)ring)
                      (a:num))
                     ((ring_mul:(A)ring->A->A->A) (r:(A)ring) (y:A)
                     (p2':A))) =
                     (ring_1:(A)ring->A) (r:(A)ring) /\
                     (ring_add:(A)ring->A->A->A) (r:(A)ring)
                     ((ring_mul:(A)ring->A->A->A) (r:(A)ring) (x:A)
                     (p2':A))
                     ((ring_mul:(A)ring->A->A->A) (r:(A)ring) (p1':A)
                     (y:A)) =
                     (ring_0:(A)ring->A) (r:(A)ring)) [10]
        proof
          let d be A;
          assume (ring_sub:(A)ring->A->A->A) (r:(A)ring)
                 ((ring_pow:(A)ring->A->num->A) (r:(A)ring) (x:A) 2)
                 ((ring_mul:(A)ring->A->A->A) (r:(A)ring)
                  ((ring_of_num:(A)ring->num->A) (r:(A)ring) (a:num))
                 ((ring_pow:(A)ring->A->num->A) (r:(A)ring) (y:A) 2)) =
                 (d:A) [11];
          ~((ring_pow:(A)ring->A->num->A) (r:(A)ring)
            ((ring_div:(A)ring->A->A->A) (r:(A)ring) (x:A) (y:A))
            2 =
            (ring_of_num:(A)ring->num->A) (r:(A)ring) (a:num))
          ==> ~((ring_sub:(A)ring->A->A->A) (r:(A)ring)
                ((ring_pow:(A)ring->A->num->A) (r:(A)ring) (x:A) 2)
                ((ring_mul:(A)ring->A->A->A) (r:(A)ring)
                 ((ring_of_num:(A)ring->num->A) (r:(A)ring) (a:num))
                ((ring_pow:(A)ring->A->num->A) (r:(A)ring) (y:A) 2)) =
                (ring_0:(A)ring->A) (r:(A)ring)) [12]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (FIELD_TAC),4,9,8,7;
          ~((ring_pow:(A)ring->A->num->A) (r:(A)ring)
            ((ring_div:(A)ring->A->A->A) (r:(A)ring) (x:A) (y:A))
            2 =
            (ring_of_num:(A)ring->num->A) (r:(A)ring) (a:num))
          ==> ~((d:A) = (ring_0:(A)ring->A) (r:(A)ring)) [13]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (POP_ASSUM ((o) SUBST_ALL_TAC SYM)),4,9,8,7,11,12;
          ((ring_div:(A)ring->A->A->A) (r:(A)ring) (x:A) (y:A) IN
           (ring_carrier:(A)ring->A->bool) (r:(A)ring)
           ==> ~((ring_pow:(A)ring->A->num->A) (r:(A)ring)
                 ((ring_div:(A)ring->A->A->A) (r:(A)ring) (x:A) (y:A))
                 2 =
                 (ring_of_num:(A)ring->num->A) (r:(A)ring) (a:num)))
          ==> ~((d:A) = (ring_0:(A)ring->A) (r:(A)ring)) [14]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [RING_DIV]),4,9,8,7,11,13;
          ~((d:A) = (ring_0:(A)ring->A) (r:(A)ring)) [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "ring_div r x y:A")))),4,3,9,8,7,11,14;
          ~((d:A) = (ring_0:(A)ring->A) (r:(A)ring))
          ==> (?(p1':A) (p2':A).
                   ((p1':A) IN
                    (ring_carrier:(A)ring->A->bool) (r:(A)ring) /\
                    (p2':A) IN
                    (ring_carrier:(A)ring->A->bool) (r:(A)ring)) /\
                   (ring_add:(A)ring->A->A->A) (r:(A)ring)
                   ((ring_mul:(A)ring->A->A->A) (r:(A)ring) (x:A)
                   (p1':A))
                   ((ring_mul:(A)ring->A->A->A) (r:(A)ring)
                    ((ring_of_num:(A)ring->num->A) (r:(A)ring) (a:num))
                   ((ring_mul:(A)ring->A->A->A) (r:(A)ring) (y:A)
                   (p2':A))) =
                   (ring_1:(A)ring->A) (r:(A)ring) /\
                   (ring_add:(A)ring->A->A->A) (r:(A)ring)
                   ((ring_mul:(A)ring->A->A->A) (r:(A)ring) (x:A)
                   (p2':A))
                   ((ring_mul:(A)ring->A->A->A) (r:(A)ring) (p1':A)
                   (y:A)) =
                   (ring_0:(A)ring->A) (r:(A)ring)) [16]
          proof
            assume ~((d:A) = (ring_0:(A)ring->A) (r:(A)ring)) [17];
            ~((ring_sub:(A)ring->A->A->A) (r:(A)ring)
              ((ring_pow:(A)ring->A->num->A) (r:(A)ring) (x:A) 2)
              ((ring_mul:(A)ring->A->A->A) (r:(A)ring)
               ((ring_of_num:(A)ring->num->A) (r:(A)ring) (a:num))
              ((ring_pow:(A)ring->A->num->A) (r:(A)ring) (y:A) 2)) =
              (ring_0:(A)ring->A) (r:(A)ring))
            ==> ((ring_div:(A)ring->A->A->A) (r:(A)ring) (x:A)
                 ((ring_sub:(A)ring->A->A->A) (r:(A)ring)
                  ((ring_pow:(A)ring->A->num->A) (r:(A)ring) (x:A) 2)
                 ((ring_mul:(A)ring->A->A->A) (r:(A)ring)
                  ((ring_of_num:(A)ring->num->A) (r:(A)ring) (a:num))
                 ((ring_pow:(A)ring->A->num->A) (r:(A)ring) (y:A) 2))) IN
                 (ring_carrier:(A)ring->A->bool) (r:(A)ring) /\
                 (ring_div:(A)ring->A->A->A) (r:(A)ring)
                 ((ring_neg:(A)ring->A->A) (r:(A)ring) (y:A))
                 ((ring_sub:(A)ring->A->A->A) (r:(A)ring)
                  ((ring_pow:(A)ring->A->num->A) (r:(A)ring) (x:A) 2)
                 ((ring_mul:(A)ring->A->A->A) (r:(A)ring)
                  ((ring_of_num:(A)ring->num->A) (r:(A)ring) (a:num))
                 ((ring_pow:(A)ring->A->num->A) (r:(A)ring) (y:A) 2))) IN
                 (ring_carrier:(A)ring->A->bool) (r:(A)ring)) /\
                (ring_add:(A)ring->A->A->A) (r:(A)ring)
                ((ring_mul:(A)ring->A->A->A) (r:(A)ring) (x:A)
                ((ring_div:(A)ring->A->A->A) (r:(A)ring) (x:A)
                ((ring_sub:(A)ring->A->A->A) (r:(A)ring)
                 ((ring_pow:(A)ring->A->num->A) (r:(A)ring) (x:A) 2)
                ((ring_mul:(A)ring->A->A->A) (r:(A)ring)
                 ((ring_of_num:(A)ring->num->A) (r:(A)ring) (a:num))
                ((ring_pow:(A)ring->A->num->A) (r:(A)ring) (y:A) 2)))))
                ((ring_mul:(A)ring->A->A->A) (r:(A)ring)
                 ((ring_of_num:(A)ring->num->A) (r:(A)ring) (a:num))
                ((ring_mul:(A)ring->A->A->A) (r:(A)ring) (y:A)
                ((ring_div:(A)ring->A->A->A) (r:(A)ring)
                 ((ring_neg:(A)ring->A->A) (r:(A)ring) (y:A))
                ((ring_sub:(A)ring->A->A->A) (r:(A)ring)
                 ((ring_pow:(A)ring->A->num->A) (r:(A)ring) (x:A) 2)
                ((ring_mul:(A)ring->A->A->A) (r:(A)ring)
                 ((ring_of_num:(A)ring->num->A) (r:(A)ring) (a:num))
                ((ring_pow:(A)ring->A->num->A) (r:(A)ring) (y:A) 2)))))) =
                (ring_1:(A)ring->A) (r:(A)ring) /\
                (ring_add:(A)ring->A->A->A) (r:(A)ring)
                ((ring_mul:(A)ring->A->A->A) (r:(A)ring) (x:A)
                ((ring_div:(A)ring->A->A->A) (r:(A)ring)
                 ((ring_neg:(A)ring->A->A) (r:(A)ring) (y:A))
                ((ring_sub:(A)ring->A->A->A) (r:(A)ring)
                 ((ring_pow:(A)ring->A->num->A) (r:(A)ring) (x:A) 2)
                ((ring_mul:(A)ring->A->A->A) (r:(A)ring)
                 ((ring_of_num:(A)ring->num->A) (r:(A)ring) (a:num))
                ((ring_pow:(A)ring->A->num->A) (r:(A)ring) (y:A) 2)))))
                ((ring_mul:(A)ring->A->A->A) (r:(A)ring)
                 ((ring_div:(A)ring->A->A->A) (r:(A)ring) (x:A)
                 ((ring_sub:(A)ring->A->A->A) (r:(A)ring)
                  ((ring_pow:(A)ring->A->num->A) (r:(A)ring) (x:A) 2)
                 ((ring_mul:(A)ring->A->A->A) (r:(A)ring)
                  ((ring_of_num:(A)ring->num->A) (r:(A)ring) (a:num))
                 ((ring_pow:(A)ring->A->num->A) (r:(A)ring) (y:A) 2))))
                (y:A)) =
                (ring_0:(A)ring->A) (r:(A)ring) [18]
            proof
              assume ~((ring_sub:(A)ring->A->A->A) (r:(A)ring)
                       ((ring_pow:(A)ring->A->num->A) (r:(A)ring) (x:A)
                       2)
                       ((ring_mul:(A)ring->A->A->A) (r:(A)ring)
                        ((ring_of_num:(A)ring->num->A) (r:(A)ring)
                        (a:num))
                       ((ring_pow:(A)ring->A->num->A) (r:(A)ring) (y:A)
                       2)) =
                       (ring_0:(A)ring->A) (r:(A)ring)) [19];
              (ring_div:(A)ring->A->A->A) (r:(A)ring) (x:A)
              ((ring_sub:(A)ring->A->A->A) (r:(A)ring)
               ((ring_pow:(A)ring->A->num->A) (r:(A)ring) (x:A) 2)
              ((ring_mul:(A)ring->A->A->A) (r:(A)ring)
               ((ring_of_num:(A)ring->num->A) (r:(A)ring) (a:num))
              ((ring_pow:(A)ring->A->num->A) (r:(A)ring) (y:A) 2))) IN
              (ring_carrier:(A)ring->A->bool) (r:(A)ring) [20]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (TRY RING_CARRIER_TAC),4,3,9,8,7,19;
              (ring_div:(A)ring->A->A->A) (r:(A)ring)
              ((ring_neg:(A)ring->A->A) (r:(A)ring) (y:A))
              ((ring_sub:(A)ring->A->A->A) (r:(A)ring)
               ((ring_pow:(A)ring->A->num->A) (r:(A)ring) (x:A) 2)
              ((ring_mul:(A)ring->A->A->A) (r:(A)ring)
               ((ring_of_num:(A)ring->num->A) (r:(A)ring) (a:num))
              ((ring_pow:(A)ring->A->num->A) (r:(A)ring) (y:A) 2))) IN
              (ring_carrier:(A)ring->A->bool) (r:(A)ring) [21]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (TRY RING_CARRIER_TAC),4,3,9,8,7,19;
              (ring_add:(A)ring->A->A->A) (r:(A)ring)
              ((ring_mul:(A)ring->A->A->A) (r:(A)ring) (x:A)
              ((ring_div:(A)ring->A->A->A) (r:(A)ring) (x:A)
              ((ring_sub:(A)ring->A->A->A) (r:(A)ring)
               ((ring_pow:(A)ring->A->num->A) (r:(A)ring) (x:A) 2)
              ((ring_mul:(A)ring->A->A->A) (r:(A)ring)
               ((ring_of_num:(A)ring->num->A) (r:(A)ring) (a:num))
              ((ring_pow:(A)ring->A->num->A) (r:(A)ring) (y:A) 2)))))
              ((ring_mul:(A)ring->A->A->A) (r:(A)ring)
               ((ring_of_num:(A)ring->num->A) (r:(A)ring) (a:num))
              ((ring_mul:(A)ring->A->A->A) (r:(A)ring) (y:A)
              ((ring_div:(A)ring->A->A->A) (r:(A)ring)
               ((ring_neg:(A)ring->A->A) (r:(A)ring) (y:A))
              ((ring_sub:(A)ring->A->A->A) (r:(A)ring)
               ((ring_pow:(A)ring->A->num->A) (r:(A)ring) (x:A) 2)
              ((ring_mul:(A)ring->A->A->A) (r:(A)ring)
               ((ring_of_num:(A)ring->num->A) (r:(A)ring) (a:num))
              ((ring_pow:(A)ring->A->num->A) (r:(A)ring) (y:A) 2)))))) =
              (ring_1:(A)ring->A) (r:(A)ring) [22]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (FIELD_TAC),4,9,8,7,19;
              (ring_add:(A)ring->A->A->A) (r:(A)ring)
              ((ring_mul:(A)ring->A->A->A) (r:(A)ring) (x:A)
              ((ring_div:(A)ring->A->A->A) (r:(A)ring)
               ((ring_neg:(A)ring->A->A) (r:(A)ring) (y:A))
              ((ring_sub:(A)ring->A->A->A) (r:(A)ring)
               ((ring_pow:(A)ring->A->num->A) (r:(A)ring) (x:A) 2)
              ((ring_mul:(A)ring->A->A->A) (r:(A)ring)
               ((ring_of_num:(A)ring->num->A) (r:(A)ring) (a:num))
              ((ring_pow:(A)ring->A->num->A) (r:(A)ring) (y:A) 2)))))
              ((ring_mul:(A)ring->A->A->A) (r:(A)ring)
               ((ring_div:(A)ring->A->A->A) (r:(A)ring) (x:A)
               ((ring_sub:(A)ring->A->A->A) (r:(A)ring)
                ((ring_pow:(A)ring->A->num->A) (r:(A)ring) (x:A) 2)
               ((ring_mul:(A)ring->A->A->A) (r:(A)ring)
                ((ring_of_num:(A)ring->num->A) (r:(A)ring) (a:num))
               ((ring_pow:(A)ring->A->num->A) (r:(A)ring) (y:A) 2))))
              (y:A)) =
              (ring_0:(A)ring->A) (r:(A)ring) [23]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (FIELD_TAC),4,9,8,7,19;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 4 (REPEAT CONJ_TAC),4,3,9,8,7,19,20,21,22,23;
            ((ring_div:(A)ring->A->A->A) (r:(A)ring) (x:A) (d:A) IN
             (ring_carrier:(A)ring->A->bool) (r:(A)ring) /\
             (ring_div:(A)ring->A->A->A) (r:(A)ring)
             ((ring_neg:(A)ring->A->A) (r:(A)ring) (y:A))
             (d:A) IN
             (ring_carrier:(A)ring->A->bool) (r:(A)ring)) /\
            (ring_add:(A)ring->A->A->A) (r:(A)ring)
            ((ring_mul:(A)ring->A->A->A) (r:(A)ring) (x:A)
            ((ring_div:(A)ring->A->A->A) (r:(A)ring) (x:A) (d:A)))
            ((ring_mul:(A)ring->A->A->A) (r:(A)ring)
             ((ring_of_num:(A)ring->num->A) (r:(A)ring) (a:num))
            ((ring_mul:(A)ring->A->A->A) (r:(A)ring) (y:A)
            ((ring_div:(A)ring->A->A->A) (r:(A)ring)
             ((ring_neg:(A)ring->A->A) (r:(A)ring) (y:A))
            (d:A)))) =
            (ring_1:(A)ring->A) (r:(A)ring) /\
            (ring_add:(A)ring->A->A->A) (r:(A)ring)
            ((ring_mul:(A)ring->A->A->A) (r:(A)ring) (x:A)
            ((ring_div:(A)ring->A->A->A) (r:(A)ring)
             ((ring_neg:(A)ring->A->A) (r:(A)ring) (y:A))
            (d:A)))
            ((ring_mul:(A)ring->A->A->A) (r:(A)ring)
             ((ring_div:(A)ring->A->A->A) (r:(A)ring) (x:A) (d:A))
            (y:A)) =
            (ring_0:(A)ring->A) (r:(A)ring) [24]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) SUBST_ALL_TAC SYM)),4,3,9,8,7,11,17,18;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "ring_div r x d:A"; parse_term "ring_div r (ring_neg r y) d:A"]),4,3,9,8,7,11,17,24;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(d:A = ring_0 r)") ASSUME_TAC),4,3,9,8,7,11,15,16;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ABBREV_TAC
  (parse_term
     "d:A = ring_sub r (ring_pow r x 2)\n                               (ring_mul r (ring_of_num r a)\n                                           (ring_pow r y 2))")),4,3,9,8,7,10;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),4,3,6;
    !(p1:A) (p2:A).
    ((p1:A) IN (ring_carrier:(A)ring->A->bool) (r:(A)ring) /\
    (p2:A) IN (ring_carrier:(A)ring->A->bool) (r:(A)ring)) /\
    ~((p1:A) = (ring_0:(A)ring->A) (r:(A)ring) /\
    (p2:A) = (ring_0:(A)ring->A) (r:(A)ring))
    ==> (?(p1':A) (p2':A).
       ((p1':A) IN (ring_carrier:(A)ring->A->bool) (r:(A)ring) /\
        (p2':A) IN (ring_carrier:(A)ring->A->bool) (r:(A)ring)) /\
       (ring_add:(A)ring->A->A->A) (r:(A)ring)
       ((ring_mul:(A)ring->A->A->A) (r:(A)ring) (p1:A) (p1':A))
       ((ring_mul:(A)ring->A->A->A) (r:(A)ring)
        ((ring_of_num:(A)ring->num->A) (r:(A)ring) (a:num))
       ((ring_mul:(A)ring->A->A->A) (r:(A)ring) (p2:A) (p2':A))) =
       (ring_1:(A)ring->A) (r:(A)ring) /\
       (ring_add:(A)ring->A->A->A) (r:(A)ring)
       ((ring_mul:(A)ring->A->A->A) (r:(A)ring) (p1:A) (p2':A))
       ((ring_mul:(A)ring->A->A->A) (r:(A)ring) (p1':A) (p2:A)) =
       (ring_0:(A)ring->A) (r:(A)ring)) [25]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "x:A"; parse_term "y:A"]),4,3,5;
    ~((ring_1:(A)ring->A) (r:(A)ring) = (ring_0:(A)ring->A) (r:(A)ring)) /\
    (!(p1:A) (p2:A).
    ((p1:A) IN (ring_carrier:(A)ring->A->bool) (r:(A)ring) /\
    (p2:A) IN (ring_carrier:(A)ring->A->bool) (r:(A)ring)) /\
    ~((p1:A) = (ring_0:(A)ring->A) (r:(A)ring) /\
    (p2:A) = (ring_0:(A)ring->A) (r:(A)ring))
    ==> (?(p1':A) (p2':A).
        ((p1':A) IN (ring_carrier:(A)ring->A->bool) (r:(A)ring) /\
         (p2':A) IN (ring_carrier:(A)ring->A->bool) (r:(A)ring)) /\
        (ring_add:(A)ring->A->A->A) (r:(A)ring)
        ((ring_mul:(A)ring->A->A->A) (r:(A)ring) (p1:A) (p1':A))
        ((ring_mul:(A)ring->A->A->A) (r:(A)ring)
         ((ring_of_num:(A)ring->num->A) (r:(A)ring) (a:num))
        ((ring_mul:(A)ring->A->A->A) (r:(A)ring) (p2:A) (p2':A))) =
        (ring_1:(A)ring->A) (r:(A)ring) /\
        (ring_add:(A)ring->A->A->A) (r:(A)ring)
        ((ring_mul:(A)ring->A->A->A) (r:(A)ring) (p1:A) (p2':A))
        ((ring_mul:(A)ring->A->A->A) (r:(A)ring) (p1':A) (p2:A)) =
        (ring_0:(A)ring->A) (r:(A)ring))) [26]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [FIELD_NONTRIVIAL]),4,3,25;
    ~((ring_1:(A)ring->A) (r:(A)ring),(ring_0:(A)ring->A) (r:(A)ring) =
    (ring_0:(A)ring->A) (r:(A)ring),(ring_0:(A)ring->A) (r:(A)ring)) /\
    (!(x:A#A).
    (x:A#A) IN
    (ring_carrier:(A)ring->A->bool) (r:(A)ring) CROSS
    (ring_carrier:(A)ring->A->bool) (r:(A)ring) /\
    ~((x:A#A) =
    (ring_0:(A)ring->A) (r:(A)ring),(ring_0:(A)ring->A) (r:(A)ring))
    ==> (?(y:A#A).
        (y:A#A) IN
        (ring_carrier:(A)ring->A->bool) (r:(A)ring) CROSS
        (ring_carrier:(A)ring->A->bool) (r:(A)ring) /\
        (\((x1:A),(y1:A)) ((x2:A),(y2:A)).
             (ring_add:(A)ring->A->A->A) (r:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (r:(A)ring) (x1:A) (x2:A))
             ((ring_mul:(A)ring->A->A->A) (r:(A)ring)
              ((ring_of_num:(A)ring->num->A) (r:(A)ring) (a:num))
             ((ring_mul:(A)ring->A->A->A) (r:(A)ring) (y1:A) (y2:A))),
             (ring_add:(A)ring->A->A->A) (r:(A)ring)
             ((ring_mul:(A)ring->A->A->A) (r:(A)ring) (x1:A) (y2:A))
             ((ring_mul:(A)ring->A->A->A) (r:(A)ring) (x2:A) (y1:A)))
        (x:A#A)
        (y:A#A) =
        (ring_1:(A)ring->A) (r:(A)ring),(ring_0:(A)ring->A) (r:(A)ring))) [27]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [FORALL_PAIR_THM; EXISTS_PAIR_THM; IN_CROSS; PAIR_EQ]),4,3,26;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [field; QUADRATIC_EXTENSION]),4,3,27;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let sqintmod_field = new_definition
 `sqintmod_field = quadratic_extension (integer_mod_ring p_25519) 2`;;

let FIELD_SQINTMOD_FIELD = Miz3_inline.prove
 (`field sqintmod_field`,
  ("@binding:EC/x25519.ml:259:4:FIELD_SQINTMOD_FIELD:0", {miz|(field:(int#int)ring->bool) (sqintmod_field:(int#int)ring) [1]
proof
  ~(57896044618658097711785492504343953926634992332820282019728792003956564819948 =
    1 MOD
    57896044618658097711785492504343953926634992332820282019728792003956564819949) [2]
    by CONV_TAC NUM_REDUCE_CONV;
  ~(2 EXP
    28948022309329048855892746252171976963317496166410141009864396001978282409974 MOD
    57896044618658097711785492504343953926634992332820282019728792003956564819949 =
    1 MOD
    57896044618658097711785492504343953926634992332820282019728792003956564819949) [3]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (ONCE_DEPTH_CONV EXP_MOD_CONV)),2;
  ~((F:bool) \/
    (2 EXP
     28948022309329048855892746252171976963317496166410141009864396001978282409974 ==
     1)
    ((num_mod:num->num->num->bool)
    57896044618658097711785492504343953926634992332820282019728792003956564819949)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [CONG]),3;
  ~((num_divides:num->num->bool)
    57896044618658097711785492504343953926634992332820282019728792003956564819949
    2 \/
    (2 EXP
     ((57896044618658097711785492504343953926634992332820282019728792003956564819949 -
       1) DIV
      2) ==
     1)
    ((num_mod:num->num->num->bool)
    57896044618658097711785492504343953926634992332820282019728792003956564819949)) [5]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC
  (DEPTH_CONV (orelsec_ (orelsec_ NUM_SUB_CONV NUM_DIV_CONV) DIVIDES_CONV))),4;
  (num_divides:num->num->bool) (p_25519:num) (2 MOD (p_25519:num)) \/
  ((2 MOD (p_25519:num)) EXP (((p_25519:num) - 1) DIV 2) == 1)
  ((num_mod:num->num->num->bool) (p_25519:num))
  ==> (F:bool) [6]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [p_25519; MOD_LT; ARITH_LE; ARITH_LT]),5;
  ~(((p_25519:num) = 0 \/ 2 MOD (p_25519:num) < (p_25519:num)) /\
    ((num_divides:num->num->bool) (p_25519:num) (2 MOD (p_25519:num)) \/
     ((2 MOD (p_25519:num)) EXP (((p_25519:num) - 1) DIV 2) == 1)
     ((num_mod:num->num->num->bool) (p_25519:num)))) [7]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC CONJUNCT2)),6;
  (field:(int)ring->bool)
  ((integer_mod_ring:num->(int)ring) (p_25519:num)) /\
  ~(((p_25519:num) = 0 \/ 2 MOD (p_25519:num) < (p_25519:num)) /\
    (?(d:num).
         ((d:num) EXP 2 == 2 MOD (p_25519:num))
         ((num_mod:num->num->num->bool) (p_25519:num)))) [8]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [FIELD_INTEGER_MOD_RING; PRIME_P25519; EULER_CRITERION]),7;
  (field:(int)ring->bool)
  ((integer_mod_ring:num->(int)ring) (p_25519:num)) /\
  ~(?(d:int).
        (d:int) IN
        (ring_carrier:(int)ring->int->bool)
        ((integer_mod_ring:num->(int)ring) (p_25519:num)) /\
        (ring_pow:(int)ring->int->num->int)
        ((integer_mod_ring:num->(int)ring) (p_25519:num))
        (d:int)
        2 =
        (int_of_num:num->int)2 rem (int_of_num:num->int)(p_25519:num)) [9]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_OF_NUM_REM; INTEGER_MOD_RING_ROOT_EXISTS]),8;
  (field:(int)ring->bool)
  ((integer_mod_ring:num->(int)ring) (p_25519:num)) /\
  ~(?(d:int).
        (d:int) IN
        (ring_carrier:(int)ring->int->bool)
        ((integer_mod_ring:num->(int)ring) (p_25519:num)) /\
        (ring_pow:(int)ring->int->num->int)
        ((integer_mod_ring:num->(int)ring) (p_25519:num))
        (d:int)
        2 =
        (ring_of_num:(int)ring->num->int)
        ((integer_mod_ring:num->(int)ring) (p_25519:num))
        2) [10]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [el 9 (CONJUNCTS INTEGER_MOD_RING_CLAUSES)]),9;
  (field:(int)ring->bool)
  ((integer_mod_ring:num->(int)ring) (p_25519:num)) /\
  (!(d:int).
       (d:int) IN
       (ring_carrier:(int)ring->int->bool)
       ((integer_mod_ring:num->(int)ring) (p_25519:num))
       ==> ~((ring_pow:(int)ring->int->num->int)
             ((integer_mod_ring:num->(int)ring) (p_25519:num))
             (d:int)
             2 =
             (ring_of_num:(int)ring->num->int)
             ((integer_mod_ring:num->(int)ring) (p_25519:num))
             2)) [11] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [TAUT (parse_term "p ==> ~q <=> ~(p /\\ q)"); GSYM NOT_EXISTS_THM]),10;
  (field:(int#int)ring->bool)
  ((quadratic_extension:(int)ring->num->(int#int)ring)
   ((integer_mod_ring:num->(int)ring) (p_25519:num))
  2) [12]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FIELD_QUADRATIC_EXTENSION),11;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [sqintmod_field]),12;
|miz}));;

let RING_CHAR_SQINTMOD_FIELD = Miz3_inline.prove
 (`ring_char sqintmod_field = p_25519`,
  ("@binding:EC/x25519.ml:274:4:RING_CHAR_SQINTMOD_FIELD:0", {miz|ring_char sqintmod_field = p_25519 by REWRITE_TAC [sqintmod_field; RING_CHAR_QUADRATIC_EXTENSION; INTEGER_MOD_RING_CHAR];
|miz}));;

let SQUARE_ROOTS_SQINTMOD_FIELD = Miz3_inline.prove
 (`!n. ?x. x IN ring_carrier sqintmod_field /\
           ring_pow sqintmod_field x 2 = ring_of_num sqintmod_field n`,
  ("@binding:EC/x25519.ml:279:4:SQUARE_ROOTS_SQINTMOD_FIELD:0", {miz|!n. (exists x.
    x IN ring_carrier sqintmod_field /\
    ring_pow sqintmod_field x 2 = ring_of_num sqintmod_field n)
proof
  let n be num;
  exists p p1 p2.
      ((&p_25519 = (&0 :int) \/
        (&0 :int) <= &p1 rem p /\ &p1 rem p < &p_25519) /\
       (&p_25519 = (&0 :int) \/
        (&0 :int) <= &p2 rem p /\ &p2 rem p < &p_25519)) /\
      ((&p1 rem p * &p1 rem p) rem &p_25519 +
       (&2 rem &p_25519 * (&p2 rem p * &p2 rem p) rem &p_25519) rem
       &p_25519) rem
      &p_25519,
      ((&p1 rem p * &p2 rem p) rem &p_25519 +
       (&p1 rem p * &p2 rem p) rem &p_25519) rem
      &p_25519 =
      &n rem &p_25519,(&0 :int) [sufficient7]
  proof
    take (&p_25519 :int);
    now [first]
      let m be num;
      assume (m EXP 2 == n) (mod p_25519) [hyp];
      thus exists p1 p2.
          (p1 * p1 + 2 * p2 * p2) MOD p_25519 = n MOD p_25519 /\
          (p1 * p2 + p1 * p2) MOD p_25519 = 0
      proof
        (m * m + 2 * 0 * 0) MOD p_25519 = n MOD p_25519 /\
        (m * 0 + m * 0) MOD p_25519 = 0 [sufficient14] by (REWRITE_TAC [ADD_CLAUSES; MULT_CLAUSES; MOD_0] THEN ASM_REWRITE_TAC [GSYM EXP_2; GSYM CONG]), hyp;
      qed by MAP_EVERY EXISTS_TAC [`m:num`; `0`], hyp, sufficient14;
    end;
    now [second]
      let m be num;
      assume (m EXP 2 == 2 * n) (mod p_25519) [hyp2];
      thus exists p1 p2.
          (p1 * p1 + 2 * p2 * p2) MOD p_25519 = n MOD p_25519 /\
          (p1 * p2 + p1 * p2) MOD p_25519 = 0
      proof
        coprime (p_25519,2) [sufficient19] by (REWRITE_TAC [p_25519] THEN CONV_TAC COPRIME_CONV), hyp2;
        (m EXP 2 == 2 * n) (mod p_25519) /\
        (2 * inverse_mod p_25519 2 == 1) (mod p_25519) [sufficient18] by ASM_REWRITE_TAC [INVERSE_MOD_RMUL_EQ], hyp2, sufficient19;
        (2 * (m * inverse_mod p_25519 2) EXP 2 == n) (mod p_25519) [sufficient17] by MATCH_MP_TAC
          (NUMBER_RULE
             `(m EXP 2 == t * n) (mod p) /\ (t * i == 1) (mod p)
            ==> (t * (m * i) EXP 2 == n) (mod p)`), sufficient18;
        (2 * (m * inverse_mod p_25519 2) * m * inverse_mod p_25519 2) MOD
        p_25519 =
        n MOD p_25519 [sufficient16] by ASM_REWRITE_TAC [GSYM EXP_2; GSYM CONG], hyp2, sufficient17;
        (0 * 0 + 2 * (m * inverse_mod p_25519 2) * m * inverse_mod p_25519 2) MOD
        p_25519 =
        n MOD p_25519 /\
        (0 * m * inverse_mod p_25519 2 + 0 * m * inverse_mod p_25519 2) MOD
        p_25519 =
        0 [sufficient15] by REWRITE_TAC [ADD_CLAUSES; MULT_CLAUSES; MOD_0], sufficient16;
      qed by MAP_EVERY EXISTS_TAC [`0`; `m * inverse_mod p_25519 2`], hyp2, sufficient15;
    end;
    (exists x.
         (x EXP 2 == n) (mod p_25519) \/ (x EXP 2 == 2 * n) (mod p_25519))
    ==> (exists p1 p2.
             (p1 * p1 + 2 * p2 * p2) MOD p_25519 = n MOD p_25519 /\
             (p1 * p2 + p1 * p2) MOD p_25519 = 0) [sufficient13] by DISCH_THEN (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC), first, second;
    exists p1 p2.
        (p1 * p1 + 2 * p2 * p2) MOD p_25519 = n MOD p_25519 /\
        (p1 * p2 + p1 * p2) MOD p_25519 = 0 [sufficient12] by exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"!a. ?x. (x EXP 2 == a) (mod p_25519) \\\\/ (x EXP 2 == 2 * a) (mod p_25519)\"),\n      (then_\n         (then_\n            (then_\n               (then_\n                  (then_\n                     (then_\n                        (then_\n                           (then_\n                              (thenl_\n                                 (then_\n                                    (thenl_\n                                       (then_\n                                          (then_\n                                             (then_\n                                                (then_\n                                                   (then_\n                                                      (then_\n                                                         (then_\n                                                            (then_\n                                                               (then_\n                                                                  (then_\n                                                                    (then_\n                                                                    (SIMP_TAC\n                                                                    [EXISTS_OR_THM;\n                                                                    EULER_CRITERION;\n                                                                    PRIME_P25519;\n                                                                    PRIME_DIVPROD_EQ])\n                                                                    GEN_TAC)\n                                                                    (MP_TAC\n                                                                    (SPECL\n                                                                    [\n                                                                    parse_term\n                                                                    \"p_25519\";\n                                                                    parse_term\n                                                                    \"1\";\n                                                                    parse_term\n                                                                    \"a EXP ((p_25519 - 1) DIV 2)\"]\n                                                                    CONG_SQUARE_1_PRIME_POWER)))\n                                                                  (MP_TAC\n                                                                    (ONCE_REWRITE_RULE\n                                                                    [COPRIME_SYM]\n                                                                    (SPECL\n                                                                    [\n                                                                    parse_term\n                                                                    \"a:num\";\n                                                                    parse_term\n                                                                    \"p_25519\"]\n                                                                    FERMAT_LITTLE_PRIME))))\n                                                               (MP_TAC\n                                                                  (SPECL\n                                                                    [\n                                                                    parse_term\n                                                                    \"p_25519\";\n                                                                    parse_term\n                                                                    \"a:num\"]\n                                                                    PRIME_COPRIME_EQ)))\n                                                            (REWRITE_TAC\n                                                               [PRIME_P25519]))\n                                                         (ASM_CASES_TAC\n                                                            (parse_term\n                                                               \"p_25519 divides a\")))\n                                                      (ASM_REWRITE_TAC []))\n                                                   DISCH_TAC)\n                                                (ASM_REWRITE_TAC\n                                                   [EXP_1; EXP_EXP]))\n                                             DISCH_TAC) ANTS_TAC)\n                                       [REWRITE_TAC [p_25519; ARITH_EQ];\n                                       ALL_TAC])\n                                    (SUBGOAL_THEN\n                                       (parse_term\n                                          \"(p_25519 - 1) DIV 2 * 2 = p_25519 - 1\")\n                                       SUBST1_TAC))\n                                 [then_ (REWRITE_TAC [p_25519]) ARITH_TAC;\n                                 ASM_REWRITE_TAC []])\n                              (MATCH_MP_TAC\n                                 (TAUT\n                                    (parse_term\n                                       \"(q ==> q') ==> p \\\\/ q ==> p \\\\/ r \\\\/ q'\"))))\n                           (REWRITE_TAC [MULT_EXP; CONG]))\n                        (ONCE_REWRITE_TAC [GSYM MOD_MULT_MOD2]))\n                     (DISCH_THEN SUBST1_TAC)) (REWRITE_TAC [p_25519]))\n               (CONV_TAC\n                  (DEPTH_CONV\n                     (orelsec_ (orelsec_ NUM_SUB_CONV NUM_DIV_CONV)\n                        DIVIDES_CONV))))\n            (CONV_TAC (ONCE_DEPTH_CONV EXP_MOD_CONV)))\n         (CONV_TAC NUM_REDUCE_CONV))) in\nMP_TAC (SPEC (parse_term \"n:num\") lemma)", sufficient13;
    exists p1 p2.
        (&p1 * &p1 + &2 * &p2 * &p2) rem &p_25519 = &n rem &p_25519 /\
        (&p1 * &p2 + &p1 * &p2) rem &p_25519 = &0 [sufficient11] by REWRITE_TAC [INT_OF_NUM_CLAUSES; INT_OF_NUM_REM], sufficient12;
    exists p1 p2.
        ((&p1 rem &p_25519 * &p1 rem &p_25519) rem &p_25519 +
         (&2 rem &p_25519 *
          (&p2 rem &p_25519 * &p2 rem &p_25519) rem &p_25519) rem
         &p_25519) rem
        &p_25519 =
        &n rem &p_25519 /\
        ((&p1 rem &p_25519 * &p2 rem &p_25519) rem &p_25519 +
         (&p1 rem &p_25519 * &p2 rem &p_25519) rem &p_25519) rem
        &p_25519 =
        &0 [sufficient10] by CONV_TAC INT_REM_DOWN_CONV, sufficient11;
    exists p1 p2.
        (&p_25519 = (&0 :int) \/ (&0 :int) < &p_25519) /\
        ((&p1 rem &p_25519 * &p1 rem &p_25519) rem &p_25519 +
         (&2 rem &p_25519 *
          (&p2 rem &p_25519 * &p2 rem &p_25519) rem &p_25519) rem
         &p_25519) rem
        &p_25519 =
        &n rem &p_25519 /\
        ((&p1 rem &p_25519 * &p2 rem &p_25519) rem &p_25519 +
         (&p1 rem &p_25519 * &p2 rem &p_25519) rem &p_25519) rem
        &p_25519 =
        (&0 :int) [sufficient9] by REWRITE_TAC [INT_ARITH `&p:int = &0 \/ &0:int < &p`], sufficient10;
    exists p1 p2.
        ((&p_25519 = (&0 :int) \/
          (&0 :int) <= &p1 rem &p_25519 /\
          ((&0 :int) < &p_25519 \/ &p_25519 = (&0 :int) /\ &p1 < (&0 :int))) /\
         (&p_25519 = (&0 :int) \/
          (&0 :int) <= &p2 rem &p_25519 /\
          ((&0 :int) < &p_25519 \/ &p_25519 = (&0 :int) /\ &p2 < (&0 :int)))) /\
        ((&p1 rem &p_25519 * &p1 rem &p_25519) rem &p_25519 +
         (&2 rem &p_25519 *
          (&p2 rem &p_25519 * &p2 rem &p_25519) rem &p_25519) rem
         &p_25519) rem
        &p_25519 =
        &n rem &p_25519 /\
        ((&p1 rem &p_25519 * &p2 rem &p_25519) rem &p_25519 +
         (&p1 rem &p_25519 * &p2 rem &p_25519) rem &p_25519) rem
        &p_25519 =
        (&0 :int) [sufficient8] by SIMP_TAC [INT_ARITH `~(&p:int < &0)`; INT_POS; INT_REM_POS_EQ], sufficient9;
  qed by REWRITE_TAC [INT_LT_REM_EQ; PAIR_EQ], sufficient8;
  exists p1 p2.
      ((&p_25519 = (&0 :int) \/ (&0 :int) <= p1 /\ p1 < &p_25519) /\
       (&p_25519 = (&0 :int) \/ (&0 :int) <= p2 /\ p2 < &p_25519)) /\
      ((p1 * p1) rem &p_25519 +
       (&2 rem &p_25519 * (p2 * p2) rem &p_25519) rem &p_25519) rem
      &p_25519,
      ((p1 * p2) rem &p_25519 + (p1 * p2) rem &p_25519) rem &p_25519 =
      &n rem &p_25519,(&0 :int) [sufficient6] by MATCH_MP_TAC
    (MESON []
       `!p. (?x y. P (&x rem p) (&y rem p)) ==> (?x y. P x y)`), sufficient7;
  exists p1 p2.
      (p1 IN ring_carrier (integer_mod_ring p_25519) /\
       p2 IN ring_carrier (integer_mod_ring p_25519)) /\
      ring_add (integer_mod_ring p_25519)
      (ring_mul (integer_mod_ring p_25519) p1 p1)
      (ring_mul (integer_mod_ring p_25519)
       (ring_of_num (integer_mod_ring p_25519) 2)
      (ring_mul (integer_mod_ring p_25519) p2 p2)),
      ring_add (integer_mod_ring p_25519)
      (ring_mul (integer_mod_ring p_25519) p1 p2)
      (ring_mul (integer_mod_ring p_25519) p1 p2) =
      ring_of_num (integer_mod_ring p_25519) n,
      ring_0 (integer_mod_ring p_25519) [sufficient5] by REWRITE_TAC [IN_INTEGER_MOD_RING_CARRIER; INTEGER_MOD_RING_CLAUSES], sufficient6;
  exists x.
      x IN
      ring_carrier (integer_mod_ring p_25519) CROSS
      ring_carrier (integer_mod_ring p_25519) /\
      (\(x1,y1) (x2,y2).
           ring_add (integer_mod_ring p_25519)
           (ring_mul (integer_mod_ring p_25519) x1 x2)
           (ring_mul (integer_mod_ring p_25519)
            (ring_of_num (integer_mod_ring p_25519) 2)
           (ring_mul (integer_mod_ring p_25519) y1 y2)),
           ring_add (integer_mod_ring p_25519)
           (ring_mul (integer_mod_ring p_25519) x1 y2)
           (ring_mul (integer_mod_ring p_25519) x2 y1))
      x
      x =
      ring_of_num (quadratic_extension (integer_mod_ring p_25519) 2) n [sufficient4] by REWRITE_TAC [RING_OF_NUM_QUADRATIC_EXTENSION; EXISTS_PAIR_THM; IN_CROSS], sufficient5;
  exists x.
      x IN ring_carrier sqintmod_field /\
      ring_mul sqintmod_field x x = ring_of_num sqintmod_field n [sufficient3] by REWRITE_TAC [sqintmod_field; QUADRATIC_EXTENSION], sufficient4;
  exists x.
      ~(x IN ring_carrier sqintmod_field
        ==> ~(ring_mul sqintmod_field x x = ring_of_num sqintmod_field n)) [sufficient2] by REWRITE_TAC [NOT_IMP], sufficient3;
  exists x.
      ~(x IN ring_carrier sqintmod_field
        ==> ~(ring_pow sqintmod_field x 2 = ring_of_num sqintmod_field n)) [sufficient] by SIMP_TAC [RING_POW_2], sufficient2;
qed by ONCE_REWRITE_TAC [TAUT `p /\ q <=> ~(p ==> ~q)`], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* An explicitly computational definition of the pure x25519 function as     *)
(* "purex25519_def" and then an equivalent "purex25519" corresponding to the *)
(* way Bernstein defines it in https://cr.yp.to/ecdh/curve25519-20060209.pdf *)
(* Theorem 2.1. The "pure" means it does not prenormalize n and q, although  *)
(* it does automatically/implicitly reduce the q input modulo p_25519.       *)
(* ------------------------------------------------------------------------- *)

let x25519_ladderstep = define
 `x25519_ladderstep b P (P0,P1) =
        if b then (montgomery_xzdiffadd curve25519 P P1 P0,
                   montgomery_xzdouble curve25519 P1)
        else (montgomery_xzdouble curve25519 P0,
              montgomery_xzdiffadd curve25519 P P1 P0)`;;

let x25519_ladder = define
 `x25519_ladder n P =
    if n = 0 then ((&1,&0),P)
    else x25519_ladderstep (n MOD 2 = 1) P (x25519_ladder (n DIV 2) P)`;;

let purex25519_def = define
 `purex25519(n,q) =
        if q MOD p_25519 = 0 then 0 else
        let (X,Z) = FST(x25519_ladder n (&q,&1)) in
        let x = num_of_int(X rem &p_25519)
        and z = num_of_int(Z rem &p_25519) in
        if z = 0 then 0 else
        (x * inverse_mod p_25519 z) MOD p_25519`;;

let PUREX25519_LADDER = Miz3_inline.prove
 (`!(f:A ring) x y n.
        field f /\ ring_char f = p_25519 /\
        SOME(ring_of_num f x,y) IN group_carrier (curve25519x_group f) /\
        ~(ring_of_num f x = ring_0 f)
        ==> let (X,Z),(X',Z') = x25519_ladder n (&x,&1) in
            montgomery_xz f (group_pow (curve25519x_group f)
                                       (SOME(ring_of_num f x,y)) n)
                            (ring_of_int f X,ring_of_int f Z) /\
            montgomery_xz f (group_pow (curve25519x_group f)
                                       (SOME(ring_of_num f x,y)) (n+1))
                            (ring_of_int f X',ring_of_int f Z')`,
  ("@binding:EC/x25519.ml:358:4:PUREX25519_LADDER:0", {miz|!(f:(A)ring) (x:num) (y:A) (n:num).
    (field:(A)ring->bool) (f:(A)ring) /\
    (ring_char:(A)ring->num) (f:(A)ring) = (p_25519:num) /\
    (SOME:A#A->(A#A)option)
    ((ring_of_num:(A)ring->num->A) (f:(A)ring) (x:num),(y:A)) IN
    (group_carrier:((A#A)option)group->(A#A)option->bool)
    ((curve25519x_group:(A)ring->((A#A)option)group) (f:(A)ring)) /\
    ~((ring_of_num:(A)ring->num->A) (f:(A)ring) (x:num) =
      (ring_0:(A)ring->A) (f:(A)ring))
    ==> (let ((X:int),(Z:int)),(X':int),(Z':int) =
             (x25519_ladder:num->int#int->(int#int)#int#int) (n:num)
             ((int_of_num:num->int)(x:num),(int_of_num:num->int)1) in
         (montgomery_xz:(A)ring->(A#A)option->A#A->bool) (f:(A)ring)
         ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
          ((curve25519x_group:(A)ring->((A#A)option)group) (f:(A)ring))
          ((SOME:A#A->(A#A)option)
          ((ring_of_num:(A)ring->num->A) (f:(A)ring) (x:num),(y:A)))
         (n:num))
         ((ring_of_int:(A)ring->int->A) (f:(A)ring) (X:int),
          (ring_of_int:(A)ring->int->A) (f:(A)ring) (Z:int)) /\
         (montgomery_xz:(A)ring->(A#A)option->A#A->bool) (f:(A)ring)
         ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
          ((curve25519x_group:(A)ring->((A#A)option)group) (f:(A)ring))
          ((SOME:A#A->(A#A)option)
          ((ring_of_num:(A)ring->num->A) (f:(A)ring) (x:num),(y:A)))
         ((n:num) + 1))
         ((ring_of_int:(A)ring->int->A) (f:(A)ring) (X':int),
          (ring_of_int:(A)ring->int->A) (f:(A)ring) (Z':int))) [1]
proof
  !(y:A) (f:(A)ring) (x:num).
      (field:(A)ring->bool) (f:(A)ring) /\
      (ring_char:(A)ring->num) (f:(A)ring) = (p_25519:num) /\
      (SOME:A#A->(A#A)option)
      ((ring_of_num:(A)ring->num->A) (f:(A)ring) (x:num),(y:A)) IN
      (group_carrier:((A#A)option)group->(A#A)option->bool)
      ((curve25519x_group:(A)ring->((A#A)option)group) (f:(A)ring)) /\
      ~((ring_of_num:(A)ring->num->A) (f:(A)ring) (x:num) =
        (ring_0:(A)ring->A) (f:(A)ring))
      ==> (!(n:num).
               let ((X:int),(Z:int)),(X':int),(Z':int) =
                   (x25519_ladder:num->int#int->(int#int)#int#int)
                   (n:num)
                   ((int_of_num:num->int)(x:num),
                    (int_of_num:num->int)1) in
               (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
               (f:(A)ring)
               ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                ((curve25519x_group:(A)ring->((A#A)option)group)
                (f:(A)ring))
                ((SOME:A#A->(A#A)option)
                ((ring_of_num:(A)ring->num->A) (f:(A)ring) (x:num),
                 (y:A)))
               (n:num))
               ((ring_of_int:(A)ring->int->A) (f:(A)ring) (X:int),
                (ring_of_int:(A)ring->int->A) (f:(A)ring) (Z:int)) /\
               (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
               (f:(A)ring)
               ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                ((curve25519x_group:(A)ring->((A#A)option)group)
                (f:(A)ring))
                ((SOME:A#A->(A#A)option)
                ((ring_of_num:(A)ring->num->A) (f:(A)ring) (x:num),
                 (y:A)))
               ((n:num) + 1))
               ((ring_of_int:(A)ring->int->A) (f:(A)ring) (X':int),
                (ring_of_int:(A)ring->int->A) (f:(A)ring) (Z':int))) [2]
  proof
    let y be A;
    let f be (A)ring;
    let x be num;
    ~((ring_of_num:(A)ring->num->A) (f:(A)ring) (x:num) =
    (ring_0:(A)ring->A) (f:(A)ring))
    ==> (SOME:A#A->(A#A)option)
    ((ring_of_num:(A)ring->num->A) (f:(A)ring) (x:num),(y:A)) IN
    (group_carrier:((A#A)option)group->(A#A)option->bool)
    ((curve25519x_group:(A)ring->((A#A)option)group) (f:(A)ring))
    ==> (ring_char:(A)ring->num) (f:(A)ring) = (p_25519:num)
    ==> (field:(A)ring->bool) (f:(A)ring)
    ==> (!(n:num).
    let ((X:int),(Z:int)),(X':int),(Z':int) =
       (x25519_ladder:num->int#int->(int#int)#int#int) (n:num)
       ((int_of_num:num->int)(x:num),(int_of_num:num->int)1) in
    (montgomery_xz:(A)ring->(A#A)option->A#A->bool) (f:(A)ring)
    ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
    ((curve25519x_group:(A)ring->((A#A)option)group) (f:(A)ring))
    ((SOME:A#A->(A#A)option)
    ((ring_of_num:(A)ring->num->A) (f:(A)ring) (x:num),(y:A)))
    (n:num))
    ((ring_of_int:(A)ring->int->A) (f:(A)ring) (X:int),
    (ring_of_int:(A)ring->int->A) (f:(A)ring) (Z:int)) /\
    (montgomery_xz:(A)ring->(A#A)option->A#A->bool) (f:(A)ring)
    ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
    ((curve25519x_group:(A)ring->((A#A)option)group) (f:(A)ring))
    ((SOME:A#A->(A#A)option)
    ((ring_of_num:(A)ring->num->A) (f:(A)ring) (x:num),(y:A)))
    ((n:num) + 1))
    ((ring_of_int:(A)ring->int->A) (f:(A)ring) (X':int),
    (ring_of_int:(A)ring->int->A) (f:(A)ring) (Z':int))) [3]
    proof
      assume ~((ring_of_num:(A)ring->num->A) (f:(A)ring) (x:num) =
               (ring_0:(A)ring->A) (f:(A)ring)) [4];
      assume (SOME:A#A->(A#A)option)
             ((ring_of_num:(A)ring->num->A) (f:(A)ring) (x:num),(y:A)) IN
             (group_carrier:((A#A)option)group->(A#A)option->bool)
             ((curve25519x_group:(A)ring->((A#A)option)group)
             (f:(A)ring)) [5];
      assume (ring_char:(A)ring->num) (f:(A)ring) = (p_25519:num) [6];
      assume (field:(A)ring->bool) (f:(A)ring) [7];
      !(n:num).
          (!(m:num).
               (m:num) < (n:num)
               ==> (let ((X:int),(Z:int)),(X':int),(Z':int) =
                        (x25519_ladder:num->int#int->(int#int)#int#int)
                        (m:num)
                        ((int_of_num:num->int)(x:num),
                         (int_of_num:num->int)1) in
                    (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                    (f:(A)ring)
                    ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                     ((curve25519x_group:(A)ring->((A#A)option)group)
                     (f:(A)ring))
                     ((SOME:A#A->(A#A)option)
                     ((ring_of_num:(A)ring->num->A) (f:(A)ring) (x:num),
                      (y:A)))
                    (m:num))
                    ((ring_of_int:(A)ring->int->A) (f:(A)ring) (X:int),
                     (ring_of_int:(A)ring->int->A) (f:(A)ring) (Z:int)) /\
                    (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                    (f:(A)ring)
                    ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                     ((curve25519x_group:(A)ring->((A#A)option)group)
                     (f:(A)ring))
                     ((SOME:A#A->(A#A)option)
                     ((ring_of_num:(A)ring->num->A) (f:(A)ring) (x:num),
                      (y:A)))
                    ((m:num) + 1))
                    ((ring_of_int:(A)ring->int->A) (f:(A)ring) (X':int),
                     (ring_of_int:(A)ring->int->A) (f:(A)ring) (Z':int))))
          ==> (let ((X:int),(Z:int)),(X':int),(Z':int) =
                   (x25519_ladder:num->int#int->(int#int)#int#int)
                   (n:num)
                   ((int_of_num:num->int)(x:num),
                    (int_of_num:num->int)1) in
               (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
               (f:(A)ring)
               ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                ((curve25519x_group:(A)ring->((A#A)option)group)
                (f:(A)ring))
                ((SOME:A#A->(A#A)option)
                ((ring_of_num:(A)ring->num->A) (f:(A)ring) (x:num),
                 (y:A)))
               (n:num))
               ((ring_of_int:(A)ring->int->A) (f:(A)ring) (X:int),
                (ring_of_int:(A)ring->int->A) (f:(A)ring) (Z:int)) /\
               (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
               (f:(A)ring)
               ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                ((curve25519x_group:(A)ring->((A#A)option)group)
                (f:(A)ring))
                ((SOME:A#A->(A#A)option)
                ((ring_of_num:(A)ring->num->A) (f:(A)ring) (x:num),
                 (y:A)))
               ((n:num) + 1))
               ((ring_of_int:(A)ring->int->A) (f:(A)ring) (X':int),
                (ring_of_int:(A)ring->int->A) (f:(A)ring) (Z':int))) [8]
      proof
        let n be num;
        (!(m:num).
             (m:num) < (n:num)
             ==> (let ((X:int),(Z:int)),(X':int),(Z':int) =
                      (x25519_ladder:num->int#int->(int#int)#int#int)
                      (m:num)
                      ((int_of_num:num->int)(x:num),
                       (int_of_num:num->int)1) in
                  (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                  (f:(A)ring)
                  ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                   ((curve25519x_group:(A)ring->((A#A)option)group)
                   (f:(A)ring))
                   ((SOME:A#A->(A#A)option)
                   ((ring_of_num:(A)ring->num->A) (f:(A)ring) (x:num),
                    (y:A)))
                  (m:num))
                  ((ring_of_int:(A)ring->int->A) (f:(A)ring) (X:int),
                   (ring_of_int:(A)ring->int->A) (f:(A)ring) (Z:int)) /\
                  (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                  (f:(A)ring)
                  ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                   ((curve25519x_group:(A)ring->((A#A)option)group)
                   (f:(A)ring))
                   ((SOME:A#A->(A#A)option)
                   ((ring_of_num:(A)ring->num->A) (f:(A)ring) (x:num),
                    (y:A)))
                  ((m:num) + 1))
                  ((ring_of_int:(A)ring->int->A) (f:(A)ring) (X':int),
                   (ring_of_int:(A)ring->int->A) (f:(A)ring) (Z':int))))
        ==> (let ((X:int),(Z:int)),(X':int),(Z':int) =
                 (x25519_ladder:num->int#int->(int#int)#int#int)
                 (n:num)
                 ((int_of_num:num->int)(x:num),(int_of_num:num->int)1) in
             (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
             (f:(A)ring)
             ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
              ((curve25519x_group:(A)ring->((A#A)option)group)
              (f:(A)ring))
              ((SOME:A#A->(A#A)option)
              ((ring_of_num:(A)ring->num->A) (f:(A)ring) (x:num),(y:A)))
             (n:num))
             ((ring_of_int:(A)ring->int->A) (f:(A)ring) (X:int),
              (ring_of_int:(A)ring->int->A) (f:(A)ring) (Z:int)) /\
             (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
             (f:(A)ring)
             ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
              ((curve25519x_group:(A)ring->((A#A)option)group)
              (f:(A)ring))
              ((SOME:A#A->(A#A)option)
              ((ring_of_num:(A)ring->num->A) (f:(A)ring) (x:num),(y:A)))
             ((n:num) + 1))
             ((ring_of_int:(A)ring->int->A) (f:(A)ring) (X':int),
              (ring_of_int:(A)ring->int->A) (f:(A)ring) (Z':int))) [9]
        proof
          assume !(m:num).
                     (m:num) < (n:num)
                     ==> (let ((X:int),(Z:int)),(X':int),(Z':int) =
                              (x25519_ladder:num->int#int->(int#int)#int#int)
                              (m:num)
                              ((int_of_num:num->int)(x:num),
                               (int_of_num:num->int)1) in
                          (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                          (f:(A)ring)
                          ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                           ((curve25519x_group:(A)ring->((A#A)option)group)
                           (f:(A)ring))
                           ((SOME:A#A->(A#A)option)
                           ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                            (x:num),
                            (y:A)))
                          (m:num))
                          ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                           (X:int),
                           (ring_of_int:(A)ring->int->A) (f:(A)ring)
                           (Z:int)) /\
                          (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                          (f:(A)ring)
                          ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                           ((curve25519x_group:(A)ring->((A#A)option)group)
                           (f:(A)ring))
                           ((SOME:A#A->(A#A)option)
                           ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                            (x:num),
                            (y:A)))
                          ((m:num) + 1))
                          ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                           (X':int),
                           (ring_of_int:(A)ring->int->A) (f:(A)ring)
                           (Z':int))) [10];
          (n:num) = 0
          ==> (let ((X:int),(Z:int)),(X':int),(Z':int) =
                   ((int_of_num:num->int)1,(int_of_num:num->int)0),
                   (int_of_num:num->int)(x:num),
                   (int_of_num:num->int)1 in
               (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
               (f:(A)ring)
               ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                ((curve25519x_group:(A)ring->((A#A)option)group)
                (f:(A)ring))
                ((SOME:A#A->(A#A)option)
                ((ring_of_num:(A)ring->num->A) (f:(A)ring) (x:num),
                 (y:A)))
               (n:num))
               ((ring_of_int:(A)ring->int->A) (f:(A)ring) (X:int),
                (ring_of_int:(A)ring->int->A) (f:(A)ring) (Z:int)) /\
               (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
               (f:(A)ring)
               ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                ((curve25519x_group:(A)ring->((A#A)option)group)
                (f:(A)ring))
                ((SOME:A#A->(A#A)option)
                ((ring_of_num:(A)ring->num->A) (f:(A)ring) (x:num),
                 (y:A)))
               ((n:num) + 1))
               ((ring_of_int:(A)ring->int->A) (f:(A)ring) (X':int),
                (ring_of_int:(A)ring->int->A) (f:(A)ring) (Z':int))) [11]
          proof
            assume (n:num) = 0 [12];
            (ring_of_int:(A)ring->int->A) (f:(A)ring)
            ((int_of_num:num->int)(x:num)) =
            (ring_of_num:(A)ring->num->A) (f:(A)ring) (x:num) [13]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REWRITE_TAC [RING_OF_INT_OF_NUM]),7,6,5,4,10,12;
            ~((ring_1:(A)ring->A) (f:(A)ring) =
              (ring_0:(A)ring->A) (f:(A)ring)) /\
            ~((ring_1:(A)ring->A) (f:(A)ring) =
              (ring_0:(A)ring->A) (f:(A)ring)) /\
            (ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_of_int:(A)ring->int->A) (f:(A)ring)
            ((int_of_num:num->int)(x:num)))
            ((ring_1:(A)ring->A) (f:(A)ring)) =
            (ring_of_num:(A)ring->num->A) (f:(A)ring) (x:num) [14]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [FIELD_NONTRIVIAL; RING_DIV_1; RING_OF_INT]),7,6,5,4,10,12,13;
            (~((ring_of_int:(A)ring->int->A) (f:(A)ring)
               ((int_of_num:num->int)1) =
               (ring_0:(A)ring->A) (f:(A)ring)) /\
             (ring_of_int:(A)ring->int->A) (f:(A)ring)
             ((int_of_num:num->int)0) =
             (ring_0:(A)ring->A) (f:(A)ring)) /\
            ~((ring_of_int:(A)ring->int->A) (f:(A)ring)
              ((int_of_num:num->int)1) =
              (ring_0:(A)ring->A) (f:(A)ring)) /\
            (ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_of_int:(A)ring->int->A) (f:(A)ring)
            ((int_of_num:num->int)(x:num)))
            ((ring_of_int:(A)ring->int->A) (f:(A)ring)
            ((int_of_num:num->int)1)) =
            (ring_of_num:(A)ring->num->A) (f:(A)ring) (x:num) [15]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM RING_OF_INT_CLAUSES]),7,6,5,4,10,12,14;
            ((ring_of_int:(A)ring->int->A) (f:(A)ring)
             ((int_of_num:num->int)1) IN
             (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
             (ring_of_int:(A)ring->int->A) (f:(A)ring)
             ((int_of_num:num->int)0) IN
             (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
             ~((ring_of_int:(A)ring->int->A) (f:(A)ring)
               ((int_of_num:num->int)1) =
               (ring_0:(A)ring->A) (f:(A)ring)) /\
             (ring_of_int:(A)ring->int->A) (f:(A)ring)
             ((int_of_num:num->int)0) =
             (ring_0:(A)ring->A) (f:(A)ring)) /\
            (ring_of_int:(A)ring->int->A) (f:(A)ring)
            ((int_of_num:num->int)(x:num)) IN
            (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
            (ring_of_int:(A)ring->int->A) (f:(A)ring)
            ((int_of_num:num->int)1) IN
            (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
            ~((ring_of_int:(A)ring->int->A) (f:(A)ring)
              ((int_of_num:num->int)1) =
              (ring_0:(A)ring->A) (f:(A)ring)) /\
            (ring_div:(A)ring->A->A->A) (f:(A)ring)
            ((ring_of_int:(A)ring->int->A) (f:(A)ring)
            ((int_of_num:num->int)(x:num)))
            ((ring_of_int:(A)ring->int->A) (f:(A)ring)
            ((int_of_num:num->int)1)) =
            (ring_of_num:(A)ring->num->A) (f:(A)ring) (x:num) [16]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [RING_OF_INT]),7,6,5,4,10,12,15;
            (montgomery_xz:(A)ring->(A#A)option->A#A->bool) (f:(A)ring)
            (NONE:(A#A)option)
            ((ring_of_int:(A)ring->int->A) (f:(A)ring)
             ((int_of_num:num->int)1),
             (ring_of_int:(A)ring->int->A) (f:(A)ring)
             ((int_of_num:num->int)0)) /\
            (montgomery_xz:(A)ring->(A#A)option->A#A->bool) (f:(A)ring)
            ((SOME:A#A->(A#A)option)
            ((ring_of_num:(A)ring->num->A) (f:(A)ring) (x:num),(y:A)))
            ((ring_of_int:(A)ring->int->A) (f:(A)ring)
             ((int_of_num:num->int)(x:num)),
             (ring_of_int:(A)ring->int->A) (f:(A)ring)
             ((int_of_num:num->int)1)) [17]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [montgomery_xz]),7,6,5,4,10,12,16;
            let ((X:int),(Z:int)),(X':int),(Z':int) =
                ((int_of_num:num->int)1,(int_of_num:num->int)0),
                (int_of_num:num->int)(x:num),
                (int_of_num:num->int)1 in
            (montgomery_xz:(A)ring->(A#A)option->A#A->bool) (f:(A)ring)
            (NONE:(A#A)option)
            ((ring_of_int:(A)ring->int->A) (f:(A)ring) (X:int),
             (ring_of_int:(A)ring->int->A) (f:(A)ring) (Z:int)) /\
            (montgomery_xz:(A)ring->(A#A)option->A#A->bool) (f:(A)ring)
            ((SOME:A#A->(A#A)option)
            ((ring_of_num:(A)ring->num->A) (f:(A)ring) (x:num),(y:A)))
            ((ring_of_int:(A)ring->int->A) (f:(A)ring) (X':int),
             (ring_of_int:(A)ring->int->A) (f:(A)ring) (Z':int)) [18]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (CONV_TAC let_CONV),7,6,5,4,10,12,17;
            let ((X:int),(Z:int)),(X':int),(Z':int) =
                ((int_of_num:num->int)1,(int_of_num:num->int)0),
                (int_of_num:num->int)(x:num),
                (int_of_num:num->int)1 in
            (montgomery_xz:(A)ring->(A#A)option->A#A->bool) (f:(A)ring)
            ((group_id:((A#A)option)group->(A#A)option)
            ((curve25519x_group:(A)ring->((A#A)option)group)
            (f:(A)ring)))
            ((ring_of_int:(A)ring->int->A) (f:(A)ring) (X:int),
             (ring_of_int:(A)ring->int->A) (f:(A)ring) (Z:int)) /\
            (montgomery_xz:(A)ring->(A#A)option->A#A->bool) (f:(A)ring)
            ((SOME:A#A->(A#A)option)
            ((ring_of_num:(A)ring->num->A) (f:(A)ring) (x:num),(y:A)))
            ((ring_of_int:(A)ring->int->A) (f:(A)ring) (X':int),
             (ring_of_int:(A)ring->int->A) (f:(A)ring) (Z':int)) [19]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [CURVE25519X_GROUP]),7,6,5,4,10,12,18;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [group_pow; GROUP_POW_1; ADD_CLAUSES]),7,6,5,4,10,12,19;
          ~((n:num) = 0)
          ==> (let ((X:int),(Z:int)),(X':int),(Z':int) =
                   (x25519_ladderstep:bool->int#int->(int#int)#int#int->(int#int)#int#int)
                   ((n:num) MOD 2 = 1)
                   ((int_of_num:num->int)(x:num),
                    (int_of_num:num->int)1)
                   ((x25519_ladder:num->int#int->(int#int)#int#int)
                    ((n:num) DIV 2)
                   ((int_of_num:num->int)(x:num),
                    (int_of_num:num->int)1)) in
               (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
               (f:(A)ring)
               ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                ((curve25519x_group:(A)ring->((A#A)option)group)
                (f:(A)ring))
                ((SOME:A#A->(A#A)option)
                ((ring_of_num:(A)ring->num->A) (f:(A)ring) (x:num),
                 (y:A)))
               (n:num))
               ((ring_of_int:(A)ring->int->A) (f:(A)ring) (X:int),
                (ring_of_int:(A)ring->int->A) (f:(A)ring) (Z:int)) /\
               (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
               (f:(A)ring)
               ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                ((curve25519x_group:(A)ring->((A#A)option)group)
                (f:(A)ring))
                ((SOME:A#A->(A#A)option)
                ((ring_of_num:(A)ring->num->A) (f:(A)ring) (x:num),
                 (y:A)))
               ((n:num) + 1))
               ((ring_of_int:(A)ring->int->A) (f:(A)ring) (X':int),
                (ring_of_int:(A)ring->int->A) (f:(A)ring) (Z':int))) [20]
          proof
            assume ~((n:num) = 0) [21];
            !(P:(int#int)#int#int).
                (x25519_ladder:num->int#int->(int#int)#int#int)
                ((n:num) DIV 2)
                ((int_of_num:num->int)(x:num),(int_of_num:num->int)1) =
                (P:(int#int)#int#int)
                ==> (let ((X:int),(Z:int)),(X':int),(Z':int) =
                         (P:(int#int)#int#int) in
                     (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                     (f:(A)ring)
                     ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                      ((curve25519x_group:(A)ring->((A#A)option)group)
                      (f:(A)ring))
                      ((SOME:A#A->(A#A)option)
                      ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                       (x:num),
                       (y:A)))
                     ((n:num) DIV 2))
                     ((ring_of_int:(A)ring->int->A) (f:(A)ring) (X:int),
                      (ring_of_int:(A)ring->int->A) (f:(A)ring) (Z:int)) /\
                     (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                     (f:(A)ring)
                     ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                      ((curve25519x_group:(A)ring->((A#A)option)group)
                      (f:(A)ring))
                      ((SOME:A#A->(A#A)option)
                      ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                       (x:num),
                       (y:A)))
                     ((n:num) DIV 2 + 1))
                     ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                      (X':int),
                      (ring_of_int:(A)ring->int->A) (f:(A)ring)
                      (Z':int)))
                ==> (let ((X:int),(Z:int)),(X':int),(Z':int) =
                         (x25519_ladderstep:bool->int#int->(int#int)#int#int->(int#int)#int#int)
                         ((n:num) MOD 2 = 1)
                         ((int_of_num:num->int)(x:num),
                          (int_of_num:num->int)1)
                         (P:(int#int)#int#int) in
                     (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                     (f:(A)ring)
                     ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                      ((curve25519x_group:(A)ring->((A#A)option)group)
                      (f:(A)ring))
                      ((SOME:A#A->(A#A)option)
                      ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                       (x:num),
                       (y:A)))
                     (n:num))
                     ((ring_of_int:(A)ring->int->A) (f:(A)ring) (X:int),
                      (ring_of_int:(A)ring->int->A) (f:(A)ring) (Z:int)) /\
                     (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                     (f:(A)ring)
                     ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                      ((curve25519x_group:(A)ring->((A#A)option)group)
                      (f:(A)ring))
                      ((SOME:A#A->(A#A)option)
                      ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                       (x:num),
                       (y:A)))
                     ((n:num) + 1))
                     ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                      (X':int),
                      (ring_of_int:(A)ring->int->A) (f:(A)ring)
                      (Z':int))) [22]
            proof
              let P be (int#int)#int#int;
              assume (x25519_ladder:num->int#int->(int#int)#int#int)
                     ((n:num) DIV 2)
                     ((int_of_num:num->int)(x:num),
                      (int_of_num:num->int)1) =
                     (P:(int#int)#int#int) [23];
              !(Xn:int) (Zn:int) (Xm:int) (Zm:int).
                  (x25519_ladder:num->int#int->(int#int)#int#int)
                  ((n:num) DIV 2)
                  ((int_of_num:num->int)(x:num),(int_of_num:num->int)1) =
                  ((Xn:int),(Zn:int)),(Xm:int),(Zm:int)
                  ==> (let ((X:int),(Z:int)),(X':int),(Z':int) =
                           ((Xn:int),(Zn:int)),(Xm:int),(Zm:int) in
                       (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                       (f:(A)ring)
                       ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                        ((curve25519x_group:(A)ring->((A#A)option)group)
                        (f:(A)ring))
                        ((SOME:A#A->(A#A)option)
                        ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                         (x:num),
                         (y:A)))
                       ((n:num) DIV 2))
                       ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                        (X:int),
                        (ring_of_int:(A)ring->int->A) (f:(A)ring)
                        (Z:int)) /\
                       (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                       (f:(A)ring)
                       ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                        ((curve25519x_group:(A)ring->((A#A)option)group)
                        (f:(A)ring))
                        ((SOME:A#A->(A#A)option)
                        ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                         (x:num),
                         (y:A)))
                       ((n:num) DIV 2 + 1))
                       ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                        (X':int),
                        (ring_of_int:(A)ring->int->A) (f:(A)ring)
                        (Z':int)))
                  ==> (let ((X:int),(Z:int)),(X':int),(Z':int) =
                           (x25519_ladderstep:bool->int#int->(int#int)#int#int->(int#int)#int#int)
                           ((n:num) MOD 2 = 1)
                           ((int_of_num:num->int)(x:num),
                            (int_of_num:num->int)1)
                           (((Xn:int),(Zn:int)),(Xm:int),(Zm:int)) in
                       (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                       (f:(A)ring)
                       ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                        ((curve25519x_group:(A)ring->((A#A)option)group)
                        (f:(A)ring))
                        ((SOME:A#A->(A#A)option)
                        ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                         (x:num),
                         (y:A)))
                       (n:num))
                       ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                        (X:int),
                        (ring_of_int:(A)ring->int->A) (f:(A)ring)
                        (Z:int)) /\
                       (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                       (f:(A)ring)
                       ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                        ((curve25519x_group:(A)ring->((A#A)option)group)
                        (f:(A)ring))
                        ((SOME:A#A->(A#A)option)
                        ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                         (x:num),
                         (y:A)))
                       ((n:num) + 1))
                       ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                        (X':int),
                        (ring_of_int:(A)ring->int->A) (f:(A)ring)
                        (Z':int))) [24]
              proof
                let Xn Zn Xm Zm be int;
                !(m:num).
                    (n:num) DIV 2 = (m:num)
                    ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                        (f:(A)ring)
                        ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                         ((curve25519x_group:(A)ring->((A#A)option)group)
                         (f:(A)ring))
                         ((SOME:A#A->(A#A)option)
                         ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                          (x:num),
                          (y:A)))
                        (m:num))
                        ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                         (Xn:int),
                         (ring_of_int:(A)ring->int->A) (f:(A)ring)
                         (Zn:int)) /\
                        (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                        (f:(A)ring)
                        ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                         ((curve25519x_group:(A)ring->((A#A)option)group)
                         (f:(A)ring))
                         ((SOME:A#A->(A#A)option)
                         ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                          (x:num),
                          (y:A)))
                        ((m:num) + 1))
                        ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                         (Xm:int),
                         (ring_of_int:(A)ring->int->A) (f:(A)ring)
                         (Zm:int))
                    ==> (let ((X:int),(Z:int)),(X':int),(Z':int) =
                             (x25519_ladderstep:bool->int#int->(int#int)#int#int->(int#int)#int#int)
                             ((n:num) MOD 2 = 1)
                             ((int_of_num:num->int)(x:num),
                              (int_of_num:num->int)1)
                             (((Xn:int),(Zn:int)),(Xm:int),(Zm:int)) in
                         (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                         (f:(A)ring)
                         ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                          ((curve25519x_group:(A)ring->((A#A)option)group)
                          (f:(A)ring))
                          ((SOME:A#A->(A#A)option)
                          ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                           (x:num),
                           (y:A)))
                         (n:num))
                         ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                          (X:int),
                          (ring_of_int:(A)ring->int->A) (f:(A)ring)
                          (Z:int)) /\
                         (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                         (f:(A)ring)
                         ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                          ((curve25519x_group:(A)ring->((A#A)option)group)
                          (f:(A)ring))
                          ((SOME:A#A->(A#A)option)
                          ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                           (x:num),
                           (y:A)))
                         ((n:num) + 1))
                         ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                          (X':int),
                          (ring_of_int:(A)ring->int->A) (f:(A)ring)
                          (Z':int))) [25]
                proof
                  let m be num;
                  assume (n:num) DIV 2 = (m:num) [26];
                  !(b:num).
                      (n:num) MOD 2 = (b:num)
                      ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                          (f:(A)ring)
                          ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                           ((curve25519x_group:(A)ring->((A#A)option)group)
                           (f:(A)ring))
                           ((SOME:A#A->(A#A)option)
                           ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                            (x:num),
                            (y:A)))
                          (m:num))
                          ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                           (Xn:int),
                           (ring_of_int:(A)ring->int->A) (f:(A)ring)
                           (Zn:int)) /\
                          (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                          (f:(A)ring)
                          ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                           ((curve25519x_group:(A)ring->((A#A)option)group)
                           (f:(A)ring))
                           ((SOME:A#A->(A#A)option)
                           ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                            (x:num),
                            (y:A)))
                          ((m:num) + 1))
                          ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                           (Xm:int),
                           (ring_of_int:(A)ring->int->A) (f:(A)ring)
                           (Zm:int))
                      ==> (let ((X:int),(Z:int)),(X':int),(Z':int) =
                               (x25519_ladderstep:bool->int#int->(int#int)#int#int->(int#int)#int#int)
                               ((b:num) = 1)
                               ((int_of_num:num->int)(x:num),
                                (int_of_num:num->int)1)
                               (((Xn:int),(Zn:int)),(Xm:int),(Zm:int)) in
                           (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                           (f:(A)ring)
                           ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                            ((curve25519x_group:(A)ring->((A#A)option)group)
                            (f:(A)ring))
                            ((SOME:A#A->(A#A)option)
                            ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                             (x:num),
                             (y:A)))
                           (n:num))
                           ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                            (X:int),
                            (ring_of_int:(A)ring->int->A) (f:(A)ring)
                            (Z:int)) /\
                           (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                           (f:(A)ring)
                           ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                            ((curve25519x_group:(A)ring->((A#A)option)group)
                            (f:(A)ring))
                            ((SOME:A#A->(A#A)option)
                            ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                             (x:num),
                             (y:A)))
                           ((n:num) + 1))
                           ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                            (X':int),
                            (ring_of_int:(A)ring->int->A) (f:(A)ring)
                            (Z':int))) [27]
                  proof
                    let b be num;
                    assume (n:num) MOD 2 = (b:num) [28];
                    (n:num) = 2 * (n:num) DIV 2 + (n:num) MOD 2 [29]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),7,6,5,4,21,26,28;
                    (n:num) = 2 * (m:num) + (b:num) [30]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXPAND_TAC ["m"; "b"]),7,6,5,4,21,26,28,29;
                    (2 * (m:num) + (b:num)) MOD 2 = (b:num)
                    ==> (2 * (m:num) + (b:num)) DIV 2 = (m:num)
                    ==> ~(2 * (m:num) + (b:num) = 0)
                    ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                        (f:(A)ring)
                        ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                         ((curve25519x_group:(A)ring->((A#A)option)group)
                         (f:(A)ring))
                         ((SOME:A#A->(A#A)option)
                         ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                          (x:num),
                          (y:A)))
                        (m:num))
                        ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                         (Xn:int),
                         (ring_of_int:(A)ring->int->A) (f:(A)ring)
                         (Zn:int)) /\
                        (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                        (f:(A)ring)
                        ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                         ((curve25519x_group:(A)ring->((A#A)option)group)
                         (f:(A)ring))
                         ((SOME:A#A->(A#A)option)
                         ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                          (x:num),
                          (y:A)))
                        ((m:num) + 1))
                        ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                         (Xm:int),
                         (ring_of_int:(A)ring->int->A) (f:(A)ring)
                         (Zm:int))
                    ==> (let ((X:int),(Z:int)),(X':int),(Z':int) =
                             (x25519_ladderstep:bool->int#int->(int#int)#int#int->(int#int)#int#int)
                             ((b:num) = 1)
                             ((int_of_num:num->int)(x:num),
                              (int_of_num:num->int)1)
                             (((Xn:int),(Zn:int)),(Xm:int),(Zm:int)) in
                         (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                         (f:(A)ring)
                         ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                          ((curve25519x_group:(A)ring->((A#A)option)group)
                          (f:(A)ring))
                          ((SOME:A#A->(A#A)option)
                          ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                           (x:num),
                           (y:A)))
                         (2 * (m:num) + (b:num)))
                         ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                          (X:int),
                          (ring_of_int:(A)ring->int->A) (f:(A)ring)
                          (Z:int)) /\
                         (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                         (f:(A)ring)
                         ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                          ((curve25519x_group:(A)ring->((A#A)option)group)
                          (f:(A)ring))
                          ((SOME:A#A->(A#A)option)
                          ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                           (x:num),
                           (y:A)))
                         ((2 * (m:num) + (b:num)) + 1))
                         ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                          (X':int),
                          (ring_of_int:(A)ring->int->A) (f:(A)ring)
                          (Z':int))) [31]
                    proof
                      assume (2 * (m:num) + (b:num)) MOD 2 = (b:num) [32];
                      assume (2 * (m:num) + (b:num)) DIV 2 = (m:num) [33];
                      assume ~(2 * (m:num) + (b:num) = 0) [34];
                      (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                      (f:(A)ring)
                      ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                       ((curve25519x_group:(A)ring->((A#A)option)group)
                       (f:(A)ring))
                       ((SOME:A#A->(A#A)option)
                       ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                        (x:num),
                        (y:A)))
                      ((m:num) + 1))
                      ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                       (Xm:int),
                       (ring_of_int:(A)ring->int->A) (f:(A)ring)
                       (Zm:int))
                      ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                          (f:(A)ring)
                          ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                           ((curve25519x_group:(A)ring->((A#A)option)group)
                           (f:(A)ring))
                           ((SOME:A#A->(A#A)option)
                           ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                            (x:num),
                            (y:A)))
                          (m:num))
                          ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                           (Xn:int),
                           (ring_of_int:(A)ring->int->A) (f:(A)ring)
                           (Zn:int))
                      ==> (let ((X:int),(Z:int)),(X':int),(Z':int) =
                               (x25519_ladderstep:bool->int#int->(int#int)#int#int->(int#int)#int#int)
                               ((b:num) = 1)
                               ((int_of_num:num->int)(x:num),
                                (int_of_num:num->int)1)
                               (((Xn:int),(Zn:int)),(Xm:int),(Zm:int)) in
                           (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                           (f:(A)ring)
                           ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                            ((curve25519x_group:(A)ring->((A#A)option)group)
                            (f:(A)ring))
                            ((SOME:A#A->(A#A)option)
                            ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                             (x:num),
                             (y:A)))
                           (2 * (m:num) + (b:num)))
                           ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                            (X:int),
                            (ring_of_int:(A)ring->int->A) (f:(A)ring)
                            (Z:int)) /\
                           (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                           (f:(A)ring)
                           ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                            ((curve25519x_group:(A)ring->((A#A)option)group)
                            (f:(A)ring))
                            ((SOME:A#A->(A#A)option)
                            ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                             (x:num),
                             (y:A)))
                           ((2 * (m:num) + (b:num)) + 1))
                           ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                            (X':int),
                            (ring_of_int:(A)ring->int->A) (f:(A)ring)
                            (Z':int))) [35]
                      proof
                        assume (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                               (f:(A)ring)
                               ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                ((curve25519x_group:(A)ring->((A#A)option)group)
                                (f:(A)ring))
                                ((SOME:A#A->(A#A)option)
                                ((ring_of_num:(A)ring->num->A)
                                 (f:(A)ring)
                                 (x:num),
                                 (y:A)))
                               ((m:num) + 1))
                               ((ring_of_int:(A)ring->int->A)
                                (f:(A)ring)
                                (Xm:int),
                                (ring_of_int:(A)ring->int->A)
                                (f:(A)ring)
                                (Zm:int)) [36];
                        assume (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                               (f:(A)ring)
                               ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                ((curve25519x_group:(A)ring->((A#A)option)group)
                                (f:(A)ring))
                                ((SOME:A#A->(A#A)option)
                                ((ring_of_num:(A)ring->num->A)
                                 (f:(A)ring)
                                 (x:num),
                                 (y:A)))
                               (m:num))
                               ((ring_of_int:(A)ring->int->A)
                                (f:(A)ring)
                                (Xn:int),
                                (ring_of_int:(A)ring->int->A)
                                (f:(A)ring)
                                (Zn:int)) [37];
                        (ring_of_num:(A)ring->num->A) (f:(A)ring)
                        (x:num) IN
                        (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
                        (ring_1:(A)ring->A) (f:(A)ring) IN
                        (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
                        ~((ring_1:(A)ring->A) (f:(A)ring) =
                          (ring_0:(A)ring->A) (f:(A)ring)) /\
                        (ring_div:(A)ring->A->A->A) (f:(A)ring)
                        ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                        (x:num))
                        ((ring_1:(A)ring->A) (f:(A)ring)) =
                        (ring_of_num:(A)ring->num->A) (f:(A)ring)
                        (x:num) [38]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [RING_DIV_1; RING_OF_NUM; RING_1; FIELD_NONTRIVIAL]),7,6,5,4,34,33,32,37,36;
                        (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                        (f:(A)ring)
                        ((SOME:A#A->(A#A)option)
                        ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                         (x:num),
                         (y:A)))
                        ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                         (x:num),
                         (ring_1:(A)ring->A) (f:(A)ring)) [39]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [montgomery_xz]),7,6,5,4,34,33,32,37,36,38;
                        (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                        (f:(A)ring)
                        ((SOME:A#A->(A#A)option)
                        ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                         (x:num),
                         (y:A)))
                        ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                         (x:num),
                         (ring_1:(A)ring->A) (f:(A)ring))
                        ==> (let ((X:int),(Z:int)),(X':int),(Z':int) =
                                 (x25519_ladderstep:bool->int#int->(int#int)#int#int->(int#int)#int#int)
                                 ((b:num) = 1)
                                 ((int_of_num:num->int)(x:num),
                                  (int_of_num:num->int)1)
                                 (((Xn:int),(Zn:int)),
                                  (Xm:int),
                                  (Zm:int)) in
                             (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                             (f:(A)ring)
                             ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                              ((curve25519x_group:(A)ring->((A#A)option)group)
                              (f:(A)ring))
                              ((SOME:A#A->(A#A)option)
                              ((ring_of_num:(A)ring->num->A)
                               (f:(A)ring)
                               (x:num),
                               (y:A)))
                             (2 * (m:num) + (b:num)))
                             ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                              (X:int),
                              (ring_of_int:(A)ring->int->A) (f:(A)ring)
                              (Z:int)) /\
                             (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                             (f:(A)ring)
                             ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                              ((curve25519x_group:(A)ring->((A#A)option)group)
                              (f:(A)ring))
                              ((SOME:A#A->(A#A)option)
                              ((ring_of_num:(A)ring->num->A)
                               (f:(A)ring)
                               (x:num),
                               (y:A)))
                             ((2 * (m:num) + (b:num)) + 1))
                             ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                              (X':int),
                              (ring_of_int:(A)ring->int->A) (f:(A)ring)
                              (Z':int))) [40]
                        proof
                          assume (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                 (f:(A)ring)
                                 ((SOME:A#A->(A#A)option)
                                 ((ring_of_num:(A)ring->num->A)
                                  (f:(A)ring)
                                  (x:num),
                                  (y:A)))
                                 ((ring_of_num:(A)ring->num->A)
                                  (f:(A)ring)
                                  (x:num),
                                  (ring_1:(A)ring->A) (f:(A)ring)) [41];
                          (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                          (f:(A)ring)
                          ((SOME:A#A->(A#A)option)
                          ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                           (x:num),
                           (y:A)))
                          ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                           (x:num),
                           (ring_1:(A)ring->A) (f:(A)ring))
                          ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                              (f:(A)ring)
                              ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                               ((curve25519x_group:(A)ring->((A#A)option)group)
                               (f:(A)ring))
                               ((SOME:A#A->(A#A)option)
                               ((ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                (x:num),
                                (y:A)))
                              ((m:num) + 1))
                              ((ring_of_int:(A)ring->int->A)
                               (f:(A)ring)
                               (Xm:int),
                               (ring_of_int:(A)ring->int->A)
                               (f:(A)ring)
                               (Zm:int))
                          ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                              (f:(A)ring)
                              ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                               ((curve25519x_group:(A)ring->((A#A)option)group)
                               (f:(A)ring))
                               ((SOME:A#A->(A#A)option)
                               ((ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                (x:num),
                                (y:A)))
                              (m:num))
                              ((ring_of_int:(A)ring->int->A)
                               (f:(A)ring)
                               (Xn:int),
                               (ring_of_int:(A)ring->int->A)
                               (f:(A)ring)
                               (Zn:int))
                          ==> (2 * (m:num) + 1) DIV 2 = (m:num)
                          ==> ~(2 * (m:num) + 1 = 0)
                          ==> (let ((X:int),(Z:int)),(X':int),(Z':int) =
                                   (x25519_ladderstep:bool->int#int->(int#int)#int#int->(int#int)#int#int)
                                   (1 = 1)
                                   ((int_of_num:num->int)(x:num),
                                    (int_of_num:num->int)1)
                                   (((Xn:int),(Zn:int)),
                                    (Xm:int),
                                    (Zm:int)) in
                               (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                               (f:(A)ring)
                               ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                ((curve25519x_group:(A)ring->((A#A)option)group)
                                (f:(A)ring))
                                ((SOME:A#A->(A#A)option)
                                ((ring_of_num:(A)ring->num->A)
                                 (f:(A)ring)
                                 (x:num),
                                 (y:A)))
                               (2 * (m:num) + 1))
                               ((ring_of_int:(A)ring->int->A)
                                (f:(A)ring)
                                (X:int),
                                (ring_of_int:(A)ring->int->A)
                                (f:(A)ring)
                                (Z:int)) /\
                               (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                               (f:(A)ring)
                               ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                ((curve25519x_group:(A)ring->((A#A)option)group)
                                (f:(A)ring))
                                ((SOME:A#A->(A#A)option)
                                ((ring_of_num:(A)ring->num->A)
                                 (f:(A)ring)
                                 (x:num),
                                 (y:A)))
                               ((2 * (m:num) + 1) + 1))
                               ((ring_of_int:(A)ring->int->A)
                                (f:(A)ring)
                                (X':int),
                                (ring_of_int:(A)ring->int->A)
                                (f:(A)ring)
                                (Z':int))) [42]
                          proof
                            assume (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                   (f:(A)ring)
                                   ((SOME:A#A->(A#A)option)
                                   ((ring_of_num:(A)ring->num->A)
                                    (f:(A)ring)
                                    (x:num),
                                    (y:A)))
                                   ((ring_of_num:(A)ring->num->A)
                                    (f:(A)ring)
                                    (x:num),
                                    (ring_1:(A)ring->A) (f:(A)ring)) [43];
                            assume (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                   (f:(A)ring)
                                   ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                    ((curve25519x_group:(A)ring->((A#A)option)group)
                                    (f:(A)ring))
                                    ((SOME:A#A->(A#A)option)
                                    ((ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     (x:num),
                                     (y:A)))
                                   ((m:num) + 1))
                                   ((ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                    (Xm:int),
                                    (ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                    (Zm:int)) [44];
                            assume (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                   (f:(A)ring)
                                   ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                    ((curve25519x_group:(A)ring->((A#A)option)group)
                                    (f:(A)ring))
                                    ((SOME:A#A->(A#A)option)
                                    ((ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     (x:num),
                                     (y:A)))
                                   (m:num))
                                   ((ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                    (Xn:int),
                                    (ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                    (Zn:int)) [45];
                            assume (2 * (m:num) + 1) DIV 2 = (m:num) [46];
                            assume ~(2 * (m:num) + 1 = 0) [47];
                            !(X:int) (Z:int) (X':int) (Z':int).
                                (montgomery_xzdiffadd:(int)ring#int#int->int#int->int#int->int#int->int#int)
                                (curve25519:(int)ring#int#int)
                                ((int_of_num:num->int)(x:num),
                                 (int_of_num:num->int)1)
                                ((Xm:int),(Zm:int))
                                ((Xn:int),(Zn:int)),
                                (montgomery_xzdouble:(int)ring#int#int->int#int->int#int)
                                (curve25519:(int)ring#int#int)
                                ((Xm:int),(Zm:int)) =
                                ((X:int),(Z:int)),(X':int),(Z':int)
                                ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                    (f:(A)ring)
                                    ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                     ((curve25519x_group:(A)ring->((A#A)option)group)
                                     (f:(A)ring))
                                     ((SOME:A#A->(A#A)option)
                                     ((ring_of_num:(A)ring->num->A)
                                      (f:(A)ring)
                                      (x:num),
                                      (y:A)))
                                    (2 * (m:num) + 1))
                                    ((ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                     (X:int),
                                     (ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                     (Z:int)) /\
                                    (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                    (f:(A)ring)
                                    ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                     ((curve25519x_group:(A)ring->((A#A)option)group)
                                     (f:(A)ring))
                                     ((SOME:A#A->(A#A)option)
                                     ((ring_of_num:(A)ring->num->A)
                                      (f:(A)ring)
                                      (x:num),
                                      (y:A)))
                                    ((2 * (m:num) + 1) + 1))
                                    ((ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                     (X':int),
                                     (ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                     (Z':int)) [48]
                            proof
                              let X Z X' Z' be int;
                              assume (montgomery_xzdiffadd:(int)ring#int#int->int#int->int#int->int#int->int#int)
                                     (curve25519:(int)ring#int#int)
                                     ((int_of_num:num->int)(x:num),
                                      (int_of_num:num->int)1)
                                     ((Xm:int),(Zm:int))
                                     ((Xn:int),(Zn:int)),
                                     (montgomery_xzdouble:(int)ring#int#int->int#int->int#int)
                                     (curve25519:(int)ring#int#int)
                                     ((Xm:int),(Zm:int)) =
                                     ((X:int),(Z:int)),
                                     (X':int),
                                     (Z':int) [49];
                              (int_mul:int->int->int)
                              ((int_mul:int->int->int)
                               ((int_of_num:num->int)4)
                              ((int_of_num:num->int)1))
                              ((int_pow:int->num->int)
                               ((int_sub:int->int->int)
                                ((int_mul:int->int->int) (Xm:int)
                                (Xn:int))
                               ((int_mul:int->int->int) (Zm:int)
                               (Zn:int)))
                              2) rem
                              (int_of_num:num->int)(p_25519:num) =
                              (int_mul:int->int->int)
                              ((int_mul:int->int->int)
                               ((int_of_num:num->int)4)
                              ((int_of_num:num->int)1))
                              ((int_pow:int->num->int)
                               ((int_sub:int->int->int)
                                ((int_mul:int->int->int) (Xm:int)
                                (Xn:int))
                               ((int_mul:int->int->int) (Zm:int)
                               (Zn:int)))
                              2) rem
                              (int_of_num:num->int)(p_25519:num) /\
                              (int_mul:int->int->int)
                              ((int_mul:int->int->int)
                               ((int_of_num:num->int)4)
                              ((int_of_num:num->int)(x:num)))
                              ((int_pow:int->num->int)
                               ((int_sub:int->int->int)
                                ((int_mul:int->int->int) (Xm:int)
                                (Zn:int))
                               ((int_mul:int->int->int) (Xn:int)
                               (Zm:int)))
                              2) rem
                              (int_of_num:num->int)(p_25519:num) =
                              (int_mul:int->int->int)
                              ((int_mul:int->int->int)
                               ((int_of_num:num->int)4)
                              ((int_of_num:num->int)(x:num)))
                              ((int_pow:int->num->int)
                               ((int_sub:int->int->int)
                                ((int_mul:int->int->int) (Xm:int)
                                (Zn:int))
                               ((int_mul:int->int->int) (Xn:int)
                               (Zm:int)))
                              2) rem
                              (int_of_num:num->int)(p_25519:num) [50]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),7,6,5,4,47,46,45,44,43;
                              (int_mul:int->int->int)
                              ((int_mul:int->int->int)
                               ((int_of_num:num->int)4)
                              ((int_of_num:num->int)1))
                              ((int_pow:int->num->int)
                               ((int_sub:int->int->int)
                                ((int_mul:int->int->int) (Xm:int)
                                (Xn:int))
                               ((int_mul:int->int->int) (Zm:int)
                               (Zn:int)))
                              2) rem
                              (int_of_num:num->int)(p_25519:num) =
                              (int_mul:int->int->int)
                              ((int_mul:int->int->int)
                               ((int_of_num:num->int)4 rem
                                (int_of_num:num->int)(p_25519:num))
                               ((int_of_num:num->int)1) rem
                               (int_of_num:num->int)(p_25519:num))
                              ((int_pow:int->num->int)
                               ((int_sub:int->int->int)
                                ((int_mul:int->int->int) (Xm:int)
                                 (Xn:int) rem
                                 (int_of_num:num->int)(p_25519:num))
                                ((int_mul:int->int->int) (Zm:int)
                                 (Zn:int) rem
                                 (int_of_num:num->int)(p_25519:num)) rem
                                (int_of_num:num->int)(p_25519:num))
                               2 rem
                               (int_of_num:num->int)(p_25519:num)) rem
                              (int_of_num:num->int)(p_25519:num) rem
                              (int_of_num:num->int)(p_25519:num) /\
                              (int_mul:int->int->int)
                              ((int_mul:int->int->int)
                               ((int_of_num:num->int)4)
                              ((int_of_num:num->int)(x:num)))
                              ((int_pow:int->num->int)
                               ((int_sub:int->int->int)
                                ((int_mul:int->int->int) (Xm:int)
                                (Zn:int))
                               ((int_mul:int->int->int) (Xn:int)
                               (Zm:int)))
                              2) rem
                              (int_of_num:num->int)(p_25519:num) =
                              (int_mul:int->int->int)
                              ((int_mul:int->int->int)
                               ((int_of_num:num->int)4 rem
                                (int_of_num:num->int)(p_25519:num))
                               ((int_of_num:num->int)(x:num)) rem
                               (int_of_num:num->int)(p_25519:num))
                              ((int_pow:int->num->int)
                               ((int_sub:int->int->int)
                                ((int_mul:int->int->int) (Xm:int)
                                 (Zn:int) rem
                                 (int_of_num:num->int)(p_25519:num))
                                ((int_mul:int->int->int) (Xn:int)
                                 (Zm:int) rem
                                 (int_of_num:num->int)(p_25519:num)) rem
                                (int_of_num:num->int)(p_25519:num))
                               2 rem
                               (int_of_num:num->int)(p_25519:num)) rem
                              (int_of_num:num->int)(p_25519:num) rem
                              (int_of_num:num->int)(p_25519:num) [51]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC INT_REM_DOWN_CONV),7,6,5,4,47,46,45,44,43,50;
                              ((int_mul:int->int->int)
                               ((int_mul:int->int->int)
                                ((int_of_num:num->int)4)
                               ((int_of_num:num->int)1))
                               ((int_pow:int->num->int)
                                ((int_sub:int->int->int)
                                 ((int_mul:int->int->int) (Xm:int)
                                 (Xn:int))
                                ((int_mul:int->int->int) (Zm:int)
                                (Zn:int)))
                               2) ==
                               (int_mul:int->int->int)
                               ((int_mul:int->int->int)
                                ((int_of_num:num->int)4 rem
                                 (int_of_num:num->int)(p_25519:num))
                                ((int_of_num:num->int)1) rem
                                (int_of_num:num->int)(p_25519:num))
                               ((int_pow:int->num->int)
                                ((int_sub:int->int->int)
                                 ((int_mul:int->int->int) (Xm:int)
                                  (Xn:int) rem
                                  (int_of_num:num->int)(p_25519:num))
                                 ((int_mul:int->int->int) (Zm:int)
                                  (Zn:int) rem
                                  (int_of_num:num->int)(p_25519:num)) rem
                                 (int_of_num:num->int)(p_25519:num))
                                2 rem
                                (int_of_num:num->int)(p_25519:num)) rem
                               (int_of_num:num->int)(p_25519:num))
                              ((int_mod:int->int->int->bool)
                              ((int_of_num:num->int)((ring_char:(A)ring->num)
                                                    (f:(A)ring)))) /\
                              ((int_mul:int->int->int)
                               ((int_mul:int->int->int)
                                ((int_of_num:num->int)4)
                               ((int_of_num:num->int)(x:num)))
                               ((int_pow:int->num->int)
                                ((int_sub:int->int->int)
                                 ((int_mul:int->int->int) (Xm:int)
                                 (Zn:int))
                                ((int_mul:int->int->int) (Xn:int)
                                (Zm:int)))
                               2) ==
                               (int_mul:int->int->int)
                               ((int_mul:int->int->int)
                                ((int_of_num:num->int)4 rem
                                 (int_of_num:num->int)(p_25519:num))
                                ((int_of_num:num->int)(x:num)) rem
                                (int_of_num:num->int)(p_25519:num))
                               ((int_pow:int->num->int)
                                ((int_sub:int->int->int)
                                 ((int_mul:int->int->int) (Xm:int)
                                  (Zn:int) rem
                                  (int_of_num:num->int)(p_25519:num))
                                 ((int_mul:int->int->int) (Xn:int)
                                  (Zm:int) rem
                                  (int_of_num:num->int)(p_25519:num)) rem
                                 (int_of_num:num->int)(p_25519:num))
                                2 rem
                                (int_of_num:num->int)(p_25519:num)) rem
                               (int_of_num:num->int)(p_25519:num))
                              ((int_mod:int->int->int->bool)
                              ((int_of_num:num->int)((ring_char:(A)ring->num)
                                                    (f:(A)ring)))) [52]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM INT_REM_EQ]),7,6,5,4,47,46,45,44,43,51;
                              (ring_of_int:(A)ring->int->A) (f:(A)ring)
                              ((int_mul:int->int->int)
                               ((int_mul:int->int->int)
                                ((int_of_num:num->int)4)
                               ((int_of_num:num->int)1))
                              ((int_pow:int->num->int)
                               ((int_sub:int->int->int)
                                ((int_mul:int->int->int) (Xm:int)
                                (Xn:int))
                               ((int_mul:int->int->int) (Zm:int)
                               (Zn:int)))
                              2)) =
                              (ring_of_int:(A)ring->int->A) (f:(A)ring)
                              ((ring_mul:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((ring_of_int:(int)ring->int->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                ((int_of_num:num->int)4))
                               ((int_of_num:num->int)1))
                              ((ring_pow:(int)ring->int->num->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_sub:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((ring_mul:(int)ring->int->int->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                 (Xm:int)
                                (Xn:int))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Zm:int)
                               (Zn:int)))
                              2)) /\
                              (ring_of_int:(A)ring->int->A) (f:(A)ring)
                              ((int_mul:int->int->int)
                               ((int_mul:int->int->int)
                                ((int_of_num:num->int)4)
                               ((int_of_num:num->int)(x:num)))
                              ((int_pow:int->num->int)
                               ((int_sub:int->int->int)
                                ((int_mul:int->int->int) (Xm:int)
                                (Zn:int))
                               ((int_mul:int->int->int) (Xn:int)
                               (Zm:int)))
                              2)) =
                              (ring_of_int:(A)ring->int->A) (f:(A)ring)
                              ((ring_mul:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((ring_of_int:(int)ring->int->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                ((int_of_num:num->int)4))
                               ((int_of_num:num->int)(x:num)))
                              ((ring_pow:(int)ring->int->num->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_sub:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((ring_mul:(int)ring->int->int->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                 (Xm:int)
                                (Zn:int))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Xn:int)
                               (Zm:int)))
                              2)) [53]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INTEGER_MOD_RING_CLAUSES; RING_OF_INT_EQ]),7,6,5,4,47,46,45,44,43,52;
                              (ring_mul:(A)ring->A->A->A) (f:(A)ring)
                              ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
                               ((ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                               4)
                              ((ring_1:(A)ring->A) (f:(A)ring)))
                              ((ring_pow:(A)ring->A->num->A)
                               (f:(A)ring)
                               ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
                                ((ring_mul:(A)ring->A->A->A)
                                 (f:(A)ring)
                                 ((ring_of_int:(A)ring->int->A)
                                  (f:(A)ring)
                                 (Xm:int))
                                ((ring_of_int:(A)ring->int->A)
                                 (f:(A)ring)
                                (Xn:int)))
                               ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
                                ((ring_of_int:(A)ring->int->A)
                                 (f:(A)ring)
                                (Zm:int))
                               ((ring_of_int:(A)ring->int->A)
                                (f:(A)ring)
                               (Zn:int))))
                              2) =
                              (ring_of_int:(A)ring->int->A) (f:(A)ring)
                              ((ring_mul:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((ring_of_num:(int)ring->num->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                4)
                               ((int_of_num:num->int)1))
                              ((ring_pow:(int)ring->int->num->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_sub:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((ring_mul:(int)ring->int->int->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                 (Xm:int)
                                (Xn:int))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Zm:int)
                               (Zn:int)))
                              2)) /\
                              (ring_mul:(A)ring->A->A->A) (f:(A)ring)
                              ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
                               ((ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                               4)
                              ((ring_of_num:(A)ring->num->A)
                               (f:(A)ring)
                              (x:num)))
                              ((ring_pow:(A)ring->A->num->A)
                               (f:(A)ring)
                               ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
                                ((ring_mul:(A)ring->A->A->A)
                                 (f:(A)ring)
                                 ((ring_of_int:(A)ring->int->A)
                                  (f:(A)ring)
                                 (Xm:int))
                                ((ring_of_int:(A)ring->int->A)
                                 (f:(A)ring)
                                (Zn:int)))
                               ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
                                ((ring_of_int:(A)ring->int->A)
                                 (f:(A)ring)
                                (Xn:int))
                               ((ring_of_int:(A)ring->int->A)
                                (f:(A)ring)
                               (Zm:int))))
                              2) =
                              (ring_of_int:(A)ring->int->A) (f:(A)ring)
                              ((ring_mul:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((ring_of_num:(int)ring->num->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                4)
                               ((int_of_num:num->int)(x:num)))
                              ((ring_pow:(int)ring->int->num->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_sub:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((ring_mul:(int)ring->int->int->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                 (Xm:int)
                                (Zn:int))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Xn:int)
                               (Zm:int)))
                              2)) [54]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [RING_OF_INT_CLAUSES; GSYM RING_OF_INT_OF_NUM]),7,6,5,4,47,46,45,44,43,53;
                              ((ring_mul:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((ring_of_num:(int)ring->num->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                4)
                               ((int_of_num:num->int)1))
                               ((ring_pow:(int)ring->int->num->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((ring_sub:(int)ring->int->int->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                 ((ring_mul:(int)ring->int->int->int)
                                  ((integer_mod_ring:num->(int)ring)
                                  (p_25519:num))
                                  (Xm:int)
                                 (Xn:int))
                                ((ring_mul:(int)ring->int->int->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                 (Zm:int)
                                (Zn:int)))
                               2) =
                               (X:int) /\
                               (ring_mul:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((ring_of_num:(int)ring->num->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                4)
                               ((int_of_num:num->int)(x:num)))
                               ((ring_pow:(int)ring->int->num->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((ring_sub:(int)ring->int->int->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                 ((ring_mul:(int)ring->int->int->int)
                                  ((integer_mod_ring:num->(int)ring)
                                  (p_25519:num))
                                  (Xm:int)
                                 (Zn:int))
                                ((ring_mul:(int)ring->int->int->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                 (Xn:int)
                                (Zm:int)))
                               2) =
                               (Z:int)) /\
                              (ring_pow:(int)ring->int->num->int)
                              ((integer_mod_ring:num->(int)ring)
                              (p_25519:num))
                              ((ring_sub:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_pow:(int)ring->int->num->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Xm:int)
                               2)
                              ((ring_pow:(int)ring->int->num->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               (Zm:int)
                              2))
                              2 =
                              (X':int) /\
                              (ring_mul:(int)ring->int->int->int)
                              ((integer_mod_ring:num->(int)ring)
                              (p_25519:num))
                              ((ring_mul:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_of_num:(int)ring->num->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                               4)
                              ((ring_mul:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               (Xm:int)
                              (Zm:int)))
                              ((ring_add:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_pow:(int)ring->int->num->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Xm:int)
                               2)
                              ((ring_add:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((int_of_num:num->int)(A_25519:num))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Xm:int)
                               (Zm:int)))
                              ((ring_pow:(int)ring->int->num->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               (Zm:int)
                              2))) =
                              (Z':int)
                              ==> (ring_mul:(A)ring->A->A->A)
                                  (f:(A)ring)
                                  ((ring_mul:(A)ring->A->A->A)
                                   (f:(A)ring)
                                   ((ring_of_num:(A)ring->num->A)
                                    (f:(A)ring)
                                   4)
                                  ((ring_1:(A)ring->A) (f:(A)ring)))
                                  ((ring_pow:(A)ring->A->num->A)
                                   (f:(A)ring)
                                   ((ring_sub:(A)ring->A->A->A)
                                    (f:(A)ring)
                                    ((ring_mul:(A)ring->A->A->A)
                                     (f:(A)ring)
                                     ((ring_of_int:(A)ring->int->A)
                                      (f:(A)ring)
                                     (Xm:int))
                                    ((ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                    (Xn:int)))
                                   ((ring_mul:(A)ring->A->A->A)
                                    (f:(A)ring)
                                    ((ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                    (Zm:int))
                                   ((ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                   (Zn:int))))
                                  2) =
                                  (ring_of_int:(A)ring->int->A)
                                  (f:(A)ring)
                                  (X:int) /\
                                  (ring_mul:(A)ring->A->A->A)
                                  (f:(A)ring)
                                  ((ring_mul:(A)ring->A->A->A)
                                   (f:(A)ring)
                                   ((ring_of_num:(A)ring->num->A)
                                    (f:(A)ring)
                                   4)
                                  ((ring_of_num:(A)ring->num->A)
                                   (f:(A)ring)
                                  (x:num)))
                                  ((ring_pow:(A)ring->A->num->A)
                                   (f:(A)ring)
                                   ((ring_sub:(A)ring->A->A->A)
                                    (f:(A)ring)
                                    ((ring_mul:(A)ring->A->A->A)
                                     (f:(A)ring)
                                     ((ring_of_int:(A)ring->int->A)
                                      (f:(A)ring)
                                     (Xm:int))
                                    ((ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                    (Zn:int)))
                                   ((ring_mul:(A)ring->A->A->A)
                                    (f:(A)ring)
                                    ((ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                    (Xn:int))
                                   ((ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                   (Zm:int))))
                                  2) =
                                  (ring_of_int:(A)ring->int->A)
                                  (f:(A)ring)
                                  (Z:int) [55]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ((o) SUBST1_TAC SYM))),7,6,5,4,47,46,45,44,43,54;
                              (ring_mul:(int)ring->int->int->int)
                              ((integer_mod_ring:num->(int)ring)
                              (p_25519:num))
                              ((ring_mul:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_of_num:(int)ring->num->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                               4)
                              ((int_of_num:num->int)1))
                              ((ring_pow:(int)ring->int->num->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_sub:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((ring_mul:(int)ring->int->int->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                 (Xm:int)
                                (Xn:int))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Zm:int)
                               (Zn:int)))
                              2),
                              (ring_mul:(int)ring->int->int->int)
                              ((integer_mod_ring:num->(int)ring)
                              (p_25519:num))
                              ((ring_mul:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_of_num:(int)ring->num->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                               4)
                              ((int_of_num:num->int)(x:num)))
                              ((ring_pow:(int)ring->int->num->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_sub:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((ring_mul:(int)ring->int->int->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                 (Xm:int)
                                (Zn:int))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Xn:int)
                               (Zm:int)))
                              2) =
                              (X:int),(Z:int) /\
                              (ring_pow:(int)ring->int->num->int)
                              ((integer_mod_ring:num->(int)ring)
                              (p_25519:num))
                              ((ring_sub:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_pow:(int)ring->int->num->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Xm:int)
                               2)
                              ((ring_pow:(int)ring->int->num->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               (Zm:int)
                              2))
                              2,
                              (ring_mul:(int)ring->int->int->int)
                              ((integer_mod_ring:num->(int)ring)
                              (p_25519:num))
                              ((ring_mul:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_of_num:(int)ring->num->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                               4)
                              ((ring_mul:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               (Xm:int)
                              (Zm:int)))
                              ((ring_add:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_pow:(int)ring->int->num->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Xm:int)
                               2)
                              ((ring_add:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((int_of_num:num->int)(A_25519:num))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Xm:int)
                               (Zm:int)))
                              ((ring_pow:(int)ring->int->num->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               (Zm:int)
                              2))) =
                              (X':int),(Z':int)
                              ==> (ring_mul:(A)ring->A->A->A)
                                  (f:(A)ring)
                                  ((ring_mul:(A)ring->A->A->A)
                                   (f:(A)ring)
                                   ((ring_of_num:(A)ring->num->A)
                                    (f:(A)ring)
                                   4)
                                  ((ring_1:(A)ring->A) (f:(A)ring)))
                                  ((ring_pow:(A)ring->A->num->A)
                                   (f:(A)ring)
                                   ((ring_sub:(A)ring->A->A->A)
                                    (f:(A)ring)
                                    ((ring_mul:(A)ring->A->A->A)
                                     (f:(A)ring)
                                     ((ring_of_int:(A)ring->int->A)
                                      (f:(A)ring)
                                     (Xm:int))
                                    ((ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                    (Xn:int)))
                                   ((ring_mul:(A)ring->A->A->A)
                                    (f:(A)ring)
                                    ((ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                    (Zm:int))
                                   ((ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                   (Zn:int))))
                                  2),
                                  (ring_mul:(A)ring->A->A->A)
                                  (f:(A)ring)
                                  ((ring_mul:(A)ring->A->A->A)
                                   (f:(A)ring)
                                   ((ring_of_num:(A)ring->num->A)
                                    (f:(A)ring)
                                   4)
                                  ((ring_of_num:(A)ring->num->A)
                                   (f:(A)ring)
                                  (x:num)))
                                  ((ring_pow:(A)ring->A->num->A)
                                   (f:(A)ring)
                                   ((ring_sub:(A)ring->A->A->A)
                                    (f:(A)ring)
                                    ((ring_mul:(A)ring->A->A->A)
                                     (f:(A)ring)
                                     ((ring_of_int:(A)ring->int->A)
                                      (f:(A)ring)
                                     (Xm:int))
                                    ((ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                    (Zn:int)))
                                   ((ring_mul:(A)ring->A->A->A)
                                    (f:(A)ring)
                                    ((ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                    (Xn:int))
                                   ((ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                   (Zm:int))))
                                  2) =
                                  (ring_of_int:(A)ring->int->A)
                                  (f:(A)ring)
                                  (X:int),
                                  (ring_of_int:(A)ring->int->A)
                                  (f:(A)ring)
                                  (Z:int) [56]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [PAIR_EQ; GSYM curve25519; curve25519x]),7,6,5,4,47,46,45,44,43,55;
                              (montgomery_xzdiffadd:(int)ring#int#int->int#int->int#int->int#int->int#int)
                              (curve25519:(int)ring#int#int)
                              ((int_of_num:num->int)(x:num),
                               (int_of_num:num->int)1)
                              ((Xm:int),(Zm:int))
                              ((Xn:int),(Zn:int)) =
                              (X:int),(Z:int) /\
                              (montgomery_xzdouble:(int)ring#int#int->int#int->int#int)
                              (curve25519:(int)ring#int#int)
                              ((Xm:int),(Zm:int)) =
                              (X':int),(Z':int)
                              ==> (montgomery_xzdiffadd:(A)ring#A#A->A#A->A#A->A#A->A#A)
                                  ((curve25519x:(A)ring->(A)ring#A#A)
                                  (f:(A)ring))
                                  ((ring_of_num:(A)ring->num->A)
                                   (f:(A)ring)
                                   (x:num),
                                   (ring_1:(A)ring->A) (f:(A)ring))
                                  ((ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (Xm:int),
                                   (ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (Zm:int))
                                  ((ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (Xn:int),
                                   (ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (Zn:int)) =
                                  (ring_of_int:(A)ring->int->A)
                                  (f:(A)ring)
                                  (X:int),
                                  (ring_of_int:(A)ring->int->A)
                                  (f:(A)ring)
                                  (Z:int) [57]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [montgomery_xzdiffadd; montgomery_xzdouble; curve25519; curve25519x]),7,6,5,4,47,46,45,44,43,56;
                              (montgomery_xzdiffadd:(A)ring#A#A->A#A->A#A->A#A->A#A)
                              ((curve25519x:(A)ring->(A)ring#A#A)
                              (f:(A)ring))
                              ((ring_of_num:(A)ring->num->A)
                               (f:(A)ring)
                               (x:num),
                               (ring_1:(A)ring->A) (f:(A)ring))
                              ((ring_of_int:(A)ring->int->A)
                               (f:(A)ring)
                               (Xm:int),
                               (ring_of_int:(A)ring->int->A)
                               (f:(A)ring)
                               (Zm:int))
                              ((ring_of_int:(A)ring->int->A)
                               (f:(A)ring)
                               (Xn:int),
                               (ring_of_int:(A)ring->int->A)
                               (f:(A)ring)
                               (Zn:int)) =
                              (ring_of_int:(A)ring->int->A) (f:(A)ring)
                              (X:int),
                              (ring_of_int:(A)ring->int->A) (f:(A)ring)
                              (Z:int) [58]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [PAIR_EQ]))),7,6,5,4,47,46,45,44,43,49,57;
                              (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                              (f:(A)ring)
                              ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                               ((curve25519x_group:(A)ring->((A#A)option)group)
                               (f:(A)ring))
                               ((SOME:A#A->(A#A)option)
                               ((ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                (x:num),
                                (y:A)))
                              (2 * (m:num) + 1))
                              ((montgomery_xzdiffadd:(A)ring#A#A->A#A->A#A->A#A->A#A)
                               ((curve25519x:(A)ring->(A)ring#A#A)
                               (f:(A)ring))
                               ((ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                (x:num),
                                (ring_1:(A)ring->A) (f:(A)ring))
                               ((ring_of_int:(A)ring->int->A)
                                (f:(A)ring)
                                (Xm:int),
                                (ring_of_int:(A)ring->int->A)
                                (f:(A)ring)
                                (Zm:int))
                              ((ring_of_int:(A)ring->int->A)
                               (f:(A)ring)
                               (Xn:int),
                               (ring_of_int:(A)ring->int->A)
                               (f:(A)ring)
                               (Zn:int))) =
                              (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                              (f:(A)ring)
                              ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                               ((curve25519x_group:(A)ring->((A#A)option)group)
                               (f:(A)ring))
                               ((SOME:A#A->(A#A)option)
                               ((ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                (x:num),
                                (y:A)))
                              (2 * (m:num) + 1))
                              ((ring_of_int:(A)ring->int->A)
                               (f:(A)ring)
                               (X:int),
                               (ring_of_int:(A)ring->int->A)
                               (f:(A)ring)
                               (Z:int)) [59]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),7,6,5,4,47,46,45,44,43,49,58;
                              (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                              (f:(A)ring)
                              ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                               ((curve25519x_group:(A)ring->((A#A)option)group)
                               (f:(A)ring))
                               ((SOME:A#A->(A#A)option)
                               ((ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                (x:num),
                                (y:A)))
                              (2 * (m:num) + 1))
                              ((montgomery_xzdiffadd:(A)ring#A#A->A#A->A#A->A#A->A#A)
                               ((curve25519x:(A)ring->(A)ring#A#A)
                               (f:(A)ring))
                               ((ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                (x:num),
                                (ring_1:(A)ring->A) (f:(A)ring))
                               ((ring_of_int:(A)ring->int->A)
                                (f:(A)ring)
                                (Xm:int),
                                (ring_of_int:(A)ring->int->A)
                                (f:(A)ring)
                                (Zm:int))
                              ((ring_of_int:(A)ring->int->A)
                               (f:(A)ring)
                               (Xn:int),
                               (ring_of_int:(A)ring->int->A)
                               (f:(A)ring)
                               (Zn:int)))
                              ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                  (f:(A)ring)
                                  ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                   ((curve25519x_group:(A)ring->((A#A)option)group)
                                   (f:(A)ring))
                                   ((SOME:A#A->(A#A)option)
                                   ((ring_of_num:(A)ring->num->A)
                                    (f:(A)ring)
                                    (x:num),
                                    (y:A)))
                                  (2 * (m:num) + 1))
                                  ((ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (X:int),
                                   (ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (Z:int)) [60]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_IMP),7,6,5,4,47,46,45,44,43,49,59;
                              ((ring_of_num:(A)ring->num->A)
                               (f:(A)ring)
                               (A_25519:num) IN
                               (ring_carrier:(A)ring->A->bool)
                               (f:(A)ring) /\
                               (ring_of_num:(A)ring->num->A)
                               (f:(A)ring)
                               1 IN
                               (ring_carrier:(A)ring->A->bool)
                               (f:(A)ring) /\
                               ~((ring_1:(A)ring->A) (f:(A)ring) =
                                 (ring_0:(A)ring->A) (f:(A)ring))
                               ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                   (f:(A)ring)
                                   ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                    ((curve25519x_group:(A)ring->((A#A)option)group)
                                    (f:(A)ring))
                                    ((SOME:A#A->(A#A)option)
                                    ((ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     (x:num),
                                     (y:A)))
                                   (2 * (m:num) + 1))
                                   ((montgomery_xzdiffadd:(A)ring#A#A->A#A->A#A->A#A->A#A)
                                    ((curve25519x:(A)ring->(A)ring#A#A)
                                    (f:(A)ring))
                                    ((ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     (x:num),
                                     (ring_1:(A)ring->A) (f:(A)ring))
                                    ((ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                     (Xm:int),
                                     (ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                     (Zm:int))
                                   ((ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                    (Xn:int),
                                    (ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                    (Zn:int))))
                              ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                  (f:(A)ring)
                                  ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                   ((curve25519x_group:(A)ring->((A#A)option)group)
                                   (f:(A)ring))
                                   ((SOME:A#A->(A#A)option)
                                   ((ring_of_num:(A)ring->num->A)
                                    (f:(A)ring)
                                    (x:num),
                                    (y:A)))
                                  (2 * (m:num) + 1))
                                  ((ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (X:int),
                                   (ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (Z:int)) [61]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [RING_OF_NUM; FIELD_NONTRIVIAL]),7,6,5,4,47,46,45,44,43,49,60;
                              (~(57896044618658097711785492504343953926634992332820282019728792003956564819949 =
                                 2) /\
                               ~(57896044618658097711785492504343953926634992332820282019728792003956564819949 =
                                 3) /\
                               (ring_of_num:(A)ring->num->A)
                               (f:(A)ring)
                               (A_25519:num) IN
                               (ring_carrier:(A)ring->A->bool)
                               (f:(A)ring) /\
                               (ring_of_num:(A)ring->num->A)
                               (f:(A)ring)
                               1 IN
                               (ring_carrier:(A)ring->A->bool)
                               (f:(A)ring) /\
                               ~((ring_1:(A)ring->A) (f:(A)ring) =
                                 (ring_0:(A)ring->A) (f:(A)ring))
                               ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                   (f:(A)ring)
                                   ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                    ((curve25519x_group:(A)ring->((A#A)option)group)
                                    (f:(A)ring))
                                    ((SOME:A#A->(A#A)option)
                                    ((ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     (x:num),
                                     (y:A)))
                                   (2 * (m:num) + 1))
                                   ((montgomery_xzdiffadd:(A)ring#A#A->A#A->A#A->A#A->A#A)
                                    ((curve25519x:(A)ring->(A)ring#A#A)
                                    (f:(A)ring))
                                    ((ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     (x:num),
                                     (ring_1:(A)ring->A) (f:(A)ring))
                                    ((ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                     (Xm:int),
                                     (ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                     (Zm:int))
                                   ((ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                    (Xn:int),
                                    (ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                    (Zn:int))))
                              ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                  (f:(A)ring)
                                  ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                   ((curve25519x_group:(A)ring->((A#A)option)group)
                                   (f:(A)ring))
                                   ((SOME:A#A->(A#A)option)
                                   ((ring_of_num:(A)ring->num->A)
                                    (f:(A)ring)
                                    (x:num),
                                    (y:A)))
                                  (2 * (m:num) + 1))
                                  ((ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (X:int),
                                   (ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (Z:int)) [62]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC NUM_REDUCE_CONV),7,6,5,4,47,46,45,44,43,49,61;
                              (~((p_25519:num) = 2) /\
                               ~((p_25519:num) = 3) /\
                               (ring_of_num:(A)ring->num->A)
                               (f:(A)ring)
                               (A_25519:num) IN
                               (ring_carrier:(A)ring->A->bool)
                               (f:(A)ring) /\
                               (ring_of_num:(A)ring->num->A)
                               (f:(A)ring)
                               1 IN
                               (ring_carrier:(A)ring->A->bool)
                               (f:(A)ring) /\
                               ~((ring_1:(A)ring->A) (f:(A)ring) =
                                 (ring_0:(A)ring->A) (f:(A)ring))
                               ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                   (f:(A)ring)
                                   ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                    ((curve25519x_group:(A)ring->((A#A)option)group)
                                    (f:(A)ring))
                                    ((SOME:A#A->(A#A)option)
                                    ((ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     (x:num),
                                     (y:A)))
                                   (2 * (m:num) + 1))
                                   ((montgomery_xzdiffadd:(A)ring#A#A->A#A->A#A->A#A->A#A)
                                    ((curve25519x:(A)ring->(A)ring#A#A)
                                    (f:(A)ring))
                                    ((ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     (x:num),
                                     (ring_1:(A)ring->A) (f:(A)ring))
                                    ((ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                     (Xm:int),
                                     (ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                     (Zm:int))
                                   ((ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                    (Xn:int),
                                    (ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                    (Zn:int))))
                              ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                  (f:(A)ring)
                                  ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                   ((curve25519x_group:(A)ring->((A#A)option)group)
                                   (f:(A)ring))
                                   ((SOME:A#A->(A#A)option)
                                   ((ring_of_num:(A)ring->num->A)
                                    (f:(A)ring)
                                    (x:num),
                                    (y:A)))
                                  (2 * (m:num) + 1))
                                  ((ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (X:int),
                                   (ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (Z:int)) [63]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [p_25519]),7,6,5,4,47,46,45,44,43,49,62;
                              (~((p_25519:num) = 2) /\
                               ~((p_25519:num) = 3) /\
                               (ring_of_num:(A)ring->num->A)
                               (f:(A)ring)
                               (A_25519:num) IN
                               (ring_carrier:(A)ring->A->bool)
                               (f:(A)ring) /\
                               (ring_of_num:(A)ring->num->A)
                               (f:(A)ring)
                               1 IN
                               (ring_carrier:(A)ring->A->bool)
                               (f:(A)ring) /\
                               (montgomery_nonsingular:(A)ring#A#A->bool)
                               ((curve25519x:(A)ring->(A)ring#A#A)
                               (f:(A)ring)) /\
                               ~((ring_1:(A)ring->A) (f:(A)ring) =
                                 (ring_0:(A)ring->A) (f:(A)ring))
                               ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                   (f:(A)ring)
                                   ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                    ((curve25519x_group:(A)ring->((A#A)option)group)
                                    (f:(A)ring))
                                    ((SOME:A#A->(A#A)option)
                                    ((ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     (x:num),
                                     (y:A)))
                                   (2 * (m:num) + 1))
                                   ((montgomery_xzdiffadd:(A)ring#A#A->A#A->A#A->A#A->A#A)
                                    ((curve25519x:(A)ring->(A)ring#A#A)
                                    (f:(A)ring))
                                    ((ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     (x:num),
                                     (ring_1:(A)ring->A) (f:(A)ring))
                                    ((ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                     (Xm:int),
                                     (ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                     (Zm:int))
                                   ((ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                    (Xn:int),
                                    (ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                    (Zn:int))))
                              ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                  (f:(A)ring)
                                  ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                   ((curve25519x_group:(A)ring->((A#A)option)group)
                                   (f:(A)ring))
                                   ((SOME:A#A->(A#A)option)
                                   ((ring_of_num:(A)ring->num->A)
                                    (f:(A)ring)
                                    (x:num),
                                    (y:A)))
                                  (2 * (m:num) + 1))
                                  ((ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (X:int),
                                   (ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (Z:int)) [64]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [MONTGOMERY_NONSINGULAR_CURVE25519X]),7,6,5,4,47,46,45,44,43,49,63;
                              ((field:(A)ring->bool) (f:(A)ring) /\
                               ~((ring_char:(A)ring->num) (f:(A)ring) =
                                 2) /\
                               ~((ring_char:(A)ring->num) (f:(A)ring) =
                                 3) /\
                               (ring_of_num:(A)ring->num->A)
                               (f:(A)ring)
                               (A_25519:num) IN
                               (ring_carrier:(A)ring->A->bool)
                               (f:(A)ring) /\
                               (ring_of_num:(A)ring->num->A)
                               (f:(A)ring)
                               1 IN
                               (ring_carrier:(A)ring->A->bool)
                               (f:(A)ring) /\
                               (montgomery_nonsingular:(A)ring#A#A->bool)
                               ((f:(A)ring),
                                (ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                (A_25519:num),
                                (ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                1) /\
                               ~((FST:A#A->A)
                                 ((ring_of_num:(A)ring->num->A)
                                  (f:(A)ring)
                                  (x:num),
                                  (ring_1:(A)ring->A) (f:(A)ring)) =
                                 (ring_0:(A)ring->A) (f:(A)ring)) /\
                               ~((SND:A#A->A)
                                 ((ring_of_num:(A)ring->num->A)
                                  (f:(A)ring)
                                  (x:num),
                                  (ring_1:(A)ring->A) (f:(A)ring)) =
                                 (ring_0:(A)ring->A) (f:(A)ring)) /\
                               (SOME:A#A->(A#A)option)
                               ((ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                (x:num),
                                (y:A)) IN
                               (group_carrier:((A#A)option)group->(A#A)option->bool)
                               ((montgomery_group:(A)ring#A#A->((A#A)option)group)
                               ((f:(A)ring),
                                (ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                (A_25519:num),
                                (ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                1)) /\
                               (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                               (f:(A)ring)
                               ((SOME:A#A->(A#A)option)
                               ((ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                (x:num),
                                (y:A)))
                               ((ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                (x:num),
                                (ring_1:(A)ring->A) (f:(A)ring)) /\
                               (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                               (f:(A)ring)
                               ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                ((montgomery_group:(A)ring#A#A->((A#A)option)group)
                                ((f:(A)ring),
                                 (ring_of_num:(A)ring->num->A)
                                 (f:(A)ring)
                                 (A_25519:num),
                                 (ring_of_num:(A)ring->num->A)
                                 (f:(A)ring)
                                 1))
                                ((SOME:A#A->(A#A)option)
                                ((ring_of_num:(A)ring->num->A)
                                 (f:(A)ring)
                                 (x:num),
                                 (y:A)))
                               ((m:num) + 1))
                               ((ring_of_int:(A)ring->int->A)
                                (f:(A)ring)
                                (Xm:int),
                                (ring_of_int:(A)ring->int->A)
                                (f:(A)ring)
                                (Zm:int)) /\
                               (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                               (f:(A)ring)
                               ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                ((montgomery_group:(A)ring#A#A->((A#A)option)group)
                                ((f:(A)ring),
                                 (ring_of_num:(A)ring->num->A)
                                 (f:(A)ring)
                                 (A_25519:num),
                                 (ring_of_num:(A)ring->num->A)
                                 (f:(A)ring)
                                 1))
                                ((SOME:A#A->(A#A)option)
                                ((ring_of_num:(A)ring->num->A)
                                 (f:(A)ring)
                                 (x:num),
                                 (y:A)))
                               (m:num))
                               ((ring_of_int:(A)ring->int->A)
                                (f:(A)ring)
                                (Xn:int),
                                (ring_of_int:(A)ring->int->A)
                                (f:(A)ring)
                                (Zn:int))
                               ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                   (f:(A)ring)
                                   ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                    ((montgomery_group:(A)ring#A#A->((A#A)option)group)
                                    ((f:(A)ring),
                                     (ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     (A_25519:num),
                                     (ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     1))
                                    ((SOME:A#A->(A#A)option)
                                    ((ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     (x:num),
                                     (y:A)))
                                   (2 * (m:num) + 1))
                                   ((montgomery_xzdiffadd:(A)ring#A#A->A#A->A#A->A#A->A#A)
                                    ((f:(A)ring),
                                     (ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     (A_25519:num),
                                     (ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     1)
                                    ((ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     (x:num),
                                     (ring_1:(A)ring->A) (f:(A)ring))
                                    ((ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                     (Xm:int),
                                     (ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                     (Zm:int))
                                   ((ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                    (Xn:int),
                                    (ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                    (Zn:int))))
                              ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                  (f:(A)ring)
                                  ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                   ((curve25519x_group:(A)ring->((A#A)option)group)
                                   (f:(A)ring))
                                   ((SOME:A#A->(A#A)option)
                                   ((ring_of_num:(A)ring->num->A)
                                    (f:(A)ring)
                                    (x:num),
                                    (y:A)))
                                  (2 * (m:num) + 1))
                                  ((ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (X:int),
                                   (ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (Z:int)) [65]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM curve25519x; GSYM curve25519x_group]),7,6,5,4,47,46,45,44,43,49,64;
                              (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                              (f:(A)ring)
                              ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                               ((curve25519x_group:(A)ring->((A#A)option)group)
                               (f:(A)ring))
                               ((SOME:A#A->(A#A)option)
                               ((ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                (x:num),
                                (y:A)))
                              (2 * (m:num) + 1))
                              ((ring_of_int:(A)ring->int->A)
                               (f:(A)ring)
                               (X:int),
                               (ring_of_int:(A)ring->int->A)
                               (f:(A)ring)
                               (Z:int)) [66] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "f:A ring";
     parse_term "ring_of_num f A_25519:A";
     parse_term "ring_of_num f 1:A";
     parse_term "SOME(ring_of_num f x,y):(A#A)option";
     parse_term "m:num";
     parse_term "(ring_of_num f x:A,ring_1 f)";
     parse_term "ring_of_int f Xm:A,ring_of_int f Zm";
     parse_term "ring_of_int f Xn:A,ring_of_int f Zn"]
     MONTGOMERY_XZDIFFADD_GROUP)),7,6,5,4,47,46,45,44,43,49,65;
                              (int_pow:int->num->int)
                              ((int_sub:int->int->int)
                               ((int_pow:int->num->int) (Xm:int) 2)
                              ((int_pow:int->num->int) (Zm:int) 2))
                              2 rem
                              (int_of_num:num->int)(p_25519:num) =
                              (int_pow:int->num->int)
                              ((int_sub:int->int->int)
                               ((int_pow:int->num->int) (Xm:int) 2)
                              ((int_pow:int->num->int) (Zm:int) 2))
                              2 rem
                              (int_of_num:num->int)(p_25519:num) /\
                              (int_mul:int->int->int)
                              ((int_mul:int->int->int)
                               ((int_of_num:num->int)4)
                              ((int_mul:int->int->int) (Xm:int)
                              (Zm:int)))
                              ((int_add:int->int->int)
                               ((int_pow:int->num->int) (Xm:int) 2)
                              ((int_add:int->int->int)
                               ((int_mul:int->int->int)
                                ((int_of_num:num->int)(A_25519:num))
                               ((int_mul:int->int->int) (Xm:int)
                               (Zm:int)))
                              ((int_pow:int->num->int) (Zm:int) 2))) rem
                              (int_of_num:num->int)(p_25519:num) =
                              (int_mul:int->int->int)
                              ((int_mul:int->int->int)
                               ((int_of_num:num->int)4)
                              ((int_mul:int->int->int) (Xm:int)
                              (Zm:int)))
                              ((int_add:int->int->int)
                               ((int_pow:int->num->int) (Xm:int) 2)
                              ((int_add:int->int->int)
                               ((int_mul:int->int->int)
                                ((int_of_num:num->int)(A_25519:num))
                               ((int_mul:int->int->int) (Xm:int)
                               (Zm:int)))
                              ((int_pow:int->num->int) (Zm:int) 2))) rem
                              (int_of_num:num->int)(p_25519:num) [67]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),7,6,5,4,47,46,45,44,43;
                              (int_pow:int->num->int)
                              ((int_sub:int->int->int)
                               ((int_pow:int->num->int) (Xm:int) 2)
                              ((int_pow:int->num->int) (Zm:int) 2))
                              2 rem
                              (int_of_num:num->int)(p_25519:num) =
                              (int_pow:int->num->int)
                              ((int_sub:int->int->int)
                               ((int_pow:int->num->int) (Xm:int) 2 rem
                                (int_of_num:num->int)(p_25519:num))
                               ((int_pow:int->num->int) (Zm:int) 2 rem
                                (int_of_num:num->int)(p_25519:num)) rem
                               (int_of_num:num->int)(p_25519:num))
                              2 rem
                              (int_of_num:num->int)(p_25519:num) rem
                              (int_of_num:num->int)(p_25519:num) /\
                              (int_mul:int->int->int)
                              ((int_mul:int->int->int)
                               ((int_of_num:num->int)4)
                              ((int_mul:int->int->int) (Xm:int)
                              (Zm:int)))
                              ((int_add:int->int->int)
                               ((int_pow:int->num->int) (Xm:int) 2)
                              ((int_add:int->int->int)
                               ((int_mul:int->int->int)
                                ((int_of_num:num->int)(A_25519:num))
                               ((int_mul:int->int->int) (Xm:int)
                               (Zm:int)))
                              ((int_pow:int->num->int) (Zm:int) 2))) rem
                              (int_of_num:num->int)(p_25519:num) =
                              (int_mul:int->int->int)
                              ((int_mul:int->int->int)
                               ((int_of_num:num->int)4 rem
                                (int_of_num:num->int)(p_25519:num))
                               ((int_mul:int->int->int) (Xm:int)
                                (Zm:int) rem
                                (int_of_num:num->int)(p_25519:num)) rem
                               (int_of_num:num->int)(p_25519:num))
                              ((int_add:int->int->int)
                               ((int_pow:int->num->int) (Xm:int) 2 rem
                                (int_of_num:num->int)(p_25519:num))
                               ((int_add:int->int->int)
                                ((int_mul:int->int->int)
                                 ((int_of_num:num->int)(A_25519:num))
                                 ((int_mul:int->int->int) (Xm:int)
                                  (Zm:int) rem
                                  (int_of_num:num->int)(p_25519:num)) rem
                                 (int_of_num:num->int)(p_25519:num))
                                ((int_pow:int->num->int) (Zm:int) 2 rem
                                 (int_of_num:num->int)(p_25519:num)) rem
                                (int_of_num:num->int)(p_25519:num)) rem
                               (int_of_num:num->int)(p_25519:num)) rem
                              (int_of_num:num->int)(p_25519:num) rem
                              (int_of_num:num->int)(p_25519:num) [68]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC INT_REM_DOWN_CONV),7,6,5,4,47,46,45,44,43,67;
                              ((int_pow:int->num->int)
                               ((int_sub:int->int->int)
                                ((int_pow:int->num->int) (Xm:int) 2)
                               ((int_pow:int->num->int) (Zm:int) 2))
                               2 ==
                               (int_pow:int->num->int)
                               ((int_sub:int->int->int)
                                ((int_pow:int->num->int) (Xm:int) 2 rem
                                 (int_of_num:num->int)(p_25519:num))
                                ((int_pow:int->num->int) (Zm:int) 2 rem
                                 (int_of_num:num->int)(p_25519:num)) rem
                                (int_of_num:num->int)(p_25519:num))
                               2 rem
                               (int_of_num:num->int)(p_25519:num))
                              ((int_mod:int->int->int->bool)
                              ((int_of_num:num->int)((ring_char:(A)ring->num)
                                                    (f:(A)ring)))) /\
                              ((int_mul:int->int->int)
                               ((int_mul:int->int->int)
                                ((int_of_num:num->int)4)
                               ((int_mul:int->int->int) (Xm:int)
                               (Zm:int)))
                               ((int_add:int->int->int)
                                ((int_pow:int->num->int) (Xm:int) 2)
                               ((int_add:int->int->int)
                                ((int_mul:int->int->int)
                                 ((int_of_num:num->int)(A_25519:num))
                                ((int_mul:int->int->int) (Xm:int)
                                (Zm:int)))
                               ((int_pow:int->num->int) (Zm:int) 2))) ==
                               (int_mul:int->int->int)
                               ((int_mul:int->int->int)
                                ((int_of_num:num->int)4 rem
                                 (int_of_num:num->int)(p_25519:num))
                                ((int_mul:int->int->int) (Xm:int)
                                 (Zm:int) rem
                                 (int_of_num:num->int)(p_25519:num)) rem
                                (int_of_num:num->int)(p_25519:num))
                               ((int_add:int->int->int)
                                ((int_pow:int->num->int) (Xm:int) 2 rem
                                 (int_of_num:num->int)(p_25519:num))
                                ((int_add:int->int->int)
                                 ((int_mul:int->int->int)
                                  ((int_of_num:num->int)(A_25519:num))
                                  ((int_mul:int->int->int) (Xm:int)
                                   (Zm:int) rem
                                   (int_of_num:num->int)(p_25519:num)) rem
                                  (int_of_num:num->int)(p_25519:num))
                                 ((int_pow:int->num->int) (Zm:int) 2 rem
                                  (int_of_num:num->int)(p_25519:num)) rem
                                 (int_of_num:num->int)(p_25519:num)) rem
                                (int_of_num:num->int)(p_25519:num)) rem
                               (int_of_num:num->int)(p_25519:num))
                              ((int_mod:int->int->int->bool)
                              ((int_of_num:num->int)((ring_char:(A)ring->num)
                                                    (f:(A)ring)))) [69]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM INT_REM_EQ]),7,6,5,4,47,46,45,44,43,68;
                              (ring_of_int:(A)ring->int->A) (f:(A)ring)
                              ((int_pow:int->num->int)
                               ((int_sub:int->int->int)
                                ((int_pow:int->num->int) (Xm:int) 2)
                               ((int_pow:int->num->int) (Zm:int) 2))
                              2) =
                              (ring_of_int:(A)ring->int->A) (f:(A)ring)
                              ((ring_pow:(int)ring->int->num->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_sub:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((ring_pow:(int)ring->int->num->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                 (Xm:int)
                                2)
                               ((ring_pow:(int)ring->int->num->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Zm:int)
                               2))
                              2) /\
                              (ring_of_int:(A)ring->int->A) (f:(A)ring)
                              ((int_mul:int->int->int)
                               ((int_mul:int->int->int)
                                ((int_of_num:num->int)4)
                               ((int_mul:int->int->int) (Xm:int)
                               (Zm:int)))
                              ((int_add:int->int->int)
                               ((int_pow:int->num->int) (Xm:int) 2)
                              ((int_add:int->int->int)
                               ((int_mul:int->int->int)
                                ((int_of_num:num->int)(A_25519:num))
                               ((int_mul:int->int->int) (Xm:int)
                               (Zm:int)))
                              ((int_pow:int->num->int) (Zm:int) 2)))) =
                              (ring_of_int:(A)ring->int->A) (f:(A)ring)
                              ((ring_mul:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((ring_of_int:(int)ring->int->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                ((int_of_num:num->int)4))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Xm:int)
                               (Zm:int)))
                              ((ring_add:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_pow:(int)ring->int->num->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Xm:int)
                               2)
                              ((ring_add:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((int_of_num:num->int)(A_25519:num))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Xm:int)
                               (Zm:int)))
                              ((ring_pow:(int)ring->int->num->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               (Zm:int)
                              2)))) [70]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INTEGER_MOD_RING_CLAUSES; RING_OF_INT_EQ]),7,6,5,4,47,46,45,44,43,69;
                              (ring_pow:(A)ring->A->num->A) (f:(A)ring)
                              ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
                               ((ring_pow:(A)ring->A->num->A)
                                (f:(A)ring)
                                ((ring_of_int:(A)ring->int->A)
                                 (f:(A)ring)
                                (Xm:int))
                               2)
                              ((ring_pow:(A)ring->A->num->A)
                               (f:(A)ring)
                               ((ring_of_int:(A)ring->int->A)
                                (f:(A)ring)
                               (Zm:int))
                              2))
                              2 =
                              (ring_of_int:(A)ring->int->A) (f:(A)ring)
                              ((ring_pow:(int)ring->int->num->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_sub:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((ring_pow:(int)ring->int->num->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                 (Xm:int)
                                2)
                               ((ring_pow:(int)ring->int->num->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Zm:int)
                               2))
                              2) /\
                              (ring_mul:(A)ring->A->A->A) (f:(A)ring)
                              ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
                               ((ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                               4)
                              ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
                               ((ring_of_int:(A)ring->int->A)
                                (f:(A)ring)
                               (Xm:int))
                              ((ring_of_int:(A)ring->int->A)
                               (f:(A)ring)
                              (Zm:int))))
                              ((ring_add:(A)ring->A->A->A) (f:(A)ring)
                               ((ring_pow:(A)ring->A->num->A)
                                (f:(A)ring)
                                ((ring_of_int:(A)ring->int->A)
                                 (f:(A)ring)
                                (Xm:int))
                               2)
                              ((ring_add:(A)ring->A->A->A) (f:(A)ring)
                               ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
                                ((ring_of_num:(A)ring->num->A)
                                 (f:(A)ring)
                                (A_25519:num))
                               ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
                                ((ring_of_int:(A)ring->int->A)
                                 (f:(A)ring)
                                (Xm:int))
                               ((ring_of_int:(A)ring->int->A)
                                (f:(A)ring)
                               (Zm:int))))
                              ((ring_pow:(A)ring->A->num->A)
                               (f:(A)ring)
                               ((ring_of_int:(A)ring->int->A)
                                (f:(A)ring)
                               (Zm:int))
                              2))) =
                              (ring_of_int:(A)ring->int->A) (f:(A)ring)
                              ((ring_mul:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((ring_of_num:(int)ring->num->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                4)
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Xm:int)
                               (Zm:int)))
                              ((ring_add:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_pow:(int)ring->int->num->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Xm:int)
                               2)
                              ((ring_add:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((int_of_num:num->int)(A_25519:num))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Xm:int)
                               (Zm:int)))
                              ((ring_pow:(int)ring->int->num->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               (Zm:int)
                              2)))) [71]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [RING_OF_INT_CLAUSES; GSYM RING_OF_INT_OF_NUM]),7,6,5,4,47,46,45,44,43,70;
                              ((ring_mul:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((ring_of_num:(int)ring->num->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                4)
                               ((int_of_num:num->int)1))
                               ((ring_pow:(int)ring->int->num->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((ring_sub:(int)ring->int->int->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                 ((ring_mul:(int)ring->int->int->int)
                                  ((integer_mod_ring:num->(int)ring)
                                  (p_25519:num))
                                  (Xm:int)
                                 (Xn:int))
                                ((ring_mul:(int)ring->int->int->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                 (Zm:int)
                                (Zn:int)))
                               2) =
                               (X:int) /\
                               (ring_mul:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((ring_of_num:(int)ring->num->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                4)
                               ((int_of_num:num->int)(x:num)))
                               ((ring_pow:(int)ring->int->num->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((ring_sub:(int)ring->int->int->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                 ((ring_mul:(int)ring->int->int->int)
                                  ((integer_mod_ring:num->(int)ring)
                                  (p_25519:num))
                                  (Xm:int)
                                 (Zn:int))
                                ((ring_mul:(int)ring->int->int->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                 (Xn:int)
                                (Zm:int)))
                               2) =
                               (Z:int)) /\
                              (ring_pow:(int)ring->int->num->int)
                              ((integer_mod_ring:num->(int)ring)
                              (p_25519:num))
                              ((ring_sub:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_pow:(int)ring->int->num->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Xm:int)
                               2)
                              ((ring_pow:(int)ring->int->num->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               (Zm:int)
                              2))
                              2 =
                              (X':int) /\
                              (ring_mul:(int)ring->int->int->int)
                              ((integer_mod_ring:num->(int)ring)
                              (p_25519:num))
                              ((ring_mul:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_of_num:(int)ring->num->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                               4)
                              ((ring_mul:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               (Xm:int)
                              (Zm:int)))
                              ((ring_add:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_pow:(int)ring->int->num->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Xm:int)
                               2)
                              ((ring_add:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((int_of_num:num->int)(A_25519:num))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Xm:int)
                               (Zm:int)))
                              ((ring_pow:(int)ring->int->num->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               (Zm:int)
                              2))) =
                              (Z':int)
                              ==> (ring_pow:(A)ring->A->num->A)
                                  (f:(A)ring)
                                  ((ring_sub:(A)ring->A->A->A)
                                   (f:(A)ring)
                                   ((ring_pow:(A)ring->A->num->A)
                                    (f:(A)ring)
                                    ((ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                    (Xm:int))
                                   2)
                                  ((ring_pow:(A)ring->A->num->A)
                                   (f:(A)ring)
                                   ((ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                   (Zm:int))
                                  2))
                                  2 =
                                  (ring_of_int:(A)ring->int->A)
                                  (f:(A)ring)
                                  (X':int) /\
                                  (ring_mul:(A)ring->A->A->A)
                                  (f:(A)ring)
                                  ((ring_mul:(A)ring->A->A->A)
                                   (f:(A)ring)
                                   ((ring_of_num:(A)ring->num->A)
                                    (f:(A)ring)
                                   4)
                                  ((ring_mul:(A)ring->A->A->A)
                                   (f:(A)ring)
                                   ((ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                   (Xm:int))
                                  ((ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                  (Zm:int))))
                                  ((ring_add:(A)ring->A->A->A)
                                   (f:(A)ring)
                                   ((ring_pow:(A)ring->A->num->A)
                                    (f:(A)ring)
                                    ((ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                    (Xm:int))
                                   2)
                                  ((ring_add:(A)ring->A->A->A)
                                   (f:(A)ring)
                                   ((ring_mul:(A)ring->A->A->A)
                                    (f:(A)ring)
                                    ((ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                    (A_25519:num))
                                   ((ring_mul:(A)ring->A->A->A)
                                    (f:(A)ring)
                                    ((ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                    (Xm:int))
                                   ((ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                   (Zm:int))))
                                  ((ring_pow:(A)ring->A->num->A)
                                   (f:(A)ring)
                                   ((ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                   (Zm:int))
                                  2))) =
                                  (ring_of_int:(A)ring->int->A)
                                  (f:(A)ring)
                                  (Z':int) [72]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ((o) SUBST1_TAC SYM))),7,6,5,4,47,46,45,44,43,71;
                              (ring_mul:(int)ring->int->int->int)
                              ((integer_mod_ring:num->(int)ring)
                              (p_25519:num))
                              ((ring_mul:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_of_num:(int)ring->num->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                               4)
                              ((int_of_num:num->int)1))
                              ((ring_pow:(int)ring->int->num->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_sub:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((ring_mul:(int)ring->int->int->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                 (Xm:int)
                                (Xn:int))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Zm:int)
                               (Zn:int)))
                              2),
                              (ring_mul:(int)ring->int->int->int)
                              ((integer_mod_ring:num->(int)ring)
                              (p_25519:num))
                              ((ring_mul:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_of_num:(int)ring->num->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                               4)
                              ((int_of_num:num->int)(x:num)))
                              ((ring_pow:(int)ring->int->num->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_sub:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((ring_mul:(int)ring->int->int->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                 (Xm:int)
                                (Zn:int))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Xn:int)
                               (Zm:int)))
                              2) =
                              (X:int),(Z:int) /\
                              (ring_pow:(int)ring->int->num->int)
                              ((integer_mod_ring:num->(int)ring)
                              (p_25519:num))
                              ((ring_sub:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_pow:(int)ring->int->num->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Xm:int)
                               2)
                              ((ring_pow:(int)ring->int->num->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               (Zm:int)
                              2))
                              2,
                              (ring_mul:(int)ring->int->int->int)
                              ((integer_mod_ring:num->(int)ring)
                              (p_25519:num))
                              ((ring_mul:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_of_num:(int)ring->num->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                               4)
                              ((ring_mul:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               (Xm:int)
                              (Zm:int)))
                              ((ring_add:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_pow:(int)ring->int->num->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Xm:int)
                               2)
                              ((ring_add:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((int_of_num:num->int)(A_25519:num))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Xm:int)
                               (Zm:int)))
                              ((ring_pow:(int)ring->int->num->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               (Zm:int)
                              2))) =
                              (X':int),(Z':int)
                              ==> (ring_pow:(A)ring->A->num->A)
                                  (f:(A)ring)
                                  ((ring_sub:(A)ring->A->A->A)
                                   (f:(A)ring)
                                   ((ring_pow:(A)ring->A->num->A)
                                    (f:(A)ring)
                                    ((ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                    (Xm:int))
                                   2)
                                  ((ring_pow:(A)ring->A->num->A)
                                   (f:(A)ring)
                                   ((ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                   (Zm:int))
                                  2))
                                  2,
                                  (ring_mul:(A)ring->A->A->A)
                                  (f:(A)ring)
                                  ((ring_mul:(A)ring->A->A->A)
                                   (f:(A)ring)
                                   ((ring_of_num:(A)ring->num->A)
                                    (f:(A)ring)
                                   4)
                                  ((ring_mul:(A)ring->A->A->A)
                                   (f:(A)ring)
                                   ((ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                   (Xm:int))
                                  ((ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                  (Zm:int))))
                                  ((ring_add:(A)ring->A->A->A)
                                   (f:(A)ring)
                                   ((ring_pow:(A)ring->A->num->A)
                                    (f:(A)ring)
                                    ((ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                    (Xm:int))
                                   2)
                                  ((ring_add:(A)ring->A->A->A)
                                   (f:(A)ring)
                                   ((ring_mul:(A)ring->A->A->A)
                                    (f:(A)ring)
                                    ((ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                    (A_25519:num))
                                   ((ring_mul:(A)ring->A->A->A)
                                    (f:(A)ring)
                                    ((ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                    (Xm:int))
                                   ((ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                   (Zm:int))))
                                  ((ring_pow:(A)ring->A->num->A)
                                   (f:(A)ring)
                                   ((ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                   (Zm:int))
                                  2))) =
                                  (ring_of_int:(A)ring->int->A)
                                  (f:(A)ring)
                                  (X':int),
                                  (ring_of_int:(A)ring->int->A)
                                  (f:(A)ring)
                                  (Z':int) [73]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [PAIR_EQ; GSYM curve25519; curve25519x]),7,6,5,4,47,46,45,44,43,72;
                              (montgomery_xzdiffadd:(int)ring#int#int->int#int->int#int->int#int->int#int)
                              (curve25519:(int)ring#int#int)
                              ((int_of_num:num->int)(x:num),
                               (int_of_num:num->int)1)
                              ((Xm:int),(Zm:int))
                              ((Xn:int),(Zn:int)) =
                              (X:int),(Z:int) /\
                              (montgomery_xzdouble:(int)ring#int#int->int#int->int#int)
                              (curve25519:(int)ring#int#int)
                              ((Xm:int),(Zm:int)) =
                              (X':int),(Z':int)
                              ==> (montgomery_xzdouble:(A)ring#A#A->A#A->A#A)
                                  ((curve25519x:(A)ring->(A)ring#A#A)
                                  (f:(A)ring))
                                  ((ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (Xm:int),
                                   (ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (Zm:int)) =
                                  (ring_of_int:(A)ring->int->A)
                                  (f:(A)ring)
                                  (X':int),
                                  (ring_of_int:(A)ring->int->A)
                                  (f:(A)ring)
                                  (Z':int) [74]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [montgomery_xzdiffadd; montgomery_xzdouble; curve25519; curve25519x]),7,6,5,4,47,46,45,44,43,73;
                              (montgomery_xzdouble:(A)ring#A#A->A#A->A#A)
                              ((curve25519x:(A)ring->(A)ring#A#A)
                              (f:(A)ring))
                              ((ring_of_int:(A)ring->int->A)
                               (f:(A)ring)
                               (Xm:int),
                               (ring_of_int:(A)ring->int->A)
                               (f:(A)ring)
                               (Zm:int)) =
                              (ring_of_int:(A)ring->int->A) (f:(A)ring)
                              (X':int),
                              (ring_of_int:(A)ring->int->A) (f:(A)ring)
                              (Z':int) [75]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [PAIR_EQ]))),7,6,5,4,47,46,45,44,43,49,74;
                              (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                              (f:(A)ring)
                              ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                               ((curve25519x_group:(A)ring->((A#A)option)group)
                               (f:(A)ring))
                               ((SOME:A#A->(A#A)option)
                               ((ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                (x:num),
                                (y:A)))
                              ((2 * (m:num) + 1) + 1))
                              ((montgomery_xzdouble:(A)ring#A#A->A#A->A#A)
                               ((curve25519x:(A)ring->(A)ring#A#A)
                               (f:(A)ring))
                              ((ring_of_int:(A)ring->int->A)
                               (f:(A)ring)
                               (Xm:int),
                               (ring_of_int:(A)ring->int->A)
                               (f:(A)ring)
                               (Zm:int))) =
                              (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                              (f:(A)ring)
                              ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                               ((curve25519x_group:(A)ring->((A#A)option)group)
                               (f:(A)ring))
                               ((SOME:A#A->(A#A)option)
                               ((ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                (x:num),
                                (y:A)))
                              ((2 * (m:num) + 1) + 1))
                              ((ring_of_int:(A)ring->int->A)
                               (f:(A)ring)
                               (X':int),
                               (ring_of_int:(A)ring->int->A)
                               (f:(A)ring)
                               (Z':int)) [76]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),7,6,5,4,47,46,45,44,43,49,75;
                              (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                              (f:(A)ring)
                              ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                               ((curve25519x_group:(A)ring->((A#A)option)group)
                               (f:(A)ring))
                               ((SOME:A#A->(A#A)option)
                               ((ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                (x:num),
                                (y:A)))
                              ((2 * (m:num) + 1) + 1))
                              ((montgomery_xzdouble:(A)ring#A#A->A#A->A#A)
                               ((curve25519x:(A)ring->(A)ring#A#A)
                               (f:(A)ring))
                              ((ring_of_int:(A)ring->int->A)
                               (f:(A)ring)
                               (Xm:int),
                               (ring_of_int:(A)ring->int->A)
                               (f:(A)ring)
                               (Zm:int)))
                              ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                  (f:(A)ring)
                                  ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                   ((curve25519x_group:(A)ring->((A#A)option)group)
                                   (f:(A)ring))
                                   ((SOME:A#A->(A#A)option)
                                   ((ring_of_num:(A)ring->num->A)
                                    (f:(A)ring)
                                    (x:num),
                                    (y:A)))
                                  ((2 * (m:num) + 1) + 1))
                                  ((ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (X':int),
                                   (ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (Z':int)) [77]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_IMP),7,6,5,4,47,46,45,44,43,49,76;
                              ((ring_of_num:(A)ring->num->A)
                               (f:(A)ring)
                               (A_25519:num) IN
                               (ring_carrier:(A)ring->A->bool)
                               (f:(A)ring) /\
                               (ring_of_num:(A)ring->num->A)
                               (f:(A)ring)
                               1 IN
                               (ring_carrier:(A)ring->A->bool)
                               (f:(A)ring)
                               ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                   (f:(A)ring)
                                   ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                    ((curve25519x_group:(A)ring->((A#A)option)group)
                                    (f:(A)ring))
                                    ((SOME:A#A->(A#A)option)
                                    ((ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     (x:num),
                                     (y:A)))
                                   ((2 * (m:num) + 1) + 1))
                                   ((montgomery_xzdouble:(A)ring#A#A->A#A->A#A)
                                    ((curve25519x:(A)ring->(A)ring#A#A)
                                    (f:(A)ring))
                                   ((ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                    (Xm:int),
                                    (ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                    (Zm:int))))
                              ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                  (f:(A)ring)
                                  ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                   ((curve25519x_group:(A)ring->((A#A)option)group)
                                   (f:(A)ring))
                                   ((SOME:A#A->(A#A)option)
                                   ((ring_of_num:(A)ring->num->A)
                                    (f:(A)ring)
                                    (x:num),
                                    (y:A)))
                                  ((2 * (m:num) + 1) + 1))
                                  ((ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (X':int),
                                   (ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (Z':int)) [78]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [RING_OF_NUM; FIELD_NONTRIVIAL]),7,6,5,4,47,46,45,44,43,49,77;
                              (~(57896044618658097711785492504343953926634992332820282019728792003956564819949 =
                                 2) /\
                               (ring_of_num:(A)ring->num->A)
                               (f:(A)ring)
                               (A_25519:num) IN
                               (ring_carrier:(A)ring->A->bool)
                               (f:(A)ring) /\
                               (ring_of_num:(A)ring->num->A)
                               (f:(A)ring)
                               1 IN
                               (ring_carrier:(A)ring->A->bool)
                               (f:(A)ring)
                               ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                   (f:(A)ring)
                                   ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                    ((curve25519x_group:(A)ring->((A#A)option)group)
                                    (f:(A)ring))
                                    ((SOME:A#A->(A#A)option)
                                    ((ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     (x:num),
                                     (y:A)))
                                   ((2 * (m:num) + 1) + 1))
                                   ((montgomery_xzdouble:(A)ring#A#A->A#A->A#A)
                                    ((curve25519x:(A)ring->(A)ring#A#A)
                                    (f:(A)ring))
                                   ((ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                    (Xm:int),
                                    (ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                    (Zm:int))))
                              ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                  (f:(A)ring)
                                  ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                   ((curve25519x_group:(A)ring->((A#A)option)group)
                                   (f:(A)ring))
                                   ((SOME:A#A->(A#A)option)
                                   ((ring_of_num:(A)ring->num->A)
                                    (f:(A)ring)
                                    (x:num),
                                    (y:A)))
                                  ((2 * (m:num) + 1) + 1))
                                  ((ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (X':int),
                                   (ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (Z':int)) [79]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC NUM_REDUCE_CONV),7,6,5,4,47,46,45,44,43,49,78;
                              (~((p_25519:num) = 2) /\
                               (ring_of_num:(A)ring->num->A)
                               (f:(A)ring)
                               (A_25519:num) IN
                               (ring_carrier:(A)ring->A->bool)
                               (f:(A)ring) /\
                               (ring_of_num:(A)ring->num->A)
                               (f:(A)ring)
                               1 IN
                               (ring_carrier:(A)ring->A->bool)
                               (f:(A)ring)
                               ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                   (f:(A)ring)
                                   ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                    ((curve25519x_group:(A)ring->((A#A)option)group)
                                    (f:(A)ring))
                                    ((SOME:A#A->(A#A)option)
                                    ((ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     (x:num),
                                     (y:A)))
                                   ((2 * (m:num) + 1) + 1))
                                   ((montgomery_xzdouble:(A)ring#A#A->A#A->A#A)
                                    ((curve25519x:(A)ring->(A)ring#A#A)
                                    (f:(A)ring))
                                   ((ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                    (Xm:int),
                                    (ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                    (Zm:int))))
                              ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                  (f:(A)ring)
                                  ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                   ((curve25519x_group:(A)ring->((A#A)option)group)
                                   (f:(A)ring))
                                   ((SOME:A#A->(A#A)option)
                                   ((ring_of_num:(A)ring->num->A)
                                    (f:(A)ring)
                                    (x:num),
                                    (y:A)))
                                  ((2 * (m:num) + 1) + 1))
                                  ((ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (X':int),
                                   (ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (Z':int)) [80]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [p_25519]),7,6,5,4,47,46,45,44,43,49,79;
                              (~((p_25519:num) = 2) /\
                               (ring_of_num:(A)ring->num->A)
                               (f:(A)ring)
                               (A_25519:num) IN
                               (ring_carrier:(A)ring->A->bool)
                               (f:(A)ring) /\
                               (ring_of_num:(A)ring->num->A)
                               (f:(A)ring)
                               1 IN
                               (ring_carrier:(A)ring->A->bool)
                               (f:(A)ring) /\
                               (montgomery_nonsingular:(A)ring#A#A->bool)
                               ((curve25519x:(A)ring->(A)ring#A#A)
                               (f:(A)ring))
                               ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                   (f:(A)ring)
                                   ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                    ((curve25519x_group:(A)ring->((A#A)option)group)
                                    (f:(A)ring))
                                    ((SOME:A#A->(A#A)option)
                                    ((ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     (x:num),
                                     (y:A)))
                                   ((2 * (m:num) + 1) + 1))
                                   ((montgomery_xzdouble:(A)ring#A#A->A#A->A#A)
                                    ((curve25519x:(A)ring->(A)ring#A#A)
                                    (f:(A)ring))
                                   ((ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                    (Xm:int),
                                    (ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                    (Zm:int))))
                              ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                  (f:(A)ring)
                                  ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                   ((curve25519x_group:(A)ring->((A#A)option)group)
                                   (f:(A)ring))
                                   ((SOME:A#A->(A#A)option)
                                   ((ring_of_num:(A)ring->num->A)
                                    (f:(A)ring)
                                    (x:num),
                                    (y:A)))
                                  ((2 * (m:num) + 1) + 1))
                                  ((ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (X':int),
                                   (ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (Z':int)) [81]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [MONTGOMERY_NONSINGULAR_CURVE25519X]),7,6,5,4,47,46,45,44,43,49,80;
                              ((field:(A)ring->bool) (f:(A)ring) /\
                               ~((ring_char:(A)ring->num) (f:(A)ring) =
                                 2) /\
                               (ring_of_num:(A)ring->num->A)
                               (f:(A)ring)
                               (A_25519:num) IN
                               (ring_carrier:(A)ring->A->bool)
                               (f:(A)ring) /\
                               (ring_of_num:(A)ring->num->A)
                               (f:(A)ring)
                               1 IN
                               (ring_carrier:(A)ring->A->bool)
                               (f:(A)ring) /\
                               (montgomery_nonsingular:(A)ring#A#A->bool)
                               ((f:(A)ring),
                                (ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                (A_25519:num),
                                (ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                1) /\
                               (SOME:A#A->(A#A)option)
                               ((ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                (x:num),
                                (y:A)) IN
                               (group_carrier:((A#A)option)group->(A#A)option->bool)
                               ((montgomery_group:(A)ring#A#A->((A#A)option)group)
                               ((f:(A)ring),
                                (ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                (A_25519:num),
                                (ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                1)) /\
                               (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                               (f:(A)ring)
                               ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                ((montgomery_group:(A)ring#A#A->((A#A)option)group)
                                ((f:(A)ring),
                                 (ring_of_num:(A)ring->num->A)
                                 (f:(A)ring)
                                 (A_25519:num),
                                 (ring_of_num:(A)ring->num->A)
                                 (f:(A)ring)
                                 1))
                                ((SOME:A#A->(A#A)option)
                                ((ring_of_num:(A)ring->num->A)
                                 (f:(A)ring)
                                 (x:num),
                                 (y:A)))
                               ((m:num) + 1))
                               ((ring_of_int:(A)ring->int->A)
                                (f:(A)ring)
                                (Xm:int),
                                (ring_of_int:(A)ring->int->A)
                                (f:(A)ring)
                                (Zm:int))
                               ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                   (f:(A)ring)
                                   ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                    ((montgomery_group:(A)ring#A#A->((A#A)option)group)
                                    ((f:(A)ring),
                                     (ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     (A_25519:num),
                                     (ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     1))
                                    ((SOME:A#A->(A#A)option)
                                    ((ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     (x:num),
                                     (y:A)))
                                   ((2 * (m:num) + 1) + 1))
                                   ((montgomery_xzdouble:(A)ring#A#A->A#A->A#A)
                                    ((f:(A)ring),
                                     (ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     (A_25519:num),
                                     (ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     1)
                                   ((ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                    (Xm:int),
                                    (ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                    (Zm:int))))
                              ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                  (f:(A)ring)
                                  ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                   ((curve25519x_group:(A)ring->((A#A)option)group)
                                   (f:(A)ring))
                                   ((SOME:A#A->(A#A)option)
                                   ((ring_of_num:(A)ring->num->A)
                                    (f:(A)ring)
                                    (x:num),
                                    (y:A)))
                                  ((2 * (m:num) + 1) + 1))
                                  ((ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (X':int),
                                   (ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (Z':int)) [82]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM curve25519x; GSYM curve25519x_group]),7,6,5,4,47,46,45,44,43,49,81;
                              ((field:(A)ring->bool) (f:(A)ring) /\
                               ~((ring_char:(A)ring->num) (f:(A)ring) =
                                 2) /\
                               (ring_of_num:(A)ring->num->A)
                               (f:(A)ring)
                               (A_25519:num) IN
                               (ring_carrier:(A)ring->A->bool)
                               (f:(A)ring) /\
                               (ring_of_num:(A)ring->num->A)
                               (f:(A)ring)
                               1 IN
                               (ring_carrier:(A)ring->A->bool)
                               (f:(A)ring) /\
                               (montgomery_nonsingular:(A)ring#A#A->bool)
                               ((f:(A)ring),
                                (ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                (A_25519:num),
                                (ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                1) /\
                               (SOME:A#A->(A#A)option)
                               ((ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                (x:num),
                                (y:A)) IN
                               (group_carrier:((A#A)option)group->(A#A)option->bool)
                               ((montgomery_group:(A)ring#A#A->((A#A)option)group)
                               ((f:(A)ring),
                                (ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                (A_25519:num),
                                (ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                1)) /\
                               (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                               (f:(A)ring)
                               ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                ((montgomery_group:(A)ring#A#A->((A#A)option)group)
                                ((f:(A)ring),
                                 (ring_of_num:(A)ring->num->A)
                                 (f:(A)ring)
                                 (A_25519:num),
                                 (ring_of_num:(A)ring->num->A)
                                 (f:(A)ring)
                                 1))
                                ((SOME:A#A->(A#A)option)
                                ((ring_of_num:(A)ring->num->A)
                                 (f:(A)ring)
                                 (x:num),
                                 (y:A)))
                               ((m:num) + 1))
                               ((ring_of_int:(A)ring->int->A)
                                (f:(A)ring)
                                (Xm:int),
                                (ring_of_int:(A)ring->int->A)
                                (f:(A)ring)
                                (Zm:int))
                               ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                   (f:(A)ring)
                                   ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                    ((montgomery_group:(A)ring#A#A->((A#A)option)group)
                                    ((f:(A)ring),
                                     (ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     (A_25519:num),
                                     (ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     1))
                                    ((SOME:A#A->(A#A)option)
                                    ((ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     (x:num),
                                     (y:A)))
                                   (2 * ((m:num) + 1)))
                                   ((montgomery_xzdouble:(A)ring#A#A->A#A->A#A)
                                    ((f:(A)ring),
                                     (ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     (A_25519:num),
                                     (ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     1)
                                   ((ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                    (Xm:int),
                                    (ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                    (Zm:int))))
                              ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                  (f:(A)ring)
                                  ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                   ((curve25519x_group:(A)ring->((A#A)option)group)
                                   (f:(A)ring))
                                   ((SOME:A#A->(A#A)option)
                                   ((ring_of_num:(A)ring->num->A)
                                    (f:(A)ring)
                                    (x:num),
                                    (y:A)))
                                  ((2 * (m:num) + 1) + 1))
                                  ((ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (X':int),
                                   (ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (Z':int)) [83]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "2 * (m + 1) = (2 * m + 1) + 1")]),7,6,5,4,47,46,45,44,43,49,82;
                              (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                              (f:(A)ring)
                              ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                               ((curve25519x_group:(A)ring->((A#A)option)group)
                               (f:(A)ring))
                               ((SOME:A#A->(A#A)option)
                               ((ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                (x:num),
                                (y:A)))
                              ((2 * (m:num) + 1) + 1))
                              ((ring_of_int:(A)ring->int->A)
                               (f:(A)ring)
                               (X':int),
                               (ring_of_int:(A)ring->int->A)
                               (f:(A)ring)
                               (Z':int)) [84] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "f:A ring";
     parse_term "ring_of_num f A_25519:A";
     parse_term "ring_of_num f 1:A";
     parse_term "SOME(ring_of_num f x,y):(A#A)option";
     parse_term "m + 1";
     parse_term "ring_of_int f Xm:A,ring_of_int f Zm"]
     MONTGOMERY_XZDOUBLE_GROUP)),7,6,5,4,47,46,45,44,43,49,83;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),7,6,5,4,47,46,45,44,43,49,66,84;
                            let ((X:int),(Z:int)),(X':int),(Z':int) =
                                (montgomery_xzdiffadd:(int)ring#int#int->int#int->int#int->int#int->int#int)
                                (curve25519:(int)ring#int#int)
                                ((int_of_num:num->int)(x:num),
                                 (int_of_num:num->int)1)
                                ((Xm:int),(Zm:int))
                                ((Xn:int),(Zn:int)),
                                (montgomery_xzdouble:(int)ring#int#int->int#int->int#int)
                                (curve25519:(int)ring#int#int)
                                ((Xm:int),(Zm:int)) in
                            (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                            (f:(A)ring)
                            ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                             ((curve25519x_group:(A)ring->((A#A)option)group)
                             (f:(A)ring))
                             ((SOME:A#A->(A#A)option)
                             ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                              (x:num),
                              (y:A)))
                            (2 * (m:num) + 1))
                            ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                             (X:int),
                             (ring_of_int:(A)ring->int->A) (f:(A)ring)
                             (Z:int)) /\
                            (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                            (f:(A)ring)
                            ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                             ((curve25519x_group:(A)ring->((A#A)option)group)
                             (f:(A)ring))
                             ((SOME:A#A->(A#A)option)
                             ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                              (x:num),
                              (y:A)))
                            ((2 * (m:num) + 1) + 1))
                            ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                             (X':int),
                             (ring_of_int:(A)ring->int->A) (f:(A)ring)
                             (Z':int)) [85]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (LET_TAC),7,6,5,4,47,46,45,44,43,48;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_EQ; x25519_ladderstep]),7,6,5,4,47,46,45,44,43,85;
                          (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                          (f:(A)ring)
                          ((SOME:A#A->(A#A)option)
                          ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                           (x:num),
                           (y:A)))
                          ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                           (x:num),
                           (ring_1:(A)ring->A) (f:(A)ring))
                          ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                              (f:(A)ring)
                              ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                               ((curve25519x_group:(A)ring->((A#A)option)group)
                               (f:(A)ring))
                               ((SOME:A#A->(A#A)option)
                               ((ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                (x:num),
                                (y:A)))
                              ((m:num) + 1))
                              ((ring_of_int:(A)ring->int->A)
                               (f:(A)ring)
                               (Xm:int),
                               (ring_of_int:(A)ring->int->A)
                               (f:(A)ring)
                               (Zm:int))
                          ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                              (f:(A)ring)
                              ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                               ((curve25519x_group:(A)ring->((A#A)option)group)
                               (f:(A)ring))
                               ((SOME:A#A->(A#A)option)
                               ((ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                (x:num),
                                (y:A)))
                              (m:num))
                              ((ring_of_int:(A)ring->int->A)
                               (f:(A)ring)
                               (Xn:int),
                               (ring_of_int:(A)ring->int->A)
                               (f:(A)ring)
                               (Zn:int))
                          ==> (2 * (m:num) + 0) DIV 2 = (m:num)
                          ==> ~(2 * (m:num) + 0 = 0)
                          ==> (let ((X:int),(Z:int)),(X':int),(Z':int) =
                                   (x25519_ladderstep:bool->int#int->(int#int)#int#int->(int#int)#int#int)
                                   (0 = 1)
                                   ((int_of_num:num->int)(x:num),
                                    (int_of_num:num->int)1)
                                   (((Xn:int),(Zn:int)),
                                    (Xm:int),
                                    (Zm:int)) in
                               (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                               (f:(A)ring)
                               ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                ((curve25519x_group:(A)ring->((A#A)option)group)
                                (f:(A)ring))
                                ((SOME:A#A->(A#A)option)
                                ((ring_of_num:(A)ring->num->A)
                                 (f:(A)ring)
                                 (x:num),
                                 (y:A)))
                               (2 * (m:num) + 0))
                               ((ring_of_int:(A)ring->int->A)
                                (f:(A)ring)
                                (X:int),
                                (ring_of_int:(A)ring->int->A)
                                (f:(A)ring)
                                (Z:int)) /\
                               (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                               (f:(A)ring)
                               ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                ((curve25519x_group:(A)ring->((A#A)option)group)
                                (f:(A)ring))
                                ((SOME:A#A->(A#A)option)
                                ((ring_of_num:(A)ring->num->A)
                                 (f:(A)ring)
                                 (x:num),
                                 (y:A)))
                               ((2 * (m:num) + 0) + 1))
                               ((ring_of_int:(A)ring->int->A)
                                (f:(A)ring)
                                (X':int),
                                (ring_of_int:(A)ring->int->A)
                                (f:(A)ring)
                                (Z':int))) [86]
                          proof
                            assume (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                   (f:(A)ring)
                                   ((SOME:A#A->(A#A)option)
                                   ((ring_of_num:(A)ring->num->A)
                                    (f:(A)ring)
                                    (x:num),
                                    (y:A)))
                                   ((ring_of_num:(A)ring->num->A)
                                    (f:(A)ring)
                                    (x:num),
                                    (ring_1:(A)ring->A) (f:(A)ring)) [87];
                            assume (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                   (f:(A)ring)
                                   ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                    ((curve25519x_group:(A)ring->((A#A)option)group)
                                    (f:(A)ring))
                                    ((SOME:A#A->(A#A)option)
                                    ((ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     (x:num),
                                     (y:A)))
                                   ((m:num) + 1))
                                   ((ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                    (Xm:int),
                                    (ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                    (Zm:int)) [88];
                            assume (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                   (f:(A)ring)
                                   ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                    ((curve25519x_group:(A)ring->((A#A)option)group)
                                    (f:(A)ring))
                                    ((SOME:A#A->(A#A)option)
                                    ((ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     (x:num),
                                     (y:A)))
                                   (m:num))
                                   ((ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                    (Xn:int),
                                    (ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                    (Zn:int)) [89];
                            assume (2 * (m:num) + 0) DIV 2 = (m:num) [90];
                            assume ~(2 * (m:num) + 0 = 0) [91];
                            !(X:int) (Z:int) (X':int) (Z':int).
                                (montgomery_xzdouble:(int)ring#int#int->int#int->int#int)
                                (curve25519:(int)ring#int#int)
                                ((Xn:int),(Zn:int)),
                                (montgomery_xzdiffadd:(int)ring#int#int->int#int->int#int->int#int->int#int)
                                (curve25519:(int)ring#int#int)
                                ((int_of_num:num->int)(x:num),
                                 (int_of_num:num->int)1)
                                ((Xm:int),(Zm:int))
                                ((Xn:int),(Zn:int)) =
                                ((X:int),(Z:int)),(X':int),(Z':int)
                                ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                    (f:(A)ring)
                                    ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                     ((curve25519x_group:(A)ring->((A#A)option)group)
                                     (f:(A)ring))
                                     ((SOME:A#A->(A#A)option)
                                     ((ring_of_num:(A)ring->num->A)
                                      (f:(A)ring)
                                      (x:num),
                                      (y:A)))
                                    (2 * (m:num) + 0))
                                    ((ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                     (X:int),
                                     (ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                     (Z:int)) /\
                                    (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                    (f:(A)ring)
                                    ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                     ((curve25519x_group:(A)ring->((A#A)option)group)
                                     (f:(A)ring))
                                     ((SOME:A#A->(A#A)option)
                                     ((ring_of_num:(A)ring->num->A)
                                      (f:(A)ring)
                                      (x:num),
                                      (y:A)))
                                    ((2 * (m:num) + 0) + 1))
                                    ((ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                     (X':int),
                                     (ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                     (Z':int)) [92]
                            proof
                              let X Z X' Z' be int;
                              assume (montgomery_xzdouble:(int)ring#int#int->int#int->int#int)
                                     (curve25519:(int)ring#int#int)
                                     ((Xn:int),(Zn:int)),
                                     (montgomery_xzdiffadd:(int)ring#int#int->int#int->int#int->int#int->int#int)
                                     (curve25519:(int)ring#int#int)
                                     ((int_of_num:num->int)(x:num),
                                      (int_of_num:num->int)1)
                                     ((Xm:int),(Zm:int))
                                     ((Xn:int),(Zn:int)) =
                                     ((X:int),(Z:int)),
                                     (X':int),
                                     (Z':int) [93];
                              (int_pow:int->num->int)
                              ((int_sub:int->int->int)
                               ((int_pow:int->num->int) (Xn:int) 2)
                              ((int_pow:int->num->int) (Zn:int) 2))
                              2 rem
                              (int_of_num:num->int)(p_25519:num) =
                              (int_pow:int->num->int)
                              ((int_sub:int->int->int)
                               ((int_pow:int->num->int) (Xn:int) 2)
                              ((int_pow:int->num->int) (Zn:int) 2))
                              2 rem
                              (int_of_num:num->int)(p_25519:num) /\
                              (int_mul:int->int->int)
                              ((int_mul:int->int->int)
                               ((int_of_num:num->int)4)
                              ((int_mul:int->int->int) (Xn:int)
                              (Zn:int)))
                              ((int_add:int->int->int)
                               ((int_pow:int->num->int) (Xn:int) 2)
                              ((int_add:int->int->int)
                               ((int_mul:int->int->int)
                                ((int_of_num:num->int)(A_25519:num))
                               ((int_mul:int->int->int) (Xn:int)
                               (Zn:int)))
                              ((int_pow:int->num->int) (Zn:int) 2))) rem
                              (int_of_num:num->int)(p_25519:num) =
                              (int_mul:int->int->int)
                              ((int_mul:int->int->int)
                               ((int_of_num:num->int)4)
                              ((int_mul:int->int->int) (Xn:int)
                              (Zn:int)))
                              ((int_add:int->int->int)
                               ((int_pow:int->num->int) (Xn:int) 2)
                              ((int_add:int->int->int)
                               ((int_mul:int->int->int)
                                ((int_of_num:num->int)(A_25519:num))
                               ((int_mul:int->int->int) (Xn:int)
                               (Zn:int)))
                              ((int_pow:int->num->int) (Zn:int) 2))) rem
                              (int_of_num:num->int)(p_25519:num) [94]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),7,6,5,4,91,90,89,88,87;
                              (int_pow:int->num->int)
                              ((int_sub:int->int->int)
                               ((int_pow:int->num->int) (Xn:int) 2)
                              ((int_pow:int->num->int) (Zn:int) 2))
                              2 rem
                              (int_of_num:num->int)(p_25519:num) =
                              (int_pow:int->num->int)
                              ((int_sub:int->int->int)
                               ((int_pow:int->num->int) (Xn:int) 2 rem
                                (int_of_num:num->int)(p_25519:num))
                               ((int_pow:int->num->int) (Zn:int) 2 rem
                                (int_of_num:num->int)(p_25519:num)) rem
                               (int_of_num:num->int)(p_25519:num))
                              2 rem
                              (int_of_num:num->int)(p_25519:num) rem
                              (int_of_num:num->int)(p_25519:num) /\
                              (int_mul:int->int->int)
                              ((int_mul:int->int->int)
                               ((int_of_num:num->int)4)
                              ((int_mul:int->int->int) (Xn:int)
                              (Zn:int)))
                              ((int_add:int->int->int)
                               ((int_pow:int->num->int) (Xn:int) 2)
                              ((int_add:int->int->int)
                               ((int_mul:int->int->int)
                                ((int_of_num:num->int)(A_25519:num))
                               ((int_mul:int->int->int) (Xn:int)
                               (Zn:int)))
                              ((int_pow:int->num->int) (Zn:int) 2))) rem
                              (int_of_num:num->int)(p_25519:num) =
                              (int_mul:int->int->int)
                              ((int_mul:int->int->int)
                               ((int_of_num:num->int)4 rem
                                (int_of_num:num->int)(p_25519:num))
                               ((int_mul:int->int->int) (Xn:int)
                                (Zn:int) rem
                                (int_of_num:num->int)(p_25519:num)) rem
                               (int_of_num:num->int)(p_25519:num))
                              ((int_add:int->int->int)
                               ((int_pow:int->num->int) (Xn:int) 2 rem
                                (int_of_num:num->int)(p_25519:num))
                               ((int_add:int->int->int)
                                ((int_mul:int->int->int)
                                 ((int_of_num:num->int)(A_25519:num))
                                 ((int_mul:int->int->int) (Xn:int)
                                  (Zn:int) rem
                                  (int_of_num:num->int)(p_25519:num)) rem
                                 (int_of_num:num->int)(p_25519:num))
                                ((int_pow:int->num->int) (Zn:int) 2 rem
                                 (int_of_num:num->int)(p_25519:num)) rem
                                (int_of_num:num->int)(p_25519:num)) rem
                               (int_of_num:num->int)(p_25519:num)) rem
                              (int_of_num:num->int)(p_25519:num) rem
                              (int_of_num:num->int)(p_25519:num) [95]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC INT_REM_DOWN_CONV),7,6,5,4,91,90,89,88,87,94;
                              ((int_pow:int->num->int)
                               ((int_sub:int->int->int)
                                ((int_pow:int->num->int) (Xn:int) 2)
                               ((int_pow:int->num->int) (Zn:int) 2))
                               2 ==
                               (int_pow:int->num->int)
                               ((int_sub:int->int->int)
                                ((int_pow:int->num->int) (Xn:int) 2 rem
                                 (int_of_num:num->int)(p_25519:num))
                                ((int_pow:int->num->int) (Zn:int) 2 rem
                                 (int_of_num:num->int)(p_25519:num)) rem
                                (int_of_num:num->int)(p_25519:num))
                               2 rem
                               (int_of_num:num->int)(p_25519:num))
                              ((int_mod:int->int->int->bool)
                              ((int_of_num:num->int)((ring_char:(A)ring->num)
                                                    (f:(A)ring)))) /\
                              ((int_mul:int->int->int)
                               ((int_mul:int->int->int)
                                ((int_of_num:num->int)4)
                               ((int_mul:int->int->int) (Xn:int)
                               (Zn:int)))
                               ((int_add:int->int->int)
                                ((int_pow:int->num->int) (Xn:int) 2)
                               ((int_add:int->int->int)
                                ((int_mul:int->int->int)
                                 ((int_of_num:num->int)(A_25519:num))
                                ((int_mul:int->int->int) (Xn:int)
                                (Zn:int)))
                               ((int_pow:int->num->int) (Zn:int) 2))) ==
                               (int_mul:int->int->int)
                               ((int_mul:int->int->int)
                                ((int_of_num:num->int)4 rem
                                 (int_of_num:num->int)(p_25519:num))
                                ((int_mul:int->int->int) (Xn:int)
                                 (Zn:int) rem
                                 (int_of_num:num->int)(p_25519:num)) rem
                                (int_of_num:num->int)(p_25519:num))
                               ((int_add:int->int->int)
                                ((int_pow:int->num->int) (Xn:int) 2 rem
                                 (int_of_num:num->int)(p_25519:num))
                                ((int_add:int->int->int)
                                 ((int_mul:int->int->int)
                                  ((int_of_num:num->int)(A_25519:num))
                                  ((int_mul:int->int->int) (Xn:int)
                                   (Zn:int) rem
                                   (int_of_num:num->int)(p_25519:num)) rem
                                  (int_of_num:num->int)(p_25519:num))
                                 ((int_pow:int->num->int) (Zn:int) 2 rem
                                  (int_of_num:num->int)(p_25519:num)) rem
                                 (int_of_num:num->int)(p_25519:num)) rem
                                (int_of_num:num->int)(p_25519:num)) rem
                               (int_of_num:num->int)(p_25519:num))
                              ((int_mod:int->int->int->bool)
                              ((int_of_num:num->int)((ring_char:(A)ring->num)
                                                    (f:(A)ring)))) [96]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM INT_REM_EQ]),7,6,5,4,91,90,89,88,87,95;
                              (ring_of_int:(A)ring->int->A) (f:(A)ring)
                              ((int_pow:int->num->int)
                               ((int_sub:int->int->int)
                                ((int_pow:int->num->int) (Xn:int) 2)
                               ((int_pow:int->num->int) (Zn:int) 2))
                              2) =
                              (ring_of_int:(A)ring->int->A) (f:(A)ring)
                              ((ring_pow:(int)ring->int->num->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_sub:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((ring_pow:(int)ring->int->num->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                 (Xn:int)
                                2)
                               ((ring_pow:(int)ring->int->num->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Zn:int)
                               2))
                              2) /\
                              (ring_of_int:(A)ring->int->A) (f:(A)ring)
                              ((int_mul:int->int->int)
                               ((int_mul:int->int->int)
                                ((int_of_num:num->int)4)
                               ((int_mul:int->int->int) (Xn:int)
                               (Zn:int)))
                              ((int_add:int->int->int)
                               ((int_pow:int->num->int) (Xn:int) 2)
                              ((int_add:int->int->int)
                               ((int_mul:int->int->int)
                                ((int_of_num:num->int)(A_25519:num))
                               ((int_mul:int->int->int) (Xn:int)
                               (Zn:int)))
                              ((int_pow:int->num->int) (Zn:int) 2)))) =
                              (ring_of_int:(A)ring->int->A) (f:(A)ring)
                              ((ring_mul:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((ring_of_int:(int)ring->int->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                ((int_of_num:num->int)4))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Xn:int)
                               (Zn:int)))
                              ((ring_add:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_pow:(int)ring->int->num->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Xn:int)
                               2)
                              ((ring_add:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((int_of_num:num->int)(A_25519:num))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Xn:int)
                               (Zn:int)))
                              ((ring_pow:(int)ring->int->num->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               (Zn:int)
                              2)))) [97]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INTEGER_MOD_RING_CLAUSES; RING_OF_INT_EQ]),7,6,5,4,91,90,89,88,87,96;
                              (ring_pow:(A)ring->A->num->A) (f:(A)ring)
                              ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
                               ((ring_pow:(A)ring->A->num->A)
                                (f:(A)ring)
                                ((ring_of_int:(A)ring->int->A)
                                 (f:(A)ring)
                                (Xn:int))
                               2)
                              ((ring_pow:(A)ring->A->num->A)
                               (f:(A)ring)
                               ((ring_of_int:(A)ring->int->A)
                                (f:(A)ring)
                               (Zn:int))
                              2))
                              2 =
                              (ring_of_int:(A)ring->int->A) (f:(A)ring)
                              ((ring_pow:(int)ring->int->num->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_sub:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((ring_pow:(int)ring->int->num->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                 (Xn:int)
                                2)
                               ((ring_pow:(int)ring->int->num->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Zn:int)
                               2))
                              2) /\
                              (ring_mul:(A)ring->A->A->A) (f:(A)ring)
                              ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
                               ((ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                               4)
                              ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
                               ((ring_of_int:(A)ring->int->A)
                                (f:(A)ring)
                               (Xn:int))
                              ((ring_of_int:(A)ring->int->A)
                               (f:(A)ring)
                              (Zn:int))))
                              ((ring_add:(A)ring->A->A->A) (f:(A)ring)
                               ((ring_pow:(A)ring->A->num->A)
                                (f:(A)ring)
                                ((ring_of_int:(A)ring->int->A)
                                 (f:(A)ring)
                                (Xn:int))
                               2)
                              ((ring_add:(A)ring->A->A->A) (f:(A)ring)
                               ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
                                ((ring_of_num:(A)ring->num->A)
                                 (f:(A)ring)
                                (A_25519:num))
                               ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
                                ((ring_of_int:(A)ring->int->A)
                                 (f:(A)ring)
                                (Xn:int))
                               ((ring_of_int:(A)ring->int->A)
                                (f:(A)ring)
                               (Zn:int))))
                              ((ring_pow:(A)ring->A->num->A)
                               (f:(A)ring)
                               ((ring_of_int:(A)ring->int->A)
                                (f:(A)ring)
                               (Zn:int))
                              2))) =
                              (ring_of_int:(A)ring->int->A) (f:(A)ring)
                              ((ring_mul:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((ring_of_num:(int)ring->num->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                4)
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Xn:int)
                               (Zn:int)))
                              ((ring_add:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_pow:(int)ring->int->num->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Xn:int)
                               2)
                              ((ring_add:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((int_of_num:num->int)(A_25519:num))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Xn:int)
                               (Zn:int)))
                              ((ring_pow:(int)ring->int->num->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               (Zn:int)
                              2)))) [98]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [RING_OF_INT_CLAUSES; GSYM RING_OF_INT_OF_NUM]),7,6,5,4,91,90,89,88,87,97;
                              ((ring_pow:(int)ring->int->num->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_sub:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((ring_pow:(int)ring->int->num->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                 (Xn:int)
                                2)
                               ((ring_pow:(int)ring->int->num->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Zn:int)
                               2))
                               2 =
                               (X:int) /\
                               (ring_mul:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((ring_of_num:(int)ring->num->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                4)
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Xn:int)
                               (Zn:int)))
                               ((ring_add:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((ring_pow:(int)ring->int->num->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                 (Xn:int)
                                2)
                               ((ring_add:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((ring_mul:(int)ring->int->int->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                 ((int_of_num:num->int)(A_25519:num))
                                ((ring_mul:(int)ring->int->int->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                 (Xn:int)
                                (Zn:int)))
                               ((ring_pow:(int)ring->int->num->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Zn:int)
                               2))) =
                               (Z:int)) /\
                              (ring_mul:(int)ring->int->int->int)
                              ((integer_mod_ring:num->(int)ring)
                              (p_25519:num))
                              ((ring_mul:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_of_num:(int)ring->num->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                               4)
                              ((int_of_num:num->int)1))
                              ((ring_pow:(int)ring->int->num->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_sub:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((ring_mul:(int)ring->int->int->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                 (Xm:int)
                                (Xn:int))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Zm:int)
                               (Zn:int)))
                              2) =
                              (X':int) /\
                              (ring_mul:(int)ring->int->int->int)
                              ((integer_mod_ring:num->(int)ring)
                              (p_25519:num))
                              ((ring_mul:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_of_num:(int)ring->num->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                               4)
                              ((int_of_num:num->int)(x:num)))
                              ((ring_pow:(int)ring->int->num->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_sub:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((ring_mul:(int)ring->int->int->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                 (Xm:int)
                                (Zn:int))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Xn:int)
                               (Zm:int)))
                              2) =
                              (Z':int)
                              ==> (ring_pow:(A)ring->A->num->A)
                                  (f:(A)ring)
                                  ((ring_sub:(A)ring->A->A->A)
                                   (f:(A)ring)
                                   ((ring_pow:(A)ring->A->num->A)
                                    (f:(A)ring)
                                    ((ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                    (Xn:int))
                                   2)
                                  ((ring_pow:(A)ring->A->num->A)
                                   (f:(A)ring)
                                   ((ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                   (Zn:int))
                                  2))
                                  2 =
                                  (ring_of_int:(A)ring->int->A)
                                  (f:(A)ring)
                                  (X:int) /\
                                  (ring_mul:(A)ring->A->A->A)
                                  (f:(A)ring)
                                  ((ring_mul:(A)ring->A->A->A)
                                   (f:(A)ring)
                                   ((ring_of_num:(A)ring->num->A)
                                    (f:(A)ring)
                                   4)
                                  ((ring_mul:(A)ring->A->A->A)
                                   (f:(A)ring)
                                   ((ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                   (Xn:int))
                                  ((ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                  (Zn:int))))
                                  ((ring_add:(A)ring->A->A->A)
                                   (f:(A)ring)
                                   ((ring_pow:(A)ring->A->num->A)
                                    (f:(A)ring)
                                    ((ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                    (Xn:int))
                                   2)
                                  ((ring_add:(A)ring->A->A->A)
                                   (f:(A)ring)
                                   ((ring_mul:(A)ring->A->A->A)
                                    (f:(A)ring)
                                    ((ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                    (A_25519:num))
                                   ((ring_mul:(A)ring->A->A->A)
                                    (f:(A)ring)
                                    ((ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                    (Xn:int))
                                   ((ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                   (Zn:int))))
                                  ((ring_pow:(A)ring->A->num->A)
                                   (f:(A)ring)
                                   ((ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                   (Zn:int))
                                  2))) =
                                  (ring_of_int:(A)ring->int->A)
                                  (f:(A)ring)
                                  (Z:int) [99]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ((o) SUBST1_TAC SYM))),7,6,5,4,91,90,89,88,87,98;
                              (ring_pow:(int)ring->int->num->int)
                              ((integer_mod_ring:num->(int)ring)
                              (p_25519:num))
                              ((ring_sub:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_pow:(int)ring->int->num->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Xn:int)
                               2)
                              ((ring_pow:(int)ring->int->num->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               (Zn:int)
                              2))
                              2,
                              (ring_mul:(int)ring->int->int->int)
                              ((integer_mod_ring:num->(int)ring)
                              (p_25519:num))
                              ((ring_mul:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_of_num:(int)ring->num->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                               4)
                              ((ring_mul:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               (Xn:int)
                              (Zn:int)))
                              ((ring_add:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_pow:(int)ring->int->num->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Xn:int)
                               2)
                              ((ring_add:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((int_of_num:num->int)(A_25519:num))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Xn:int)
                               (Zn:int)))
                              ((ring_pow:(int)ring->int->num->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               (Zn:int)
                              2))) =
                              (X:int),(Z:int) /\
                              (ring_mul:(int)ring->int->int->int)
                              ((integer_mod_ring:num->(int)ring)
                              (p_25519:num))
                              ((ring_mul:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_of_num:(int)ring->num->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                               4)
                              ((int_of_num:num->int)1))
                              ((ring_pow:(int)ring->int->num->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_sub:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((ring_mul:(int)ring->int->int->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                 (Xm:int)
                                (Xn:int))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Zm:int)
                               (Zn:int)))
                              2),
                              (ring_mul:(int)ring->int->int->int)
                              ((integer_mod_ring:num->(int)ring)
                              (p_25519:num))
                              ((ring_mul:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_of_num:(int)ring->num->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                               4)
                              ((int_of_num:num->int)(x:num)))
                              ((ring_pow:(int)ring->int->num->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_sub:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((ring_mul:(int)ring->int->int->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                 (Xm:int)
                                (Zn:int))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Xn:int)
                               (Zm:int)))
                              2) =
                              (X':int),(Z':int)
                              ==> (ring_pow:(A)ring->A->num->A)
                                  (f:(A)ring)
                                  ((ring_sub:(A)ring->A->A->A)
                                   (f:(A)ring)
                                   ((ring_pow:(A)ring->A->num->A)
                                    (f:(A)ring)
                                    ((ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                    (Xn:int))
                                   2)
                                  ((ring_pow:(A)ring->A->num->A)
                                   (f:(A)ring)
                                   ((ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                   (Zn:int))
                                  2))
                                  2,
                                  (ring_mul:(A)ring->A->A->A)
                                  (f:(A)ring)
                                  ((ring_mul:(A)ring->A->A->A)
                                   (f:(A)ring)
                                   ((ring_of_num:(A)ring->num->A)
                                    (f:(A)ring)
                                   4)
                                  ((ring_mul:(A)ring->A->A->A)
                                   (f:(A)ring)
                                   ((ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                   (Xn:int))
                                  ((ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                  (Zn:int))))
                                  ((ring_add:(A)ring->A->A->A)
                                   (f:(A)ring)
                                   ((ring_pow:(A)ring->A->num->A)
                                    (f:(A)ring)
                                    ((ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                    (Xn:int))
                                   2)
                                  ((ring_add:(A)ring->A->A->A)
                                   (f:(A)ring)
                                   ((ring_mul:(A)ring->A->A->A)
                                    (f:(A)ring)
                                    ((ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                    (A_25519:num))
                                   ((ring_mul:(A)ring->A->A->A)
                                    (f:(A)ring)
                                    ((ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                    (Xn:int))
                                   ((ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                   (Zn:int))))
                                  ((ring_pow:(A)ring->A->num->A)
                                   (f:(A)ring)
                                   ((ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                   (Zn:int))
                                  2))) =
                                  (ring_of_int:(A)ring->int->A)
                                  (f:(A)ring)
                                  (X:int),
                                  (ring_of_int:(A)ring->int->A)
                                  (f:(A)ring)
                                  (Z:int) [100]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [PAIR_EQ; GSYM curve25519; curve25519x]),7,6,5,4,91,90,89,88,87,99;
                              (montgomery_xzdouble:(int)ring#int#int->int#int->int#int)
                              (curve25519:(int)ring#int#int)
                              ((Xn:int),(Zn:int)) =
                              (X:int),(Z:int) /\
                              (montgomery_xzdiffadd:(int)ring#int#int->int#int->int#int->int#int->int#int)
                              (curve25519:(int)ring#int#int)
                              ((int_of_num:num->int)(x:num),
                               (int_of_num:num->int)1)
                              ((Xm:int),(Zm:int))
                              ((Xn:int),(Zn:int)) =
                              (X':int),(Z':int)
                              ==> (montgomery_xzdouble:(A)ring#A#A->A#A->A#A)
                                  ((curve25519x:(A)ring->(A)ring#A#A)
                                  (f:(A)ring))
                                  ((ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (Xn:int),
                                   (ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (Zn:int)) =
                                  (ring_of_int:(A)ring->int->A)
                                  (f:(A)ring)
                                  (X:int),
                                  (ring_of_int:(A)ring->int->A)
                                  (f:(A)ring)
                                  (Z:int) [101]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [montgomery_xzdiffadd; montgomery_xzdouble; curve25519; curve25519x]),7,6,5,4,91,90,89,88,87,100;
                              (montgomery_xzdouble:(A)ring#A#A->A#A->A#A)
                              ((curve25519x:(A)ring->(A)ring#A#A)
                              (f:(A)ring))
                              ((ring_of_int:(A)ring->int->A)
                               (f:(A)ring)
                               (Xn:int),
                               (ring_of_int:(A)ring->int->A)
                               (f:(A)ring)
                               (Zn:int)) =
                              (ring_of_int:(A)ring->int->A) (f:(A)ring)
                              (X:int),
                              (ring_of_int:(A)ring->int->A) (f:(A)ring)
                              (Z:int) [102]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [PAIR_EQ]))),7,6,5,4,91,90,89,88,87,93,101;
                              (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                              (f:(A)ring)
                              ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                               ((curve25519x_group:(A)ring->((A#A)option)group)
                               (f:(A)ring))
                               ((SOME:A#A->(A#A)option)
                               ((ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                (x:num),
                                (y:A)))
                              (2 * (m:num)))
                              ((montgomery_xzdouble:(A)ring#A#A->A#A->A#A)
                               ((curve25519x:(A)ring->(A)ring#A#A)
                               (f:(A)ring))
                              ((ring_of_int:(A)ring->int->A)
                               (f:(A)ring)
                               (Xn:int),
                               (ring_of_int:(A)ring->int->A)
                               (f:(A)ring)
                               (Zn:int))) =
                              (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                              (f:(A)ring)
                              ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                               ((curve25519x_group:(A)ring->((A#A)option)group)
                               (f:(A)ring))
                               ((SOME:A#A->(A#A)option)
                               ((ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                (x:num),
                                (y:A)))
                              (2 * (m:num)))
                              ((ring_of_int:(A)ring->int->A)
                               (f:(A)ring)
                               (X:int),
                               (ring_of_int:(A)ring->int->A)
                               (f:(A)ring)
                               (Z:int)) [103]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),7,6,5,4,91,90,89,88,87,93,102;
                              (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                              (f:(A)ring)
                              ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                               ((curve25519x_group:(A)ring->((A#A)option)group)
                               (f:(A)ring))
                               ((SOME:A#A->(A#A)option)
                               ((ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                (x:num),
                                (y:A)))
                              (2 * (m:num)))
                              ((montgomery_xzdouble:(A)ring#A#A->A#A->A#A)
                               ((curve25519x:(A)ring->(A)ring#A#A)
                               (f:(A)ring))
                              ((ring_of_int:(A)ring->int->A)
                               (f:(A)ring)
                               (Xn:int),
                               (ring_of_int:(A)ring->int->A)
                               (f:(A)ring)
                               (Zn:int)))
                              ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                  (f:(A)ring)
                                  ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                   ((curve25519x_group:(A)ring->((A#A)option)group)
                                   (f:(A)ring))
                                   ((SOME:A#A->(A#A)option)
                                   ((ring_of_num:(A)ring->num->A)
                                    (f:(A)ring)
                                    (x:num),
                                    (y:A)))
                                  (2 * (m:num)))
                                  ((ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (X:int),
                                   (ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (Z:int)) [104]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_IMP),7,6,5,4,91,90,89,88,87,93,103;
                              ((ring_of_num:(A)ring->num->A)
                               (f:(A)ring)
                               (A_25519:num) IN
                               (ring_carrier:(A)ring->A->bool)
                               (f:(A)ring) /\
                               (ring_of_num:(A)ring->num->A)
                               (f:(A)ring)
                               1 IN
                               (ring_carrier:(A)ring->A->bool)
                               (f:(A)ring)
                               ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                   (f:(A)ring)
                                   ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                    ((curve25519x_group:(A)ring->((A#A)option)group)
                                    (f:(A)ring))
                                    ((SOME:A#A->(A#A)option)
                                    ((ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     (x:num),
                                     (y:A)))
                                   (2 * (m:num)))
                                   ((montgomery_xzdouble:(A)ring#A#A->A#A->A#A)
                                    ((curve25519x:(A)ring->(A)ring#A#A)
                                    (f:(A)ring))
                                   ((ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                    (Xn:int),
                                    (ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                    (Zn:int))))
                              ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                  (f:(A)ring)
                                  ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                   ((curve25519x_group:(A)ring->((A#A)option)group)
                                   (f:(A)ring))
                                   ((SOME:A#A->(A#A)option)
                                   ((ring_of_num:(A)ring->num->A)
                                    (f:(A)ring)
                                    (x:num),
                                    (y:A)))
                                  (2 * (m:num)))
                                  ((ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (X:int),
                                   (ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (Z:int)) [105]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [RING_OF_NUM; FIELD_NONTRIVIAL]),7,6,5,4,91,90,89,88,87,93,104;
                              (~(57896044618658097711785492504343953926634992332820282019728792003956564819949 =
                                 2) /\
                               (ring_of_num:(A)ring->num->A)
                               (f:(A)ring)
                               (A_25519:num) IN
                               (ring_carrier:(A)ring->A->bool)
                               (f:(A)ring) /\
                               (ring_of_num:(A)ring->num->A)
                               (f:(A)ring)
                               1 IN
                               (ring_carrier:(A)ring->A->bool)
                               (f:(A)ring)
                               ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                   (f:(A)ring)
                                   ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                    ((curve25519x_group:(A)ring->((A#A)option)group)
                                    (f:(A)ring))
                                    ((SOME:A#A->(A#A)option)
                                    ((ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     (x:num),
                                     (y:A)))
                                   (2 * (m:num)))
                                   ((montgomery_xzdouble:(A)ring#A#A->A#A->A#A)
                                    ((curve25519x:(A)ring->(A)ring#A#A)
                                    (f:(A)ring))
                                   ((ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                    (Xn:int),
                                    (ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                    (Zn:int))))
                              ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                  (f:(A)ring)
                                  ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                   ((curve25519x_group:(A)ring->((A#A)option)group)
                                   (f:(A)ring))
                                   ((SOME:A#A->(A#A)option)
                                   ((ring_of_num:(A)ring->num->A)
                                    (f:(A)ring)
                                    (x:num),
                                    (y:A)))
                                  (2 * (m:num)))
                                  ((ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (X:int),
                                   (ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (Z:int)) [106]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC NUM_REDUCE_CONV),7,6,5,4,91,90,89,88,87,93,105;
                              (~((p_25519:num) = 2) /\
                               (ring_of_num:(A)ring->num->A)
                               (f:(A)ring)
                               (A_25519:num) IN
                               (ring_carrier:(A)ring->A->bool)
                               (f:(A)ring) /\
                               (ring_of_num:(A)ring->num->A)
                               (f:(A)ring)
                               1 IN
                               (ring_carrier:(A)ring->A->bool)
                               (f:(A)ring)
                               ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                   (f:(A)ring)
                                   ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                    ((curve25519x_group:(A)ring->((A#A)option)group)
                                    (f:(A)ring))
                                    ((SOME:A#A->(A#A)option)
                                    ((ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     (x:num),
                                     (y:A)))
                                   (2 * (m:num)))
                                   ((montgomery_xzdouble:(A)ring#A#A->A#A->A#A)
                                    ((curve25519x:(A)ring->(A)ring#A#A)
                                    (f:(A)ring))
                                   ((ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                    (Xn:int),
                                    (ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                    (Zn:int))))
                              ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                  (f:(A)ring)
                                  ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                   ((curve25519x_group:(A)ring->((A#A)option)group)
                                   (f:(A)ring))
                                   ((SOME:A#A->(A#A)option)
                                   ((ring_of_num:(A)ring->num->A)
                                    (f:(A)ring)
                                    (x:num),
                                    (y:A)))
                                  (2 * (m:num)))
                                  ((ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (X:int),
                                   (ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (Z:int)) [107]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [p_25519]),7,6,5,4,91,90,89,88,87,93,106;
                              (~((p_25519:num) = 2) /\
                               (ring_of_num:(A)ring->num->A)
                               (f:(A)ring)
                               (A_25519:num) IN
                               (ring_carrier:(A)ring->A->bool)
                               (f:(A)ring) /\
                               (ring_of_num:(A)ring->num->A)
                               (f:(A)ring)
                               1 IN
                               (ring_carrier:(A)ring->A->bool)
                               (f:(A)ring) /\
                               (montgomery_nonsingular:(A)ring#A#A->bool)
                               ((curve25519x:(A)ring->(A)ring#A#A)
                               (f:(A)ring))
                               ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                   (f:(A)ring)
                                   ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                    ((curve25519x_group:(A)ring->((A#A)option)group)
                                    (f:(A)ring))
                                    ((SOME:A#A->(A#A)option)
                                    ((ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     (x:num),
                                     (y:A)))
                                   (2 * (m:num)))
                                   ((montgomery_xzdouble:(A)ring#A#A->A#A->A#A)
                                    ((curve25519x:(A)ring->(A)ring#A#A)
                                    (f:(A)ring))
                                   ((ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                    (Xn:int),
                                    (ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                    (Zn:int))))
                              ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                  (f:(A)ring)
                                  ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                   ((curve25519x_group:(A)ring->((A#A)option)group)
                                   (f:(A)ring))
                                   ((SOME:A#A->(A#A)option)
                                   ((ring_of_num:(A)ring->num->A)
                                    (f:(A)ring)
                                    (x:num),
                                    (y:A)))
                                  (2 * (m:num)))
                                  ((ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (X:int),
                                   (ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (Z:int)) [108]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [MONTGOMERY_NONSINGULAR_CURVE25519X]),7,6,5,4,91,90,89,88,87,93,107;
                              ((field:(A)ring->bool) (f:(A)ring) /\
                               ~((ring_char:(A)ring->num) (f:(A)ring) =
                                 2) /\
                               (ring_of_num:(A)ring->num->A)
                               (f:(A)ring)
                               (A_25519:num) IN
                               (ring_carrier:(A)ring->A->bool)
                               (f:(A)ring) /\
                               (ring_of_num:(A)ring->num->A)
                               (f:(A)ring)
                               1 IN
                               (ring_carrier:(A)ring->A->bool)
                               (f:(A)ring) /\
                               (montgomery_nonsingular:(A)ring#A#A->bool)
                               ((f:(A)ring),
                                (ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                (A_25519:num),
                                (ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                1) /\
                               (SOME:A#A->(A#A)option)
                               ((ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                (x:num),
                                (y:A)) IN
                               (group_carrier:((A#A)option)group->(A#A)option->bool)
                               ((montgomery_group:(A)ring#A#A->((A#A)option)group)
                               ((f:(A)ring),
                                (ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                (A_25519:num),
                                (ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                1)) /\
                               (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                               (f:(A)ring)
                               ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                ((montgomery_group:(A)ring#A#A->((A#A)option)group)
                                ((f:(A)ring),
                                 (ring_of_num:(A)ring->num->A)
                                 (f:(A)ring)
                                 (A_25519:num),
                                 (ring_of_num:(A)ring->num->A)
                                 (f:(A)ring)
                                 1))
                                ((SOME:A#A->(A#A)option)
                                ((ring_of_num:(A)ring->num->A)
                                 (f:(A)ring)
                                 (x:num),
                                 (y:A)))
                               (m:num))
                               ((ring_of_int:(A)ring->int->A)
                                (f:(A)ring)
                                (Xn:int),
                                (ring_of_int:(A)ring->int->A)
                                (f:(A)ring)
                                (Zn:int))
                               ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                   (f:(A)ring)
                                   ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                    ((montgomery_group:(A)ring#A#A->((A#A)option)group)
                                    ((f:(A)ring),
                                     (ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     (A_25519:num),
                                     (ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     1))
                                    ((SOME:A#A->(A#A)option)
                                    ((ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     (x:num),
                                     (y:A)))
                                   (2 * (m:num)))
                                   ((montgomery_xzdouble:(A)ring#A#A->A#A->A#A)
                                    ((f:(A)ring),
                                     (ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     (A_25519:num),
                                     (ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     1)
                                   ((ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                    (Xn:int),
                                    (ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                    (Zn:int))))
                              ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                  (f:(A)ring)
                                  ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                   ((curve25519x_group:(A)ring->((A#A)option)group)
                                   (f:(A)ring))
                                   ((SOME:A#A->(A#A)option)
                                   ((ring_of_num:(A)ring->num->A)
                                    (f:(A)ring)
                                    (x:num),
                                    (y:A)))
                                  (2 * (m:num)))
                                  ((ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (X:int),
                                   (ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (Z:int)) [109]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM curve25519x; GSYM curve25519x_group]),7,6,5,4,91,90,89,88,87,93,108;
                              ((field:(A)ring->bool) (f:(A)ring) /\
                               ~((ring_char:(A)ring->num) (f:(A)ring) =
                                 2) /\
                               (ring_of_num:(A)ring->num->A)
                               (f:(A)ring)
                               (A_25519:num) IN
                               (ring_carrier:(A)ring->A->bool)
                               (f:(A)ring) /\
                               (ring_of_num:(A)ring->num->A)
                               (f:(A)ring)
                               1 IN
                               (ring_carrier:(A)ring->A->bool)
                               (f:(A)ring) /\
                               (montgomery_nonsingular:(A)ring#A#A->bool)
                               ((f:(A)ring),
                                (ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                (A_25519:num),
                                (ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                1) /\
                               (SOME:A#A->(A#A)option)
                               ((ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                (x:num),
                                (y:A)) IN
                               (group_carrier:((A#A)option)group->(A#A)option->bool)
                               ((montgomery_group:(A)ring#A#A->((A#A)option)group)
                               ((f:(A)ring),
                                (ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                (A_25519:num),
                                (ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                1)) /\
                               (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                               (f:(A)ring)
                               ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                ((montgomery_group:(A)ring#A#A->((A#A)option)group)
                                ((f:(A)ring),
                                 (ring_of_num:(A)ring->num->A)
                                 (f:(A)ring)
                                 (A_25519:num),
                                 (ring_of_num:(A)ring->num->A)
                                 (f:(A)ring)
                                 1))
                                ((SOME:A#A->(A#A)option)
                                ((ring_of_num:(A)ring->num->A)
                                 (f:(A)ring)
                                 (x:num),
                                 (y:A)))
                               (m:num))
                               ((ring_of_int:(A)ring->int->A)
                                (f:(A)ring)
                                (Xn:int),
                                (ring_of_int:(A)ring->int->A)
                                (f:(A)ring)
                                (Zn:int))
                               ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                   (f:(A)ring)
                                   ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                    ((montgomery_group:(A)ring#A#A->((A#A)option)group)
                                    ((f:(A)ring),
                                     (ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     (A_25519:num),
                                     (ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     1))
                                    ((SOME:A#A->(A#A)option)
                                    ((ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     (x:num),
                                     (y:A)))
                                   (2 * (m:num)))
                                   ((montgomery_xzdouble:(A)ring#A#A->A#A->A#A)
                                    ((f:(A)ring),
                                     (ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     (A_25519:num),
                                     (ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     1)
                                   ((ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                    (Xn:int),
                                    (ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                    (Zn:int))))
                              ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                  (f:(A)ring)
                                  ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                   ((curve25519x_group:(A)ring->((A#A)option)group)
                                   (f:(A)ring))
                                   ((SOME:A#A->(A#A)option)
                                   ((ring_of_num:(A)ring->num->A)
                                    (f:(A)ring)
                                    (x:num),
                                    (y:A)))
                                  (2 * (m:num) + 0))
                                  ((ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (X:int),
                                   (ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (Z:int)) [110]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ADD_CLAUSES]),7,6,5,4,91,90,89,88,87,93,109;
                              (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                              (f:(A)ring)
                              ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                               ((curve25519x_group:(A)ring->((A#A)option)group)
                               (f:(A)ring))
                               ((SOME:A#A->(A#A)option)
                               ((ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                (x:num),
                                (y:A)))
                              (2 * (m:num) + 0))
                              ((ring_of_int:(A)ring->int->A)
                               (f:(A)ring)
                               (X:int),
                               (ring_of_int:(A)ring->int->A)
                               (f:(A)ring)
                               (Z:int)) [111] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "f:A ring";
     parse_term "ring_of_num f A_25519:A";
     parse_term "ring_of_num f 1:A";
     parse_term "SOME(ring_of_num f x,y):(A#A)option";
     parse_term "m:num";
     parse_term "ring_of_int f Xn:A,ring_of_int f Zn"]
     MONTGOMERY_XZDOUBLE_GROUP)),7,6,5,4,91,90,89,88,87,93,110;
                              (int_mul:int->int->int)
                              ((int_mul:int->int->int)
                               ((int_of_num:num->int)4)
                              ((int_of_num:num->int)1))
                              ((int_pow:int->num->int)
                               ((int_sub:int->int->int)
                                ((int_mul:int->int->int) (Xm:int)
                                (Xn:int))
                               ((int_mul:int->int->int) (Zm:int)
                               (Zn:int)))
                              2) rem
                              (int_of_num:num->int)(p_25519:num) =
                              (int_mul:int->int->int)
                              ((int_mul:int->int->int)
                               ((int_of_num:num->int)4)
                              ((int_of_num:num->int)1))
                              ((int_pow:int->num->int)
                               ((int_sub:int->int->int)
                                ((int_mul:int->int->int) (Xm:int)
                                (Xn:int))
                               ((int_mul:int->int->int) (Zm:int)
                               (Zn:int)))
                              2) rem
                              (int_of_num:num->int)(p_25519:num) /\
                              (int_mul:int->int->int)
                              ((int_mul:int->int->int)
                               ((int_of_num:num->int)4)
                              ((int_of_num:num->int)(x:num)))
                              ((int_pow:int->num->int)
                               ((int_sub:int->int->int)
                                ((int_mul:int->int->int) (Xm:int)
                                (Zn:int))
                               ((int_mul:int->int->int) (Xn:int)
                               (Zm:int)))
                              2) rem
                              (int_of_num:num->int)(p_25519:num) =
                              (int_mul:int->int->int)
                              ((int_mul:int->int->int)
                               ((int_of_num:num->int)4)
                              ((int_of_num:num->int)(x:num)))
                              ((int_pow:int->num->int)
                               ((int_sub:int->int->int)
                                ((int_mul:int->int->int) (Xm:int)
                                (Zn:int))
                               ((int_mul:int->int->int) (Xn:int)
                               (Zm:int)))
                              2) rem
                              (int_of_num:num->int)(p_25519:num) [112]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),7,6,5,4,91,90,89,88,87;
                              (int_mul:int->int->int)
                              ((int_mul:int->int->int)
                               ((int_of_num:num->int)4)
                              ((int_of_num:num->int)1))
                              ((int_pow:int->num->int)
                               ((int_sub:int->int->int)
                                ((int_mul:int->int->int) (Xm:int)
                                (Xn:int))
                               ((int_mul:int->int->int) (Zm:int)
                               (Zn:int)))
                              2) rem
                              (int_of_num:num->int)(p_25519:num) =
                              (int_mul:int->int->int)
                              ((int_mul:int->int->int)
                               ((int_of_num:num->int)4 rem
                                (int_of_num:num->int)(p_25519:num))
                               ((int_of_num:num->int)1) rem
                               (int_of_num:num->int)(p_25519:num))
                              ((int_pow:int->num->int)
                               ((int_sub:int->int->int)
                                ((int_mul:int->int->int) (Xm:int)
                                 (Xn:int) rem
                                 (int_of_num:num->int)(p_25519:num))
                                ((int_mul:int->int->int) (Zm:int)
                                 (Zn:int) rem
                                 (int_of_num:num->int)(p_25519:num)) rem
                                (int_of_num:num->int)(p_25519:num))
                               2 rem
                               (int_of_num:num->int)(p_25519:num)) rem
                              (int_of_num:num->int)(p_25519:num) rem
                              (int_of_num:num->int)(p_25519:num) /\
                              (int_mul:int->int->int)
                              ((int_mul:int->int->int)
                               ((int_of_num:num->int)4)
                              ((int_of_num:num->int)(x:num)))
                              ((int_pow:int->num->int)
                               ((int_sub:int->int->int)
                                ((int_mul:int->int->int) (Xm:int)
                                (Zn:int))
                               ((int_mul:int->int->int) (Xn:int)
                               (Zm:int)))
                              2) rem
                              (int_of_num:num->int)(p_25519:num) =
                              (int_mul:int->int->int)
                              ((int_mul:int->int->int)
                               ((int_of_num:num->int)4 rem
                                (int_of_num:num->int)(p_25519:num))
                               ((int_of_num:num->int)(x:num)) rem
                               (int_of_num:num->int)(p_25519:num))
                              ((int_pow:int->num->int)
                               ((int_sub:int->int->int)
                                ((int_mul:int->int->int) (Xm:int)
                                 (Zn:int) rem
                                 (int_of_num:num->int)(p_25519:num))
                                ((int_mul:int->int->int) (Xn:int)
                                 (Zm:int) rem
                                 (int_of_num:num->int)(p_25519:num)) rem
                                (int_of_num:num->int)(p_25519:num))
                               2 rem
                               (int_of_num:num->int)(p_25519:num)) rem
                              (int_of_num:num->int)(p_25519:num) rem
                              (int_of_num:num->int)(p_25519:num) [113]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC INT_REM_DOWN_CONV),7,6,5,4,91,90,89,88,87,112;
                              ((int_mul:int->int->int)
                               ((int_mul:int->int->int)
                                ((int_of_num:num->int)4)
                               ((int_of_num:num->int)1))
                               ((int_pow:int->num->int)
                                ((int_sub:int->int->int)
                                 ((int_mul:int->int->int) (Xm:int)
                                 (Xn:int))
                                ((int_mul:int->int->int) (Zm:int)
                                (Zn:int)))
                               2) ==
                               (int_mul:int->int->int)
                               ((int_mul:int->int->int)
                                ((int_of_num:num->int)4 rem
                                 (int_of_num:num->int)(p_25519:num))
                                ((int_of_num:num->int)1) rem
                                (int_of_num:num->int)(p_25519:num))
                               ((int_pow:int->num->int)
                                ((int_sub:int->int->int)
                                 ((int_mul:int->int->int) (Xm:int)
                                  (Xn:int) rem
                                  (int_of_num:num->int)(p_25519:num))
                                 ((int_mul:int->int->int) (Zm:int)
                                  (Zn:int) rem
                                  (int_of_num:num->int)(p_25519:num)) rem
                                 (int_of_num:num->int)(p_25519:num))
                                2 rem
                                (int_of_num:num->int)(p_25519:num)) rem
                               (int_of_num:num->int)(p_25519:num))
                              ((int_mod:int->int->int->bool)
                              ((int_of_num:num->int)((ring_char:(A)ring->num)
                                                    (f:(A)ring)))) /\
                              ((int_mul:int->int->int)
                               ((int_mul:int->int->int)
                                ((int_of_num:num->int)4)
                               ((int_of_num:num->int)(x:num)))
                               ((int_pow:int->num->int)
                                ((int_sub:int->int->int)
                                 ((int_mul:int->int->int) (Xm:int)
                                 (Zn:int))
                                ((int_mul:int->int->int) (Xn:int)
                                (Zm:int)))
                               2) ==
                               (int_mul:int->int->int)
                               ((int_mul:int->int->int)
                                ((int_of_num:num->int)4 rem
                                 (int_of_num:num->int)(p_25519:num))
                                ((int_of_num:num->int)(x:num)) rem
                                (int_of_num:num->int)(p_25519:num))
                               ((int_pow:int->num->int)
                                ((int_sub:int->int->int)
                                 ((int_mul:int->int->int) (Xm:int)
                                  (Zn:int) rem
                                  (int_of_num:num->int)(p_25519:num))
                                 ((int_mul:int->int->int) (Xn:int)
                                  (Zm:int) rem
                                  (int_of_num:num->int)(p_25519:num)) rem
                                 (int_of_num:num->int)(p_25519:num))
                                2 rem
                                (int_of_num:num->int)(p_25519:num)) rem
                               (int_of_num:num->int)(p_25519:num))
                              ((int_mod:int->int->int->bool)
                              ((int_of_num:num->int)((ring_char:(A)ring->num)
                                                    (f:(A)ring)))) [114]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM INT_REM_EQ]),7,6,5,4,91,90,89,88,87,113;
                              (ring_of_int:(A)ring->int->A) (f:(A)ring)
                              ((int_mul:int->int->int)
                               ((int_mul:int->int->int)
                                ((int_of_num:num->int)4)
                               ((int_of_num:num->int)1))
                              ((int_pow:int->num->int)
                               ((int_sub:int->int->int)
                                ((int_mul:int->int->int) (Xm:int)
                                (Xn:int))
                               ((int_mul:int->int->int) (Zm:int)
                               (Zn:int)))
                              2)) =
                              (ring_of_int:(A)ring->int->A) (f:(A)ring)
                              ((ring_mul:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((ring_of_int:(int)ring->int->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                ((int_of_num:num->int)4))
                               ((int_of_num:num->int)1))
                              ((ring_pow:(int)ring->int->num->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_sub:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((ring_mul:(int)ring->int->int->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                 (Xm:int)
                                (Xn:int))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Zm:int)
                               (Zn:int)))
                              2)) /\
                              (ring_of_int:(A)ring->int->A) (f:(A)ring)
                              ((int_mul:int->int->int)
                               ((int_mul:int->int->int)
                                ((int_of_num:num->int)4)
                               ((int_of_num:num->int)(x:num)))
                              ((int_pow:int->num->int)
                               ((int_sub:int->int->int)
                                ((int_mul:int->int->int) (Xm:int)
                                (Zn:int))
                               ((int_mul:int->int->int) (Xn:int)
                               (Zm:int)))
                              2)) =
                              (ring_of_int:(A)ring->int->A) (f:(A)ring)
                              ((ring_mul:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((ring_of_int:(int)ring->int->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                ((int_of_num:num->int)4))
                               ((int_of_num:num->int)(x:num)))
                              ((ring_pow:(int)ring->int->num->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_sub:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((ring_mul:(int)ring->int->int->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                 (Xm:int)
                                (Zn:int))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Xn:int)
                               (Zm:int)))
                              2)) [115]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INTEGER_MOD_RING_CLAUSES; RING_OF_INT_EQ]),7,6,5,4,91,90,89,88,87,114;
                              (ring_mul:(A)ring->A->A->A) (f:(A)ring)
                              ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
                               ((ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                               4)
                              ((ring_1:(A)ring->A) (f:(A)ring)))
                              ((ring_pow:(A)ring->A->num->A)
                               (f:(A)ring)
                               ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
                                ((ring_mul:(A)ring->A->A->A)
                                 (f:(A)ring)
                                 ((ring_of_int:(A)ring->int->A)
                                  (f:(A)ring)
                                 (Xm:int))
                                ((ring_of_int:(A)ring->int->A)
                                 (f:(A)ring)
                                (Xn:int)))
                               ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
                                ((ring_of_int:(A)ring->int->A)
                                 (f:(A)ring)
                                (Zm:int))
                               ((ring_of_int:(A)ring->int->A)
                                (f:(A)ring)
                               (Zn:int))))
                              2) =
                              (ring_of_int:(A)ring->int->A) (f:(A)ring)
                              ((ring_mul:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((ring_of_num:(int)ring->num->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                4)
                               ((int_of_num:num->int)1))
                              ((ring_pow:(int)ring->int->num->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_sub:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((ring_mul:(int)ring->int->int->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                 (Xm:int)
                                (Xn:int))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Zm:int)
                               (Zn:int)))
                              2)) /\
                              (ring_mul:(A)ring->A->A->A) (f:(A)ring)
                              ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
                               ((ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                               4)
                              ((ring_of_num:(A)ring->num->A)
                               (f:(A)ring)
                              (x:num)))
                              ((ring_pow:(A)ring->A->num->A)
                               (f:(A)ring)
                               ((ring_sub:(A)ring->A->A->A) (f:(A)ring)
                                ((ring_mul:(A)ring->A->A->A)
                                 (f:(A)ring)
                                 ((ring_of_int:(A)ring->int->A)
                                  (f:(A)ring)
                                 (Xm:int))
                                ((ring_of_int:(A)ring->int->A)
                                 (f:(A)ring)
                                (Zn:int)))
                               ((ring_mul:(A)ring->A->A->A) (f:(A)ring)
                                ((ring_of_int:(A)ring->int->A)
                                 (f:(A)ring)
                                (Xn:int))
                               ((ring_of_int:(A)ring->int->A)
                                (f:(A)ring)
                               (Zm:int))))
                              2) =
                              (ring_of_int:(A)ring->int->A) (f:(A)ring)
                              ((ring_mul:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((ring_of_num:(int)ring->num->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                4)
                               ((int_of_num:num->int)(x:num)))
                              ((ring_pow:(int)ring->int->num->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_sub:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((ring_mul:(int)ring->int->int->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                 (Xm:int)
                                (Zn:int))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Xn:int)
                               (Zm:int)))
                              2)) [116]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [RING_OF_INT_CLAUSES; GSYM RING_OF_INT_OF_NUM]),7,6,5,4,91,90,89,88,87,115;
                              ((ring_pow:(int)ring->int->num->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_sub:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((ring_pow:(int)ring->int->num->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                 (Xn:int)
                                2)
                               ((ring_pow:(int)ring->int->num->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Zn:int)
                               2))
                               2 =
                               (X:int) /\
                               (ring_mul:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((ring_of_num:(int)ring->num->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                4)
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Xn:int)
                               (Zn:int)))
                               ((ring_add:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((ring_pow:(int)ring->int->num->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                 (Xn:int)
                                2)
                               ((ring_add:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((ring_mul:(int)ring->int->int->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                 ((int_of_num:num->int)(A_25519:num))
                                ((ring_mul:(int)ring->int->int->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                 (Xn:int)
                                (Zn:int)))
                               ((ring_pow:(int)ring->int->num->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Zn:int)
                               2))) =
                               (Z:int)) /\
                              (ring_mul:(int)ring->int->int->int)
                              ((integer_mod_ring:num->(int)ring)
                              (p_25519:num))
                              ((ring_mul:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_of_num:(int)ring->num->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                               4)
                              ((int_of_num:num->int)1))
                              ((ring_pow:(int)ring->int->num->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_sub:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((ring_mul:(int)ring->int->int->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                 (Xm:int)
                                (Xn:int))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Zm:int)
                               (Zn:int)))
                              2) =
                              (X':int) /\
                              (ring_mul:(int)ring->int->int->int)
                              ((integer_mod_ring:num->(int)ring)
                              (p_25519:num))
                              ((ring_mul:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_of_num:(int)ring->num->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                               4)
                              ((int_of_num:num->int)(x:num)))
                              ((ring_pow:(int)ring->int->num->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_sub:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((ring_mul:(int)ring->int->int->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                 (Xm:int)
                                (Zn:int))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Xn:int)
                               (Zm:int)))
                              2) =
                              (Z':int)
                              ==> (ring_mul:(A)ring->A->A->A)
                                  (f:(A)ring)
                                  ((ring_mul:(A)ring->A->A->A)
                                   (f:(A)ring)
                                   ((ring_of_num:(A)ring->num->A)
                                    (f:(A)ring)
                                   4)
                                  ((ring_1:(A)ring->A) (f:(A)ring)))
                                  ((ring_pow:(A)ring->A->num->A)
                                   (f:(A)ring)
                                   ((ring_sub:(A)ring->A->A->A)
                                    (f:(A)ring)
                                    ((ring_mul:(A)ring->A->A->A)
                                     (f:(A)ring)
                                     ((ring_of_int:(A)ring->int->A)
                                      (f:(A)ring)
                                     (Xm:int))
                                    ((ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                    (Xn:int)))
                                   ((ring_mul:(A)ring->A->A->A)
                                    (f:(A)ring)
                                    ((ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                    (Zm:int))
                                   ((ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                   (Zn:int))))
                                  2) =
                                  (ring_of_int:(A)ring->int->A)
                                  (f:(A)ring)
                                  (X':int) /\
                                  (ring_mul:(A)ring->A->A->A)
                                  (f:(A)ring)
                                  ((ring_mul:(A)ring->A->A->A)
                                   (f:(A)ring)
                                   ((ring_of_num:(A)ring->num->A)
                                    (f:(A)ring)
                                   4)
                                  ((ring_of_num:(A)ring->num->A)
                                   (f:(A)ring)
                                  (x:num)))
                                  ((ring_pow:(A)ring->A->num->A)
                                   (f:(A)ring)
                                   ((ring_sub:(A)ring->A->A->A)
                                    (f:(A)ring)
                                    ((ring_mul:(A)ring->A->A->A)
                                     (f:(A)ring)
                                     ((ring_of_int:(A)ring->int->A)
                                      (f:(A)ring)
                                     (Xm:int))
                                    ((ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                    (Zn:int)))
                                   ((ring_mul:(A)ring->A->A->A)
                                    (f:(A)ring)
                                    ((ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                    (Xn:int))
                                   ((ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                   (Zm:int))))
                                  2) =
                                  (ring_of_int:(A)ring->int->A)
                                  (f:(A)ring)
                                  (Z':int) [117]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ((o) SUBST1_TAC SYM))),7,6,5,4,91,90,89,88,87,116;
                              (ring_pow:(int)ring->int->num->int)
                              ((integer_mod_ring:num->(int)ring)
                              (p_25519:num))
                              ((ring_sub:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_pow:(int)ring->int->num->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Xn:int)
                               2)
                              ((ring_pow:(int)ring->int->num->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               (Zn:int)
                              2))
                              2,
                              (ring_mul:(int)ring->int->int->int)
                              ((integer_mod_ring:num->(int)ring)
                              (p_25519:num))
                              ((ring_mul:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_of_num:(int)ring->num->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                               4)
                              ((ring_mul:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               (Xn:int)
                              (Zn:int)))
                              ((ring_add:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_pow:(int)ring->int->num->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Xn:int)
                               2)
                              ((ring_add:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((int_of_num:num->int)(A_25519:num))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Xn:int)
                               (Zn:int)))
                              ((ring_pow:(int)ring->int->num->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               (Zn:int)
                              2))) =
                              (X:int),(Z:int) /\
                              (ring_mul:(int)ring->int->int->int)
                              ((integer_mod_ring:num->(int)ring)
                              (p_25519:num))
                              ((ring_mul:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_of_num:(int)ring->num->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                               4)
                              ((int_of_num:num->int)1))
                              ((ring_pow:(int)ring->int->num->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_sub:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((ring_mul:(int)ring->int->int->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                 (Xm:int)
                                (Xn:int))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Zm:int)
                               (Zn:int)))
                              2),
                              (ring_mul:(int)ring->int->int->int)
                              ((integer_mod_ring:num->(int)ring)
                              (p_25519:num))
                              ((ring_mul:(int)ring->int->int->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_of_num:(int)ring->num->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                               4)
                              ((int_of_num:num->int)(x:num)))
                              ((ring_pow:(int)ring->int->num->int)
                               ((integer_mod_ring:num->(int)ring)
                               (p_25519:num))
                               ((ring_sub:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                ((ring_mul:(int)ring->int->int->int)
                                 ((integer_mod_ring:num->(int)ring)
                                 (p_25519:num))
                                 (Xm:int)
                                (Zn:int))
                               ((ring_mul:(int)ring->int->int->int)
                                ((integer_mod_ring:num->(int)ring)
                                (p_25519:num))
                                (Xn:int)
                               (Zm:int)))
                              2) =
                              (X':int),(Z':int)
                              ==> (ring_mul:(A)ring->A->A->A)
                                  (f:(A)ring)
                                  ((ring_mul:(A)ring->A->A->A)
                                   (f:(A)ring)
                                   ((ring_of_num:(A)ring->num->A)
                                    (f:(A)ring)
                                   4)
                                  ((ring_1:(A)ring->A) (f:(A)ring)))
                                  ((ring_pow:(A)ring->A->num->A)
                                   (f:(A)ring)
                                   ((ring_sub:(A)ring->A->A->A)
                                    (f:(A)ring)
                                    ((ring_mul:(A)ring->A->A->A)
                                     (f:(A)ring)
                                     ((ring_of_int:(A)ring->int->A)
                                      (f:(A)ring)
                                     (Xm:int))
                                    ((ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                    (Xn:int)))
                                   ((ring_mul:(A)ring->A->A->A)
                                    (f:(A)ring)
                                    ((ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                    (Zm:int))
                                   ((ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                   (Zn:int))))
                                  2),
                                  (ring_mul:(A)ring->A->A->A)
                                  (f:(A)ring)
                                  ((ring_mul:(A)ring->A->A->A)
                                   (f:(A)ring)
                                   ((ring_of_num:(A)ring->num->A)
                                    (f:(A)ring)
                                   4)
                                  ((ring_of_num:(A)ring->num->A)
                                   (f:(A)ring)
                                  (x:num)))
                                  ((ring_pow:(A)ring->A->num->A)
                                   (f:(A)ring)
                                   ((ring_sub:(A)ring->A->A->A)
                                    (f:(A)ring)
                                    ((ring_mul:(A)ring->A->A->A)
                                     (f:(A)ring)
                                     ((ring_of_int:(A)ring->int->A)
                                      (f:(A)ring)
                                     (Xm:int))
                                    ((ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                    (Zn:int)))
                                   ((ring_mul:(A)ring->A->A->A)
                                    (f:(A)ring)
                                    ((ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                    (Xn:int))
                                   ((ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                   (Zm:int))))
                                  2) =
                                  (ring_of_int:(A)ring->int->A)
                                  (f:(A)ring)
                                  (X':int),
                                  (ring_of_int:(A)ring->int->A)
                                  (f:(A)ring)
                                  (Z':int) [118]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [PAIR_EQ; GSYM curve25519; curve25519x]),7,6,5,4,91,90,89,88,87,117;
                              (montgomery_xzdouble:(int)ring#int#int->int#int->int#int)
                              (curve25519:(int)ring#int#int)
                              ((Xn:int),(Zn:int)) =
                              (X:int),(Z:int) /\
                              (montgomery_xzdiffadd:(int)ring#int#int->int#int->int#int->int#int->int#int)
                              (curve25519:(int)ring#int#int)
                              ((int_of_num:num->int)(x:num),
                               (int_of_num:num->int)1)
                              ((Xm:int),(Zm:int))
                              ((Xn:int),(Zn:int)) =
                              (X':int),(Z':int)
                              ==> (montgomery_xzdiffadd:(A)ring#A#A->A#A->A#A->A#A->A#A)
                                  ((curve25519x:(A)ring->(A)ring#A#A)
                                  (f:(A)ring))
                                  ((ring_of_num:(A)ring->num->A)
                                   (f:(A)ring)
                                   (x:num),
                                   (ring_1:(A)ring->A) (f:(A)ring))
                                  ((ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (Xm:int),
                                   (ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (Zm:int))
                                  ((ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (Xn:int),
                                   (ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (Zn:int)) =
                                  (ring_of_int:(A)ring->int->A)
                                  (f:(A)ring)
                                  (X':int),
                                  (ring_of_int:(A)ring->int->A)
                                  (f:(A)ring)
                                  (Z':int) [119]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [montgomery_xzdiffadd; montgomery_xzdouble; curve25519; curve25519x]),7,6,5,4,91,90,89,88,87,118;
                              (montgomery_xzdiffadd:(A)ring#A#A->A#A->A#A->A#A->A#A)
                              ((curve25519x:(A)ring->(A)ring#A#A)
                              (f:(A)ring))
                              ((ring_of_num:(A)ring->num->A)
                               (f:(A)ring)
                               (x:num),
                               (ring_1:(A)ring->A) (f:(A)ring))
                              ((ring_of_int:(A)ring->int->A)
                               (f:(A)ring)
                               (Xm:int),
                               (ring_of_int:(A)ring->int->A)
                               (f:(A)ring)
                               (Zm:int))
                              ((ring_of_int:(A)ring->int->A)
                               (f:(A)ring)
                               (Xn:int),
                               (ring_of_int:(A)ring->int->A)
                               (f:(A)ring)
                               (Zn:int)) =
                              (ring_of_int:(A)ring->int->A) (f:(A)ring)
                              (X':int),
                              (ring_of_int:(A)ring->int->A) (f:(A)ring)
                              (Z':int) [120]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [PAIR_EQ]))),7,6,5,4,91,90,89,88,87,93,119;
                              (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                              (f:(A)ring)
                              ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                               ((curve25519x_group:(A)ring->((A#A)option)group)
                               (f:(A)ring))
                               ((SOME:A#A->(A#A)option)
                               ((ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                (x:num),
                                (y:A)))
                              (2 * (m:num) + 1))
                              ((montgomery_xzdiffadd:(A)ring#A#A->A#A->A#A->A#A->A#A)
                               ((curve25519x:(A)ring->(A)ring#A#A)
                               (f:(A)ring))
                               ((ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                (x:num),
                                (ring_1:(A)ring->A) (f:(A)ring))
                               ((ring_of_int:(A)ring->int->A)
                                (f:(A)ring)
                                (Xm:int),
                                (ring_of_int:(A)ring->int->A)
                                (f:(A)ring)
                                (Zm:int))
                              ((ring_of_int:(A)ring->int->A)
                               (f:(A)ring)
                               (Xn:int),
                               (ring_of_int:(A)ring->int->A)
                               (f:(A)ring)
                               (Zn:int))) =
                              (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                              (f:(A)ring)
                              ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                               ((curve25519x_group:(A)ring->((A#A)option)group)
                               (f:(A)ring))
                               ((SOME:A#A->(A#A)option)
                               ((ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                (x:num),
                                (y:A)))
                              (2 * (m:num) + 1))
                              ((ring_of_int:(A)ring->int->A)
                               (f:(A)ring)
                               (X':int),
                               (ring_of_int:(A)ring->int->A)
                               (f:(A)ring)
                               (Z':int)) [121]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),7,6,5,4,91,90,89,88,87,93,120;
                              (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                              (f:(A)ring)
                              ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                               ((curve25519x_group:(A)ring->((A#A)option)group)
                               (f:(A)ring))
                               ((SOME:A#A->(A#A)option)
                               ((ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                (x:num),
                                (y:A)))
                              (2 * (m:num) + 1))
                              ((montgomery_xzdiffadd:(A)ring#A#A->A#A->A#A->A#A->A#A)
                               ((curve25519x:(A)ring->(A)ring#A#A)
                               (f:(A)ring))
                               ((ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                (x:num),
                                (ring_1:(A)ring->A) (f:(A)ring))
                               ((ring_of_int:(A)ring->int->A)
                                (f:(A)ring)
                                (Xm:int),
                                (ring_of_int:(A)ring->int->A)
                                (f:(A)ring)
                                (Zm:int))
                              ((ring_of_int:(A)ring->int->A)
                               (f:(A)ring)
                               (Xn:int),
                               (ring_of_int:(A)ring->int->A)
                               (f:(A)ring)
                               (Zn:int)))
                              ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                  (f:(A)ring)
                                  ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                   ((curve25519x_group:(A)ring->((A#A)option)group)
                                   (f:(A)ring))
                                   ((SOME:A#A->(A#A)option)
                                   ((ring_of_num:(A)ring->num->A)
                                    (f:(A)ring)
                                    (x:num),
                                    (y:A)))
                                  (2 * (m:num) + 1))
                                  ((ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (X':int),
                                   (ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (Z':int)) [122]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_IMP),7,6,5,4,91,90,89,88,87,93,121;
                              ((ring_of_num:(A)ring->num->A)
                               (f:(A)ring)
                               (A_25519:num) IN
                               (ring_carrier:(A)ring->A->bool)
                               (f:(A)ring) /\
                               (ring_of_num:(A)ring->num->A)
                               (f:(A)ring)
                               1 IN
                               (ring_carrier:(A)ring->A->bool)
                               (f:(A)ring) /\
                               ~((ring_1:(A)ring->A) (f:(A)ring) =
                                 (ring_0:(A)ring->A) (f:(A)ring))
                               ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                   (f:(A)ring)
                                   ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                    ((curve25519x_group:(A)ring->((A#A)option)group)
                                    (f:(A)ring))
                                    ((SOME:A#A->(A#A)option)
                                    ((ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     (x:num),
                                     (y:A)))
                                   (2 * (m:num) + 1))
                                   ((montgomery_xzdiffadd:(A)ring#A#A->A#A->A#A->A#A->A#A)
                                    ((curve25519x:(A)ring->(A)ring#A#A)
                                    (f:(A)ring))
                                    ((ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     (x:num),
                                     (ring_1:(A)ring->A) (f:(A)ring))
                                    ((ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                     (Xm:int),
                                     (ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                     (Zm:int))
                                   ((ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                    (Xn:int),
                                    (ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                    (Zn:int))))
                              ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                  (f:(A)ring)
                                  ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                   ((curve25519x_group:(A)ring->((A#A)option)group)
                                   (f:(A)ring))
                                   ((SOME:A#A->(A#A)option)
                                   ((ring_of_num:(A)ring->num->A)
                                    (f:(A)ring)
                                    (x:num),
                                    (y:A)))
                                  (2 * (m:num) + 1))
                                  ((ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (X':int),
                                   (ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (Z':int)) [123]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [RING_OF_NUM; FIELD_NONTRIVIAL]),7,6,5,4,91,90,89,88,87,93,122;
                              (~(57896044618658097711785492504343953926634992332820282019728792003956564819949 =
                                 2) /\
                               ~(57896044618658097711785492504343953926634992332820282019728792003956564819949 =
                                 3) /\
                               (ring_of_num:(A)ring->num->A)
                               (f:(A)ring)
                               (A_25519:num) IN
                               (ring_carrier:(A)ring->A->bool)
                               (f:(A)ring) /\
                               (ring_of_num:(A)ring->num->A)
                               (f:(A)ring)
                               1 IN
                               (ring_carrier:(A)ring->A->bool)
                               (f:(A)ring) /\
                               ~((ring_1:(A)ring->A) (f:(A)ring) =
                                 (ring_0:(A)ring->A) (f:(A)ring))
                               ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                   (f:(A)ring)
                                   ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                    ((curve25519x_group:(A)ring->((A#A)option)group)
                                    (f:(A)ring))
                                    ((SOME:A#A->(A#A)option)
                                    ((ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     (x:num),
                                     (y:A)))
                                   (2 * (m:num) + 1))
                                   ((montgomery_xzdiffadd:(A)ring#A#A->A#A->A#A->A#A->A#A)
                                    ((curve25519x:(A)ring->(A)ring#A#A)
                                    (f:(A)ring))
                                    ((ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     (x:num),
                                     (ring_1:(A)ring->A) (f:(A)ring))
                                    ((ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                     (Xm:int),
                                     (ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                     (Zm:int))
                                   ((ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                    (Xn:int),
                                    (ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                    (Zn:int))))
                              ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                  (f:(A)ring)
                                  ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                   ((curve25519x_group:(A)ring->((A#A)option)group)
                                   (f:(A)ring))
                                   ((SOME:A#A->(A#A)option)
                                   ((ring_of_num:(A)ring->num->A)
                                    (f:(A)ring)
                                    (x:num),
                                    (y:A)))
                                  (2 * (m:num) + 1))
                                  ((ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (X':int),
                                   (ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (Z':int)) [124]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC NUM_REDUCE_CONV),7,6,5,4,91,90,89,88,87,93,123;
                              (~((p_25519:num) = 2) /\
                               ~((p_25519:num) = 3) /\
                               (ring_of_num:(A)ring->num->A)
                               (f:(A)ring)
                               (A_25519:num) IN
                               (ring_carrier:(A)ring->A->bool)
                               (f:(A)ring) /\
                               (ring_of_num:(A)ring->num->A)
                               (f:(A)ring)
                               1 IN
                               (ring_carrier:(A)ring->A->bool)
                               (f:(A)ring) /\
                               ~((ring_1:(A)ring->A) (f:(A)ring) =
                                 (ring_0:(A)ring->A) (f:(A)ring))
                               ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                   (f:(A)ring)
                                   ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                    ((curve25519x_group:(A)ring->((A#A)option)group)
                                    (f:(A)ring))
                                    ((SOME:A#A->(A#A)option)
                                    ((ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     (x:num),
                                     (y:A)))
                                   (2 * (m:num) + 1))
                                   ((montgomery_xzdiffadd:(A)ring#A#A->A#A->A#A->A#A->A#A)
                                    ((curve25519x:(A)ring->(A)ring#A#A)
                                    (f:(A)ring))
                                    ((ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     (x:num),
                                     (ring_1:(A)ring->A) (f:(A)ring))
                                    ((ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                     (Xm:int),
                                     (ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                     (Zm:int))
                                   ((ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                    (Xn:int),
                                    (ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                    (Zn:int))))
                              ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                  (f:(A)ring)
                                  ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                   ((curve25519x_group:(A)ring->((A#A)option)group)
                                   (f:(A)ring))
                                   ((SOME:A#A->(A#A)option)
                                   ((ring_of_num:(A)ring->num->A)
                                    (f:(A)ring)
                                    (x:num),
                                    (y:A)))
                                  (2 * (m:num) + 1))
                                  ((ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (X':int),
                                   (ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (Z':int)) [125]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [p_25519]),7,6,5,4,91,90,89,88,87,93,124;
                              (~((p_25519:num) = 2) /\
                               ~((p_25519:num) = 3) /\
                               (ring_of_num:(A)ring->num->A)
                               (f:(A)ring)
                               (A_25519:num) IN
                               (ring_carrier:(A)ring->A->bool)
                               (f:(A)ring) /\
                               (ring_of_num:(A)ring->num->A)
                               (f:(A)ring)
                               1 IN
                               (ring_carrier:(A)ring->A->bool)
                               (f:(A)ring) /\
                               (montgomery_nonsingular:(A)ring#A#A->bool)
                               ((curve25519x:(A)ring->(A)ring#A#A)
                               (f:(A)ring)) /\
                               ~((ring_1:(A)ring->A) (f:(A)ring) =
                                 (ring_0:(A)ring->A) (f:(A)ring))
                               ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                   (f:(A)ring)
                                   ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                    ((curve25519x_group:(A)ring->((A#A)option)group)
                                    (f:(A)ring))
                                    ((SOME:A#A->(A#A)option)
                                    ((ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     (x:num),
                                     (y:A)))
                                   (2 * (m:num) + 1))
                                   ((montgomery_xzdiffadd:(A)ring#A#A->A#A->A#A->A#A->A#A)
                                    ((curve25519x:(A)ring->(A)ring#A#A)
                                    (f:(A)ring))
                                    ((ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     (x:num),
                                     (ring_1:(A)ring->A) (f:(A)ring))
                                    ((ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                     (Xm:int),
                                     (ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                     (Zm:int))
                                   ((ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                    (Xn:int),
                                    (ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                    (Zn:int))))
                              ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                  (f:(A)ring)
                                  ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                   ((curve25519x_group:(A)ring->((A#A)option)group)
                                   (f:(A)ring))
                                   ((SOME:A#A->(A#A)option)
                                   ((ring_of_num:(A)ring->num->A)
                                    (f:(A)ring)
                                    (x:num),
                                    (y:A)))
                                  (2 * (m:num) + 1))
                                  ((ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (X':int),
                                   (ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (Z':int)) [126]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [MONTGOMERY_NONSINGULAR_CURVE25519X]),7,6,5,4,91,90,89,88,87,93,125;
                              ((field:(A)ring->bool) (f:(A)ring) /\
                               ~((ring_char:(A)ring->num) (f:(A)ring) =
                                 2) /\
                               ~((ring_char:(A)ring->num) (f:(A)ring) =
                                 3) /\
                               (ring_of_num:(A)ring->num->A)
                               (f:(A)ring)
                               (A_25519:num) IN
                               (ring_carrier:(A)ring->A->bool)
                               (f:(A)ring) /\
                               (ring_of_num:(A)ring->num->A)
                               (f:(A)ring)
                               1 IN
                               (ring_carrier:(A)ring->A->bool)
                               (f:(A)ring) /\
                               (montgomery_nonsingular:(A)ring#A#A->bool)
                               ((f:(A)ring),
                                (ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                (A_25519:num),
                                (ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                1) /\
                               ~((ring_of_num:(A)ring->num->A)
                                 (f:(A)ring)
                                 (x:num) =
                                 (ring_0:(A)ring->A) (f:(A)ring)) /\
                               ~((ring_1:(A)ring->A) (f:(A)ring) =
                                 (ring_0:(A)ring->A) (f:(A)ring)) /\
                               (SOME:A#A->(A#A)option)
                               ((ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                (x:num),
                                (y:A)) IN
                               (group_carrier:((A#A)option)group->(A#A)option->bool)
                               ((montgomery_group:(A)ring#A#A->((A#A)option)group)
                               ((f:(A)ring),
                                (ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                (A_25519:num),
                                (ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                1)) /\
                               (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                               (f:(A)ring)
                               ((SOME:A#A->(A#A)option)
                               ((ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                (x:num),
                                (y:A)))
                               ((ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                (x:num),
                                (ring_1:(A)ring->A) (f:(A)ring)) /\
                               (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                               (f:(A)ring)
                               ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                ((montgomery_group:(A)ring#A#A->((A#A)option)group)
                                ((f:(A)ring),
                                 (ring_of_num:(A)ring->num->A)
                                 (f:(A)ring)
                                 (A_25519:num),
                                 (ring_of_num:(A)ring->num->A)
                                 (f:(A)ring)
                                 1))
                                ((SOME:A#A->(A#A)option)
                                ((ring_of_num:(A)ring->num->A)
                                 (f:(A)ring)
                                 (x:num),
                                 (y:A)))
                               ((m:num) + 1))
                               ((ring_of_int:(A)ring->int->A)
                                (f:(A)ring)
                                (Xm:int),
                                (ring_of_int:(A)ring->int->A)
                                (f:(A)ring)
                                (Zm:int)) /\
                               (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                               (f:(A)ring)
                               ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                ((montgomery_group:(A)ring#A#A->((A#A)option)group)
                                ((f:(A)ring),
                                 (ring_of_num:(A)ring->num->A)
                                 (f:(A)ring)
                                 (A_25519:num),
                                 (ring_of_num:(A)ring->num->A)
                                 (f:(A)ring)
                                 1))
                                ((SOME:A#A->(A#A)option)
                                ((ring_of_num:(A)ring->num->A)
                                 (f:(A)ring)
                                 (x:num),
                                 (y:A)))
                               (m:num))
                               ((ring_of_int:(A)ring->int->A)
                                (f:(A)ring)
                                (Xn:int),
                                (ring_of_int:(A)ring->int->A)
                                (f:(A)ring)
                                (Zn:int))
                               ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                   (f:(A)ring)
                                   ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                    ((montgomery_group:(A)ring#A#A->((A#A)option)group)
                                    ((f:(A)ring),
                                     (ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     (A_25519:num),
                                     (ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     1))
                                    ((SOME:A#A->(A#A)option)
                                    ((ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     (x:num),
                                     (y:A)))
                                   (2 * (m:num) + 1))
                                   ((montgomery_xzdiffadd:(A)ring#A#A->A#A->A#A->A#A->A#A)
                                    ((f:(A)ring),
                                     (ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     (A_25519:num),
                                     (ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     1)
                                    ((ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     (x:num),
                                     (ring_1:(A)ring->A) (f:(A)ring))
                                    ((ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                     (Xm:int),
                                     (ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                     (Zm:int))
                                   ((ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                    (Xn:int),
                                    (ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                    (Zn:int))))
                              ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                  (f:(A)ring)
                                  ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                   ((curve25519x_group:(A)ring->((A#A)option)group)
                                   (f:(A)ring))
                                   ((SOME:A#A->(A#A)option)
                                   ((ring_of_num:(A)ring->num->A)
                                    (f:(A)ring)
                                    (x:num),
                                    (y:A)))
                                  (2 * (m:num) + 1))
                                  ((ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (X':int),
                                   (ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (Z':int)) [127]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM curve25519x; GSYM curve25519x_group]),7,6,5,4,91,90,89,88,87,93,126;
                              ((field:(A)ring->bool) (f:(A)ring) /\
                               ~((ring_char:(A)ring->num) (f:(A)ring) =
                                 2) /\
                               ~((ring_char:(A)ring->num) (f:(A)ring) =
                                 3) /\
                               (ring_of_num:(A)ring->num->A)
                               (f:(A)ring)
                               (A_25519:num) IN
                               (ring_carrier:(A)ring->A->bool)
                               (f:(A)ring) /\
                               (ring_of_num:(A)ring->num->A)
                               (f:(A)ring)
                               1 IN
                               (ring_carrier:(A)ring->A->bool)
                               (f:(A)ring) /\
                               (montgomery_nonsingular:(A)ring#A#A->bool)
                               ((f:(A)ring),
                                (ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                (A_25519:num),
                                (ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                1) /\
                               ~((FST:A#A->A)
                                 ((ring_of_num:(A)ring->num->A)
                                  (f:(A)ring)
                                  (x:num),
                                  (ring_1:(A)ring->A) (f:(A)ring)) =
                                 (ring_0:(A)ring->A) (f:(A)ring)) /\
                               ~((SND:A#A->A)
                                 ((ring_of_num:(A)ring->num->A)
                                  (f:(A)ring)
                                  (x:num),
                                  (ring_1:(A)ring->A) (f:(A)ring)) =
                                 (ring_0:(A)ring->A) (f:(A)ring)) /\
                               (SOME:A#A->(A#A)option)
                               ((ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                (x:num),
                                (y:A)) IN
                               (group_carrier:((A#A)option)group->(A#A)option->bool)
                               ((montgomery_group:(A)ring#A#A->((A#A)option)group)
                               ((f:(A)ring),
                                (ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                (A_25519:num),
                                (ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                1)) /\
                               (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                               (f:(A)ring)
                               ((SOME:A#A->(A#A)option)
                               ((ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                (x:num),
                                (y:A)))
                               ((ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                (x:num),
                                (ring_1:(A)ring->A) (f:(A)ring)) /\
                               (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                               (f:(A)ring)
                               ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                ((montgomery_group:(A)ring#A#A->((A#A)option)group)
                                ((f:(A)ring),
                                 (ring_of_num:(A)ring->num->A)
                                 (f:(A)ring)
                                 (A_25519:num),
                                 (ring_of_num:(A)ring->num->A)
                                 (f:(A)ring)
                                 1))
                                ((SOME:A#A->(A#A)option)
                                ((ring_of_num:(A)ring->num->A)
                                 (f:(A)ring)
                                 (x:num),
                                 (y:A)))
                               ((m:num) + 1))
                               ((ring_of_int:(A)ring->int->A)
                                (f:(A)ring)
                                (Xm:int),
                                (ring_of_int:(A)ring->int->A)
                                (f:(A)ring)
                                (Zm:int)) /\
                               (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                               (f:(A)ring)
                               ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                ((montgomery_group:(A)ring#A#A->((A#A)option)group)
                                ((f:(A)ring),
                                 (ring_of_num:(A)ring->num->A)
                                 (f:(A)ring)
                                 (A_25519:num),
                                 (ring_of_num:(A)ring->num->A)
                                 (f:(A)ring)
                                 1))
                                ((SOME:A#A->(A#A)option)
                                ((ring_of_num:(A)ring->num->A)
                                 (f:(A)ring)
                                 (x:num),
                                 (y:A)))
                               (m:num))
                               ((ring_of_int:(A)ring->int->A)
                                (f:(A)ring)
                                (Xn:int),
                                (ring_of_int:(A)ring->int->A)
                                (f:(A)ring)
                                (Zn:int))
                               ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                   (f:(A)ring)
                                   ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                    ((montgomery_group:(A)ring#A#A->((A#A)option)group)
                                    ((f:(A)ring),
                                     (ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     (A_25519:num),
                                     (ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     1))
                                    ((SOME:A#A->(A#A)option)
                                    ((ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     (x:num),
                                     (y:A)))
                                   (2 * (m:num) + 1))
                                   ((montgomery_xzdiffadd:(A)ring#A#A->A#A->A#A->A#A->A#A)
                                    ((f:(A)ring),
                                     (ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     (A_25519:num),
                                     (ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     1)
                                    ((ring_of_num:(A)ring->num->A)
                                     (f:(A)ring)
                                     (x:num),
                                     (ring_1:(A)ring->A) (f:(A)ring))
                                    ((ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                     (Xm:int),
                                     (ring_of_int:(A)ring->int->A)
                                     (f:(A)ring)
                                     (Zm:int))
                                   ((ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                    (Xn:int),
                                    (ring_of_int:(A)ring->int->A)
                                    (f:(A)ring)
                                    (Zn:int))))
                              ==> (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                                  (f:(A)ring)
                                  ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                                   ((curve25519x_group:(A)ring->((A#A)option)group)
                                   (f:(A)ring))
                                   ((SOME:A#A->(A#A)option)
                                   ((ring_of_num:(A)ring->num->A)
                                    (f:(A)ring)
                                    (x:num),
                                    (y:A)))
                                  ((2 * (m:num) + 0) + 1))
                                  ((ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (X':int),
                                   (ring_of_int:(A)ring->int->A)
                                   (f:(A)ring)
                                   (Z':int)) [128]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ADD_CLAUSES]),7,6,5,4,91,90,89,88,87,93,127;
                              (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                              (f:(A)ring)
                              ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                               ((curve25519x_group:(A)ring->((A#A)option)group)
                               (f:(A)ring))
                               ((SOME:A#A->(A#A)option)
                               ((ring_of_num:(A)ring->num->A)
                                (f:(A)ring)
                                (x:num),
                                (y:A)))
                              ((2 * (m:num) + 0) + 1))
                              ((ring_of_int:(A)ring->int->A)
                               (f:(A)ring)
                               (X':int),
                               (ring_of_int:(A)ring->int->A)
                               (f:(A)ring)
                               (Z':int)) [129] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "f:A ring";
     parse_term "ring_of_num f A_25519:A";
     parse_term "ring_of_num f 1:A";
     parse_term "SOME(ring_of_num f x,y):(A#A)option";
     parse_term "m:num";
     parse_term "(ring_of_num f x:A,ring_1 f)";
     parse_term "ring_of_int f Xm:A,ring_of_int f Zm";
     parse_term "ring_of_int f Xn:A,ring_of_int f Zn"]
     MONTGOMERY_XZDIFFADD_GROUP)),7,6,5,4,91,90,89,88,87,93,128;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),7,6,5,4,91,90,89,88,87,93,111,129;
                            let ((X:int),(Z:int)),(X':int),(Z':int) =
                                (montgomery_xzdouble:(int)ring#int#int->int#int->int#int)
                                (curve25519:(int)ring#int#int)
                                ((Xn:int),(Zn:int)),
                                (montgomery_xzdiffadd:(int)ring#int#int->int#int->int#int->int#int->int#int)
                                (curve25519:(int)ring#int#int)
                                ((int_of_num:num->int)(x:num),
                                 (int_of_num:num->int)1)
                                ((Xm:int),(Zm:int))
                                ((Xn:int),(Zn:int)) in
                            (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                            (f:(A)ring)
                            ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                             ((curve25519x_group:(A)ring->((A#A)option)group)
                             (f:(A)ring))
                             ((SOME:A#A->(A#A)option)
                             ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                              (x:num),
                              (y:A)))
                            (2 * (m:num) + 0))
                            ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                             (X:int),
                             (ring_of_int:(A)ring->int->A) (f:(A)ring)
                             (Z:int)) /\
                            (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                            (f:(A)ring)
                            ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                             ((curve25519x_group:(A)ring->((A#A)option)group)
                             (f:(A)ring))
                             ((SOME:A#A->(A#A)option)
                             ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                              (x:num),
                              (y:A)))
                            ((2 * (m:num) + 0) + 1))
                            ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                             (X':int),
                             (ring_of_int:(A)ring->int->A) (f:(A)ring)
                             (Z':int)) [130]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (LET_TAC),7,6,5,4,91,90,89,88,87,92;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_EQ; x25519_ladderstep]),7,6,5,4,91,90,89,88,87,130;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (FIRST_X_ASSUM
  ((o) (DISJ_CASES_THEN SUBST_ALL_TAC)
     (MATCH_MP (ARITH_RULE (parse_term "n MOD 2 = b ==> b = 1 \\/ b = 0"))))),7,6,5,4,34,33,32,37,36,41,42,86;
                      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "montgomery_xz (f:A ring)\n                  (SOME (ring_of_num f x,y)) (ring_of_num f x,ring_1 f)")
  ASSUME_TAC),7,6,5,4,34,33,32,37,36,39,40;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),7,6,5,4,34,33,32,35;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "n = 2 * m + b") SUBST_ALL_TAC),7,6,5,4,21,26,28,30,31;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "b = n MOD 2")),7,6,5,4,21,26,27;
                (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                (f:(A)ring)
                ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                 ((curve25519x_group:(A)ring->((A#A)option)group)
                 (f:(A)ring))
                 ((SOME:A#A->(A#A)option)
                 ((ring_of_num:(A)ring->num->A) (f:(A)ring) (x:num),
                  (y:A)))
                ((n:num) DIV 2))
                ((ring_of_int:(A)ring->int->A) (f:(A)ring) (Xn:int),
                 (ring_of_int:(A)ring->int->A) (f:(A)ring) (Zn:int)) /\
                (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                (f:(A)ring)
                ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                 ((curve25519x_group:(A)ring->((A#A)option)group)
                 (f:(A)ring))
                 ((SOME:A#A->(A#A)option)
                 ((ring_of_num:(A)ring->num->A) (f:(A)ring) (x:num),
                  (y:A)))
                ((n:num) DIV 2 + 1))
                ((ring_of_int:(A)ring->int->A) (f:(A)ring) (Xm:int),
                 (ring_of_int:(A)ring->int->A) (f:(A)ring) (Zm:int))
                ==> (let ((X:int),(Z:int)),(X':int),(Z':int) =
                         (x25519_ladderstep:bool->int#int->(int#int)#int#int->(int#int)#int#int)
                         ((n:num) MOD 2 = 1)
                         ((int_of_num:num->int)(x:num),
                          (int_of_num:num->int)1)
                         (((Xn:int),(Zn:int)),(Xm:int),(Zm:int)) in
                     (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                     (f:(A)ring)
                     ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                      ((curve25519x_group:(A)ring->((A#A)option)group)
                      (f:(A)ring))
                      ((SOME:A#A->(A#A)option)
                      ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                       (x:num),
                       (y:A)))
                     (n:num))
                     ((ring_of_int:(A)ring->int->A) (f:(A)ring) (X:int),
                      (ring_of_int:(A)ring->int->A) (f:(A)ring) (Z:int)) /\
                     (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                     (f:(A)ring)
                     ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                      ((curve25519x_group:(A)ring->((A#A)option)group)
                      (f:(A)ring))
                      ((SOME:A#A->(A#A)option)
                      ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                       (x:num),
                       (y:A)))
                     ((n:num) + 1))
                     ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                      (X':int),
                      (ring_of_int:(A)ring->int->A) (f:(A)ring)
                      (Z':int))) [131]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "m = n DIV 2")),7,6,5,4,21,25;
                (let ((X:int),(Z:int)),(X':int),(Z':int) =
                     ((Xn:int),(Zn:int)),(Xm:int),(Zm:int) in
                 (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                 (f:(A)ring)
                 ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                  ((curve25519x_group:(A)ring->((A#A)option)group)
                  (f:(A)ring))
                  ((SOME:A#A->(A#A)option)
                  ((ring_of_num:(A)ring->num->A) (f:(A)ring) (x:num),
                   (y:A)))
                 ((n:num) DIV 2))
                 ((ring_of_int:(A)ring->int->A) (f:(A)ring) (X:int),
                  (ring_of_int:(A)ring->int->A) (f:(A)ring) (Z:int)) /\
                 (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                 (f:(A)ring)
                 ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                  ((curve25519x_group:(A)ring->((A#A)option)group)
                  (f:(A)ring))
                  ((SOME:A#A->(A#A)option)
                  ((ring_of_num:(A)ring->num->A) (f:(A)ring) (x:num),
                   (y:A)))
                 ((n:num) DIV 2 + 1))
                 ((ring_of_int:(A)ring->int->A) (f:(A)ring) (X':int),
                  (ring_of_int:(A)ring->int->A) (f:(A)ring) (Z':int)))
                ==> (let ((X:int),(Z:int)),(X':int),(Z':int) =
                         (x25519_ladderstep:bool->int#int->(int#int)#int#int->(int#int)#int#int)
                         ((n:num) MOD 2 = 1)
                         ((int_of_num:num->int)(x:num),
                          (int_of_num:num->int)1)
                         (((Xn:int),(Zn:int)),(Xm:int),(Zm:int)) in
                     (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                     (f:(A)ring)
                     ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                      ((curve25519x_group:(A)ring->((A#A)option)group)
                      (f:(A)ring))
                      ((SOME:A#A->(A#A)option)
                      ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                       (x:num),
                       (y:A)))
                     (n:num))
                     ((ring_of_int:(A)ring->int->A) (f:(A)ring) (X:int),
                      (ring_of_int:(A)ring->int->A) (f:(A)ring) (Z:int)) /\
                     (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                     (f:(A)ring)
                     ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                      ((curve25519x_group:(A)ring->((A#A)option)group)
                      (f:(A)ring))
                      ((SOME:A#A->(A#A)option)
                      ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                       (x:num),
                       (y:A)))
                     ((n:num) + 1))
                     ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                      (X':int),
                      (ring_of_int:(A)ring->int->A) (f:(A)ring)
                      (Z':int))) [132]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (CONV_TAC (LAND_CONV (ONCE_DEPTH_CONV let_CONV))),7,6,5,4,21,131;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),7,6,5,4,21,132;
              !(p1:int) (p2:int) (p1':int) (p2':int).
                  (x25519_ladder:num->int#int->(int#int)#int#int)
                  ((n:num) DIV 2)
                  ((int_of_num:num->int)(x:num),(int_of_num:num->int)1) =
                  ((p1:int),(p2:int)),(p1':int),(p2':int)
                  ==> (let ((X:int),(Z:int)),(X':int),(Z':int) =
                           ((p1:int),(p2:int)),(p1':int),(p2':int) in
                       (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                       (f:(A)ring)
                       ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                        ((curve25519x_group:(A)ring->((A#A)option)group)
                        (f:(A)ring))
                        ((SOME:A#A->(A#A)option)
                        ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                         (x:num),
                         (y:A)))
                       ((n:num) DIV 2))
                       ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                        (X:int),
                        (ring_of_int:(A)ring->int->A) (f:(A)ring)
                        (Z:int)) /\
                       (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                       (f:(A)ring)
                       ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                        ((curve25519x_group:(A)ring->((A#A)option)group)
                        (f:(A)ring))
                        ((SOME:A#A->(A#A)option)
                        ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                         (x:num),
                         (y:A)))
                       ((n:num) DIV 2 + 1))
                       ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                        (X':int),
                        (ring_of_int:(A)ring->int->A) (f:(A)ring)
                        (Z':int)))
                  ==> (let ((X:int),(Z:int)),(X':int),(Z':int) =
                           (x25519_ladderstep:bool->int#int->(int#int)#int#int->(int#int)#int#int)
                           ((n:num) MOD 2 = 1)
                           ((int_of_num:num->int)(x:num),
                            (int_of_num:num->int)1)
                           (((p1:int),(p2:int)),(p1':int),(p2':int)) in
                       (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                       (f:(A)ring)
                       ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                        ((curve25519x_group:(A)ring->((A#A)option)group)
                        (f:(A)ring))
                        ((SOME:A#A->(A#A)option)
                        ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                         (x:num),
                         (y:A)))
                       (n:num))
                       ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                        (X:int),
                        (ring_of_int:(A)ring->int->A) (f:(A)ring)
                        (Z:int)) /\
                       (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                       (f:(A)ring)
                       ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                        ((curve25519x_group:(A)ring->((A#A)option)group)
                        (f:(A)ring))
                        ((SOME:A#A->(A#A)option)
                        ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                         (x:num),
                         (y:A)))
                       ((n:num) + 1))
                       ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                        (X':int),
                        (ring_of_int:(A)ring->int->A) (f:(A)ring)
                        (Z':int))) [133] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "Xn:int";
  parse_term "Zn:int";
  parse_term "Xm:int";
  parse_term "Zm:int"]),7,6,5,4,21,24;
              !(P:(int#int)#int#int).
                  (x25519_ladder:num->int#int->(int#int)#int#int)
                  ((n:num) DIV 2)
                  ((int_of_num:num->int)(x:num),(int_of_num:num->int)1) =
                  (P:(int#int)#int#int)
                  ==> (let ((X:int),(Z:int)),(X':int),(Z':int) =
                           (P:(int#int)#int#int) in
                       (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                       (f:(A)ring)
                       ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                        ((curve25519x_group:(A)ring->((A#A)option)group)
                        (f:(A)ring))
                        ((SOME:A#A->(A#A)option)
                        ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                         (x:num),
                         (y:A)))
                       ((n:num) DIV 2))
                       ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                        (X:int),
                        (ring_of_int:(A)ring->int->A) (f:(A)ring)
                        (Z:int)) /\
                       (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                       (f:(A)ring)
                       ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                        ((curve25519x_group:(A)ring->((A#A)option)group)
                        (f:(A)ring))
                        ((SOME:A#A->(A#A)option)
                        ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                         (x:num),
                         (y:A)))
                       ((n:num) DIV 2 + 1))
                       ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                        (X':int),
                        (ring_of_int:(A)ring->int->A) (f:(A)ring)
                        (Z':int)))
                  ==> (let ((X:int),(Z:int)),(X':int),(Z':int) =
                           (x25519_ladderstep:bool->int#int->(int#int)#int#int->(int#int)#int#int)
                           ((n:num) MOD 2 = 1)
                           ((int_of_num:num->int)(x:num),
                            (int_of_num:num->int)1)
                           (P:(int#int)#int#int) in
                       (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                       (f:(A)ring)
                       ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                        ((curve25519x_group:(A)ring->((A#A)option)group)
                        (f:(A)ring))
                        ((SOME:A#A->(A#A)option)
                        ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                         (x:num),
                         (y:A)))
                       (n:num))
                       ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                        (X:int),
                        (ring_of_int:(A)ring->int->A) (f:(A)ring)
                        (Z:int)) /\
                       (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                       (f:(A)ring)
                       ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                        ((curve25519x_group:(A)ring->((A#A)option)group)
                        (f:(A)ring))
                        ((SOME:A#A->(A#A)option)
                        ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                         (x:num),
                         (y:A)))
                       ((n:num) + 1))
                       ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                        (X':int),
                        (ring_of_int:(A)ring->int->A) (f:(A)ring)
                        (Z':int))) [134]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_PAIR_THM]),7,6,5,4,21,133;
              (x25519_ladder:num->int#int->(int#int)#int#int)
              ((n:num) DIV 2)
              ((int_of_num:num->int)(x:num),(int_of_num:num->int)1) =
              (P:(int#int)#int#int)
              ==> (let ((X:int),(Z:int)),(X':int),(Z':int) =
                       (P:(int#int)#int#int) in
                   (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                   (f:(A)ring)
                   ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                    ((curve25519x_group:(A)ring->((A#A)option)group)
                    (f:(A)ring))
                    ((SOME:A#A->(A#A)option)
                    ((ring_of_num:(A)ring->num->A) (f:(A)ring) (x:num),
                     (y:A)))
                   ((n:num) DIV 2))
                   ((ring_of_int:(A)ring->int->A) (f:(A)ring) (X:int),
                    (ring_of_int:(A)ring->int->A) (f:(A)ring) (Z:int)) /\
                   (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                   (f:(A)ring)
                   ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                    ((curve25519x_group:(A)ring->((A#A)option)group)
                    (f:(A)ring))
                    ((SOME:A#A->(A#A)option)
                    ((ring_of_num:(A)ring->num->A) (f:(A)ring) (x:num),
                     (y:A)))
                   ((n:num) DIV 2 + 1))
                   ((ring_of_int:(A)ring->int->A) (f:(A)ring) (X':int),
                    (ring_of_int:(A)ring->int->A) (f:(A)ring) (Z':int)))
              ==> (let ((X:int),(Z:int)),(X':int),(Z':int) =
                       (x25519_ladderstep:bool->int#int->(int#int)#int#int->(int#int)#int#int)
                       ((n:num) MOD 2 = 1)
                       ((int_of_num:num->int)(x:num),
                        (int_of_num:num->int)1)
                       (P:(int#int)#int#int) in
                   (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                   (f:(A)ring)
                   ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                    ((curve25519x_group:(A)ring->((A#A)option)group)
                    (f:(A)ring))
                    ((SOME:A#A->(A#A)option)
                    ((ring_of_num:(A)ring->num->A) (f:(A)ring) (x:num),
                     (y:A)))
                   (n:num))
                   ((ring_of_int:(A)ring->int->A) (f:(A)ring) (X:int),
                    (ring_of_int:(A)ring->int->A) (f:(A)ring) (Z:int)) /\
                   (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                   (f:(A)ring)
                   ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                    ((curve25519x_group:(A)ring->((A#A)option)group)
                    (f:(A)ring))
                    ((SOME:A#A->(A#A)option)
                    ((ring_of_num:(A)ring->num->A) (f:(A)ring) (x:num),
                     (y:A)))
                   ((n:num) + 1))
                   ((ring_of_int:(A)ring->int->A) (f:(A)ring) (X':int),
                    (ring_of_int:(A)ring->int->A) (f:(A)ring) (Z':int))) [135] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SPEC_TAC
  ((parse_term "P:(int#int)#(int#int)"),
    (parse_term "P:(int#int)#(int#int)"))),7,6,5,4,21,134;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),7,6,5,4,21,23,135;
            (let ((X:int),(Z:int)),(X':int),(Z':int) =
                 (x25519_ladder:num->int#int->(int#int)#int#int)
                 ((n:num) DIV 2)
                 ((int_of_num:num->int)(x:num),(int_of_num:num->int)1) in
             (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
             (f:(A)ring)
             ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
              ((curve25519x_group:(A)ring->((A#A)option)group)
              (f:(A)ring))
              ((SOME:A#A->(A#A)option)
              ((ring_of_num:(A)ring->num->A) (f:(A)ring) (x:num),(y:A)))
             ((n:num) DIV 2))
             ((ring_of_int:(A)ring->int->A) (f:(A)ring) (X:int),
              (ring_of_int:(A)ring->int->A) (f:(A)ring) (Z:int)) /\
             (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
             (f:(A)ring)
             ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
              ((curve25519x_group:(A)ring->((A#A)option)group)
              (f:(A)ring))
              ((SOME:A#A->(A#A)option)
              ((ring_of_num:(A)ring->num->A) (f:(A)ring) (x:num),(y:A)))
             ((n:num) DIV 2 + 1))
             ((ring_of_int:(A)ring->int->A) (f:(A)ring) (X':int),
              (ring_of_int:(A)ring->int->A) (f:(A)ring) (Z':int)))
            ==> (let ((X:int),(Z:int)),(X':int),(Z':int) =
                     (x25519_ladderstep:bool->int#int->(int#int)#int#int->(int#int)#int#int)
                     ((n:num) MOD 2 = 1)
                     ((int_of_num:num->int)(x:num),
                      (int_of_num:num->int)1)
                     ((x25519_ladder:num->int#int->(int#int)#int#int)
                      ((n:num) DIV 2)
                     ((int_of_num:num->int)(x:num),
                      (int_of_num:num->int)1)) in
                 (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                 (f:(A)ring)
                 ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                  ((curve25519x_group:(A)ring->((A#A)option)group)
                  (f:(A)ring))
                  ((SOME:A#A->(A#A)option)
                  ((ring_of_num:(A)ring->num->A) (f:(A)ring) (x:num),
                   (y:A)))
                 (n:num))
                 ((ring_of_int:(A)ring->int->A) (f:(A)ring) (X:int),
                  (ring_of_int:(A)ring->int->A) (f:(A)ring) (Z:int)) /\
                 (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                 (f:(A)ring)
                 ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                  ((curve25519x_group:(A)ring->((A#A)option)group)
                  (f:(A)ring))
                  ((SOME:A#A->(A#A)option)
                  ((ring_of_num:(A)ring->num->A) (f:(A)ring) (x:num),
                   (y:A)))
                 ((n:num) + 1))
                 ((ring_of_int:(A)ring->int->A) (f:(A)ring) (X':int),
                  (ring_of_int:(A)ring->int->A) (f:(A)ring) (Z':int))) [136]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "P = x25519_ladder (n DIV 2) (&x,&1)")),7,6,5,4,21,22;
            ((n:num) DIV 2 < (n:num)
             ==> (let ((X:int),(Z:int)),(X':int),(Z':int) =
                      (x25519_ladder:num->int#int->(int#int)#int#int)
                      ((n:num) DIV 2)
                      ((int_of_num:num->int)(x:num),
                       (int_of_num:num->int)1) in
                  (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                  (f:(A)ring)
                  ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                   ((curve25519x_group:(A)ring->((A#A)option)group)
                   (f:(A)ring))
                   ((SOME:A#A->(A#A)option)
                   ((ring_of_num:(A)ring->num->A) (f:(A)ring) (x:num),
                    (y:A)))
                  ((n:num) DIV 2))
                  ((ring_of_int:(A)ring->int->A) (f:(A)ring) (X:int),
                   (ring_of_int:(A)ring->int->A) (f:(A)ring) (Z:int)) /\
                  (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                  (f:(A)ring)
                  ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                   ((curve25519x_group:(A)ring->((A#A)option)group)
                   (f:(A)ring))
                   ((SOME:A#A->(A#A)option)
                   ((ring_of_num:(A)ring->num->A) (f:(A)ring) (x:num),
                    (y:A)))
                  ((n:num) DIV 2 + 1))
                  ((ring_of_int:(A)ring->int->A) (f:(A)ring) (X':int),
                   (ring_of_int:(A)ring->int->A) (f:(A)ring) (Z':int))))
            ==> (let ((X:int),(Z:int)),(X':int),(Z':int) =
                     (x25519_ladderstep:bool->int#int->(int#int)#int#int->(int#int)#int#int)
                     ((n:num) MOD 2 = 1)
                     ((int_of_num:num->int)(x:num),
                      (int_of_num:num->int)1)
                     ((x25519_ladder:num->int#int->(int#int)#int#int)
                      ((n:num) DIV 2)
                     ((int_of_num:num->int)(x:num),
                      (int_of_num:num->int)1)) in
                 (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                 (f:(A)ring)
                 ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                  ((curve25519x_group:(A)ring->((A#A)option)group)
                  (f:(A)ring))
                  ((SOME:A#A->(A#A)option)
                  ((ring_of_num:(A)ring->num->A) (f:(A)ring) (x:num),
                   (y:A)))
                 (n:num))
                 ((ring_of_int:(A)ring->int->A) (f:(A)ring) (X:int),
                  (ring_of_int:(A)ring->int->A) (f:(A)ring) (Z:int)) /\
                 (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                 (f:(A)ring)
                 ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                  ((curve25519x_group:(A)ring->((A#A)option)group)
                  (f:(A)ring))
                  ((SOME:A#A->(A#A)option)
                  ((ring_of_num:(A)ring->num->A) (f:(A)ring) (x:num),
                   (y:A)))
                 ((n:num) + 1))
                 ((ring_of_int:(A)ring->int->A) (f:(A)ring) (X':int),
                  (ring_of_int:(A)ring->int->A) (f:(A)ring) (Z':int))) [137]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ARITH_RULE (parse_term "n DIV 2 < n <=> ~(n = 0)")]),7,6,5,4,21,136;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "n DIV 2")))),7,6,5,4,10,21,137;
          let ((X:int),(Z:int)),(X':int),(Z':int) =
              (if (n:num) = 0
               then ((int_of_num:num->int)1,(int_of_num:num->int)0),
                    (int_of_num:num->int)(x:num),
                    (int_of_num:num->int)1
               else (x25519_ladderstep:bool->int#int->(int#int)#int#int->(int#int)#int#int)
                    ((n:num) MOD 2 = 1)
                    ((int_of_num:num->int)(x:num),
                     (int_of_num:num->int)1)
                    ((x25519_ladder:num->int#int->(int#int)#int#int)
                     ((n:num) DIV 2)
                    ((int_of_num:num->int)(x:num),
                     (int_of_num:num->int)1))) in
          (montgomery_xz:(A)ring->(A#A)option->A#A->bool) (f:(A)ring)
          ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
           ((curve25519x_group:(A)ring->((A#A)option)group)
           (f:(A)ring))
           ((SOME:A#A->(A#A)option)
           ((ring_of_num:(A)ring->num->A) (f:(A)ring) (x:num),(y:A)))
          (n:num))
          ((ring_of_int:(A)ring->int->A) (f:(A)ring) (X:int),
           (ring_of_int:(A)ring->int->A) (f:(A)ring) (Z:int)) /\
          (montgomery_xz:(A)ring->(A#A)option->A#A->bool) (f:(A)ring)
          ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
           ((curve25519x_group:(A)ring->((A#A)option)group)
           (f:(A)ring))
           ((SOME:A#A->(A#A)option)
           ((ring_of_num:(A)ring->num->A) (f:(A)ring) (x:num),(y:A)))
          ((n:num) + 1))
          ((ring_of_int:(A)ring->int->A) (f:(A)ring) (X':int),
           (ring_of_int:(A)ring->int->A) (f:(A)ring) (Z':int)) [138]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (COND_CASES_TAC),7,6,5,4,10,11,20;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [x25519_ladder]),7,6,5,4,10,138;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_TAC),7,6,5,4,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC num_WF),7,6,5,4,8;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
  !(f:(A)ring) (x:num) (y:A).
      (field:(A)ring->bool) (f:(A)ring) /\
      (ring_char:(A)ring->num) (f:(A)ring) = (p_25519:num) /\
      (SOME:A#A->(A#A)option)
      ((ring_of_num:(A)ring->num->A) (f:(A)ring) (x:num),(y:A)) IN
      (group_carrier:((A#A)option)group->(A#A)option->bool)
      ((curve25519x_group:(A)ring->((A#A)option)group) (f:(A)ring)) /\
      ~((ring_of_num:(A)ring->num->A) (f:(A)ring) (x:num) =
        (ring_0:(A)ring->A) (f:(A)ring))
      ==> (!(n:num).
               let ((X:int),(Z:int)),(X':int),(Z':int) =
                   (x25519_ladder:num->int#int->(int#int)#int#int)
                   (n:num)
                   ((int_of_num:num->int)(x:num),
                    (int_of_num:num->int)1) in
               (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
               (f:(A)ring)
               ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                ((curve25519x_group:(A)ring->((A#A)option)group)
                (f:(A)ring))
                ((SOME:A#A->(A#A)option)
                ((ring_of_num:(A)ring->num->A) (f:(A)ring) (x:num),
                 (y:A)))
               (n:num))
               ((ring_of_int:(A)ring->int->A) (f:(A)ring) (X:int),
                (ring_of_int:(A)ring->int->A) (f:(A)ring) (Z:int)) /\
               (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
               (f:(A)ring)
               ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                ((curve25519x_group:(A)ring->((A#A)option)group)
                (f:(A)ring))
                ((SOME:A#A->(A#A)option)
                ((ring_of_num:(A)ring->num->A) (f:(A)ring) (x:num),
                 (y:A)))
               ((n:num) + 1))
               ((ring_of_int:(A)ring->int->A) (f:(A)ring) (X':int),
                (ring_of_int:(A)ring->int->A) (f:(A)ring) (Z':int))) [139]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM]),139;
|miz}));;

let PUREX25519_BOUND = Miz3_inline.prove
 (`!n q. purex25519(n,q) < p_25519`,
  ("@binding:EC/x25519.ml:440:4:PUREX25519_BOUND:0", {miz|forall n q. purex25519 (n,q) < p_25519
proof
  let n q be num;
  now [sufficient2]
    let X Z be int;
    assume FST (x25519_ladder n (&q,&1)) = X,Z [hyp];
    thus (if q MOD p_25519 = 0
     then 0
     else let x = num_of_int (X rem &p_25519)
          and z = num_of_int (Z rem &p_25519) in
          if z = 0 then 0 else (x * inverse_mod p_25519 z) MOD p_25519) <
    p_25519
    proof
      now [branch]
        assume q MOD p_25519 = 0 [hyp2];
        thus 0 < p_25519 by (ASM_REWRITE_TAC [MOD_LT_EQ_LT; p_25519] THEN CONV_TAC NUM_REDUCE_CONV), hyp, hyp2;
      end;
      now [branch2]
        assume ~(q MOD p_25519 = 0) [hyp3];
        assume num_of_int (Z rem &p_25519) = 0 [hyp4];
        thus 0 < p_25519 by (ASM_REWRITE_TAC [MOD_LT_EQ_LT; p_25519] THEN CONV_TAC NUM_REDUCE_CONV), hyp, hyp3, hyp4;
      end;
      now [branch3]
        assume ~(q MOD p_25519 = 0) [hyp5];
        assume ~(num_of_int (Z rem &p_25519) = 0) [hyp6];
        thus (num_of_int (X rem &p_25519) *
         inverse_mod p_25519 (num_of_int (Z rem &p_25519))) MOD
        p_25519 <
        p_25519 by (ASM_REWRITE_TAC [MOD_LT_EQ_LT; p_25519] THEN CONV_TAC NUM_REDUCE_CONV), hyp, hyp5, hyp6;
      end;
      (if q MOD p_25519 = 0
       then 0
       else if num_of_int (Z rem &p_25519) = 0
            then 0
            else (num_of_int (X rem &p_25519) *
                  inverse_mod p_25519 (num_of_int (Z rem &p_25519))) MOD
                 p_25519) <
      p_25519 [sufficient3] by REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC [])), hyp, branch, branch2, branch3;
    qed by CONV_TAC (TOP_DEPTH_CONV let_CONV), hyp, sufficient3;
  end;
  (if q MOD p_25519 = 0
   then 0
   else let X,Z = FST (x25519_ladder n (&q,&1)) in
        let x = num_of_int (X rem &p_25519)
        and z = num_of_int (Z rem &p_25519) in
        if z = 0 then 0 else (x * inverse_mod p_25519 z) MOD p_25519) <
  p_25519 [sufficient] by LET_TAC, sufficient2;
qed by REWRITE_TAC [purex25519_def], sufficient;
|miz}));;

let PUREX25519 = Miz3_inline.prove
 (`!(f:A ring) n q Q.
        field f /\ ring_char f = p_25519 /\
        Q IN group_carrier(curve25519x_group f) /\
        montgomery_xmap f Q = ring_of_num f q
        ==> montgomery_xmap f (group_pow (curve25519x_group f) Q n) =
            ring_of_num f (purex25519(n,q))`,
  ("@binding:EC/x25519.ml:448:4:PUREX25519:0", {miz|!(f:(A)ring) (n:num) (q:num) (Q:(A#A)option).
    (field:(A)ring->bool) (f:(A)ring) /\
    (ring_char:(A)ring->num) (f:(A)ring) = (p_25519:num) /\
    (Q:(A#A)option) IN
    (group_carrier:((A#A)option)group->(A#A)option->bool)
    ((curve25519x_group:(A)ring->((A#A)option)group) (f:(A)ring)) /\
    (montgomery_xmap:(A)ring->(A#A)option->A) (f:(A)ring)
    (Q:(A#A)option) =
    (ring_of_num:(A)ring->num->A) (f:(A)ring) (q:num)
    ==> (montgomery_xmap:(A)ring->(A#A)option->A) (f:(A)ring)
        ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
         ((curve25519x_group:(A)ring->((A#A)option)group) (f:(A)ring))
         (Q:(A#A)option)
        (n:num)) =
        (ring_of_num:(A)ring->num->A) (f:(A)ring)
        ((purex25519:num#num->num) ((n:num),(q:num))) [1]
proof
  let f be (A)ring;
  let n q be num;
  (NONE:(A#A)option) IN
  (montgomery_curve:(A)ring#A#A->(A#A)option->bool)
  ((curve25519x:(A)ring->(A)ring#A#A) (f:(A)ring))
  ==> (ring_char:(A)ring->num) (f:(A)ring) = (p_25519:num)
  ==> (field:(A)ring->bool) (f:(A)ring)
  ==> (ring_0:(A)ring->A) (f:(A)ring) =
      (ring_of_num:(A)ring->num->A) (f:(A)ring) (q:num)
  ==> (ring_of_num:(A)ring->num->A) (f:(A)ring) (q:num) =
      (ring_of_num:(A)ring->num->A) (f:(A)ring)
      (if (q:num) MOD (p_25519:num) = 0
       then 0
       else let (X:int),(Z:int) =
                (FST:(int#int)#int#int->int#int)
                ((x25519_ladder:num->int#int->(int#int)#int#int)
                 (n:num)
                ((int_of_num:num->int)(q:num),(int_of_num:num->int)1)) in
            let (x:num) =
                (num_of_int:int->num)
                ((X:int) rem (int_of_num:num->int)(p_25519:num))
            and (z:num) =
                (num_of_int:int->num)
                ((Z:int) rem (int_of_num:num->int)(p_25519:num)) in
            if (z:num) = 0
            then 0
            else ((x:num) *
                  (inverse_mod:num->num->num) (p_25519:num) (z:num)) MOD
                 (p_25519:num)) [2]
  proof
    assume (NONE:(A#A)option) IN
           (montgomery_curve:(A)ring#A#A->(A#A)option->bool)
           ((curve25519x:(A)ring->(A)ring#A#A) (f:(A)ring)) [3];
    assume (ring_char:(A)ring->num) (f:(A)ring) = (p_25519:num) [4];
    assume (field:(A)ring->bool) (f:(A)ring) [5];
    (ring_of_num:(A)ring->num->A) (f:(A)ring) (q:num) =
    (ring_0:(A)ring->A) (f:(A)ring)
    ==> (ring_of_num:(A)ring->num->A) (f:(A)ring) (q:num) =
    (ring_of_num:(A)ring->num->A) (f:(A)ring)
    (if (q:num) MOD (p_25519:num) = 0
     then 0
     else let (X:int),(Z:int) =
        (FST:(int#int)#int#int->int#int)
        ((x25519_ladder:num->int#int->(int#int)#int#int) (n:num)
        ((int_of_num:num->int)(q:num),(int_of_num:num->int)1)) in
    let (x:num) =
        (num_of_int:int->num)
        ((X:int) rem (int_of_num:num->int)(p_25519:num))
    and (z:num) =
        (num_of_int:int->num)
        ((Z:int) rem (int_of_num:num->int)(p_25519:num)) in
    if (z:num) = 0
     then 0
     else ((x:num) * (inverse_mod:num->num->num) (p_25519:num) (z:num)) MOD
         (p_25519:num)) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [RING_OF_NUM_EQ_0; DIVIDES_MOD; RING_OF_NUM_0]),5,4,3;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC SYM)),5,4,3,6;
  (field:(A)ring->bool) (f:(A)ring)
  ==> (ring_char:(A)ring->num) (f:(A)ring) = (p_25519:num)
  ==> (NONE:(A#A)option) IN
      (montgomery_curve:(A)ring#A#A->(A#A)option->bool)
      ((curve25519x:(A)ring->(A)ring#A#A) (f:(A)ring))
  ==> (ring_0:(A)ring->A) (f:(A)ring) =
      (ring_of_num:(A)ring->num->A) (f:(A)ring) (q:num)
  ==> (ring_of_num:(A)ring->num->A) (f:(A)ring) (q:num) =
      (ring_of_num:(A)ring->num->A) (f:(A)ring)
      (if (q:num) MOD (p_25519:num) = 0
       then 0
       else let (X:int),(Z:int) =
                (FST:(int#int)#int#int->int#int)
                ((x25519_ladder:num->int#int->(int#int)#int#int)
                 (n:num)
                ((int_of_num:num->int)(q:num),(int_of_num:num->int)1)) in
            let (x:num) =
                (num_of_int:int->num)
                ((X:int) rem (int_of_num:num->int)(p_25519:num))
            and (z:num) =
                (num_of_int:int->num)
                ((Z:int) rem (int_of_num:num->int)(p_25519:num)) in
            if (z:num) = 0
            then 0
            else ((x:num) *
                  (inverse_mod:num->num->num) (p_25519:num) (z:num)) MOD
                 (p_25519:num)) [7]
    by MIZ3_HOL_BRANCHES [] 1 (REPLICATE_TAC 3 DISCH_TAC),2;
  (field:(A)ring->bool) (f:(A)ring)
  ==> (ring_char:(A)ring->num) (f:(A)ring) = (p_25519:num)
  ==> (group_id:((A#A)option)group->(A#A)option)
      ((curve25519x_group:(A)ring->((A#A)option)group) (f:(A)ring)) IN
      (group_carrier:((A#A)option)group->(A#A)option->bool)
      ((curve25519x_group:(A)ring->((A#A)option)group) (f:(A)ring))
  ==> (montgomery_xmap:(A)ring->(A#A)option->A) (f:(A)ring)
      ((group_id:((A#A)option)group->(A#A)option)
      ((curve25519x_group:(A)ring->((A#A)option)group) (f:(A)ring))) =
      (ring_of_num:(A)ring->num->A) (f:(A)ring) (q:num)
  ==> (ring_of_num:(A)ring->num->A) (f:(A)ring) (q:num) =
      (ring_of_num:(A)ring->num->A) (f:(A)ring)
      ((purex25519:num#num->num) ((n:num),(q:num))) [8]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [CURVE25519X_GROUP; purex25519_def; montgomery_xmap]),7;
  (field:(A)ring->bool) (f:(A)ring) /\
  (ring_char:(A)ring->num) (f:(A)ring) = (p_25519:num) /\
  (NONE:(A#A)option) IN
  (group_carrier:((A#A)option)group->(A#A)option->bool)
  ((curve25519x_group:(A)ring->((A#A)option)group) (f:(A)ring)) /\
  (montgomery_xmap:(A)ring->(A#A)option->A) (f:(A)ring)
  (NONE:(A#A)option) =
  (ring_of_num:(A)ring->num->A) (f:(A)ring) (q:num)
  ==> (montgomery_xmap:(A)ring->(A#A)option->A) (f:(A)ring)
      ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
       ((curve25519x_group:(A)ring->((A#A)option)group) (f:(A)ring))
       (NONE:(A#A)option)
      (n:num)) =
      (ring_of_num:(A)ring->num->A) (f:(A)ring)
      ((purex25519:num#num->num) ((n:num),(q:num))) [9]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [GSYM CURVE25519X_GROUP; GROUP_POW_ID; IMP_CONJ]),8;
  !(x:A) (y:A).
      (field:(A)ring->bool) (f:(A)ring) /\
      (ring_char:(A)ring->num) (f:(A)ring) = (p_25519:num) /\
      (SOME:A#A->(A#A)option) ((x:A),(y:A)) IN
      (group_carrier:((A#A)option)group->(A#A)option->bool)
      ((curve25519x_group:(A)ring->((A#A)option)group) (f:(A)ring)) /\
      (montgomery_xmap:(A)ring->(A#A)option->A) (f:(A)ring)
      ((SOME:A#A->(A#A)option) ((x:A),(y:A))) =
      (ring_of_num:(A)ring->num->A) (f:(A)ring) (q:num)
      ==> (montgomery_xmap:(A)ring->(A#A)option->A) (f:(A)ring)
          ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
           ((curve25519x_group:(A)ring->((A#A)option)group)
           (f:(A)ring))
           ((SOME:A#A->(A#A)option) ((x:A),(y:A)))
          (n:num)) =
          (ring_of_num:(A)ring->num->A) (f:(A)ring)
          ((purex25519:num#num->num) ((n:num),(q:num))) [10]
  proof
    let x y be A;
    (ring_of_num:(A)ring->num->A) (f:(A)ring) (q:num) =
    (ring_0:(A)ring->A) (f:(A)ring)
    ==> (field:(A)ring->bool) (f:(A)ring) /\
    (ring_char:(A)ring->num) (f:(A)ring) = (p_25519:num) /\
    (SOME:A#A->(A#A)option) ((x:A),(y:A)) IN
    (group_carrier:((A#A)option)group->(A#A)option->bool)
    ((curve25519x_group:(A)ring->((A#A)option)group) (f:(A)ring)) /\
    (montgomery_xmap:(A)ring->(A#A)option->A) (f:(A)ring)
    ((SOME:A#A->(A#A)option) ((x:A),(y:A))) =
    (ring_of_num:(A)ring->num->A) (f:(A)ring) (q:num)
    ==> (montgomery_xmap:(A)ring->(A#A)option->A) (f:(A)ring)
    ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
    ((curve25519x_group:(A)ring->((A#A)option)group) (f:(A)ring))
    ((SOME:A#A->(A#A)option) ((x:A),(y:A)))
    (n:num)) =
    (ring_of_num:(A)ring->num->A) (f:(A)ring)
    ((purex25519:num#num->num) ((n:num),(q:num))) [11]
    proof
      assume (ring_of_num:(A)ring->num->A) (f:(A)ring) (q:num) =
             (ring_0:(A)ring->A) (f:(A)ring) [12];
      (x:A) = (ring_0:(A)ring->A) (f:(A)ring)
      ==> (SOME:A#A->(A#A)option) ((x:A),(y:A)) IN
          (group_carrier:((A#A)option)group->(A#A)option->bool)
          ((curve25519x_group:(A)ring->((A#A)option)group) (f:(A)ring))
      ==> (ring_char:(A)ring->num) (f:(A)ring) = (p_25519:num)
      ==> (field:(A)ring->bool) (f:(A)ring)
      ==> (montgomery_xmap:(A)ring->(A#A)option->A) (f:(A)ring)
          ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
           ((curve25519x_group:(A)ring->((A#A)option)group)
           (f:(A)ring))
           ((SOME:A#A->(A#A)option) ((x:A),(y:A)))
          (n:num)) =
          (ring_of_num:(A)ring->num->A) (f:(A)ring)
          ((purex25519:num#num->num) ((n:num),(q:num))) [13]
      proof
        assume (x:A) = (ring_0:(A)ring->A) (f:(A)ring) [14];
        assume (SOME:A#A->(A#A)option) ((x:A),(y:A)) IN
               (group_carrier:((A#A)option)group->(A#A)option->bool)
               ((curve25519x_group:(A)ring->((A#A)option)group)
               (f:(A)ring)) [15];
        assume (ring_char:(A)ring->num) (f:(A)ring) = (p_25519:num) [16];
        assume (field:(A)ring->bool) (f:(A)ring) [17];
        (SOME:A#A->(A#A)option) ((ring_0:(A)ring->A) (f:(A)ring),(y:A)) IN
        (group_carrier:((A#A)option)group->(A#A)option->bool)
        ((curve25519x_group:(A)ring->((A#A)option)group) (f:(A)ring))
        ==> (montgomery_xmap:(A)ring->(A#A)option->A) (f:(A)ring)
            ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
             ((curve25519x_group:(A)ring->((A#A)option)group)
             (f:(A)ring))
             ((SOME:A#A->(A#A)option)
             ((ring_0:(A)ring->A) (f:(A)ring),(y:A)))
            (n:num)) =
            (ring_of_num:(A)ring->num->A) (f:(A)ring)
            ((purex25519:num#num->num) ((n:num),(q:num))) [18]
        proof
          assume (SOME:A#A->(A#A)option)
                 ((ring_0:(A)ring->A) (f:(A)ring),(y:A)) IN
                 (group_carrier:((A#A)option)group->(A#A)option->bool)
                 ((curve25519x_group:(A)ring->((A#A)option)group)
                 (f:(A)ring)) [19];
          (montgomery_curve:(A)ring#A#A->(A#A)option->bool)
          ((curve25519x:(A)ring->(A)ring#A#A) (f:(A)ring))
          ((SOME:A#A->(A#A)option)
          ((ring_0:(A)ring->A) (f:(A)ring),(y:A))) [20]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [CURVE25519X_GROUP; IN]),12,17,16,19;
          (SOME:A#A->(A#A)option)
          ((ring_0:(A)ring->A) (f:(A)ring),
           (ring_0:(A)ring->A) (f:(A)ring)) IN
          (group_carrier:((A#A)option)group->(A#A)option->bool)
          ((curve25519x_group:(A)ring->((A#A)option)group) (f:(A)ring))
          ==> (montgomery_xmap:(A)ring->(A#A)option->A) (f:(A)ring)
              ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
               ((curve25519x_group:(A)ring->((A#A)option)group)
               (f:(A)ring))
               ((SOME:A#A->(A#A)option)
               ((ring_0:(A)ring->A) (f:(A)ring),
                (ring_0:(A)ring->A) (f:(A)ring)))
              (n:num)) =
              (ring_of_num:(A)ring->num->A) (f:(A)ring)
              ((purex25519:num#num->num) ((n:num),(q:num))) [21]
          proof
            assume (SOME:A#A->(A#A)option)
                   ((ring_0:(A)ring->A) (f:(A)ring),
                    (ring_0:(A)ring->A) (f:(A)ring)) IN
                   (group_carrier:((A#A)option)group->(A#A)option->bool)
                   ((curve25519x_group:(A)ring->((A#A)option)group)
                   (f:(A)ring)) [22];
            (EVEN:num->bool) (n:num)
            ==> (q:num) MOD (p_25519:num) = 0
            ==> (montgomery_xmap:(A)ring->(A#A)option->A) (f:(A)ring)
                (NONE:(A#A)option) =
                (ring_0:(A)ring->A) (f:(A)ring) [23]
            proof
              assume (EVEN:num->bool) (n:num) [24];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [montgomery_xmap]),17,16,22,24;
            ~(EVEN:num->bool) (n:num)
            ==> (q:num) MOD (p_25519:num) = 0
            ==> (montgomery_xmap:(A)ring->(A#A)option->A) (f:(A)ring)
                ((SOME:A#A->(A#A)option)
                ((ring_0:(A)ring->A) (f:(A)ring),
                 (ring_0:(A)ring->A) (f:(A)ring))) =
                (ring_0:(A)ring->A) (f:(A)ring) [25]
            proof
              assume ~(EVEN:num->bool) (n:num) [26];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [montgomery_xmap]),17,16,22,26;
            (q:num) MOD (p_25519:num) = 0
            ==> (montgomery_xmap:(A)ring->(A#A)option->A) (f:(A)ring)
                (if (EVEN:num->bool) (n:num)
                 then (NONE:(A#A)option)
                 else (SOME:A#A->(A#A)option)
                      ((ring_0:(A)ring->A) (f:(A)ring),
                       (ring_0:(A)ring->A) (f:(A)ring))) =
                (ring_0:(A)ring->A) (f:(A)ring) [27]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (COND_CASES_TAC),17,16,22,23,25;
            (num_divides:num->num->bool)
            ((ring_char:(A)ring->num) (f:(A)ring))
            (q:num)
            ==> (montgomery_xmap:(A)ring->(A#A)option->A) (f:(A)ring)
                (if (EVEN:num->bool) (n:num)
                 then (NONE:(A#A)option)
                 else (SOME:A#A->(A#A)option)
                      ((ring_0:(A)ring->A) (f:(A)ring),
                       (ring_0:(A)ring->A) (f:(A)ring))) =
                (ring_of_num:(A)ring->num->A) (f:(A)ring)
                ((purex25519:num#num->num) ((n:num),(q:num))) [28]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [DIVIDES_MOD; purex25519_def; RING_OF_NUM_0]),17,16,22,27;
            (montgomery_xmap:(A)ring->(A#A)option->A) (f:(A)ring)
            (if (EVEN:num->bool) (n:num)
             then (NONE:(A#A)option)
             else (SOME:A#A->(A#A)option)
                  ((ring_0:(A)ring->A) (f:(A)ring),
                   (ring_0:(A)ring->A) (f:(A)ring))) =
            (ring_of_num:(A)ring->num->A) (f:(A)ring)
            ((purex25519:num#num->num) ((n:num),(q:num))) [29]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [RING_OF_NUM_EQ_0]))),12,17,16,22,28;
            (group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
            ((curve25519x_group:(A)ring->((A#A)option)group)
            (f:(A)ring))
            ((SOME:A#A->(A#A)option)
            ((ring_0:(A)ring->A) (f:(A)ring),
             (ring_0:(A)ring->A) (f:(A)ring)))
            (n:num) =
            (if (EVEN:num->bool) (n:num)
             then (NONE:(A#A)option)
             else (SOME:A#A->(A#A)option)
                  ((ring_0:(A)ring->A) (f:(A)ring),
                   (ring_0:(A)ring->A) (f:(A)ring)))
            ==> (montgomery_xmap:(A)ring->(A#A)option->A) (f:(A)ring)
                ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                 ((curve25519x_group:(A)ring->((A#A)option)group)
                 (f:(A)ring))
                 ((SOME:A#A->(A#A)option)
                 ((ring_0:(A)ring->A) (f:(A)ring),
                  (ring_0:(A)ring->A) (f:(A)ring)))
                (n:num)) =
                (ring_of_num:(A)ring->num->A) (f:(A)ring)
                ((purex25519:num#num->num) ((n:num),(q:num))) [30]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),12,17,16,22,29;
            ((field:(A)ring->bool) (f:(A)ring) /\
             (ring_char:(A)ring->num) (f:(A)ring) = (p_25519:num)
             ==> (group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                 ((curve25519x_group:(A)ring->((A#A)option)group)
                 (f:(A)ring))
                 ((SOME:A#A->(A#A)option)
                 ((ring_0:(A)ring->A) (f:(A)ring),
                  (ring_0:(A)ring->A) (f:(A)ring)))
                 (n:num) =
                 (if (EVEN:num->bool) (n:num)
                  then (NONE:(A#A)option)
                  else (SOME:A#A->(A#A)option)
                       ((ring_0:(A)ring->A) (f:(A)ring),
                        (ring_0:(A)ring->A) (f:(A)ring))))
            ==> (montgomery_xmap:(A)ring->(A#A)option->A) (f:(A)ring)
                ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                 ((curve25519x_group:(A)ring->((A#A)option)group)
                 (f:(A)ring))
                 ((SOME:A#A->(A#A)option)
                 ((ring_0:(A)ring->A) (f:(A)ring),
                  (ring_0:(A)ring->A) (f:(A)ring)))
                (n:num)) =
                (ring_of_num:(A)ring->num->A) (f:(A)ring)
                ((purex25519:num#num->num) ((n:num),(q:num))) [31]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),12,17,16,22,30;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC
  (ISPECL [parse_term "f:A ring"; parse_term "n:num"]
     GROUP_POW_CURVE25519X_TORSION)),12,17,16,22,31;
          (y:A) = (ring_0:(A)ring->A) (f:(A)ring)
          ==> (montgomery_xmap:(A)ring->(A#A)option->A) (f:(A)ring)
              ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
               ((curve25519x_group:(A)ring->((A#A)option)group)
               (f:(A)ring))
               ((SOME:A#A->(A#A)option)
               ((ring_0:(A)ring->A) (f:(A)ring),(y:A)))
              (n:num)) =
              (ring_of_num:(A)ring->num->A) (f:(A)ring)
              ((purex25519:num#num->num) ((n:num),(q:num))) [32]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),12,17,16,19,21;
          ((montgomery_curve:(A)ring#A#A->(A#A)option->bool)
           ((curve25519x:(A)ring->(A)ring#A#A) (f:(A)ring))
           ((SOME:A#A->(A#A)option)
           ((ring_0:(A)ring->A) (f:(A)ring),(y:A)))
           ==> (y:A) = (ring_0:(A)ring->A) (f:(A)ring))
          ==> (montgomery_xmap:(A)ring->(A#A)option->A) (f:(A)ring)
              ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
               ((curve25519x_group:(A)ring->((A#A)option)group)
               (f:(A)ring))
               ((SOME:A#A->(A#A)option)
               ((ring_0:(A)ring->A) (f:(A)ring),(y:A)))
              (n:num)) =
              (ring_of_num:(A)ring->num->A) (f:(A)ring)
              ((purex25519:num#num->num) ((n:num),(q:num))) [33]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ANTS_TAC),12,17,16,19,20,32;
          ((field:(A)ring->bool) (f:(A)ring) /\
           (ring_char:(A)ring->num) (f:(A)ring) = (p_25519:num) /\
           (montgomery_curve:(A)ring#A#A->(A#A)option->bool)
           ((curve25519x:(A)ring->(A)ring#A#A) (f:(A)ring))
           ((SOME:A#A->(A#A)option)
           ((ring_of_num:(A)ring->num->A) (f:(A)ring) 0,(y:A)))
           ==> ((y:A) = (ring_0:(A)ring->A) (f:(A)ring)) =
               (ring_of_num:(A)ring->num->A) (f:(A)ring) 0 =
               (ring_0:(A)ring->A) (f:(A)ring))
          ==> (montgomery_xmap:(A)ring->(A#A)option->A) (f:(A)ring)
              ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
               ((curve25519x_group:(A)ring->((A#A)option)group)
               (f:(A)ring))
               ((SOME:A#A->(A#A)option)
               ((ring_0:(A)ring->A) (f:(A)ring),(y:A)))
              (n:num)) =
              (ring_of_num:(A)ring->num->A) (f:(A)ring)
              ((purex25519:num#num->num) ((n:num),(q:num))) [34]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [RING_OF_NUM_0]),12,17,16,19,33;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC
  (ISPECL [parse_term "f:A ring"; parse_term "0"; parse_term "y:A"]
     SPECIALLY_NONSINGULAR_CURVE25519X)),12,17,16,19,34;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_THEN (parse_term "x:A = ring_0 f") SUBST_ALL_TAC),12,17,16,15,14,18;
      (field:(A)ring->bool) (f:(A)ring) /\
      (ring_char:(A)ring->num) (f:(A)ring) = (p_25519:num) /\
      (SOME:A#A->(A#A)option) ((x:A),(y:A)) IN
      (group_carrier:((A#A)option)group->(A#A)option->bool)
      ((curve25519x_group:(A)ring->((A#A)option)group) (f:(A)ring)) /\
      (x:A) = (ring_0:(A)ring->A) (f:(A)ring)
      ==> (montgomery_xmap:(A)ring->(A#A)option->A) (f:(A)ring)
          ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
           ((curve25519x_group:(A)ring->((A#A)option)group)
           (f:(A)ring))
           ((SOME:A#A->(A#A)option) ((x:A),(y:A)))
          (n:num)) =
          (ring_of_num:(A)ring->num->A) (f:(A)ring)
          ((purex25519:num#num->num) ((n:num),(q:num))) [35]
        by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),12,13;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [montgomery_xmap]),12,35;
    ~((ring_of_num:(A)ring->num->A) (f:(A)ring) (q:num) =
    (ring_0:(A)ring->A) (f:(A)ring))
    ==> (field:(A)ring->bool) (f:(A)ring) /\
    (ring_char:(A)ring->num) (f:(A)ring) = (p_25519:num) /\
    (SOME:A#A->(A#A)option) ((x:A),(y:A)) IN
    (group_carrier:((A#A)option)group->(A#A)option->bool)
    ((curve25519x_group:(A)ring->((A#A)option)group) (f:(A)ring)) /\
    (montgomery_xmap:(A)ring->(A#A)option->A) (f:(A)ring)
    ((SOME:A#A->(A#A)option) ((x:A),(y:A))) =
    (ring_of_num:(A)ring->num->A) (f:(A)ring) (q:num)
    ==> (montgomery_xmap:(A)ring->(A#A)option->A) (f:(A)ring)
    ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
    ((curve25519x_group:(A)ring->((A#A)option)group) (f:(A)ring))
    ((SOME:A#A->(A#A)option) ((x:A),(y:A)))
    (n:num)) =
    (ring_of_num:(A)ring->num->A) (f:(A)ring)
    ((purex25519:num#num->num) ((n:num),(q:num))) [36]
    proof
      assume ~((ring_of_num:(A)ring->num->A) (f:(A)ring) (q:num) =
               (ring_0:(A)ring->A) (f:(A)ring)) [37];
      (montgomery_xmap:(A)ring->(A#A)option->A) (f:(A)ring)
      ((SOME:A#A->(A#A)option) ((x:A),(y:A))) =
      (ring_of_num:(A)ring->num->A) (f:(A)ring) (q:num)
      ==> (SOME:A#A->(A#A)option) ((x:A),(y:A)) IN
          (group_carrier:((A#A)option)group->(A#A)option->bool)
          ((curve25519x_group:(A)ring->((A#A)option)group) (f:(A)ring))
      ==> (ring_char:(A)ring->num) (f:(A)ring) = (p_25519:num)
      ==> (field:(A)ring->bool) (f:(A)ring)
      ==> (montgomery_xmap:(A)ring->(A#A)option->A) (f:(A)ring)
          ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
           ((curve25519x_group:(A)ring->((A#A)option)group)
           (f:(A)ring))
           ((SOME:A#A->(A#A)option) ((x:A),(y:A)))
          (n:num)) =
          (ring_of_num:(A)ring->num->A) (f:(A)ring)
          ((purex25519:num#num->num) ((n:num),(q:num))) [38]
      proof
        assume (montgomery_xmap:(A)ring->(A#A)option->A) (f:(A)ring)
               ((SOME:A#A->(A#A)option) ((x:A),(y:A))) =
               (ring_of_num:(A)ring->num->A) (f:(A)ring) (q:num) [39];
        assume (SOME:A#A->(A#A)option) ((x:A),(y:A)) IN
               (group_carrier:((A#A)option)group->(A#A)option->bool)
               ((curve25519x_group:(A)ring->((A#A)option)group)
               (f:(A)ring)) [40];
        assume (ring_char:(A)ring->num) (f:(A)ring) = (p_25519:num) [41];
        assume (field:(A)ring->bool) (f:(A)ring) [42];
        (SOME:A#A->(A#A)option)
        ((ring_of_num:(A)ring->num->A) (f:(A)ring) (q:num),(y:A)) IN
        (group_carrier:((A#A)option)group->(A#A)option->bool)
        ((curve25519x_group:(A)ring->((A#A)option)group) (f:(A)ring))
        ==> (montgomery_xmap:(A)ring->(A#A)option->A) (f:(A)ring)
            ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
             ((curve25519x_group:(A)ring->((A#A)option)group)
             (f:(A)ring))
             ((SOME:A#A->(A#A)option)
             ((ring_of_num:(A)ring->num->A) (f:(A)ring) (q:num),(y:A)))
            (n:num)) =
            (ring_of_num:(A)ring->num->A) (f:(A)ring)
            ((purex25519:num#num->num) ((n:num),(q:num))) [43]
        proof
          assume (SOME:A#A->(A#A)option)
                 ((ring_of_num:(A)ring->num->A) (f:(A)ring) (q:num),
                  (y:A)) IN
                 (group_carrier:((A#A)option)group->(A#A)option->bool)
                 ((curve25519x_group:(A)ring->((A#A)option)group)
                 (f:(A)ring)) [44];
          ~((q:num) MOD (p_25519:num) = 0)
          ==> (montgomery_xmap:(A)ring->(A#A)option->A) (f:(A)ring)
              ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
               ((curve25519x_group:(A)ring->((A#A)option)group)
               (f:(A)ring))
               ((SOME:A#A->(A#A)option)
               ((ring_of_num:(A)ring->num->A) (f:(A)ring) (q:num),
                (y:A)))
              (n:num)) =
              (ring_of_num:(A)ring->num->A) (f:(A)ring)
              (let (X:int),(Z:int) =
                   (FST:(int#int)#int#int->int#int)
                   ((x25519_ladder:num->int#int->(int#int)#int#int)
                    (n:num)
                   ((int_of_num:num->int)(q:num),
                    (int_of_num:num->int)1)) in
               let (x:num) =
                   (num_of_int:int->num)
                   ((X:int) rem (int_of_num:num->int)(p_25519:num))
               and (z:num) =
                   (num_of_int:int->num)
                   ((Z:int) rem (int_of_num:num->int)(p_25519:num)) in
               if (z:num) = 0
               then 0
               else ((x:num) *
                     (inverse_mod:num->num->num) (p_25519:num) (z:num)) MOD
                    (p_25519:num)) [45]
          proof
            assume ~((q:num) MOD (p_25519:num) = 0) [46];
            !(P:(int#int)#int#int).
                (x25519_ladder:num->int#int->(int#int)#int#int) (n:num)
                ((int_of_num:num->int)(q:num),(int_of_num:num->int)1) =
                (P:(int#int)#int#int)
                ==> (let ((X:int),(Z:int)),(X':int),(Z':int) =
                         (P:(int#int)#int#int) in
                     (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                     (f:(A)ring)
                     ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                      ((curve25519x_group:(A)ring->((A#A)option)group)
                      (f:(A)ring))
                      ((SOME:A#A->(A#A)option)
                      ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                       (q:num),
                       (y:A)))
                     (n:num))
                     ((ring_of_int:(A)ring->int->A) (f:(A)ring) (X:int),
                      (ring_of_int:(A)ring->int->A) (f:(A)ring) (Z:int)) /\
                     (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                     (f:(A)ring)
                     ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                      ((curve25519x_group:(A)ring->((A#A)option)group)
                      (f:(A)ring))
                      ((SOME:A#A->(A#A)option)
                      ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                       (q:num),
                       (y:A)))
                     ((n:num) + 1))
                     ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                      (X':int),
                      (ring_of_int:(A)ring->int->A) (f:(A)ring)
                      (Z':int)))
                ==> (montgomery_xmap:(A)ring->(A#A)option->A)
                    (f:(A)ring)
                    ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                     ((curve25519x_group:(A)ring->((A#A)option)group)
                     (f:(A)ring))
                     ((SOME:A#A->(A#A)option)
                     ((ring_of_num:(A)ring->num->A) (f:(A)ring) (q:num),
                      (y:A)))
                    (n:num)) =
                    (ring_of_num:(A)ring->num->A) (f:(A)ring)
                    (let (X:int),(Z:int) =
                         (FST:(int#int)#int#int->int#int)
                         (P:(int#int)#int#int) in
                     let (x:num) =
                         (num_of_int:int->num)
                         ((X:int) rem
                          (int_of_num:num->int)(p_25519:num))
                     and (z:num) =
                         (num_of_int:int->num)
                         ((Z:int) rem
                          (int_of_num:num->int)(p_25519:num)) in
                     if (z:num) = 0
                     then 0
                     else ((x:num) *
                           (inverse_mod:num->num->num) (p_25519:num)
                           (z:num)) MOD
                          (p_25519:num)) [47]
            proof
              let P be (int#int)#int#int;
              assume (x25519_ladder:num->int#int->(int#int)#int#int)
                     (n:num)
                     ((int_of_num:num->int)(q:num),
                      (int_of_num:num->int)1) =
                     (P:(int#int)#int#int) [48];
              !(Xm:int) (Zm:int) (Xn:int) (Zn:int).
                  (x25519_ladder:num->int#int->(int#int)#int#int)
                  (n:num)
                  ((int_of_num:num->int)(q:num),(int_of_num:num->int)1) =
                  ((Xn:int),(Zn:int)),(Xm:int),(Zm:int)
                  ==> (let ((X:int),(Z:int)),(X':int),(Z':int) =
                           ((Xn:int),(Zn:int)),(Xm:int),(Zm:int) in
                       (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                       (f:(A)ring)
                       ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                        ((curve25519x_group:(A)ring->((A#A)option)group)
                        (f:(A)ring))
                        ((SOME:A#A->(A#A)option)
                        ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                         (q:num),
                         (y:A)))
                       (n:num))
                       ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                        (X:int),
                        (ring_of_int:(A)ring->int->A) (f:(A)ring)
                        (Z:int)) /\
                       (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                       (f:(A)ring)
                       ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                        ((curve25519x_group:(A)ring->((A#A)option)group)
                        (f:(A)ring))
                        ((SOME:A#A->(A#A)option)
                        ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                         (q:num),
                         (y:A)))
                       ((n:num) + 1))
                       ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                        (X':int),
                        (ring_of_int:(A)ring->int->A) (f:(A)ring)
                        (Z':int)))
                  ==> (montgomery_xmap:(A)ring->(A#A)option->A)
                      (f:(A)ring)
                      ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                       ((curve25519x_group:(A)ring->((A#A)option)group)
                       (f:(A)ring))
                       ((SOME:A#A->(A#A)option)
                       ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                        (q:num),
                        (y:A)))
                      (n:num)) =
                      (ring_of_num:(A)ring->num->A) (f:(A)ring)
                      (let (X:int),(Z:int) = (Xn:int),(Zn:int) in
                       let (x:num) =
                           (num_of_int:int->num)
                           ((X:int) rem
                            (int_of_num:num->int)(p_25519:num))
                       and (z:num) =
                           (num_of_int:int->num)
                           ((Z:int) rem
                            (int_of_num:num->int)(p_25519:num)) in
                       if (z:num) = 0
                       then 0
                       else ((x:num) *
                             (inverse_mod:num->num->num) (p_25519:num)
                             (z:num)) MOD
                            (p_25519:num)) [49]
              proof
                let Xm Zm Xn Zn be int;
                (int_le:int->int->bool) ((int_of_num:num->int)0)
                ((Xn:int) rem (int_of_num:num->int)(p_25519:num)) [50]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [INT_REM_POS_EQ; p_25519; INT_OF_NUM_EQ; ARITH_EQ]),42,41,44,46;
                (int_of_num:num->int)((num_of_int:int->num)
                                     ((Xn:int) rem
                                      (int_of_num:num->int)(p_25519:num))) =
                (Xn:int) rem (int_of_num:num->int)(p_25519:num) [51]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC INT_OF_NUM_OF_INT),42,41,44,46,50;
                (int_le:int->int->bool) ((int_of_num:num->int)0)
                ((Zn:int) rem (int_of_num:num->int)(p_25519:num)) [52]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [INT_REM_POS_EQ; p_25519; INT_OF_NUM_EQ; ARITH_EQ]),42,41,44,46;
                (int_of_num:num->int)((num_of_int:int->num)
                                     ((Zn:int) rem
                                      (int_of_num:num->int)(p_25519:num))) =
                (Zn:int) rem (int_of_num:num->int)(p_25519:num) [53]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC INT_OF_NUM_OF_INT),42,41,44,46,52;
                (int_of_num:num->int)((num_of_int:int->num)
                                     ((Xn:int) rem
                                      (int_of_num:num->int)(p_25519:num))) =
                (Xn:int) rem (int_of_num:num->int)(p_25519:num) /\
                (int_of_num:num->int)((num_of_int:int->num)
                                     ((Zn:int) rem
                                      (int_of_num:num->int)(p_25519:num))) =
                (Zn:int) rem (int_of_num:num->int)(p_25519:num) [54]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),42,41,44,46,51,53;
                (int_of_num:num->int)((num_of_int:int->num)
                                     ((Zn:int) rem
                                      (int_of_num:num->int)(p_25519:num))) =
                (Zn:int) rem (int_of_num:num->int)(p_25519:num)
                ==> (int_of_num:num->int)((num_of_int:int->num)
                                         ((Xn:int) rem
                                          (int_of_num:num->int)
                                          (p_25519:num))) =
                    (Xn:int) rem (int_of_num:num->int)(p_25519:num)
                ==> ((ring_of_int:(A)ring->int->A) (f:(A)ring) (Xn:int) IN
                     (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
                     (ring_of_int:(A)ring->int->A) (f:(A)ring) (Zn:int) IN
                     (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
                     ~((ring_of_int:(A)ring->int->A) (f:(A)ring)
                       (Xn:int) =
                       (ring_0:(A)ring->A) (f:(A)ring)) /\
                     (ring_of_int:(A)ring->int->A) (f:(A)ring) (Zn:int) =
                     (ring_0:(A)ring->A) (f:(A)ring)
                     ==> (ring_0:(A)ring->A) (f:(A)ring) =
                         (ring_of_num:(A)ring->num->A) (f:(A)ring)
                         (if (num_of_int:int->num)
                             ((Zn:int) rem
                              (int_of_num:num->int)(p_25519:num)) =
                             0
                          then 0
                          else ((num_of_int:int->num)
                                ((Xn:int) rem
                                 (int_of_num:num->int)(p_25519:num)) *
                                (inverse_mod:num->num->num)
                                (p_25519:num)
                                ((num_of_int:int->num)
                                ((Zn:int) rem
                                 (int_of_num:num->int)(p_25519:num)))) MOD
                               (p_25519:num))) /\
                    (!(p1:A).
                         (ring_of_int:(A)ring->int->A) (f:(A)ring)
                         (Xn:int) IN
                         (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
                         (ring_of_int:(A)ring->int->A) (f:(A)ring)
                         (Zn:int) IN
                         (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
                         ~((ring_of_int:(A)ring->int->A) (f:(A)ring)
                           (Zn:int) =
                           (ring_0:(A)ring->A) (f:(A)ring)) /\
                         (ring_div:(A)ring->A->A->A) (f:(A)ring)
                         ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                         (Xn:int))
                         ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                         (Zn:int)) =
                         (p1:A)
                         ==> (p1:A) =
                             (ring_of_num:(A)ring->num->A) (f:(A)ring)
                             (if (num_of_int:int->num)
                                 ((Zn:int) rem
                                  (int_of_num:num->int)(p_25519:num)) =
                                 0
                              then 0
                              else ((num_of_int:int->num)
                                    ((Xn:int) rem
                                     (int_of_num:num->int)(p_25519:num)) *
                                    (inverse_mod:num->num->num)
                                    (p_25519:num)
                                    ((num_of_int:int->num)
                                    ((Zn:int) rem
                                     (int_of_num:num->int)(p_25519:num)))) MOD
                                   (p_25519:num))) [55]
                proof
                  assume (int_of_num:num->int)((num_of_int:int->num)
                                              ((Zn:int) rem
                                               (int_of_num:num->int)
                                               (p_25519:num))) =
                         (Zn:int) rem
                         (int_of_num:num->int)(p_25519:num) [56];
                  assume (int_of_num:num->int)((num_of_int:int->num)
                                              ((Xn:int) rem
                                               (int_of_num:num->int)
                                               (p_25519:num))) =
                         (Xn:int) rem
                         (int_of_num:num->int)(p_25519:num) [57];
                  !(p1:A).
                      (ring_of_int:(A)ring->int->A) (f:(A)ring)
                      (Xn:int) IN
                      (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
                      (ring_of_int:(A)ring->int->A) (f:(A)ring)
                      (Zn:int) IN
                      (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
                      ~((Zn:int) rem (int_of_num:num->int)(p_25519:num) =
                        (int_of_num:num->int)0) /\
                      (ring_div:(A)ring->A->A->A) (f:(A)ring)
                      ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                      (Xn:int))
                      ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                      (Zn:int)) =
                      (p1:A)
                      ==> (p1:A) =
                          (ring_of_num:(A)ring->num->A) (f:(A)ring)
                          (((num_of_int:int->num)
                            ((Xn:int) rem
                             (int_of_num:num->int)(p_25519:num)) *
                            (inverse_mod:num->num->num) (p_25519:num)
                            ((num_of_int:int->num)
                            ((Zn:int) rem
                             (int_of_num:num->int)(p_25519:num)))) MOD
                           (p_25519:num)) [58]
                  proof
                    let p1 be A;
                    (ring_div:(A)ring->A->A->A) (f:(A)ring)
                    ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                    (Xn:int))
                    ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                    (Zn:int)) =
                    (p1:A)
                    ==> ~((Zn:int) rem
                          (int_of_num:num->int)(p_25519:num) =
                          (int_of_num:num->int)0)
                    ==> (ring_of_int:(A)ring->int->A) (f:(A)ring)
                        (Zn:int) IN
                        (ring_carrier:(A)ring->A->bool) (f:(A)ring)
                    ==> (ring_of_int:(A)ring->int->A) (f:(A)ring)
                        (Xn:int) IN
                        (ring_carrier:(A)ring->A->bool) (f:(A)ring)
                    ==> (p1:A) =
                        (ring_of_num:(A)ring->num->A) (f:(A)ring)
                        (((num_of_int:int->num)
                          ((Xn:int) rem
                           (int_of_num:num->int)(p_25519:num)) *
                          (inverse_mod:num->num->num) (p_25519:num)
                          ((num_of_int:int->num)
                          ((Zn:int) rem
                           (int_of_num:num->int)(p_25519:num)))) MOD
                         (p_25519:num)) [59]
                    proof
                      assume (ring_div:(A)ring->A->A->A) (f:(A)ring)
                             ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                             (Xn:int))
                             ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                             (Zn:int)) =
                             (p1:A) [60];
                      assume ~((Zn:int) rem
                               (int_of_num:num->int)(p_25519:num) =
                               (int_of_num:num->int)0) [61];
                      assume (ring_of_int:(A)ring->int->A) (f:(A)ring)
                             (Zn:int) IN
                             (ring_carrier:(A)ring->A->bool)
                             (f:(A)ring) [62];
                      assume (ring_of_int:(A)ring->int->A) (f:(A)ring)
                             (Xn:int) IN
                             (ring_carrier:(A)ring->A->bool)
                             (f:(A)ring) [63];
                      ((Zn:int) ==
                       (int_of_num:num->int)((num_of_int:int->num)
                                            ((Zn:int) rem
                                             (int_of_num:num->int)
                                             (p_25519:num))))
                      ((int_mod:int->int->int->bool)
                      ((int_of_num:num->int)(p_25519:num))) [64]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [INT_CONG_RREM; INT_CONG_REFL]),42,41,44,46,57,56,63,62,61;
                      ((int_mul:int->int->int)
                       ((int_of_num:num->int)((inverse_mod:num->num->num)
                                              (p_25519:num)
                                             ((num_of_int:int->num)
                                             ((Zn:int) rem
                                              (int_of_num:num->int)
                                              (p_25519:num)))))
                       (Zn:int) ==
                       (int_mul:int->int->int)
                       ((int_of_num:num->int)((inverse_mod:num->num->num)
                                              (p_25519:num)
                                             ((num_of_int:int->num)
                                             ((Zn:int) rem
                                              (int_of_num:num->int)
                                              (p_25519:num)))))
                       ((int_of_num:num->int)((num_of_int:int->num)
                                             ((Zn:int) rem
                                              (int_of_num:num->int)
                                              (p_25519:num)))))
                      ((int_mod:int->int->int->bool)
                      ((int_of_num:num->int)(p_25519:num))) [65]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INT_CONG_LMUL),42,41,44,46,57,56,63,62,61,64;
                      ~(num_divides:num->num->bool) (p_25519:num)
                       ((num_of_int:int->num)
                       ((Zn:int) rem
                        (int_of_num:num->int)(p_25519:num))) [66]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [num_divides; GSYM INT_REM_EQ_0; INT_REM_REM]),42,41,44,46,57,56,63,62,61;
                      (num_coprime:num#num->bool)
                      ((p_25519:num),
                       (num_of_int:int->num)
                       ((Zn:int) rem
                        (int_of_num:num->int)(p_25519:num))) [67]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [PRIME_COPRIME_EQ; PRIME_P25519]),42,41,44,46,57,56,63,62,61,66;
                      ((inverse_mod:num->num->num) (p_25519:num)
                       ((num_of_int:int->num)
                       ((Zn:int) rem
                        (int_of_num:num->int)(p_25519:num))) *
                       (num_of_int:int->num)
                       ((Zn:int) rem
                        (int_of_num:num->int)(p_25519:num)) ==
                       1)
                      ((num_mod:num->num->num->bool) (p_25519:num)) [68]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INVERSE_MOD_LMUL_EQ]),42,41,44,46,57,56,63,62,61,67;
                      ((int_mul:int->int->int)
                       ((int_of_num:num->int)((inverse_mod:num->num->num)
                                              (p_25519:num)
                                             ((num_of_int:int->num)
                                             ((Zn:int) rem
                                              (int_of_num:num->int)
                                              (p_25519:num)))))
                       ((int_of_num:num->int)((num_of_int:int->num)
                                             ((Zn:int) rem
                                              (int_of_num:num->int)
                                              (p_25519:num)))) ==
                       (int_of_num:num->int)1)
                      ((int_mod:int->int->int->bool)
                      ((int_of_num:num->int)(p_25519:num))) [69]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INT_OF_NUM_CLAUSES; GSYM num_congruent]),42,41,44,46,57,56,63,62,61,68;
                      ((int_mul:int->int->int)
                       ((int_of_num:num->int)((inverse_mod:num->num->num)
                                              (p_25519:num)
                                             ((num_of_int:int->num)
                                             ((Zn:int) rem
                                              (int_of_num:num->int)
                                              (p_25519:num)))))
                       (Zn:int) ==
                       (int_mul:int->int->int)
                       ((int_of_num:num->int)((inverse_mod:num->num->num)
                                              (p_25519:num)
                                             ((num_of_int:int->num)
                                             ((Zn:int) rem
                                              (int_of_num:num->int)
                                              (p_25519:num)))))
                       ((int_of_num:num->int)((num_of_int:int->num)
                                             ((Zn:int) rem
                                              (int_of_num:num->int)
                                              (p_25519:num)))))
                      ((int_mod:int->int->int->bool)
                      ((int_of_num:num->int)(p_25519:num))) /\
                      ((int_mul:int->int->int)
                       ((int_of_num:num->int)((inverse_mod:num->num->num)
                                              (p_25519:num)
                                             ((num_of_int:int->num)
                                             ((Zn:int) rem
                                              (int_of_num:num->int)
                                              (p_25519:num)))))
                       ((int_of_num:num->int)((num_of_int:int->num)
                                             ((Zn:int) rem
                                              (int_of_num:num->int)
                                              (p_25519:num)))) ==
                       (int_of_num:num->int)1)
                      ((int_mod:int->int->int->bool)
                      ((int_of_num:num->int)(p_25519:num))) [70]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),42,41,44,46,57,56,63,62,61,65,69;
                      ?(y:int).
                          ((int_mul:int->int->int)
                           ((int_of_num:num->int)((inverse_mod:num->num->num)
                                                  (p_25519:num)
                                                 ((num_of_int:int->num)
                                                 ((Zn:int) rem
                                                  (int_of_num:num->int)
                                                  (p_25519:num)))))
                           (Zn:int) ==
                           (y:int))
                          ((int_mod:int->int->int->bool)
                          ((int_of_num:num->int)(p_25519:num))) /\
                          ((y:int) == (int_of_num:num->int)1)
                          ((int_mod:int->int->int->bool)
                          ((int_of_num:num->int)(p_25519:num))) [71]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "&(inverse_mod p_25519 (num_of_int (Zn rem &p_25519))) *\n    &(num_of_int (Zn rem &p_25519)):int")),42,41,44,46,57,56,63,62,61,70;
                      ((int_mul:int->int->int)
                       ((int_of_num:num->int)((inverse_mod:num->num->num)
                                              (p_25519:num)
                                             ((num_of_int:int->num)
                                             ((Zn:int) rem
                                              (int_of_num:num->int)
                                              (p_25519:num)))))
                       (Zn:int) ==
                       (int_of_num:num->int)1)
                      ((int_mod:int->int->int->bool)
                      ((int_of_num:num->int)(p_25519:num))) [72]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INT_CONG_TRANS),42,41,44,46,57,56,63,62,61,71;
                      (ring_mul:(A)ring->A->A->A) (f:(A)ring)
                      ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                      ((int_of_num:num->int)((inverse_mod:num->num->num)
                                             (p_25519:num)
                                            ((num_of_int:int->num)
                                            ((Zn:int) rem
                                             (int_of_num:num->int)
                                             (p_25519:num))))))
                      ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                      (Zn:int)) =
                      (ring_1:(A)ring->A) (f:(A)ring) [73]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [RING_OF_INT_CLAUSES; RING_OF_INT_EQ]),42,41,44,46,57,56,63,62,61,72;
                      (ring_of_int:(A)ring->int->A) (f:(A)ring)
                      ((int_of_num:num->int)((inverse_mod:num->num->num)
                                             (p_25519:num)
                                            ((num_of_int:int->num)
                                            ((Zn:int) rem
                                             (int_of_num:num->int)
                                             (p_25519:num))))) IN
                      (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
                      (ring_of_int:(A)ring->int->A) (f:(A)ring)
                      (Zn:int) IN
                      (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
                      (ring_mul:(A)ring->A->A->A) (f:(A)ring)
                      ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                      ((int_of_num:num->int)((inverse_mod:num->num->num)
                                             (p_25519:num)
                                            ((num_of_int:int->num)
                                            ((Zn:int) rem
                                             (int_of_num:num->int)
                                             (p_25519:num))))))
                      ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                      (Zn:int)) =
                      (ring_1:(A)ring->A) (f:(A)ring) [74]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM RING_OF_INT_OF_NUM; RING_OF_INT]),42,41,44,46,57,56,63,62,61,73;
                      (ring_inv:(A)ring->A->A) (f:(A)ring)
                      ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                      (Zn:int)) =
                      (ring_of_int:(A)ring->int->A) (f:(A)ring)
                      ((int_of_num:num->int)((inverse_mod:num->num->num)
                                             (p_25519:num)
                                            ((num_of_int:int->num)
                                            ((Zn:int) rem
                                             (int_of_num:num->int)
                                             (p_25519:num))))) [75]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC RING_LINV_UNIQUE),42,41,44,46,57,56,63,62,61,74;
                      (ring_mul:(A)ring->A->A->A) (f:(A)ring)
                      ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                      (Xn:int))
                      ((ring_inv:(A)ring->A->A) (f:(A)ring)
                      ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                      (Zn:int))) =
                      (ring_mul:(A)ring->A->A->A) (f:(A)ring)
                      ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                      (Xn:int))
                      ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                      ((int_of_num:num->int)((inverse_mod:num->num->num)
                                             (p_25519:num)
                                            ((num_of_int:int->num)
                                            ((Zn:int) rem
                                             (int_of_num:num->int)
                                             (p_25519:num)))))) [76]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),42,41,44,46,57,56,63,62,61,75;
                      (!(n:int).
                           (ring_of_int:(A)ring->int->A) (f:(A)ring)
                           ((n:int) rem
                            (int_of_num:num->int)(p_25519:num)) =
                           (ring_of_int:(A)ring->int->A) (f:(A)ring)
                           (n:int))
                      ==> (ring_mul:(A)ring->A->A->A) (f:(A)ring)
                          ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                          (Xn:int))
                          ((ring_inv:(A)ring->A->A) (f:(A)ring)
                          ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                          (Zn:int))) =
                          (ring_mul:(A)ring->A->A->A) (f:(A)ring)
                          ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                          (Xn:int))
                          ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                          ((int_of_num:num->int)((inverse_mod:num->num->num)
                                                 (p_25519:num)
                                                ((num_of_int:int->num)
                                                ((Zn:int) rem
                                                 (int_of_num:num->int)
                                                 (p_25519:num)))))) [77]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),42,41,44,46,57,56,63,62,61,76;
                      (!(n:int).
                           (ring_of_int:(A)ring->int->A) (f:(A)ring)
                           ((n:int) rem
                            (int_of_num:num->int)((ring_char:(A)ring->num)
                                                 (f:(A)ring))) =
                           (ring_of_int:(A)ring->int->A) (f:(A)ring)
                           (n:int))
                      ==> (ring_mul:(A)ring->A->A->A) (f:(A)ring)
                          ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                          (Xn:int))
                          ((ring_inv:(A)ring->A->A) (f:(A)ring)
                          ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                          (Zn:int))) =
                          (ring_mul:(A)ring->A->A->A) (f:(A)ring)
                          ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                          ((Xn:int) rem
                           (int_of_num:num->int)(p_25519:num)))
                          ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                          ((int_of_num:num->int)((inverse_mod:num->num->num)
                                                 (p_25519:num)
                                                ((num_of_int:int->num)
                                                ((Zn:int) rem
                                                 (int_of_num:num->int)
                                                 (p_25519:num)))))) [78]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),42,41,44,46,57,56,63,62,61,77;
                      (ring_mul:(A)ring->A->A->A) (f:(A)ring)
                      ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                      (Xn:int))
                      ((ring_inv:(A)ring->A->A) (f:(A)ring)
                      ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                      (Zn:int))) =
                      (ring_mul:(A)ring->A->A->A) (f:(A)ring)
                      ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                      ((Xn:int) rem (int_of_num:num->int)(p_25519:num)))
                      ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                      ((int_of_num:num->int)((inverse_mod:num->num->num)
                                             (p_25519:num)
                                            ((num_of_int:int->num)
                                            ((Zn:int) rem
                                             (int_of_num:num->int)
                                             (p_25519:num)))))) [79]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (ISPEC (parse_term "f:A ring") RING_OF_INT_REM)),42,41,44,46,57,56,63,62,61,78;
                      (ring_mul:(A)ring->A->A->A) (f:(A)ring)
                      ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                      (Xn:int))
                      ((ring_inv:(A)ring->A->A) (f:(A)ring)
                      ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                      (Zn:int))) =
                      (ring_mul:(A)ring->A->A->A) (f:(A)ring)
                      ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                      ((num_of_int:int->num)
                      ((Xn:int) rem (int_of_num:num->int)(p_25519:num))))
                      ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                      ((inverse_mod:num->num->num) (p_25519:num)
                      ((num_of_int:int->num)
                      ((Zn:int) rem (int_of_num:num->int)(p_25519:num))))) [80]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM RING_OF_INT_OF_NUM]),42,41,44,46,57,56,63,62,61,79;
                      (ring_div:(A)ring->A->A->A) (f:(A)ring)
                      ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                      (Xn:int))
                      ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                      (Zn:int)) =
                      (ring_of_num:(A)ring->num->A) (f:(A)ring)
                      ((num_of_int:int->num)
                       ((Xn:int) rem
                        (int_of_num:num->int)(p_25519:num)) *
                       (inverse_mod:num->num->num) (p_25519:num)
                       ((num_of_int:int->num)
                       ((Zn:int) rem
                        (int_of_num:num->int)(p_25519:num)))) [81]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ring_div; RING_OF_NUM_MUL]),42,41,44,46,57,56,63,62,61,80;
                      (!(n:num).
                           (ring_of_num:(A)ring->num->A) (f:(A)ring)
                           ((n:num) MOD (p_25519:num)) =
                           (ring_of_num:(A)ring->num->A) (f:(A)ring)
                           (n:num))
                      ==> (ring_div:(A)ring->A->A->A) (f:(A)ring)
                          ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                          (Xn:int))
                          ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                          (Zn:int)) =
                          (ring_of_num:(A)ring->num->A) (f:(A)ring)
                          ((num_of_int:int->num)
                           ((Xn:int) rem
                            (int_of_num:num->int)(p_25519:num)) *
                           (inverse_mod:num->num->num) (p_25519:num)
                           ((num_of_int:int->num)
                           ((Zn:int) rem
                            (int_of_num:num->int)(p_25519:num)))) [82]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),42,41,44,46,57,56,63,62,61,81;
                      (!(n:num).
                           (ring_of_num:(A)ring->num->A) (f:(A)ring)
                           ((n:num) MOD
                            (ring_char:(A)ring->num) (f:(A)ring)) =
                           (ring_of_num:(A)ring->num->A) (f:(A)ring)
                           (n:num))
                      ==> (ring_div:(A)ring->A->A->A) (f:(A)ring)
                          ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                          (Xn:int))
                          ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                          (Zn:int)) =
                          (ring_of_num:(A)ring->num->A) (f:(A)ring)
                          (((num_of_int:int->num)
                            ((Xn:int) rem
                             (int_of_num:num->int)(p_25519:num)) *
                            (inverse_mod:num->num->num) (p_25519:num)
                            ((num_of_int:int->num)
                            ((Zn:int) rem
                             (int_of_num:num->int)(p_25519:num)))) MOD
                           (p_25519:num)) [83]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),42,41,44,46,57,56,63,62,61,82;
                      (ring_div:(A)ring->A->A->A) (f:(A)ring)
                      ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                      (Xn:int))
                      ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                      (Zn:int)) =
                      (ring_of_num:(A)ring->num->A) (f:(A)ring)
                      (((num_of_int:int->num)
                        ((Xn:int) rem
                         (int_of_num:num->int)(p_25519:num)) *
                        (inverse_mod:num->num->num) (p_25519:num)
                        ((num_of_int:int->num)
                        ((Zn:int) rem
                         (int_of_num:num->int)(p_25519:num)))) MOD
                       (p_25519:num)) [84]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (ISPEC (parse_term "f:A ring") RING_OF_NUM_MOD)),42,41,44,46,57,56,63,62,61,83;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) SUBST1_TAC SYM)),42,41,44,46,57,56,63,62,61,60,84;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),42,41,44,46,57,56,59;
                  ((ring_of_int:(A)ring->int->A) (f:(A)ring) (Xn:int) IN
                   (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
                   (ring_of_int:(A)ring->int->A) (f:(A)ring) (Zn:int) IN
                   (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
                   ~((ring_of_int:(A)ring->int->A) (f:(A)ring) (Xn:int) =
                     (ring_0:(A)ring->A) (f:(A)ring)) /\
                   (ring_of_int:(A)ring->int->A) (f:(A)ring) (Zn:int) =
                   (ring_0:(A)ring->A) (f:(A)ring)
                   ==> (ring_0:(A)ring->A) (f:(A)ring) =
                       (ring_of_num:(A)ring->num->A) (f:(A)ring)
                       (if (Zn:int) rem
                           (int_of_num:num->int)(p_25519:num) =
                           (int_of_num:num->int)0
                        then 0
                        else ((num_of_int:int->num)
                              ((Xn:int) rem
                               (int_of_num:num->int)(p_25519:num)) *
                              (inverse_mod:num->num->num) (p_25519:num)
                              ((num_of_int:int->num)
                              ((Zn:int) rem
                               (int_of_num:num->int)(p_25519:num)))) MOD
                             (p_25519:num))) /\
                  (!(p1:A).
                       (ring_of_int:(A)ring->int->A) (f:(A)ring)
                       (Xn:int) IN
                       (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
                       (ring_of_int:(A)ring->int->A) (f:(A)ring)
                       (Zn:int) IN
                       (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
                       ~((ring_of_int:(A)ring->int->A) (f:(A)ring)
                         (Zn:int) =
                         (ring_0:(A)ring->A) (f:(A)ring)) /\
                       (ring_div:(A)ring->A->A->A) (f:(A)ring)
                       ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                       (Xn:int))
                       ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                       (Zn:int)) =
                       (p1:A)
                       ==> (p1:A) =
                           (ring_of_num:(A)ring->num->A) (f:(A)ring)
                           (if (Zn:int) rem
                               (int_of_num:num->int)(p_25519:num) =
                               (int_of_num:num->int)0
                            then 0
                            else ((num_of_int:int->num)
                                  ((Xn:int) rem
                                   (int_of_num:num->int)(p_25519:num)) *
                                  (inverse_mod:num->num->num)
                                  (p_25519:num)
                                  ((num_of_int:int->num)
                                  ((Zn:int) rem
                                   (int_of_num:num->int)(p_25519:num)))) MOD
                                 (p_25519:num))) [85]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [RING_OF_INT_EQ_0; GSYM INT_REM_EQ_0; RING_OF_NUM_0]),42,41,44,46,57,56,58;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM INT_OF_NUM_EQ]),42,41,44,46,57,56,85;
                ((ring_of_int:(A)ring->int->A) (f:(A)ring) (Xn:int) IN
                 (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
                 (ring_of_int:(A)ring->int->A) (f:(A)ring) (Zn:int) IN
                 (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
                 ~((ring_of_int:(A)ring->int->A) (f:(A)ring) (Xn:int) =
                   (ring_0:(A)ring->A) (f:(A)ring)) /\
                 (ring_of_int:(A)ring->int->A) (f:(A)ring) (Zn:int) =
                 (ring_0:(A)ring->A) (f:(A)ring)
                 ==> (ring_0:(A)ring->A) (f:(A)ring) =
                     (ring_of_num:(A)ring->num->A) (f:(A)ring)
                     (if (num_of_int:int->num)
                         ((Zn:int) rem
                          (int_of_num:num->int)(p_25519:num)) =
                         0
                      then 0
                      else ((num_of_int:int->num)
                            ((Xn:int) rem
                             (int_of_num:num->int)(p_25519:num)) *
                            (inverse_mod:num->num->num) (p_25519:num)
                            ((num_of_int:int->num)
                            ((Zn:int) rem
                             (int_of_num:num->int)(p_25519:num)))) MOD
                           (p_25519:num))) /\
                (!(p1:A).
                     (ring_of_int:(A)ring->int->A) (f:(A)ring) (Xn:int) IN
                     (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
                     (ring_of_int:(A)ring->int->A) (f:(A)ring) (Zn:int) IN
                     (ring_carrier:(A)ring->A->bool) (f:(A)ring) /\
                     ~((ring_of_int:(A)ring->int->A) (f:(A)ring)
                       (Zn:int) =
                       (ring_0:(A)ring->A) (f:(A)ring)) /\
                     (ring_div:(A)ring->A->A->A) (f:(A)ring)
                     ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                     (Xn:int))
                     ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                     (Zn:int)) =
                     (p1:A)
                     ==> (p1:A) =
                         (ring_of_num:(A)ring->num->A) (f:(A)ring)
                         (if (num_of_int:int->num)
                             ((Zn:int) rem
                              (int_of_num:num->int)(p_25519:num)) =
                             0
                          then 0
                          else ((num_of_int:int->num)
                                ((Xn:int) rem
                                 (int_of_num:num->int)(p_25519:num)) *
                                (inverse_mod:num->num->num)
                                (p_25519:num)
                                ((num_of_int:int->num)
                                ((Zn:int) rem
                                 (int_of_num:num->int)(p_25519:num)))) MOD
                               (p_25519:num))) [86] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "&(num_of_int(Xn rem &p_25519)) = Xn rem &p_25519 /\\\n    &(num_of_int(Zn rem &p_25519)) = Zn rem &p_25519")
  STRIP_ASSUME_TAC),42,41,44,46,54,55;
                ((montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                 (f:(A)ring)
                 (NONE:(A#A)option)
                 ((ring_of_int:(A)ring->int->A) (f:(A)ring) (Xn:int),
                  (ring_of_int:(A)ring->int->A) (f:(A)ring) (Zn:int))
                 ==> (montgomery_xmap:(A)ring->(A#A)option->A)
                     (f:(A)ring)
                     (NONE:(A#A)option) =
                     (ring_of_num:(A)ring->num->A) (f:(A)ring)
                     (if (num_of_int:int->num)
                         ((Zn:int) rem
                          (int_of_num:num->int)(p_25519:num)) =
                         0
                      then 0
                      else ((num_of_int:int->num)
                            ((Xn:int) rem
                             (int_of_num:num->int)(p_25519:num)) *
                            (inverse_mod:num->num->num) (p_25519:num)
                            ((num_of_int:int->num)
                            ((Zn:int) rem
                             (int_of_num:num->int)(p_25519:num)))) MOD
                           (p_25519:num))) /\
                (!(p1:A) (p2:A).
                     (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                     (f:(A)ring)
                     ((SOME:A#A->(A#A)option) ((p1:A),(p2:A)))
                     ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                      (Xn:int),
                      (ring_of_int:(A)ring->int->A) (f:(A)ring)
                      (Zn:int))
                     ==> (montgomery_xmap:(A)ring->(A#A)option->A)
                         (f:(A)ring)
                         ((SOME:A#A->(A#A)option) ((p1:A),(p2:A))) =
                         (ring_of_num:(A)ring->num->A) (f:(A)ring)
                         (if (num_of_int:int->num)
                             ((Zn:int) rem
                              (int_of_num:num->int)(p_25519:num)) =
                             0
                          then 0
                          else ((num_of_int:int->num)
                                ((Xn:int) rem
                                 (int_of_num:num->int)(p_25519:num)) *
                                (inverse_mod:num->num->num)
                                (p_25519:num)
                                ((num_of_int:int->num)
                                ((Zn:int) rem
                                 (int_of_num:num->int)(p_25519:num)))) MOD
                               (p_25519:num))) [87]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [montgomery_xz; montgomery_xmap]),42,41,44,46,86;
                !(Q:(A#A)option).
                    (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                    (f:(A)ring)
                    (Q:(A#A)option)
                    ((ring_of_int:(A)ring->int->A) (f:(A)ring) (Xn:int),
                     (ring_of_int:(A)ring->int->A) (f:(A)ring) (Zn:int))
                    ==> (montgomery_xmap:(A)ring->(A#A)option->A)
                        (f:(A)ring)
                        (Q:(A#A)option) =
                        (ring_of_num:(A)ring->num->A) (f:(A)ring)
                        (if (num_of_int:int->num)
                            ((Zn:int) rem
                             (int_of_num:num->int)(p_25519:num)) =
                            0
                         then 0
                         else ((num_of_int:int->num)
                               ((Xn:int) rem
                                (int_of_num:num->int)(p_25519:num)) *
                               (inverse_mod:num->num->num)
                               (p_25519:num)
                               ((num_of_int:int->num)
                               ((Zn:int) rem
                                (int_of_num:num->int)(p_25519:num)))) MOD
                              (p_25519:num)) [88]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_OPTION_THM; FORALL_PAIR_THM]),42,41,44,46,87;
                (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                (f:(A)ring)
                ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                 ((curve25519x_group:(A)ring->((A#A)option)group)
                 (f:(A)ring))
                 ((SOME:A#A->(A#A)option)
                 ((ring_of_num:(A)ring->num->A) (f:(A)ring) (q:num),
                  (y:A)))
                (n:num))
                ((ring_of_int:(A)ring->int->A) (f:(A)ring) (Xn:int),
                 (ring_of_int:(A)ring->int->A) (f:(A)ring) (Zn:int))
                ==> (montgomery_xmap:(A)ring->(A#A)option->A)
                    (f:(A)ring)
                    ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                     ((curve25519x_group:(A)ring->((A#A)option)group)
                     (f:(A)ring))
                     ((SOME:A#A->(A#A)option)
                     ((ring_of_num:(A)ring->num->A) (f:(A)ring) (q:num),
                      (y:A)))
                    (n:num)) =
                    (ring_of_num:(A)ring->num->A) (f:(A)ring)
                    (if (num_of_int:int->num)
                        ((Zn:int) rem
                         (int_of_num:num->int)(p_25519:num)) =
                        0
                     then 0
                     else ((num_of_int:int->num)
                           ((Xn:int) rem
                            (int_of_num:num->int)(p_25519:num)) *
                           (inverse_mod:num->num->num) (p_25519:num)
                           ((num_of_int:int->num)
                           ((Zn:int) rem
                            (int_of_num:num->int)(p_25519:num)))) MOD
                          (p_25519:num)) [89] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SPEC_TAC
  ((parse_term
      "group_pow (curve25519x_group f) (SOME (ring_of_num f q,y:A)) n"),
    (parse_term "Q:(A#A)option"))),42,41,44,46,88;
                (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                (f:(A)ring)
                ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                 ((curve25519x_group:(A)ring->((A#A)option)group)
                 (f:(A)ring))
                 ((SOME:A#A->(A#A)option)
                 ((ring_of_num:(A)ring->num->A) (f:(A)ring) (q:num),
                  (y:A)))
                (n:num))
                ((ring_of_int:(A)ring->int->A) (f:(A)ring) (Xn:int),
                 (ring_of_int:(A)ring->int->A) (f:(A)ring) (Zn:int)) /\
                (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                (f:(A)ring)
                ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                 ((curve25519x_group:(A)ring->((A#A)option)group)
                 (f:(A)ring))
                 ((SOME:A#A->(A#A)option)
                 ((ring_of_num:(A)ring->num->A) (f:(A)ring) (q:num),
                  (y:A)))
                ((n:num) + 1))
                ((ring_of_int:(A)ring->int->A) (f:(A)ring) (Xm:int),
                 (ring_of_int:(A)ring->int->A) (f:(A)ring) (Zm:int))
                ==> (montgomery_xmap:(A)ring->(A#A)option->A)
                    (f:(A)ring)
                    ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                     ((curve25519x_group:(A)ring->((A#A)option)group)
                     (f:(A)ring))
                     ((SOME:A#A->(A#A)option)
                     ((ring_of_num:(A)ring->num->A) (f:(A)ring) (q:num),
                      (y:A)))
                    (n:num)) =
                    (ring_of_num:(A)ring->num->A) (f:(A)ring)
                    (if (num_of_int:int->num)
                        ((Zn:int) rem
                         (int_of_num:num->int)(p_25519:num)) =
                        0
                     then 0
                     else ((num_of_int:int->num)
                           ((Xn:int) rem
                            (int_of_num:num->int)(p_25519:num)) *
                           (inverse_mod:num->num->num) (p_25519:num)
                           ((num_of_int:int->num)
                           ((Zn:int) rem
                            (int_of_num:num->int)(p_25519:num)))) MOD
                          (p_25519:num)) [90]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC CONJUNCT1)),42,41,44,46,89;
                (let ((X:int),(Z:int)),(X':int),(Z':int) =
                     ((Xn:int),(Zn:int)),(Xm:int),(Zm:int) in
                 (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                 (f:(A)ring)
                 ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                  ((curve25519x_group:(A)ring->((A#A)option)group)
                  (f:(A)ring))
                  ((SOME:A#A->(A#A)option)
                  ((ring_of_num:(A)ring->num->A) (f:(A)ring) (q:num),
                   (y:A)))
                 (n:num))
                 ((ring_of_int:(A)ring->int->A) (f:(A)ring) (X:int),
                  (ring_of_int:(A)ring->int->A) (f:(A)ring) (Z:int)) /\
                 (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                 (f:(A)ring)
                 ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                  ((curve25519x_group:(A)ring->((A#A)option)group)
                  (f:(A)ring))
                  ((SOME:A#A->(A#A)option)
                  ((ring_of_num:(A)ring->num->A) (f:(A)ring) (q:num),
                   (y:A)))
                 ((n:num) + 1))
                 ((ring_of_int:(A)ring->int->A) (f:(A)ring) (X':int),
                  (ring_of_int:(A)ring->int->A) (f:(A)ring) (Z':int)))
                ==> (montgomery_xmap:(A)ring->(A#A)option->A)
                    (f:(A)ring)
                    ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                     ((curve25519x_group:(A)ring->((A#A)option)group)
                     (f:(A)ring))
                     ((SOME:A#A->(A#A)option)
                     ((ring_of_num:(A)ring->num->A) (f:(A)ring) (q:num),
                      (y:A)))
                    (n:num)) =
                    (ring_of_num:(A)ring->num->A) (f:(A)ring)
                    (let (X:int),(Z:int) = (Xn:int),(Zn:int) in
                     let (x:num) =
                         (num_of_int:int->num)
                         ((X:int) rem
                          (int_of_num:num->int)(p_25519:num))
                     and (z:num) =
                         (num_of_int:int->num)
                         ((Z:int) rem
                          (int_of_num:num->int)(p_25519:num)) in
                     if (z:num) = 0
                     then 0
                     else ((x:num) *
                           (inverse_mod:num->num->num) (p_25519:num)
                           (z:num)) MOD
                          (p_25519:num)) [91]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (CONV_TAC (TOP_DEPTH_CONV let_CONV)),42,41,44,46,90;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),42,41,44,46,91;
              !(p1:int) (p2:int) (p1':int) (p2':int).
                  (x25519_ladder:num->int#int->(int#int)#int#int)
                  (n:num)
                  ((int_of_num:num->int)(q:num),(int_of_num:num->int)1) =
                  ((p1:int),(p2:int)),(p1':int),(p2':int)
                  ==> (let ((X:int),(Z:int)),(X':int),(Z':int) =
                           ((p1:int),(p2:int)),(p1':int),(p2':int) in
                       (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                       (f:(A)ring)
                       ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                        ((curve25519x_group:(A)ring->((A#A)option)group)
                        (f:(A)ring))
                        ((SOME:A#A->(A#A)option)
                        ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                         (q:num),
                         (y:A)))
                       (n:num))
                       ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                        (X:int),
                        (ring_of_int:(A)ring->int->A) (f:(A)ring)
                        (Z:int)) /\
                       (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                       (f:(A)ring)
                       ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                        ((curve25519x_group:(A)ring->((A#A)option)group)
                        (f:(A)ring))
                        ((SOME:A#A->(A#A)option)
                        ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                         (q:num),
                         (y:A)))
                       ((n:num) + 1))
                       ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                        (X':int),
                        (ring_of_int:(A)ring->int->A) (f:(A)ring)
                        (Z':int)))
                  ==> (montgomery_xmap:(A)ring->(A#A)option->A)
                      (f:(A)ring)
                      ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                       ((curve25519x_group:(A)ring->((A#A)option)group)
                       (f:(A)ring))
                       ((SOME:A#A->(A#A)option)
                       ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                        (q:num),
                        (y:A)))
                      (n:num)) =
                      (ring_of_num:(A)ring->num->A) (f:(A)ring)
                      (let (X:int),(Z:int) = (p1:int),(p2:int) in
                       let (x:num) =
                           (num_of_int:int->num)
                           ((X:int) rem
                            (int_of_num:num->int)(p_25519:num))
                       and (z:num) =
                           (num_of_int:int->num)
                           ((Z:int) rem
                            (int_of_num:num->int)(p_25519:num)) in
                       if (z:num) = 0
                       then 0
                       else ((x:num) *
                             (inverse_mod:num->num->num) (p_25519:num)
                             (z:num)) MOD
                            (p_25519:num)) [92] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "Xn:int";
  parse_term "Zn:int";
  parse_term "Xm:int";
  parse_term "Zm:int"]),42,41,44,46,49;
              !(P:(int#int)#int#int).
                  (x25519_ladder:num->int#int->(int#int)#int#int)
                  (n:num)
                  ((int_of_num:num->int)(q:num),(int_of_num:num->int)1) =
                  (P:(int#int)#int#int)
                  ==> (let ((X:int),(Z:int)),(X':int),(Z':int) =
                           (P:(int#int)#int#int) in
                       (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                       (f:(A)ring)
                       ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                        ((curve25519x_group:(A)ring->((A#A)option)group)
                        (f:(A)ring))
                        ((SOME:A#A->(A#A)option)
                        ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                         (q:num),
                         (y:A)))
                       (n:num))
                       ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                        (X:int),
                        (ring_of_int:(A)ring->int->A) (f:(A)ring)
                        (Z:int)) /\
                       (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                       (f:(A)ring)
                       ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                        ((curve25519x_group:(A)ring->((A#A)option)group)
                        (f:(A)ring))
                        ((SOME:A#A->(A#A)option)
                        ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                         (q:num),
                         (y:A)))
                       ((n:num) + 1))
                       ((ring_of_int:(A)ring->int->A) (f:(A)ring)
                        (X':int),
                        (ring_of_int:(A)ring->int->A) (f:(A)ring)
                        (Z':int)))
                  ==> (montgomery_xmap:(A)ring->(A#A)option->A)
                      (f:(A)ring)
                      ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                       ((curve25519x_group:(A)ring->((A#A)option)group)
                       (f:(A)ring))
                       ((SOME:A#A->(A#A)option)
                       ((ring_of_num:(A)ring->num->A) (f:(A)ring)
                        (q:num),
                        (y:A)))
                      (n:num)) =
                      (ring_of_num:(A)ring->num->A) (f:(A)ring)
                      (let (X:int),(Z:int) =
                           (FST:(int#int)#int#int->int#int)
                           (P:(int#int)#int#int) in
                       let (x:num) =
                           (num_of_int:int->num)
                           ((X:int) rem
                            (int_of_num:num->int)(p_25519:num))
                       and (z:num) =
                           (num_of_int:int->num)
                           ((Z:int) rem
                            (int_of_num:num->int)(p_25519:num)) in
                       if (z:num) = 0
                       then 0
                       else ((x:num) *
                             (inverse_mod:num->num->num) (p_25519:num)
                             (z:num)) MOD
                            (p_25519:num)) [93]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_PAIR_THM]),42,41,44,46,92;
              (x25519_ladder:num->int#int->(int#int)#int#int) (n:num)
              ((int_of_num:num->int)(q:num),(int_of_num:num->int)1) =
              (P:(int#int)#int#int)
              ==> (let ((X:int),(Z:int)),(X':int),(Z':int) =
                       (P:(int#int)#int#int) in
                   (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                   (f:(A)ring)
                   ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                    ((curve25519x_group:(A)ring->((A#A)option)group)
                    (f:(A)ring))
                    ((SOME:A#A->(A#A)option)
                    ((ring_of_num:(A)ring->num->A) (f:(A)ring) (q:num),
                     (y:A)))
                   (n:num))
                   ((ring_of_int:(A)ring->int->A) (f:(A)ring) (X:int),
                    (ring_of_int:(A)ring->int->A) (f:(A)ring) (Z:int)) /\
                   (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                   (f:(A)ring)
                   ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                    ((curve25519x_group:(A)ring->((A#A)option)group)
                    (f:(A)ring))
                    ((SOME:A#A->(A#A)option)
                    ((ring_of_num:(A)ring->num->A) (f:(A)ring) (q:num),
                     (y:A)))
                   ((n:num) + 1))
                   ((ring_of_int:(A)ring->int->A) (f:(A)ring) (X':int),
                    (ring_of_int:(A)ring->int->A) (f:(A)ring) (Z':int)))
              ==> (montgomery_xmap:(A)ring->(A#A)option->A) (f:(A)ring)
                  ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                   ((curve25519x_group:(A)ring->((A#A)option)group)
                   (f:(A)ring))
                   ((SOME:A#A->(A#A)option)
                   ((ring_of_num:(A)ring->num->A) (f:(A)ring) (q:num),
                    (y:A)))
                  (n:num)) =
                  (ring_of_num:(A)ring->num->A) (f:(A)ring)
                  (let (X:int),(Z:int) =
                       (FST:(int#int)#int#int->int#int)
                       (P:(int#int)#int#int) in
                   let (x:num) =
                       (num_of_int:int->num)
                       ((X:int) rem (int_of_num:num->int)(p_25519:num))
                   and (z:num) =
                       (num_of_int:int->num)
                       ((Z:int) rem (int_of_num:num->int)(p_25519:num)) in
                   if (z:num) = 0
                   then 0
                   else ((x:num) *
                         (inverse_mod:num->num->num) (p_25519:num)
                         (z:num)) MOD
                        (p_25519:num)) [94] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SPEC_TAC
  ((parse_term "P:(int#int)#(int#int)"),
    (parse_term "P:(int#int)#(int#int)"))),42,41,44,46,93;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),42,41,44,46,48,94;
            (let ((X:int),(Z:int)),(X':int),(Z':int) =
                 (x25519_ladder:num->int#int->(int#int)#int#int)
                 (n:num)
                 ((int_of_num:num->int)(q:num),(int_of_num:num->int)1) in
             (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
             (f:(A)ring)
             ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
              ((curve25519x_group:(A)ring->((A#A)option)group)
              (f:(A)ring))
              ((SOME:A#A->(A#A)option)
              ((ring_of_num:(A)ring->num->A) (f:(A)ring) (q:num),(y:A)))
             (n:num))
             ((ring_of_int:(A)ring->int->A) (f:(A)ring) (X:int),
              (ring_of_int:(A)ring->int->A) (f:(A)ring) (Z:int)) /\
             (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
             (f:(A)ring)
             ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
              ((curve25519x_group:(A)ring->((A#A)option)group)
              (f:(A)ring))
              ((SOME:A#A->(A#A)option)
              ((ring_of_num:(A)ring->num->A) (f:(A)ring) (q:num),(y:A)))
             ((n:num) + 1))
             ((ring_of_int:(A)ring->int->A) (f:(A)ring) (X':int),
              (ring_of_int:(A)ring->int->A) (f:(A)ring) (Z':int)))
            ==> (montgomery_xmap:(A)ring->(A#A)option->A) (f:(A)ring)
                ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                 ((curve25519x_group:(A)ring->((A#A)option)group)
                 (f:(A)ring))
                 ((SOME:A#A->(A#A)option)
                 ((ring_of_num:(A)ring->num->A) (f:(A)ring) (q:num),
                  (y:A)))
                (n:num)) =
                (ring_of_num:(A)ring->num->A) (f:(A)ring)
                (let (X:int),(Z:int) =
                     (FST:(int#int)#int#int->int#int)
                     ((x25519_ladder:num->int#int->(int#int)#int#int)
                      (n:num)
                     ((int_of_num:num->int)(q:num),
                      (int_of_num:num->int)1)) in
                 let (x:num) =
                     (num_of_int:int->num)
                     ((X:int) rem (int_of_num:num->int)(p_25519:num))
                 and (z:num) =
                     (num_of_int:int->num)
                     ((Z:int) rem (int_of_num:num->int)(p_25519:num)) in
                 if (z:num) = 0
                 then 0
                 else ((x:num) *
                       (inverse_mod:num->num->num) (p_25519:num)
                       (z:num)) MOD
                      (p_25519:num)) [95]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "P = x25519_ladder n (&q,&1)")),42,41,44,46,47;
            ((field:(A)ring->bool) (f:(A)ring) /\
             (ring_char:(A)ring->num) (f:(A)ring) = (p_25519:num) /\
             (SOME:A#A->(A#A)option)
             ((ring_of_num:(A)ring->num->A) (f:(A)ring) (q:num),(y:A)) IN
             (group_carrier:((A#A)option)group->(A#A)option->bool)
             ((curve25519x_group:(A)ring->((A#A)option)group)
             (f:(A)ring)) /\
             ~((ring_of_num:(A)ring->num->A) (f:(A)ring) (q:num) =
               (ring_0:(A)ring->A) (f:(A)ring))
             ==> (let ((X:int),(Z:int)),(X':int),(Z':int) =
                      (x25519_ladder:num->int#int->(int#int)#int#int)
                      (n:num)
                      ((int_of_num:num->int)(q:num),
                       (int_of_num:num->int)1) in
                  (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                  (f:(A)ring)
                  ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                   ((curve25519x_group:(A)ring->((A#A)option)group)
                   (f:(A)ring))
                   ((SOME:A#A->(A#A)option)
                   ((ring_of_num:(A)ring->num->A) (f:(A)ring) (q:num),
                    (y:A)))
                  (n:num))
                  ((ring_of_int:(A)ring->int->A) (f:(A)ring) (X:int),
                   (ring_of_int:(A)ring->int->A) (f:(A)ring) (Z:int)) /\
                  (montgomery_xz:(A)ring->(A#A)option->A#A->bool)
                  (f:(A)ring)
                  ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                   ((curve25519x_group:(A)ring->((A#A)option)group)
                   (f:(A)ring))
                   ((SOME:A#A->(A#A)option)
                   ((ring_of_num:(A)ring->num->A) (f:(A)ring) (q:num),
                    (y:A)))
                  ((n:num) + 1))
                  ((ring_of_int:(A)ring->int->A) (f:(A)ring) (X':int),
                   (ring_of_int:(A)ring->int->A) (f:(A)ring) (Z':int))))
            ==> (montgomery_xmap:(A)ring->(A#A)option->A) (f:(A)ring)
                ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
                 ((curve25519x_group:(A)ring->((A#A)option)group)
                 (f:(A)ring))
                 ((SOME:A#A->(A#A)option)
                 ((ring_of_num:(A)ring->num->A) (f:(A)ring) (q:num),
                  (y:A)))
                (n:num)) =
                (ring_of_num:(A)ring->num->A) (f:(A)ring)
                (let (X:int),(Z:int) =
                     (FST:(int#int)#int#int->int#int)
                     ((x25519_ladder:num->int#int->(int#int)#int#int)
                      (n:num)
                     ((int_of_num:num->int)(q:num),
                      (int_of_num:num->int)1)) in
                 let (x:num) =
                     (num_of_int:int->num)
                     ((X:int) rem (int_of_num:num->int)(p_25519:num))
                 and (z:num) =
                     (num_of_int:int->num)
                     ((Z:int) rem (int_of_num:num->int)(p_25519:num)) in
                 if (z:num) = 0
                 then 0
                 else ((x:num) *
                       (inverse_mod:num->num->num) (p_25519:num)
                       (z:num)) MOD
                      (p_25519:num)) [96]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [RING_OF_NUM_EQ_0; DIVIDES_MOD; RING_OF_NUM_0]),42,41,44,46,95;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "f:A ring";
     parse_term "q:num";
     parse_term "y:A";
     parse_term "n:num"] PUREX25519_LADDER)),42,41,44,46,96;
          ~(num_divides:num->num->bool)
           ((ring_char:(A)ring->num) (f:(A)ring))
           (q:num)
          ==> (montgomery_xmap:(A)ring->(A#A)option->A) (f:(A)ring)
              ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
               ((curve25519x_group:(A)ring->((A#A)option)group)
               (f:(A)ring))
               ((SOME:A#A->(A#A)option)
               ((ring_of_num:(A)ring->num->A) (f:(A)ring) (q:num),
                (y:A)))
              (n:num)) =
              (ring_of_num:(A)ring->num->A) (f:(A)ring)
              ((purex25519:num#num->num) ((n:num),(q:num))) [97]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [DIVIDES_MOD; purex25519_def; RING_OF_NUM_0]),42,41,44,45;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [RING_OF_NUM_EQ_0]))),37,42,41,44,97;
        (x:A) = (ring_of_num:(A)ring->num->A) (f:(A)ring) (q:num)
        ==> (montgomery_xmap:(A)ring->(A#A)option->A) (f:(A)ring)
            ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
             ((curve25519x_group:(A)ring->((A#A)option)group)
             (f:(A)ring))
             ((SOME:A#A->(A#A)option) ((x:A),(y:A)))
            (n:num)) =
            (ring_of_num:(A)ring->num->A) (f:(A)ring)
            ((purex25519:num#num->num) ((n:num),(q:num))) [98]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),37,42,41,40,43;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE LAND_CONV [montgomery_xmap]))),37,42,41,40,39,98;
    qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),37,38;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "ring_of_num f q:A = ring_0 f")),11,36;
  !(p1:A) (p2:A).
      (field:(A)ring->bool) (f:(A)ring) /\
      (ring_char:(A)ring->num) (f:(A)ring) = (p_25519:num) /\
      (SOME:A#A->(A#A)option) ((p1:A),(p2:A)) IN
      (group_carrier:((A#A)option)group->(A#A)option->bool)
      ((curve25519x_group:(A)ring->((A#A)option)group) (f:(A)ring)) /\
      (montgomery_xmap:(A)ring->(A#A)option->A) (f:(A)ring)
      ((SOME:A#A->(A#A)option) ((p1:A),(p2:A))) =
      (ring_of_num:(A)ring->num->A) (f:(A)ring) (q:num)
      ==> (montgomery_xmap:(A)ring->(A#A)option->A) (f:(A)ring)
          ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
           ((curve25519x_group:(A)ring->((A#A)option)group)
           (f:(A)ring))
           ((SOME:A#A->(A#A)option) ((p1:A),(p2:A)))
          (n:num)) =
          (ring_of_num:(A)ring->num->A) (f:(A)ring)
          ((purex25519:num#num->num) ((n:num),(q:num))) [99]
    by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "x:A"; parse_term "y:A"]),10;
  ((field:(A)ring->bool) (f:(A)ring) /\
   (ring_char:(A)ring->num) (f:(A)ring) = (p_25519:num) /\
   (NONE:(A#A)option) IN
   (group_carrier:((A#A)option)group->(A#A)option->bool)
   ((curve25519x_group:(A)ring->((A#A)option)group) (f:(A)ring)) /\
   (montgomery_xmap:(A)ring->(A#A)option->A) (f:(A)ring)
   (NONE:(A#A)option) =
   (ring_of_num:(A)ring->num->A) (f:(A)ring) (q:num)
   ==> (montgomery_xmap:(A)ring->(A#A)option->A) (f:(A)ring)
       ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
        ((curve25519x_group:(A)ring->((A#A)option)group) (f:(A)ring))
        (NONE:(A#A)option)
       (n:num)) =
       (ring_of_num:(A)ring->num->A) (f:(A)ring)
       ((purex25519:num#num->num) ((n:num),(q:num)))) /\
  (!(p1:A) (p2:A).
       (field:(A)ring->bool) (f:(A)ring) /\
       (ring_char:(A)ring->num) (f:(A)ring) = (p_25519:num) /\
       (SOME:A#A->(A#A)option) ((p1:A),(p2:A)) IN
       (group_carrier:((A#A)option)group->(A#A)option->bool)
       ((curve25519x_group:(A)ring->((A#A)option)group) (f:(A)ring)) /\
       (montgomery_xmap:(A)ring->(A#A)option->A) (f:(A)ring)
       ((SOME:A#A->(A#A)option) ((p1:A),(p2:A))) =
       (ring_of_num:(A)ring->num->A) (f:(A)ring) (q:num)
       ==> (montgomery_xmap:(A)ring->(A#A)option->A) (f:(A)ring)
           ((group_pow:((A#A)option)group->(A#A)option->num->(A#A)option)
            ((curve25519x_group:(A)ring->((A#A)option)group)
            (f:(A)ring))
            ((SOME:A#A->(A#A)option) ((p1:A),(p2:A)))
           (n:num)) =
           (ring_of_num:(A)ring->num->A) (f:(A)ring)
           ((purex25519:num#num->num) ((n:num),(q:num)))) [100]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),9,99;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_OPTION_THM; FORALL_PAIR_THM]),100;
|miz}));;

let PUREX25519_UNIQUE = Miz3_inline.prove
 (`!n q s. purex25519(n,q) = s <=>
           s < p_25519 /\
           !Q. Q IN group_carrier(curve25519x_group sqintmod_field) /\
               montgomery_xmap sqintmod_field Q =
               ring_of_num sqintmod_field q
               ==> montgomery_xmap sqintmod_field
                     (group_pow (curve25519x_group sqintmod_field) Q n) =
                   ring_of_num sqintmod_field s`,
  ("@binding:EC/x25519.ml:525:4:PUREX25519_UNIQUE:0", {miz|!n q s. (purex25519 (n,q) = s <=>
s < p_25519 /\
(forall Q.
     Q IN group_carrier (curve25519x_group sqintmod_field) /\
     montgomery_xmap sqintmod_field Q = ring_of_num sqintmod_field q
     ==> montgomery_xmap sqintmod_field
         (group_pow (curve25519x_group sqintmod_field) Q n) =
         ring_of_num sqintmod_field s))
proof
  let n q s be num;
  purex25519 (n,q) = s
  ==> s < p_25519 /\
      (forall Q.
           Q IN group_carrier (curve25519x_group sqintmod_field) /\
           montgomery_xmap sqintmod_field Q =
           ring_of_num sqintmod_field q
           ==> montgomery_xmap sqintmod_field
               (group_pow (curve25519x_group sqintmod_field) Q n) =
               ring_of_num sqintmod_field s) [forward]
  proof
    purex25519 (n,q) < p_25519 /\
    (forall Q.
         Q IN group_carrier (curve25519x_group sqintmod_field) /\
         montgomery_xmap sqintmod_field Q = ring_of_num sqintmod_field q
         ==> montgomery_xmap sqintmod_field
             (group_pow (curve25519x_group sqintmod_field) Q n) =
             ring_of_num sqintmod_field (purex25519 (n,q))) [sufficient] by (REWRITE_TAC [PUREX25519_BOUND] THEN SIMP_TAC [PUREX25519; FIELD_SQINTMOD_FIELD; RING_CHAR_SQINTMOD_FIELD]);
  qed by DISCH_THEN ((o) SUBST1_TAC SYM), sufficient;
  now [backward]
    assume s < p_25519 /\
    (forall Q.
         Q IN group_carrier (curve25519x_group sqintmod_field) /\
         montgomery_xmap sqintmod_field Q = ring_of_num sqintmod_field q
         ==> montgomery_xmap sqintmod_field
             (group_pow (curve25519x_group sqintmod_field) Q n) =
             ring_of_num sqintmod_field s) [hyp];
    s < p_25519 [part] by MESON_TAC, hyp;
    forall Q.
        Q IN group_carrier (curve25519x_group sqintmod_field) /\
        montgomery_xmap sqintmod_field Q = ring_of_num sqintmod_field q
        ==> montgomery_xmap sqintmod_field
            (group_pow (curve25519x_group sqintmod_field) Q n) =
            ring_of_num sqintmod_field s [part2] by MESON_TAC, hyp;
    thus purex25519 (n,q) = s
    proof
      ring_of_num sqintmod_field s =
      ring_of_num sqintmod_field (purex25519 (n,q)) [first]
      proof
        exists Q.
            Q IN group_carrier (curve25519x_group sqintmod_field) /\
            montgomery_xmap sqintmod_field Q = ring_of_num sqintmod_field q [first2]
        proof
          montgomery_xmap sqintmod_field NONE = ring_of_num sqintmod_field q \/
          (exists a.
               montgomery_curve
               (sqintmod_field,
                ring_of_num sqintmod_field A_25519,
                ring_of_num sqintmod_field 1)
               (SOME a) /\
               montgomery_xmap sqintmod_field (SOME a) =
               ring_of_num sqintmod_field q) [sufficient5]
          proof
            cases;
            suppose ring_of_num sqintmod_field q = ring_0 sqintmod_field [case_hyp];
            qed by ASM_REWRITE_TAC [montgomery_xmap], case_hyp;
            suppose ~(ring_of_num sqintmod_field q = ring_0 sqintmod_field) [case_hyp2];
              exists p1 p2.
                  (p1 IN ring_carrier sqintmod_field /\
                   p2 IN ring_carrier sqintmod_field /\
                   ring_mul sqintmod_field (ring_of_num sqintmod_field 1)
                   (ring_pow sqintmod_field p2 2) =
                   ring_add sqintmod_field (ring_pow sqintmod_field p1 3)
                   (ring_add sqintmod_field
                    (ring_mul sqintmod_field (ring_of_num sqintmod_field A_25519)
                    (ring_pow sqintmod_field p1 2))
                   p1)) /\
                  montgomery_xmap sqintmod_field (SOME (p1,p2)) =
                  ring_of_num sqintmod_field q [sufficient8]
              proof
                take ring_of_num sqintmod_field q;
                exists p2.
                    p2 IN ring_carrier sqintmod_field /\
                    ring_pow sqintmod_field p2 2 =
                    ring_of_int sqintmod_field (&q pow 3 + &A_25519 * &q pow 2 + &q) [sufficient13] by REWRITE_TAC [INT_OF_NUM_CLAUSES; RING_OF_INT_OF_NUM; SQUARE_ROOTS_SQINTMOD_FIELD];
                exists p2.
                    p2 IN ring_carrier sqintmod_field /\
                    ring_pow sqintmod_field p2 2 =
                    ring_add sqintmod_field
                    (ring_pow sqintmod_field (ring_of_int sqintmod_field (&q)) 3)
                    (ring_add sqintmod_field
                     (ring_mul sqintmod_field (ring_of_int sqintmod_field (&A_25519))
                     (ring_pow sqintmod_field (ring_of_int sqintmod_field (&q)) 2))
                    (ring_of_int sqintmod_field (&q))) [sufficient12] by REWRITE_TAC [RING_OF_INT_CLAUSES], sufficient13;
                exists p2.
                    ~(p2 IN ring_carrier sqintmod_field
                      ==> ~(ring_pow sqintmod_field p2 2 =
                            ring_add sqintmod_field
                            (ring_pow sqintmod_field (ring_of_num sqintmod_field q) 3)
                            (ring_add sqintmod_field
                             (ring_mul sqintmod_field
                              (ring_of_num sqintmod_field A_25519)
                             (ring_pow sqintmod_field (ring_of_num sqintmod_field q) 2))
                            (ring_of_num sqintmod_field q)))) [sufficient11] by REWRITE_TAC [NOT_IMP; GSYM RING_OF_INT_OF_NUM], sufficient12;
                exists p2.
                    ~(p2 IN ring_carrier sqintmod_field
                      ==> ~(ring_mul sqintmod_field (ring_of_num sqintmod_field 1)
                            (ring_pow sqintmod_field p2 2) =
                            ring_add sqintmod_field
                            (ring_pow sqintmod_field (ring_of_num sqintmod_field q) 3)
                            (ring_add sqintmod_field
                             (ring_mul sqintmod_field
                              (ring_of_num sqintmod_field A_25519)
                             (ring_pow sqintmod_field (ring_of_num sqintmod_field q) 2))
                            (ring_of_num sqintmod_field q)))) [sufficient10] by SIMP_TAC [RING_OF_NUM_1; RING_MUL_LID; RING_POW], part, part2, case_hyp2, sufficient11;
                exists p2.
                    p2 IN ring_carrier sqintmod_field /\
                    ring_mul sqintmod_field (ring_of_num sqintmod_field 1)
                    (ring_pow sqintmod_field p2 2) =
                    ring_add sqintmod_field
                    (ring_pow sqintmod_field (ring_of_num sqintmod_field q) 3)
                    (ring_add sqintmod_field
                     (ring_mul sqintmod_field (ring_of_num sqintmod_field A_25519)
                     (ring_pow sqintmod_field (ring_of_num sqintmod_field q) 2))
                    (ring_of_num sqintmod_field q)) [sufficient9] by ONCE_REWRITE_TAC [TAUT `p /\ q <=> ~(p ==> ~q)`], sufficient10;
              qed by ASM_REWRITE_TAC [montgomery_xmap; RING_OF_NUM], part, part2, case_hyp2, sufficient9;
              exists p1 p2.
                  montgomery_curve
                  (sqintmod_field,
                   ring_of_num sqintmod_field A_25519,
                   ring_of_num sqintmod_field 1)
                  (SOME (p1,p2)) /\
                  montgomery_xmap sqintmod_field (SOME (p1,p2)) =
                  ring_of_num sqintmod_field q [sufficient7] by REWRITE_TAC [montgomery_curve], sufficient8;
              exists a.
                  montgomery_curve
                  (sqintmod_field,
                   ring_of_num sqintmod_field A_25519,
                   ring_of_num sqintmod_field 1)
                  (SOME a) /\
                  montgomery_xmap sqintmod_field (SOME a) =
                  ring_of_num sqintmod_field q [sufficient6] by ONCE_REWRITE_TAC [EXISTS_PAIR_THM], sufficient7;
            qed by ASM_REWRITE_TAC [montgomery_xmap], part, part2, case_hyp2, sufficient6;
          end;
          montgomery_curve (curve25519x sqintmod_field) NONE /\
          montgomery_xmap sqintmod_field NONE = ring_of_num sqintmod_field q \/
          (exists a.
               montgomery_curve (curve25519x sqintmod_field) (SOME a) /\
               montgomery_xmap sqintmod_field (SOME a) =
               ring_of_num sqintmod_field q) [sufficient4] by REWRITE_TAC [montgomery_curve; curve25519x], sufficient5;
          exists Q.
              montgomery_curve (curve25519x sqintmod_field) Q /\
              montgomery_xmap sqintmod_field Q = ring_of_num sqintmod_field q [sufficient3] by REWRITE_TAC [EXISTS_OPTION_THM], sufficient4;
          exists Q.
              Q IN montgomery_curve (curve25519x sqintmod_field) /\
              montgomery_xmap sqintmod_field Q = ring_of_num sqintmod_field q [sufficient2] by REWRITE_TAC [IN], sufficient3;
        qed by ASM_SIMP_TAC
          [FIELD_SQINTMOD_FIELD; RING_CHAR_SQINTMOD_FIELD; CURVE25519X_GROUP], part, part2, sufficient2;
        now [second]
          let Q be ((int#int)#int#int)option;
          assume Q IN group_carrier (curve25519x_group sqintmod_field) [hyp2];
          assume montgomery_xmap sqintmod_field Q = ring_of_num sqintmod_field q [hyp3];
          thus ring_of_num sqintmod_field s =
          ring_of_num sqintmod_field (purex25519 (n,q))
          proof
            Q IN group_carrier (curve25519x_group sqintmod_field) /\
            montgomery_xmap sqintmod_field Q = ring_of_num sqintmod_field q
            ==> montgomery_xmap sqintmod_field
                (group_pow (curve25519x_group sqintmod_field) Q n) =
                ring_of_num sqintmod_field s [fact] by SPEC `Q:((int#int)#(int#int))option`, part2;
            (field sqintmod_field /\
             ring_char sqintmod_field = p_25519 /\
             Q IN group_carrier (curve25519x_group sqintmod_field) /\
             montgomery_xmap sqintmod_field Q = ring_of_num sqintmod_field q
             ==> montgomery_xmap sqintmod_field
                 (group_pow (curve25519x_group sqintmod_field) Q n) =
                 ring_of_num sqintmod_field (purex25519 (n,q)))
            ==> (Q IN group_carrier (curve25519x_group sqintmod_field) /\
                 montgomery_xmap sqintmod_field Q = ring_of_num sqintmod_field q
                 ==> montgomery_xmap sqintmod_field
                     (group_pow (curve25519x_group sqintmod_field) Q n) =
                     ring_of_num sqintmod_field s)
            ==> ring_of_num sqintmod_field s =
                ring_of_num sqintmod_field (purex25519 (n,q)) [sufficient15] by ASM_SIMP_TAC [FIELD_SQINTMOD_FIELD; RING_CHAR_SQINTMOD_FIELD], hyp2, hyp3;
            (Q IN group_carrier (curve25519x_group sqintmod_field) /\
             montgomery_xmap sqintmod_field Q = ring_of_num sqintmod_field q
             ==> montgomery_xmap sqintmod_field
                 (group_pow (curve25519x_group sqintmod_field) Q n) =
                 ring_of_num sqintmod_field s)
            ==> ring_of_num sqintmod_field s =
                ring_of_num sqintmod_field (purex25519 (n,q)) [sufficient14] by MP_TAC
              (ISPECL
                 [`sqintmod_field`;
                 `n:num`;
                 `q:num`;
                 `Q:((int#int)#(int#int))option`] PUREX25519), part, hyp2, hyp3, sufficient15;
          qed by MATCH_MP_TAC, sufficient14, fact;
        end;
      qed by SUBGOAL_THEN
        `?Q. Q IN group_carrier (curve25519x_group sqintmod_field) /\
              montgomery_xmap sqintmod_field Q = ring_of_num sqintmod_field q`
        STRIP_ASSUME_TAC, part, part2, first2, second;
      ring_of_num sqintmod_field s =
      ring_of_num sqintmod_field (purex25519 (n,q))
      ==> purex25519 (n,q) = s [second2] by ASM_SIMP_TAC
        [RING_OF_NUM_EQ; PUREX25519_BOUND; MOD_LT; CONG; RING_CHAR_SQINTMOD_FIELD], part;
    qed by SUBGOAL_THEN
      `ring_of_num sqintmod_field s =
        ring_of_num sqintmod_field (purex25519(n,q))`
      MP_TAC, part, part2, first, second2;
  end;
qed by EQ_TAC, forward, backward;
|miz}));;

let purex25519 = Miz3_inline.prove
 (`!n q. purex25519(n,q) =
         @s. s < p_25519 /\
             !Q. Q IN group_carrier(curve25519x_group sqintmod_field) /\
                 montgomery_xmap sqintmod_field Q =
                 ring_of_num sqintmod_field q
                 ==> montgomery_xmap sqintmod_field
                       (group_pow (curve25519x_group sqintmod_field) Q n) =
                     ring_of_num sqintmod_field s`,
  ("@binding:EC/x25519.ml:570:4:purex25519:0", {miz|!n q. (purex25519 (n,q) =
(@s.
     s < p_25519 /\
     (forall Q.
          Q IN group_carrier (curve25519x_group sqintmod_field) /\
          montgomery_xmap sqintmod_field Q =
          ring_of_num sqintmod_field q
          ==> montgomery_xmap sqintmod_field
              (group_pow (curve25519x_group sqintmod_field) Q n) =
              ring_of_num sqintmod_field s)))
proof
  let n q be num;
  forall y.
      (\s.
           s < p_25519 /\
           (forall Q.
                Q IN group_carrier (curve25519x_group sqintmod_field) /\
                montgomery_xmap sqintmod_field Q =
                ring_of_num sqintmod_field q
                ==> montgomery_xmap sqintmod_field
                    (group_pow (curve25519x_group sqintmod_field) Q n) =
                    ring_of_num sqintmod_field s))
      y <=>
      y = purex25519 (n,q) [sufficient2] by (REWRITE_TAC [GSYM PUREX25519_UNIQUE] THEN MESON_TAC []);
  (@s.
       s < p_25519 /\
       (forall Q.
            Q IN group_carrier (curve25519x_group sqintmod_field) /\
            montgomery_xmap sqintmod_field Q =
            ring_of_num sqintmod_field q
            ==> montgomery_xmap sqintmod_field
                (group_pow (curve25519x_group sqintmod_field) Q n) =
                ring_of_num sqintmod_field s)) =
  purex25519 (n,q) [sufficient] by MATCH_MP_TAC SELECT_UNIQUE, sufficient2;
qed by CONV_TAC SYM_CONV, sufficient;
|miz}));;

let PUREX25519_MOD = Miz3_inline.prove
 (`!n q. purex25519(n,q MOD p_25519) = purex25519(n,q)`,
  ("@binding:EC/x25519.ml:583:4:PUREX25519_MOD:0", {miz|forall n q. purex25519 (n,q MOD p_25519) = purex25519 (n,q) by REWRITE_TAC [purex25519; GSYM RING_CHAR_SQINTMOD_FIELD; RING_OF_NUM_MOD];
|miz}));;

let PUREX25519_UNIQUE_IMP = Miz3_inline.prove
 (`!n q s. s < p_25519 /\
           (!(f:(int#int)ring) Q.
                field f /\ ring_char f = p_25519 /\
                Q IN group_carrier(curve25519x_group f) /\
                montgomery_xmap f Q = ring_of_num f q
                ==> montgomery_xmap f (group_pow (curve25519x_group f) Q n) =
                    ring_of_num f s)
           ==> purex25519(n,q) = s`,
  ("@binding:EC/x25519.ml:587:4:PUREX25519_UNIQUE_IMP:0", {miz|!n q s. (((((==>) :bool->bool->bool)
  ((((/\) :bool->bool->bool)
    ((((<) :num->num->bool) (s :num)) (p_25519 :num)))
   (((!) :((int#int)ring->bool)->bool)
    (\(f :(int#int)ring).
     (((!) :(((int#int)#int#int)option->bool)->bool)
      (\(Q :((int#int)#int#int)option).
       ((((==>) :bool->bool->bool)
         ((((/\) :bool->bool->bool)
           ((field :(int#int)ring->bool) (f :(int#int)ring)))
          ((((/\) :bool->bool->bool)
            ((((=) :num->num->bool)
              ((ring_char :(int#int)ring->num) (f :(int#int)ring)))
             (p_25519 :num)))
           ((((/\) :bool->bool->bool)
             ((((IN) :((int#int)#int#int)option->(((int#int)#int#int)option->bool)->bool)
               (Q :((int#int)#int#int)option))
              ((group_carrier :(((int#int)#int#int)option)group->((int#int)#int#int)option->bool)
               ((curve25519x_group :(int#int)ring->(((int#int)#int#int)option)group)
                (f :(int#int)ring)))))
            ((((=) :int#int->int#int->bool)
              (((montgomery_xmap :(int#int)ring->((int#int)#int#int)option->int#int)
                (f :(int#int)ring)) (Q :((int#int)#int#int)option)))
             (((ring_of_num :(int#int)ring->num->int#int)
               (f :(int#int)ring)) (q :num)))))))
        ((((=) :int#int->int#int->bool)
          (((montgomery_xmap :(int#int)ring->((int#int)#int#int)option->int#int)
            (f :(int#int)ring))
           ((((group_pow :(((int#int)#int#int)option)group->((int#int)#int#int)option->num->((int#int)#int#int)option)
              ((curve25519x_group :(int#int)ring->(((int#int)#int#int)option)group)
               (f :(int#int)ring))) (Q :((int#int)#int#int)option))
            (n :num))))
         (((ring_of_num :(int#int)ring->num->int#int)
           (f :(int#int)ring)) (s :num))))))))))
 ((((=) :num->num->bool)
   ((purex25519 :num#num->num)
    ((((,) :num->num->num#num) (n :num)) (q :num)))) (s :num))))
proof
  let n q s be num;
  assume s < p_25519 /\
  (forall f Q.
       (field :(int#int)ring->bool) f /\
       ring_char f = p_25519 /\
       Q IN group_carrier (curve25519x_group f) /\
       montgomery_xmap f Q = ring_of_num f q
       ==> montgomery_xmap f (group_pow (curve25519x_group f) Q n) =
           ring_of_num f s) [hyp];
  s < p_25519 [part] by MESON_TAC, hyp;
  forall f Q.
      (field :(int#int)ring->bool) f /\
      ring_char f = p_25519 /\
      Q IN group_carrier (curve25519x_group f) /\
      montgomery_xmap f Q = ring_of_num f q
      ==> montgomery_xmap f (group_pow (curve25519x_group f) Q n) =
          ring_of_num f s [part2] by MESON_TAC, hyp;
  forall Q.
      Q IN group_carrier (curve25519x_group sqintmod_field) /\
      montgomery_xmap sqintmod_field Q = ring_of_num sqintmod_field q
      ==> montgomery_xmap sqintmod_field
          (group_pow (curve25519x_group sqintmod_field) Q n) =
          ring_of_num sqintmod_field s [sufficient]
  proof
    let Q be ((int#int)#int#int)option;
    assume Q IN group_carrier (curve25519x_group sqintmod_field) /\
    montgomery_xmap sqintmod_field Q = ring_of_num sqintmod_field q [hyp2];
    Q IN group_carrier (curve25519x_group sqintmod_field) [part3] by MESON_TAC, hyp2;
    montgomery_xmap sqintmod_field Q = ring_of_num sqintmod_field q [part4] by MESON_TAC, hyp2;
    field sqintmod_field /\
    ring_char sqintmod_field = p_25519 /\
    Q IN group_carrier (curve25519x_group sqintmod_field) /\
    montgomery_xmap sqintmod_field Q = ring_of_num sqintmod_field q [sufficient2] by ASM_REWRITE_TAC [FIELD_SQINTMOD_FIELD; RING_CHAR_SQINTMOD_FIELD], part3, part4;
  qed by FIRST_X_ASSUM MATCH_MP_TAC, part, part2, part3, part4, sufficient2;
qed by ASM_REWRITE_TAC [PUREX25519_UNIQUE], part, part2, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The final version "rfcx25519" includes the prenormalization of n and q    *)
(* as in https://www.rfc-editor.org/rfc/rfc7748. Note that this includes     *)
(* an explicit masking of q to 255 bits *before* reduction modulo p_25519,   *)
(* so in that respect is slightly different from Bernstein's original paper  *)
(* which just reduces any q < 2^256 modulo p_25519.                          *)
(* ------------------------------------------------------------------------- *)

let rfcx25519 = define
 `rfcx25519(n,q) =
    purex25519(2 EXP 254 + (n MOD 2 EXP 254 - n MOD 8),
               q MOD 2 EXP 255)`;;

let RFCX25519_PUREX25519 = Miz3_inline.prove
 (`!n q. n IN {2 EXP 254 + 8 * i | i < 2 EXP 251} /\ q < 2 EXP 255
         ==> rfcx25519(n,q) = purex25519(n,q)`,
  ("@binding:EC/x25519.ml:613:4:RFCX25519_PUREX25519:0", {miz|!n q. (n IN {2 EXP 254 + 8 * i | i < 2 EXP 251} /\ q < 2 EXP 255
==> rfcx25519 (n,q) = purex25519 (n,q))
proof
  forall i.
      i < 2 EXP 251
      ==> (forall q.
               q < 2 EXP 255
               ==> rfcx25519 (2 EXP 254 + 8 * i,q) =
                   purex25519 (2 EXP 254 + 8 * i,q)) [sufficient]
  proof
    let i be num;
    assume i < 2 EXP 251 [hyp];
    let q be num;
    assume q < 2 EXP 255 [hyp2];
    2 EXP 254 +
    (2 EXP 254 + 8 * i) MOD 2 EXP 254 - (2 EXP 254 + 8 * i) MOD 8 =
    2 EXP 254 + 8 * i [first]
    proof
      8 * i <
      28948022309329048855892746252171976963317496166410141009864396001978282409984 [sufficient9] by ASM_ARITH_TAC, hyp;
      (8 * i) MOD
      28948022309329048855892746252171976963317496166410141009864396001978282409984 =
      8 * i [sufficient8] by MATCH_MP_TAC MOD_LT, sufficient9;
      28948022309329048855892746252171976963317496166410141009864396001978282409984 +
      (8 * i) MOD
      28948022309329048855892746252171976963317496166410141009864396001978282409984 =
      28948022309329048855892746252171976963317496166410141009864396001978282409984 +
      8 * i [sufficient7] by AP_TERM_TAC, sufficient8;
      28948022309329048855892746252171976963317496166410141009864396001978282409984 +
      (8 * i) MOD
      28948022309329048855892746252171976963317496166410141009864396001978282409984 -
      0 =
      28948022309329048855892746252171976963317496166410141009864396001978282409984 +
      8 * i [sufficient6] by REWRITE_TAC [SUB_0], sufficient7;
      2 EXP 254 + (8 * i) MOD 2 EXP 254 - (1 * 2 EXP 254) MOD 8 =
      1 * 2 EXP 254 + 8 * i [sufficient5] by CONV_TAC NUM_REDUCE_CONV, hyp, hyp2, sufficient6;
      2 EXP 254 +
      (1 * 2 EXP 254 + 8 * i) MOD 2 EXP 254 - (1 * 2 EXP 254 + 8 * i) MOD 8 =
      1 * 2 EXP 254 + 8 * i [sufficient4] by REWRITE_TAC [MOD_MULT_ADD], sufficient5;
    qed by ONCE_REWRITE_TAC [ARITH_RULE `a + 8 * i = 1 * a + 8 * i`], sufficient4;
    q MOD 2 EXP 255 = q [second] by ASM_SIMP_TAC [MOD_LT], hyp2;
    2 EXP 254 +
    (2 EXP 254 + 8 * i) MOD 2 EXP 254 - (2 EXP 254 + 8 * i) MOD 8,
    q MOD 2 EXP 255 =
    2 EXP 254 + 8 * i,q [sufficient3] by BINOP_TAC, hyp, hyp2, first, second;
    purex25519
    (2 EXP 254 +
     (2 EXP 254 + 8 * i) MOD 2 EXP 254 - (2 EXP 254 + 8 * i) MOD 8,
     q MOD 2 EXP 255) =
    purex25519 (2 EXP 254 + 8 * i,q) [sufficient2] by AP_TERM_TAC, sufficient3;
  qed by REWRITE_TAC [rfcx25519], sufficient2;
qed by REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The overall function is never zero on the standard basepoint X = 9.       *)
(* ------------------------------------------------------------------------- *)

let RFCX25519_BASE_NONZERO = Miz3_inline.prove
 (`!n. ~(rfcx25519(n,9) = 0)`,
  ("@binding:EC/x25519.ml:628:4:RFCX25519_BASE_NONZERO:0", {miz|forall n. ~(rfcx25519 (n,9) = 0)
proof
  let n be num;
  n MOD 8 = n MOD 2 EXP 254 MOD 2 EXP 3 [first] by (REWRITE_TAC [MOD_MOD_EXP_MIN] THEN ARITH_TAC);
  ~(purex25519
    (2 EXP 254 + n MOD 2 EXP 254 - n MOD 2 EXP 254 MOD 2 EXP 3,
     9 MOD 2 EXP 255) =
    0) [second]
  proof
    forall n.
        n < 2 EXP 254
        ==> ~(purex25519 (2 EXP 254 + n - n MOD 2 EXP 3,9 MOD 2 EXP 255) =
              0) [sufficient3]
    proof
      let n be num;
      assume n < 2 EXP 254 [hyp];
      ~(purex25519 (8 * (2 EXP 251 + n DIV 8),9 MOD 2 EXP 255) = 0) [sufficient4]
      proof
        set m = 8 * (2 EXP 251 + n DIV 8) [definition];
        8 * (2 EXP 251 + n DIV 8) = m [fold] by SYM, definition;
        now [sufficient6]
          assume purex25519 (m,9) = 0 [hyp2];
          thus false
          proof
            group_pow curve25519_group C_25519 (m * 2) = group_id curve25519_group [first2]
            proof
              montgomery_xmap (integer_mod_ring p_25519) C_25519 =
              ring_of_num (integer_mod_ring p_25519) 9 [first3]
              proof
                &9 = &9 rem &p_25519 [sufficient14] by (REWRITE_TAC [p_25519] THEN CONV_TAC INT_REDUCE_CONV), hyp, fold, hyp2;
              qed by REWRITE_TAC [montgomery_xmap; C_25519; INTEGER_MOD_RING_CLAUSES], sufficient14;
              montgomery_xmap (integer_mod_ring p_25519)
              (group_pow curve25519_group C_25519 m) =
              ring_0 (integer_mod_ring p_25519)
              ==> (~(p_25519 = 2) /\
                   &A_25519 IN ring_carrier (integer_mod_ring p_25519) /\
                   &1 IN ring_carrier (integer_mod_ring p_25519) /\
                   montgomery_nonsingular (integer_mod_ring p_25519,&A_25519,&1) /\
                   group_pow curve25519_group C_25519 m IN
                   group_carrier
                   (montgomery_group (integer_mod_ring p_25519,&A_25519,&1))
                   ==> (montgomery_xmap (integer_mod_ring p_25519)
                        (group_pow curve25519_group C_25519 m) =
                        ring_0 (integer_mod_ring p_25519) <=>
                        group_pow curve25519_group C_25519 m = NONE \/
                        group_pow curve25519_group C_25519 m =
                        SOME
                        (ring_0 (integer_mod_ring p_25519),
                         ring_0 (integer_mod_ring p_25519))))
              ==> group_pow curve25519_group (group_pow curve25519_group C_25519 m) 2 =
                  group_id curve25519_group [second2]
              proof
                now [first4]
                  assume group_pow curve25519_group C_25519 m = NONE [hyp3];
                  thus group_pow curve25519_group (group_pow curve25519_group C_25519 m) 2 =
                  group_id curve25519_group
                  proof
                    group_pow curve25519_group NONE 2 = NONE [sufficient21] by (CONV_TAC (LAND_CONV ECGROUP_POW_CONV) THEN REWRITE_TAC []), hyp, fold, hyp2, hyp3;
                  qed by ASM_REWRITE_TAC [CURVE25519_GROUP], hyp, fold, hyp2, hyp3, sufficient21;
                end;
                now [second3]
                  assume group_pow curve25519_group C_25519 m = SOME (&0,&0) [hyp4];
                  thus group_pow curve25519_group (group_pow curve25519_group C_25519 m) 2 =
                  group_id curve25519_group
                  proof
                    group_pow curve25519_group (SOME (&0,&0)) 2 = NONE [sufficient22] by (CONV_TAC (LAND_CONV ECGROUP_POW_CONV) THEN REWRITE_TAC []), hyp, fold, hyp2, hyp4;
                  qed by ASM_REWRITE_TAC [CURVE25519_GROUP], hyp, fold, hyp2, hyp4, sufficient22;
                end;
                group_pow curve25519_group C_25519 m = NONE \/
                group_pow curve25519_group C_25519 m = SOME (&0,&0)
                ==> group_pow curve25519_group (group_pow curve25519_group C_25519 m) 2 =
                    group_id curve25519_group [sufficient20] by STRIP_TAC, hyp, fold, hyp2, first4, second3;
                (~((&57896044618658097711785492504343953926634992332820282019728792003956564819949 :int) =
                   &2) /\
                 ((&57896044618658097711785492504343953926634992332820282019728792003956564819949 :int) =
                  (&0 :int) \/
                  (&0 :int) <= &486662 /\
                  &486662 <
                  (&57896044618658097711785492504343953926634992332820282019728792003956564819949 :int)) /\
                 ((&57896044618658097711785492504343953926634992332820282019728792003956564819949 :int) =
                  (&0 :int) \/
                  (&0 :int) <= &1 /\
                  &1 <
                  (&57896044618658097711785492504343953926634992332820282019728792003956564819949 :int))
                 ==> group_pow curve25519_group C_25519 m = NONE \/
                     group_pow curve25519_group C_25519 m = SOME ((&0 :int),(&0 :int)))
                ==> group_pow curve25519_group (group_pow curve25519_group C_25519 m) 2 =
                    group_id curve25519_group [sufficient19] by CONV_TAC INT_REDUCE_CONV, hyp, fold, hyp2, sufficient20;
                (~(57896044618658097711785492504343953926634992332820282019728792003956564819949 =
                   2) /\
                 ((&57896044618658097711785492504343953926634992332820282019728792003956564819949 :int) =
                  (&0 :int) \/
                  (&0 :int) <= &486662 /\
                  &486662 <
                  (&57896044618658097711785492504343953926634992332820282019728792003956564819949 :int)) /\
                 ((&57896044618658097711785492504343953926634992332820282019728792003956564819949 :int) =
                  (&0 :int) \/
                  (&0 :int) <= &1 /\
                  &1 <
                  (&57896044618658097711785492504343953926634992332820282019728792003956564819949 :int))
                 ==> group_pow curve25519_group C_25519 m = NONE \/
                     group_pow curve25519_group C_25519 m = SOME ((&0 :int),(&0 :int)))
                ==> group_pow curve25519_group (group_pow curve25519_group C_25519 m) 2 =
                    group_id curve25519_group [sufficient18] by REWRITE_TAC [GSYM INT_OF_NUM_CLAUSES], sufficient19;
                (~(p_25519 = 2) /\
                 &A_25519 IN ring_carrier (integer_mod_ring p_25519) /\
                 &1 IN ring_carrier (integer_mod_ring p_25519)
                 ==> group_pow curve25519_group C_25519 m = NONE \/
                     group_pow curve25519_group C_25519 m =
                     SOME
                     (ring_0 (integer_mod_ring p_25519),
                      ring_0 (integer_mod_ring p_25519)))
                ==> group_pow curve25519_group (group_pow curve25519_group C_25519 m) 2 =
                    group_id curve25519_group [sufficient17] by REWRITE_TAC
                  [p_25519; A_25519; INTEGER_MOD_RING_CLAUSES; IN_INTEGER_MOD_RING_CARRIER], sufficient18;
                (~(p_25519 = 2) /\
                 &A_25519 IN ring_carrier (integer_mod_ring p_25519) /\
                 &1 IN ring_carrier (integer_mod_ring p_25519) /\
                 montgomery_nonsingular (integer_mod_ring p_25519,&A_25519,&1)
                 ==> group_pow curve25519_group C_25519 m = NONE \/
                     group_pow curve25519_group C_25519 m =
                     SOME
                     (ring_0 (integer_mod_ring p_25519),
                      ring_0 (integer_mod_ring p_25519)))
                ==> group_pow curve25519_group (group_pow curve25519_group C_25519 m) 2 =
                    group_id curve25519_group [sufficient16] by REWRITE_TAC [MONTGOMERY_NONSINGULAR_CURVE25519; GSYM curve25519], sufficient17;
                (~(p_25519 = 2) /\
                 &A_25519 IN ring_carrier (integer_mod_ring p_25519) /\
                 &1 IN ring_carrier (integer_mod_ring p_25519) /\
                 montgomery_nonsingular (integer_mod_ring p_25519,&A_25519,&1) /\
                 group_pow curve25519_group C_25519 m IN
                 group_carrier
                 (montgomery_group (integer_mod_ring p_25519,&A_25519,&1))
                 ==> (ring_0 (integer_mod_ring p_25519) =
                      ring_0 (integer_mod_ring p_25519) <=>
                      group_pow curve25519_group C_25519 m = NONE \/
                      group_pow curve25519_group C_25519 m =
                      SOME
                      (ring_0 (integer_mod_ring p_25519),
                       ring_0 (integer_mod_ring p_25519))))
                ==> group_pow curve25519_group (group_pow curve25519_group C_25519 m) 2 =
                    group_id curve25519_group [sufficient15] by SIMP_TAC
                  [GSYM curve25519_group; GROUP_POW; GENERATOR_IN_GROUP_CARRIER_CURVE25519], hyp, fold, hyp2, sufficient16;
              qed by DISCH_THEN SUBST1_TAC, hyp, fold, hyp2, sufficient15;
              (montgomery_xmap (integer_mod_ring p_25519) C_25519 =
               ring_of_num (integer_mod_ring p_25519) 9
               ==> montgomery_xmap (integer_mod_ring p_25519)
                   (group_pow curve25519_group C_25519 m) =
                   ring_0 (integer_mod_ring p_25519))
              ==> (~(p_25519 = 2) /\
                   &A_25519 IN ring_carrier (integer_mod_ring p_25519) /\
                   &1 IN ring_carrier (integer_mod_ring p_25519) /\
                   montgomery_nonsingular (integer_mod_ring p_25519,&A_25519,&1) /\
                   group_pow curve25519_group C_25519 m IN
                   group_carrier
                   (montgomery_group (integer_mod_ring p_25519,&A_25519,&1))
                   ==> (montgomery_xmap (integer_mod_ring p_25519)
                        (group_pow curve25519_group C_25519 m) =
                        ring_0 (integer_mod_ring p_25519) <=>
                        group_pow curve25519_group C_25519 m = NONE \/
                        group_pow curve25519_group C_25519 m =
                        SOME
                        (ring_0 (integer_mod_ring p_25519),
                         ring_0 (integer_mod_ring p_25519))))
              ==> group_pow curve25519_group (group_pow curve25519_group C_25519 m) 2 =
                  group_id curve25519_group [sufficient13] by ANTS_TAC, hyp, fold, hyp2, first3, second2;
              (ring_char (integer_mod_ring p_25519) = p_25519 /\
               montgomery_xmap (integer_mod_ring p_25519) C_25519 =
               ring_of_num (integer_mod_ring p_25519) 9
               ==> montgomery_xmap (integer_mod_ring p_25519)
                   (group_pow curve25519_group C_25519 m) =
                   ring_of_num (integer_mod_ring p_25519) (purex25519 (m,9)))
              ==> (~(ring_char (integer_mod_ring p_25519) = 2) /\
                   &A_25519 IN ring_carrier (integer_mod_ring p_25519) /\
                   &1 IN ring_carrier (integer_mod_ring p_25519) /\
                   montgomery_nonsingular (integer_mod_ring p_25519,&A_25519,&1) /\
                   group_pow curve25519_group C_25519 m IN
                   group_carrier
                   (montgomery_group (integer_mod_ring p_25519,&A_25519,&1))
                   ==> (montgomery_xmap (integer_mod_ring p_25519)
                        (group_pow curve25519_group C_25519 m) =
                        ring_0 (integer_mod_ring p_25519) <=>
                        group_pow curve25519_group C_25519 m = NONE \/
                        group_pow curve25519_group C_25519 m =
                        SOME
                        (ring_0 (integer_mod_ring p_25519),
                         ring_0 (integer_mod_ring p_25519))))
              ==> group_pow curve25519_group (group_pow curve25519_group C_25519 m) 2 =
                  group_id curve25519_group [sufficient12] by ASM_REWRITE_TAC [INTEGER_MOD_RING_CHAR; RING_OF_NUM_0], hyp, fold, hyp2, sufficient13;
              (field (integer_mod_ring p_25519) /\
               ring_char (integer_mod_ring p_25519) = p_25519 /\
               montgomery_xmap (integer_mod_ring p_25519) C_25519 =
               ring_of_num (integer_mod_ring p_25519) 9
               ==> montgomery_xmap (integer_mod_ring p_25519)
                   (group_pow curve25519_group C_25519 m) =
                   ring_of_num (integer_mod_ring p_25519) (purex25519 (m,9)))
              ==> (field (integer_mod_ring p_25519) /\
                   ~(ring_char (integer_mod_ring p_25519) = 2) /\
                   &A_25519 IN ring_carrier (integer_mod_ring p_25519) /\
                   &1 IN ring_carrier (integer_mod_ring p_25519) /\
                   montgomery_nonsingular (integer_mod_ring p_25519,&A_25519,&1) /\
                   group_pow curve25519_group C_25519 m IN
                   group_carrier
                   (montgomery_group (integer_mod_ring p_25519,&A_25519,&1))
                   ==> (montgomery_xmap (integer_mod_ring p_25519)
                        (group_pow curve25519_group C_25519 m) =
                        ring_0 (integer_mod_ring p_25519) <=>
                        group_pow curve25519_group C_25519 m = NONE \/
                        group_pow curve25519_group C_25519 m =
                        SOME
                        (ring_0 (integer_mod_ring p_25519),
                         ring_0 (integer_mod_ring p_25519))))
              ==> group_pow curve25519_group (group_pow curve25519_group C_25519 m) 2 =
                  group_id curve25519_group [sufficient11] by REWRITE_TAC [FIELD_INTEGER_MOD_RING; PRIME_P25519], sufficient12;
              (field (integer_mod_ring p_25519) /\
               ring_char (integer_mod_ring p_25519) = p_25519 /\
               C_25519 IN group_carrier curve25519_group /\
               montgomery_xmap (integer_mod_ring p_25519) C_25519 =
               ring_of_num (integer_mod_ring p_25519) 9
               ==> montgomery_xmap (integer_mod_ring p_25519)
                   (group_pow curve25519_group C_25519 m) =
                   ring_of_num (integer_mod_ring p_25519) (purex25519 (m,9)))
              ==> (field (integer_mod_ring p_25519) /\
                   ~(ring_char (integer_mod_ring p_25519) = 2) /\
                   &A_25519 IN ring_carrier (integer_mod_ring p_25519) /\
                   &1 IN ring_carrier (integer_mod_ring p_25519) /\
                   montgomery_nonsingular (integer_mod_ring p_25519,&A_25519,&1) /\
                   group_pow curve25519_group C_25519 m IN
                   group_carrier
                   (montgomery_group (integer_mod_ring p_25519,&A_25519,&1))
                   ==> (montgomery_xmap (integer_mod_ring p_25519)
                        (group_pow curve25519_group C_25519 m) =
                        ring_0 (integer_mod_ring p_25519) <=>
                        group_pow curve25519_group C_25519 m = NONE \/
                        group_pow curve25519_group C_25519 m =
                        SOME
                        (ring_0 (integer_mod_ring p_25519),
                         ring_0 (integer_mod_ring p_25519))))
              ==> group_pow curve25519_group (group_pow curve25519_group C_25519 m) 2 =
                  group_id curve25519_group [sufficient10] by SIMP_TAC [GROUP_POW; GENERATOR_IN_GROUP_CARRIER_CURVE25519], hyp, fold, hyp2, sufficient11;
              (field (integer_mod_ring p_25519) /\
               ring_char (integer_mod_ring p_25519) = p_25519 /\
               C_25519 IN
               group_carrier (curve25519x_group (integer_mod_ring p_25519)) /\
               montgomery_xmap (integer_mod_ring p_25519) C_25519 =
               ring_of_num (integer_mod_ring p_25519) 9
               ==> montgomery_xmap (integer_mod_ring p_25519)
                   (group_pow (curve25519x_group (integer_mod_ring p_25519)) C_25519
                   m) =
                   ring_of_num (integer_mod_ring p_25519) (purex25519 (m,9)))
              ==> (field (integer_mod_ring p_25519) /\
                   ~(ring_char (integer_mod_ring p_25519) = 2) /\
                   &A_25519 IN ring_carrier (integer_mod_ring p_25519) /\
                   &1 IN ring_carrier (integer_mod_ring p_25519) /\
                   montgomery_nonsingular (integer_mod_ring p_25519,&A_25519,&1) /\
                   group_pow curve25519_group C_25519 m IN
                   group_carrier
                   (montgomery_group (integer_mod_ring p_25519,&A_25519,&1))
                   ==> (montgomery_xmap (integer_mod_ring p_25519)
                        (group_pow curve25519_group C_25519 m) =
                        ring_0 (integer_mod_ring p_25519) <=>
                        group_pow curve25519_group C_25519 m = NONE \/
                        group_pow curve25519_group C_25519 m =
                        SOME
                        (ring_0 (integer_mod_ring p_25519),
                         ring_0 (integer_mod_ring p_25519))))
              ==> group_pow curve25519_group (group_pow curve25519_group C_25519 m) 2 =
                  group_id curve25519_group [sufficient9] by REWRITE_TAC [CURVE25519X_CURVE25519_GROUP], sufficient10;
              (field (integer_mod_ring p_25519) /\
               ~(ring_char (integer_mod_ring p_25519) = 2) /\
               &A_25519 IN ring_carrier (integer_mod_ring p_25519) /\
               &1 IN ring_carrier (integer_mod_ring p_25519) /\
               montgomery_nonsingular (integer_mod_ring p_25519,&A_25519,&1) /\
               group_pow curve25519_group C_25519 m IN
               group_carrier
               (montgomery_group (integer_mod_ring p_25519,&A_25519,&1))
               ==> (montgomery_xmap (integer_mod_ring p_25519)
                    (group_pow curve25519_group C_25519 m) =
                    ring_0 (integer_mod_ring p_25519) <=>
                    group_pow curve25519_group C_25519 m = NONE \/
                    group_pow curve25519_group C_25519 m =
                    SOME
                    (ring_0 (integer_mod_ring p_25519),
                     ring_0 (integer_mod_ring p_25519))))
              ==> group_pow curve25519_group (group_pow curve25519_group C_25519 m) 2 =
                  group_id curve25519_group [sufficient8] by MP_TAC
                (ISPECL
                   [`integer_mod_ring p_25519`;
                   `m:num`;
                   `9`;
                   `C_25519`] PUREX25519), hyp, fold, hyp2, sufficient9;
              group_pow curve25519_group (group_pow curve25519_group C_25519 m) 2 =
              group_id curve25519_group [sufficient7] by MP_TAC
                (ISPECL
                   [`integer_mod_ring p_25519`;
                   `&A_25519:int`;
                   `&1:int`;
                   `group_pow curve25519_group C_25519 m`] MONTGOMERY_XMAP_EQ_0), hyp, fold, hyp2, sufficient8;
            qed by SIMP_TAC [GROUP_POW_MUL; GENERATOR_IN_GROUP_CARRIER_CURVE25519], hyp, fold, hyp2, sufficient7;
            group_pow curve25519_group C_25519 (m * 2) = group_id curve25519_group
            ==> false [second4]
            proof
              ~(7237005577332262213973186563042994240857116359379907606001950938285454250989 divides
                3618502788666131106986593281521497120414687020801267626233049500247285301248 +
                n DIV 8) [sufficient30] by (DISCH_THEN ((o) MP_TAC (MATCH_MP DIVIDES_LE)) THEN ASM_ARITH_TAC), hyp, fold, hyp2;
              ~(true
                ==> 7237005577332262213973186563042994240857116359379907606001950938285454250989 divides
                    3618502788666131106986593281521497120414687020801267626233049500247285301248 +
                    n DIV 8) [sufficient29] by REWRITE_TAC [], sufficient30;
              ~(coprime
                (7237005577332262213973186563042994240857116359379907606001950938285454250989,
                 16)
                ==> 7237005577332262213973186563042994240857116359379907606001950938285454250989 divides
                    3618502788666131106986593281521497120414687020801267626233049500247285301248 +
                    n DIV 8) [sufficient28] by CONV_TAC (ONCE_DEPTH_CONV COPRIME_CONV), hyp, fold, hyp2, sufficient29;
              ~(coprime
                (7237005577332262213973186563042994240857116359379907606001950938285454250989,
                 8 * 2)
                ==> 7237005577332262213973186563042994240857116359379907606001950938285454250989 divides
                    2 EXP 251 + n DIV 8) [sufficient27] by CONV_TAC NUM_REDUCE_CONV, hyp, fold, hyp2, sufficient28;
              (coprime (n_25519,8 * 2) ==> n_25519 divides 2 EXP 251 + n DIV 8)
              ==> false [sufficient26] by REWRITE_TAC [n_25519], sufficient27;
              ~(n_25519 divides (8 * (2 EXP 251 + n DIV 8)) * 2) [sufficient25] by DISCH_THEN
                ((o) MP_TAC
                   (MATCH_MP
                      (NUMBER_RULE
                         `p divides (d * n) * e ==> coprime(p:num,d * e) ==> p divides n`))), hyp, fold, hyp2, sufficient26;
              ~(n_25519 divides m * 2) [sufficient24] by EXPAND_TAC "m", hyp, fold, hyp2, sufficient25;
              ~(group_element_order curve25519_group C_25519 divides m * 2) [sufficient23] by REWRITE_TAC [GROUP_ELEMENT_ORDER_CURVE25519_C25519], sufficient24;
            qed by SIMP_TAC [GROUP_POW_EQ_ID; GENERATOR_IN_GROUP_CARRIER_CURVE25519], hyp, fold, hyp2, sufficient23;
          qed by SUBGOAL_THEN
            `group_pow curve25519_group C_25519 (m * 2) = group_id curve25519_group`
            MP_TAC, hyp, fold, hyp2, first2, second4;
        end;
        ~(purex25519 (m,9) = 0) [sufficient5] by DISCH_TAC, hyp, fold, sufficient6;
        ~(purex25519 (m,9 MOD 2 EXP 255) = 0) [result] by CONV_TAC NUM_REDUCE_CONV, hyp, fold, sufficient5;
      qed by SUBS, definition, result;
    qed by REWRITE_TAC
      [ARITH_RULE
         `2 EXP 254 + n - n MOD 2 EXP 3 = 8 * (2 EXP 251 + n DIV 8)`], sufficient4;
    n MOD 2 EXP 254 < 2 EXP 254
    ==> ~(purex25519
          (2 EXP 254 + n MOD 2 EXP 254 - n MOD 2 EXP 254 MOD 2 EXP 3,
           9 MOD 2 EXP 255) =
          0) [sufficient2] by SPEC_TAC (`n MOD 2 EXP 254`, `n:num`), sufficient3;
  qed by MP_TAC (ARITH_RULE `n MOD 2 EXP 254 < 2 EXP 254`), sufficient2;
  ~(purex25519 (2 EXP 254 + n MOD 2 EXP 254 - n MOD 8,9 MOD 2 EXP 255) =
    0) [sufficient] by SUBGOAL_THEN `n MOD 8 = n MOD 2 EXP 254 MOD 2 EXP 3` SUBST1_TAC, first, second;
qed by REWRITE_TAC [rfcx25519], sufficient;
|miz}));;

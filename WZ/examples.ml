(* ========================================================================= *)
(* Examples for the HOL Light implementation of the WZ method.               *)
(* ========================================================================= *)

needs "WZ/maxima.ml";;

(* Each executable example obtains its certificate from Maxima and checks it *)
(* in HOL.  The original explicit certificate is retained in a comment so   *)
(* that the example can instead be run with WZ_PROVE when Maxima is absent.  *)

(* ------------------------------------------------------------------------- *)
(* Example 1. Binomial theorem.                                              *)
(* ------------------------------------------------------------------------- *)

let WZ_EXAMPLE_1 =
  (Miz3_inline.theorem "@binding:WZ/examples.ml:15:4:WZ_EXAMPLE_1:0" {miz|!n.
    real_add
    (real_mul (real_of_num 1)
    (sum (0..n)
    (\k.
         real_div (real_of_num (binom (n,k)))
         ((real_of_num 2) spow (real_of_num n)))))
    (real_mul (real_neg (real_of_num 1))
    (sum (0..n + 1)
    (\k.
         real_div (real_of_num (binom (n + 1,k)))
         ((real_of_num 2) spow (real_of_num (n + 1)))))) =
    (real_of_num 0) [1] by exec_tactic "ACCEPT_TAC (let ntm = parse_term \"n:num\"\nand stm = parse_term \"sum (0..n) (\\\\k. &(binom (n,k)) / &2 spow &n)\"\nand atm = [] in\nWZ_PROVE ntm stm (parse_term \"&k / (&2 * (&n - &k + &1))\")\n  [parse_term \"&1\"; parse_term \"-- &1\"] atm)";
|miz});;

(* ------------------------------------------------------------------------- *)
(* Example 2. Chu-Vandermonde identity.                                      *)
(* ------------------------------------------------------------------------- *)

let WZ_EXAMPLE_2 =
  (Miz3_inline.theorem "@binding:WZ/examples.ml:30:4:WZ_EXAMPLE_2:0" {miz|!n.
    real_add
    (real_mul (real_neg (real_of_num 1))
    (sum (0..n)
    (\k.
         real_div (real_pow (real_of_num (binom (n,k))) 2)
         (real_of_num (binom (2 * n,n))))))
    (real_mul (real_of_num 1)
    (sum (0..n + 1)
    (\k.
         real_div (real_pow (real_of_num (binom (n + 1,k))) 2)
         (real_of_num (binom (2 * (n + 1),n + 1)))))) =
    (real_of_num 0) [1] by exec_tactic "ACCEPT_TAC (let ntm = parse_term \"n:num\"\nand stm =\n  parse_term\n    \"sum (0..n)\\n         (\\\\k. &(binom (n,k)) pow 2 / &(binom (2 * n,n)))\"\nand atm = [] in\nWZ_PROVE ntm stm\n  (parse_term\n     \"--(&k pow 2 * (&3 * &n - &2 * &k + &3)) /\\n(&2 * (&n - &k + &1) pow 2 * (&2 * &n + &1))\")\n  [parse_term \"-- &1\"; parse_term \"&1\"] atm)";
|miz});;

(* ------------------------------------------------------------------------- *)
(* Example 3. Shifted Chu-Vandermonde identity.                              *)
(* ------------------------------------------------------------------------- *)

let WZ_EXAMPLE_3 =
  (Miz3_inline.theorem "@binding:WZ/examples.ml:49:4:WZ_EXAMPLE_3:0" {miz|parameter m p be num;
!n.
    real_le (real_of_num p) (real_of_num m)
    ==> real_add
        (real_mul (real_of_num 1)
        (sum (0..n)
        (\k.
             real_mul (real_of_num (binom (n,k)))
             (real_mul (real_of_num (binom (m,k + p)))
             (real_div (real_of_num 1)
             (real_of_num (binom (n + m,n + p))))))))
        (real_mul (real_neg (real_of_num 1))
        (sum (0..n + 1)
        (\k.
             real_mul (real_of_num (binom (n + 1,k)))
             (real_mul (real_of_num (binom (m,k + p)))
             (real_div (real_of_num 1)
             (real_of_num (binom ((n + 1) + m,(n + 1) + p)))))))) =
        (real_of_num 0) [1] by exec_tactic "ACCEPT_TAC (let ntm = parse_term \"n:num\"\nand stm =\n  parse_term\n    \"sum (0..n)\\n         (\\\\k. &(binom (n,k)) * &(binom (m,k + p)) /\\n              &(binom (n + m,n + p)))\"\nand atm = [parse_term \"&p <= &m\"] in\nWZ_PROVE ntm stm\n  (parse_term \"(&k * (&p + &k)) / ((&n - &k + &1) * (&n + &m + &1))\")\n  [parse_term \"&1\"; parse_term \"-- &1\"] atm)";
|miz});;

(* ------------------------------------------------------------------------- *)
(* Example 4. Gosper example from Nemes et al.                               *)
(* ------------------------------------------------------------------------- *)

(* Shifting k and n avoids the pole at k = 0.                                *)

let WZ_EXAMPLE_4 =
  (Miz3_inline.theorem "@binding:WZ/examples.ml:70:4:WZ_EXAMPLE_4:0" {miz|!n.
    real_mul (real_of_num 1)
    (sum (0..n + 1)
    (\k.
         real_mul (real_of_num (binom (n + 1,k + 1)))
         (real_mul (real_add (real_of_num k) (real_of_num 1))
         (real_mul (real_add (real_of_num k) (real_of_num 1))
         (real_div (real_of_num (FACT k))
         (real_add (real_of_num n) (real_of_num 1) spow
          real_add (real_of_num k) (real_of_num 1))))))) =
    real_neg
    (real_mul
     (real_mul (real_sub (real_neg (real_of_num n)) (real_of_num 1))
     (real_of_num 1))
    (real_mul (real_of_num (binom (n + 1,1)))
    (real_mul (real_of_num 1)
    (real_mul (real_of_num 1)
    (real_mul (real_of_num 1)
    (real_inv
    (real_add (real_of_num n) (real_of_num 1) spow (real_of_num 1)))))))) [1] by exec_tactic "ACCEPT_TAC (let ntm = parse_term \"n:num\"\nand stm =\n  parse_term\n    \"sum (0..n + 1)\\n         (\\\\k. &(binom (n + 1,k + 1)) * (&k + &1) * (&k + &1) *\\n              &(FACT k) / (&n + &1) spow (&k + &1))\"\nand atm = [] in\nWZ_PROVE ntm stm (parse_term \"(-- &n - &1) / (&k + &1)\") [parse_term \"&1\"]\n  atm)";
|miz});;

(* ------------------------------------------------------------------------- *)
(* Example 5. Central-binomial identity.                                     *)
(* ------------------------------------------------------------------------- *)

let WZ_EXAMPLE_5 =
  (Miz3_inline.theorem "@binding:WZ/examples.ml:88:4:WZ_EXAMPLE_5:0" {miz|!n.
    real_add
    (real_mul (real_of_num 1)
    (sum (0..n)
    (\k.
         real_div
         (real_mul (real_neg (real_of_num 1) spow (real_of_num k))
         (real_mul (real_of_num (binom (n,k)))
         (real_mul (real_of_num (binom (2 * k,k)))
         (real_div ((real_of_num 4) spow (real_of_num n))
         ((real_of_num 4) spow (real_of_num k))))))
         (real_of_num (binom (2 * n,n))))))
    (real_mul (real_neg (real_of_num 1))
    (sum (0..n + 1)
    (\k.
         real_div
         (real_mul (real_neg (real_of_num 1) spow (real_of_num k))
         (real_mul (real_of_num (binom (n + 1,k)))
         (real_mul (real_of_num (binom (2 * k,k)))
         (real_div ((real_of_num 4) spow (real_of_num (n + 1)))
         ((real_of_num 4) spow (real_of_num k))))))
         (real_of_num (binom (2 * (n + 1),n + 1)))))) =
    (real_of_num 0) [1] by exec_tactic "ACCEPT_TAC (let ntm = parse_term \"n:num\"\nand stm =\n  parse_term\n    \"sum (0..n)\\n         (\\\\k. (-- &1 spow &k * &(binom (n,k)) *\\n               &(binom (2 * k,k)) * &4 spow &n / &4 spow &k) /\\n              &(binom (2 * n,n)))\"\nand atm = [] in\nWZ_PROVE ntm stm\n  (parse_term \"(&2 * &k pow 2) / ((&n - &k + &1) * (&2 * &n + &1))\")\n  [parse_term \"&1\"; parse_term \"-- &1\"] atm)";
|miz});;

(* ------------------------------------------------------------------------- *)
(* Example 6. Alternating binomial sum.                                      *)
(* ------------------------------------------------------------------------- *)

let WZ_EXAMPLE_6 =
  (Miz3_inline.theorem "@binding:WZ/examples.ml:108:4:WZ_EXAMPLE_6:0" {miz|!n.
    real_mul (real_of_num 1)
    (sum (0..n + 1)
    (\k.
         real_mul (real_neg (real_of_num 1) spow (real_of_num k))
         (real_of_num (binom (n + 1,k))))) =
    (real_of_num 0) [1] by exec_tactic "ACCEPT_TAC (let ntm = parse_term \"n:num\"\nand stm =\n  parse_term \"sum (0..n + 1) (\\\\k. -- &1 spow &k * &(binom (n + 1,k)))\"\nand atm = [] in\nWZ_PROVE ntm stm (parse_term \"-- &k / (&n + &1)\") [parse_term \"&1\"] atm)";
|miz});;

(* ------------------------------------------------------------------------- *)
(* Example 7. Apery-number recurrence.                                       *)
(* ------------------------------------------------------------------------- *)

let WZ_EXAMPLE_7 =
  (Miz3_inline.theorem "@binding:WZ/examples.ml:124:4:WZ_EXAMPLE_7:0" {miz|!n.
    real_add
    (real_mul
     (real_neg (real_pow (real_add (real_of_num n) (real_of_num 1)) 3))
    (sum (0..n)
    (\k.
         real_mul (real_pow (real_of_num (binom (n + k,k))) 2)
         (real_pow (real_of_num (binom (n,k))) 2))))
    (real_add
     (real_mul
      (real_mul
       (real_add (real_mul (real_of_num 2) (real_of_num n))
       (real_of_num 3))
      (real_add
       (real_mul (real_of_num 17) (real_pow (real_of_num n) 2))
      (real_add (real_mul (real_of_num 51) (real_of_num n))
      (real_of_num 39))))
     (sum (0..n + 1)
     (\k.
          real_mul (real_pow (real_of_num (binom ((n + 1) + k,k))) 2)
          (real_pow (real_of_num (binom (n + 1,k))) 2))))
    (real_mul
     (real_neg (real_pow (real_add (real_of_num n) (real_of_num 2)) 3))
    (sum (0..n + 2)
    (\k.
         real_mul (real_pow (real_of_num (binom ((n + 2) + k,k))) 2)
         (real_pow (real_of_num (binom (n + 2,k))) 2))))) =
    (real_of_num 0) [1] by exec_tactic "ACCEPT_TAC (let ntm = parse_term \"n:num\"\nand stm =\n  parse_term\n    \"sum (0..n)\\n         (\\\\k. &(binom (n + k,k)) pow 2 * &(binom (n,k)) pow 2)\"\nand atm = [] in\nWZ_PROVE ntm stm\n  (parse_term\n     \"(&4 *\\n &k pow 4 *\\n (&2 * &n + &3) *\\n (&4 * &n pow 2 + &12 * &n - &2 * &k pow 2 + &3 * &k + &8)) /\\n((&n - &k + &1) pow 2 * (&n - &k + &2) pow 2)\")\n  [parse_term \"--((&n + &1) pow 3)\";\n  parse_term \"(&2 * &n + &3) * (&17 * &n pow 2 + &51 * &n + &39)\";\n  parse_term \"--((&n + &2) pow 3)\"] atm)";
|miz});;

(* ------------------------------------------------------------------------- *)
(* Example 8. Dixon identity; A = B, Example 6.4.4.                          *)
(* ------------------------------------------------------------------------- *)

let WZ_EXAMPLE_8 =
  (Miz3_inline.theorem "@binding:WZ/examples.ml:147:4:WZ_EXAMPLE_8:0" {miz|!n.
    real_add
    (real_mul (real_neg (real_of_num 2))
    (sum (0..2 * n)
    (\k.
         real_div
         (real_mul (real_neg (real_of_num 1) spow (real_of_num k))
         (real_pow (real_of_num (binom (2 * n,k))) 3))
         (real_mul (real_neg (real_of_num 1) spow (real_of_num n))
         (real_div (real_of_num (FACT (3 * n)))
         (real_pow (real_of_num (FACT n)) 3))))))
    (real_mul (real_of_num 2)
    (sum (0..2 * (n + 1))
    (\k.
         real_div
         (real_mul (real_neg (real_of_num 1) spow (real_of_num k))
         (real_pow (real_of_num (binom (2 * (n + 1),k))) 3))
         (real_mul
          (real_neg (real_of_num 1) spow (real_of_num (n + 1)))
         (real_div (real_of_num (FACT (3 * (n + 1))))
         (real_pow (real_of_num (FACT (n + 1))) 3)))))) =
    (real_of_num 0) [1] by exec_tactic "ACCEPT_TAC (let ntm = parse_term \"n:num\"\nand stm =\n  parse_term\n    \"sum (0..2 * n)\\n         (\\\\k. (-- &1 spow &k * &(binom (2 * n,k)) pow 3) /\\n              (-- &1 spow &n * &(FACT (3 * n)) / &(FACT n) pow 3))\"\nand atm = [] in\nWZ_PROVE ntm stm\n  (parse_term\n     \"(&k pow 3 *\\n (&448 * &n pow 5 - &624 * &k * &n pow 4 +\\n  &1760 * &n pow 4 +\\n  &348 * &k pow 2 * &n pow 3 - &1932 * &k * &n pow 3 +\\n  &2728 * &n pow 3 - &90 * &k pow 3 * &n pow 2 +\\n  &792 * &k pow 2 * &n pow 2 - &2214 * &k * &n pow 2 +\\n  &2084 * &n pow 2 +\\n  &9 * &k pow 4 * &n - &132 * &k pow 3 * &n +\\n  &594 * &k pow 2 * &n - &1113 * &k * &n +\\n  &784 * &n +\\n  &6 * &k pow 4 - &48 * &k pow 3 +\\n  &147 * &k pow 2 - &207 * &k +\\n  &116)) /\\n(&3 *\\n (&2 * &n - &k + &1) pow 3 *\\n (&2 * &n - &k + &2) pow 3 *\\n (&3 * &n + &1) *\\n (&3 * &n + &2))\")\n  [parse_term \"-- &2\"; parse_term \"&2\"] atm)";
|miz});;

(* ------------------------------------------------------------------------- *)
(* Example 9. Franel-number recurrence; A = B, p. 20.                        *)
(* ------------------------------------------------------------------------- *)

let WZ_EXAMPLE_9 =
  (Miz3_inline.theorem "@binding:WZ/examples.ml:177:4:WZ_EXAMPLE_9:0" {miz|!n.
    real_add
    (real_mul
     (real_mul (real_of_num 8)
     (real_pow (real_add (real_of_num n) (real_of_num 1)) 2))
    (sum (0..n) (\k. real_pow (real_of_num (binom (n,k))) 3)))
    (real_add
     (real_mul
      (real_add (real_mul (real_of_num 7) (real_pow (real_of_num n) 2))
      (real_add (real_mul (real_of_num 21) (real_of_num n))
      (real_of_num 16)))
     (sum (0..n + 1) (\k. real_pow (real_of_num (binom (n + 1,k))) 3)))
    (real_mul
     (real_neg (real_pow (real_add (real_of_num n) (real_of_num 2)) 2))
    (sum (0..n + 2) (\k. real_pow (real_of_num (binom (n + 2,k))) 3)))) =
    (real_of_num 0) [1] by exec_tactic "ACCEPT_TAC (let ntm = parse_term \"n:num\"\nand stm = parse_term \"sum (0..n) (\\\\k. &(binom (n,k)) pow 3)\"\nand atm = [] in\nWZ_PROVE ntm stm\n  (parse_term\n     \"(&k pow 3 *\\n (&n + &1) pow 2 *\\n (&14 * &n pow 3 - &27 * &k * &n pow 2 +\\n  &74 * &n pow 2 +\\n  &18 * &k pow 2 * &n - &93 * &k * &n +\\n  &128 * &n - &4 * &k pow 3 +\\n  &30 * &k pow 2 - &78 * &k +\\n  &72)) /\\n((&n - &k + &1) pow 3 * (&n - &k + &2) pow 3)\")\n  [parse_term \"&8 * (&n + &1) pow 2\";\n  parse_term \"&7 * &n pow 2 + &21 * &n + &16\";\n  parse_term \"--((&n + &2) pow 2)\"] atm)";
|miz});;

(* ------------------------------------------------------------------------- *)
(* Example 10. A = B, p. 32.                                                 *)
(* ------------------------------------------------------------------------- *)

let WZ_EXAMPLE_10 =
  (Miz3_inline.theorem "@binding:WZ/examples.ml:200:4:WZ_EXAMPLE_10:0" {miz|!n.
    real_mul (real_of_num 1)
    (sum (0..n)
    (\k.
         real_mul
         (real_sub (real_of_num 1)
         (real_mul (real_of_num 2) (real_of_num n)))
         (real_div
          (real_mul (real_neg (real_of_num 1) spow (real_of_num k))
          (real_mul (real_of_num (binom (n,k)))
          ((real_of_num 4) spow (real_of_num k))))
         (real_of_num (binom (2 * k,k)))))) =
    real_neg
    (real_mul
     (real_mul (real_of_num 1)
     (real_inv
     (real_sub (real_mul (real_of_num 2) (real_of_num n))
     (real_of_num 1))))
    (real_mul
     (real_sub (real_of_num 1)
     (real_mul (real_of_num 2) (real_of_num n)))
    (real_mul
     (real_mul (real_neg (real_of_num 1) spow (real_of_num 0))
     (real_mul (real_of_num 1) ((real_of_num 4) spow (real_of_num 0))))
    (real_of_num 1)))) [1] by exec_tactic "ACCEPT_TAC (let ntm = parse_term \"n:num\"\nand stm =\n  parse_term\n    \"sum (0..n)\\n         (\\\\k. (&1 - &2 * &n) *\\n              (-- &1 spow &k * &(binom (n,k)) * &4 spow &k) /\\n              &(binom (2 * k,k)))\"\nand atm = [] in\nWZ_PROVE ntm stm (parse_term \"--(&2 * (&k - &1 / &2)) / (&2 * &n - &1)\")\n  [parse_term \"&1\"] atm)";
|miz});;

(* ------------------------------------------------------------------------- *)
(* Example 11. Laguerre-polynomial recurrence.                               *)
(* ------------------------------------------------------------------------- *)

let WZ_EXAMPLE_11 =
  (Miz3_inline.theorem "@binding:WZ/examples.ml:227:4:WZ_EXAMPLE_11:0" {miz|!n.
    real_add
    (real_mul (real_add (real_of_num n) (real_of_num 1))
    (sum (0..n)
    (\k.
         real_mul (real_neg (real_of_num 1) spow (real_of_num k))
         (real_div (real_of_num (binom (n,k))) (real_of_num (FACT k))))))
    (real_add
     (real_mul
      (real_mul (real_neg (real_of_num 2))
      (real_add (real_of_num n) (real_of_num 1)))
     (sum (0..n + 1)
     (\k.
          real_mul (real_neg (real_of_num 1) spow (real_of_num k))
          (real_div (real_of_num (binom (n + 1,k)))
          (real_of_num (FACT k))))))
    (real_mul (real_add (real_of_num n) (real_of_num 2))
    (sum (0..n + 2)
    (\k.
         real_mul (real_neg (real_of_num 1) spow (real_of_num k))
         (real_div (real_of_num (binom (n + 2,k)))
         (real_of_num (FACT k))))))) =
    (real_of_num 0) [1] by exec_tactic "ACCEPT_TAC (let ntm = parse_term \"n:num\"\nand stm =\n  parse_term\n    \"sum (0..n)\\n         (\\\\k. -- &1 spow &k * &(binom (n,k)) / &(FACT k))\"\nand atm = [] in\nWZ_PROVE ntm stm\n  (parse_term \"--(&k pow 2 * (&n + &1)) / ((&n - &k + &1) * (&n - &k + &2))\")\n  [parse_term \"&n + &1\";\n  parse_term \"-- &2 * (&n + &1)\";\n  parse_term \"&n + &2\"] atm)";
|miz});;

(* ------------------------------------------------------------------------- *)
(* Example 12. Dixon variant; A = B, p. 55.                                  *)
(* ------------------------------------------------------------------------- *)

let WZ_EXAMPLE_12 =
  (Miz3_inline.theorem "@binding:WZ/examples.ml:246:4:WZ_EXAMPLE_12:0" {miz|parameter a c be num;
!n.
    real_add
    (real_mul (real_of_num 2)
    (sum (:num)
    (\k.
         real_mul (real_neg (real_of_num 1) spow (real_of_num k))
         (real_div
          (real_mul (real_of_num (binom (a + n,a + k)))
          (real_mul (real_of_num (binom (a + c,c + k)))
          (real_of_num (binom (n + c,n + k)))))
         (real_div (real_of_num (FACT (a + n + c)))
         (real_mul (real_of_num (FACT a))
         (real_mul (real_of_num (FACT n)) (real_of_num (FACT c)))))))))
    (real_mul (real_neg (real_of_num 2))
    (sum (:num)
    (\k.
         real_mul (real_neg (real_of_num 1) spow (real_of_num k))
         (real_div
          (real_mul (real_of_num (binom (a + n + 1,a + k)))
          (real_mul (real_of_num (binom (a + c,c + k)))
          (real_of_num (binom ((n + 1) + c,(n + 1) + k)))))
         (real_div (real_of_num (FACT (a + (n + 1) + c)))
         (real_mul (real_of_num (FACT a))
         (real_mul (real_of_num (FACT (n + 1))) (real_of_num (FACT c))))))))) =
    real_neg
    (real_mul
     (real_mul
      (real_mul (real_add (real_of_num 0) (real_of_num a))
      (real_add (real_of_num 0) (real_of_num c)))
     (real_mul
      (real_inv
      (real_add (real_of_num n)
      (real_add (real_of_num c)
      (real_add (real_of_num a) (real_of_num 1)))))
     (real_inv
     (real_add (real_sub (real_of_num n) (real_of_num 0))
     (real_of_num 1)))))
    (real_mul (real_neg (real_of_num 1) spow (real_of_num 0))
    (real_mul
     (real_mul (real_of_num (binom (a + n,a)))
     (real_mul (real_of_num (binom (a + c,c)))
     (real_of_num (binom (n + c,n)))))
    (real_mul
     (real_div (real_of_num 1) (real_of_num (FACT (a + n + c))))
    (real_mul (real_of_num (FACT a))
    (real_mul (real_of_num (FACT n)) (real_of_num (FACT c)))))))) [1] by exec_tactic "ACCEPT_TAC (let ntm = parse_term \"n:num\"\nand stm =\n  parse_term\n    \"sum UNIV\\n         (\\\\k. -- &1 spow &k *\\n              (&(binom (a + n,a + k)) * &(binom (a + c,c + k)) *\\n               &(binom (n + c,n + k))) /\\n              (&(FACT (a + n + c)) /\\n               (&(FACT a) * &(FACT n) * &(FACT c))))\"\nand atm = [] in\nWZ_PROVE ntm stm\n  (parse_term\n     \"((&k + &a) * (&k + &c)) / ((&n + &c + &a + &1) * (&n - &k + &1))\")\n  [parse_term \"&2\"; parse_term \"-- &2\"] atm)";
|miz});;

(* ------------------------------------------------------------------------- *)
(* Example 13. Alternating Chu-Vandermonde; A = B, p. 44.                    *)
(* ------------------------------------------------------------------------- *)

let WZ_EXAMPLE_13 =
  (Miz3_inline.theorem "@binding:WZ/examples.ml:269:4:WZ_EXAMPLE_13:0" {miz|!n.
    real_add
    (real_mul (real_of_num 2)
    (sum (:num)
    (\k.
         real_div
         (real_mul (real_neg (real_of_num 1) spow (real_of_num k))
         (real_pow (real_of_num (binom (2 * n,k))) 2))
         (real_mul (real_neg (real_of_num 1) spow (real_of_num n))
         (real_of_num (binom (2 * n,n)))))))
    (real_mul (real_neg (real_of_num 2))
    (sum (:num)
    (\k.
         real_div
         (real_mul (real_neg (real_of_num 1) spow (real_of_num k))
         (real_pow (real_of_num (binom (2 * (n + 1),k))) 2))
         (real_mul
          (real_neg (real_of_num 1) spow (real_of_num (n + 1)))
         (real_of_num (binom (2 * (n + 1),n + 1))))))) =
    (real_of_num 0) [1] by exec_tactic "ACCEPT_TAC (let ntm = parse_term \"n:num\"\nand stm =\n  parse_term\n    \"sum UNIV\\n         (\\\\k. (-- &1 spow &k * &(binom (2 * n,k)) pow 2) /\\n              (-- &1 spow &n * &(binom (2 * n,n))))\"\nand atm = [] in\nWZ_PROVE ntm stm\n  (parse_term\n     \"--(&k pow 2 *\\n   (&10 * &n pow 2 - &6 * &k * &n + &17 * &n + &k pow 2 - &5 * &k + &7)) /\\n((&2 * &n - &k + &1) pow 2 * (&2 * &n - &k + &2) pow 2)\")\n  [parse_term \"&2\"; parse_term \"-- &2\"] atm)";
|miz});;

(* ------------------------------------------------------------------------- *)
(* Example 14. First binomial moment; A = B, p. 55.                          *)
(* ------------------------------------------------------------------------- *)

let WZ_EXAMPLE_14 =
  (Miz3_inline.theorem "@binding:WZ/examples.ml:292:4:WZ_EXAMPLE_14:0" {miz|!n.
    real_add
    (real_mul (real_of_num 1)
    (sum (0..n + 1)
    (\k.
         real_mul (real_of_num k)
         (real_div (real_of_num (binom (n + 1,k)))
         (real_mul (real_add (real_of_num n) (real_of_num 1))
         ((real_of_num 2) spow (real_of_num n)))))))
    (real_mul (real_neg (real_of_num 1))
    (sum (0..(n + 1) + 1)
    (\k.
         real_mul (real_of_num k)
         (real_div (real_of_num (binom ((n + 1) + 1,k)))
         (real_mul (real_add (real_of_num (n + 1)) (real_of_num 1))
         ((real_of_num 2) spow (real_of_num (n + 1)))))))) =
    (real_of_num 0) [1] by exec_tactic "ACCEPT_TAC (let ntm = parse_term \"n:num\"\nand stm =\n  parse_term\n    \"sum (0..n + 1)\\n         (\\\\k. &k * &(binom (n + 1,k)) /\\n              ((&n + &1) * &2 spow &n))\"\nand atm = [] in\nWZ_PROVE ntm stm (parse_term \"(&k - &1) / (&2 * (&n - &k + &2))\")\n  [parse_term \"&1\"; parse_term \"-- &1\"] atm)";
|miz});;

(* ------------------------------------------------------------------------- *)
(* Example 15. A = B, p. 115.                                                *)
(* ------------------------------------------------------------------------- *)

let WZ_EXAMPLE_15 =
  (Miz3_inline.theorem "@binding:WZ/examples.ml:310:4:WZ_EXAMPLE_15:0" {miz|!n.
    real_mul (real_of_num 1)
    (sum (0..n + 1)
    (\k.
         real_mul (real_of_num (binom (n + 1 + k,2 * k)))
         (real_mul (real_of_num (binom (2 * k,k)))
         (real_div (real_neg (real_of_num 1) spow (real_of_num k))
         (real_add (real_of_num k) (real_of_num 1)))))) =
    (real_of_num 0) [1] by exec_tactic "ACCEPT_TAC (let ntm = parse_term \"n:num\"\nand stm =\n  parse_term\n    \"sum (0..n + 1)\\n         (\\\\k. &(binom (n + 1 + k,2 * k)) * &(binom (2 * k,k)) *\\n              -- &1 spow &k / (&k + &1))\"\nand atm = [] in\nWZ_PROVE ntm stm\n  (parse_term \"--(&k * (&k + &1)) / (&n pow 2 + &3 * &n + &2)\")\n  [parse_term \"&1\"] atm)";
|miz});;

(* ------------------------------------------------------------------------- *)
(* Example 16. Nemes et al., Monthly problem example, p. 512.                *)
(* ------------------------------------------------------------------------- *)

let WZ_EXAMPLE_16 =
  (Miz3_inline.theorem "@binding:WZ/examples.ml:329:4:WZ_EXAMPLE_16:0" {miz|!n.
    real_add
    (real_mul (real_of_num 1)
    (sum (:num)
    (\k.
         real_mul
         (real_div (real_add (real_of_num n) (real_of_num 2))
         (real_add (real_mul (real_of_num 2) (real_of_num k))
         (real_of_num 1)))
         (real_mul (real_of_num (binom (n,2 * k)))
         (real_mul
          ((real_of_num 2) spow
           real_sub
           (real_sub (real_of_num n)
           (real_mul (real_of_num 2) (real_of_num k)))
           (real_of_num 1))
         (real_div (real_of_num (binom (2 * k + 1,k)))
         (real_of_num (binom (2 * n + 1,n)))))))))
    (real_mul (real_neg (real_of_num 1))
    (sum (:num)
    (\k.
         real_mul
         (real_div (real_add (real_of_num (n + 1)) (real_of_num 2))
         (real_add (real_mul (real_of_num 2) (real_of_num k))
         (real_of_num 1)))
         (real_mul (real_of_num (binom (n + 1,2 * k)))
         (real_mul
          ((real_of_num 2) spow
           real_sub
           (real_sub (real_of_num (n + 1))
           (real_mul (real_of_num 2) (real_of_num k)))
           (real_of_num 1))
         (real_div (real_of_num (binom (2 * k + 1,k)))
         (real_of_num (binom (2 * (n + 1) + 1,n + 1))))))))) =
    (real_of_num 0) [1] by exec_tactic "ACCEPT_TAC (let ntm = parse_term \"n:num\"\nand stm =\n  parse_term\n    \"sum UNIV\\n         (\\\\k. ((&n + &2) / (&2 * &k + &1)) *\\n              &(binom (n,2 * k)) * &2 spow (&n - &2 * &k - &1) *\\n              &(binom (2 * k + 1,k)) / &(binom (2 * n + 1,n)))\"\nand atm = [] in\nWZ_PROVE ntm stm\n  (parse_term\n     \"(&4 * &k * (&k + &1)) / ((&n - &2 * &k + &1) * (&2 * &n + &3))\")\n  [parse_term \"&1\"; parse_term \"-- &1\"] atm)";
|miz});;

(* ------------------------------------------------------------------------- *)
(* Example 17. Nemes et al., Monthly problem example, p. 518.                *)
(* ------------------------------------------------------------------------- *)

let WZ_EXAMPLE_17 =
  (Miz3_inline.theorem "@binding:WZ/examples.ml:350:4:WZ_EXAMPLE_17:0" {miz|!n.
    real_add
    (real_mul (real_of_num 1)
    (sum (:num)
    (\k.
         real_mul (real_of_num (binom (2 * n + 1,2 * k)))
         (real_div ((real_of_num 3) spow (real_of_num k))
         ((real_of_num 2) spow (real_of_num n))))))
    (real_add
     (real_mul (real_neg (real_pow (real_of_num 2) 2))
     (sum (:num)
     (\k.
          real_mul (real_of_num (binom (2 * (n + 1) + 1,2 * k)))
          (real_div ((real_of_num 3) spow (real_of_num k))
          ((real_of_num 2) spow (real_of_num (n + 1)))))))
    (real_mul (real_of_num 1)
    (sum (:num)
    (\k.
         real_mul (real_of_num (binom (2 * (n + 2) + 1,2 * k)))
         (real_div ((real_of_num 3) spow (real_of_num k))
         ((real_of_num 2) spow (real_of_num (n + 2)))))))) =
    (real_of_num 0) [1] by exec_tactic "ACCEPT_TAC (let ntm = parse_term \"n:num\"\nand stm =\n  parse_term\n    \"sum UNIV\\n         (\\\\k. &(binom (2 * n + 1,2 * k)) *\\n              &3 spow &k / &2 spow &n)\"\nand atm = [] in\nWZ_PROVE ntm stm\n  (parse_term\n     \"--(&k *\\n   (&2 * &k - &1) *\\n   (&2 * &n pow 2 + &4 * &k * &n + &n - &4 * &k pow 2 + &14 * &k - &7)) /\\n(&4 *\\n (&n - &k + &1) *\\n (&n - &k + &2) *\\n (&2 * &n - &2 * &k + &3) *\\n (&2 * &n - &2 * &k + &5))\")\n  [parse_term \"&1\"; parse_term \"--(&2 pow 2)\"; parse_term \"&1\"] atm)";
|miz});;

(* ------------------------------------------------------------------------- *)
(* Example 18. Alternative Franel sum; Koepf, p. 58.                         *)
(* ------------------------------------------------------------------------- *)

let WZ_EXAMPLE_18 =
  (Miz3_inline.theorem "@binding:WZ/examples.ml:374:4:WZ_EXAMPLE_18:0" {miz|!n.
    real_add
    (real_mul
     (real_mul (real_neg (real_of_num 8))
     (real_pow (real_add (real_of_num n) (real_of_num 1)) 2))
    (sum (0..n)
    (\k.
         real_mul (real_pow (real_of_num (binom (n,k))) 2)
         (real_of_num (binom (2 * k,n))))))
    (real_add
     (real_mul
      (real_neg
      (real_add (real_mul (real_of_num 7) (real_pow (real_of_num n) 2))
      (real_add (real_mul (real_of_num 21) (real_of_num n))
      (real_of_num 16))))
     (sum (0..n + 1)
     (\k.
          real_mul (real_pow (real_of_num (binom (n + 1,k))) 2)
          (real_of_num (binom (2 * k,n + 1))))))
    (real_mul (real_pow (real_add (real_of_num n) (real_of_num 2)) 2)
    (sum (0..n + 2)
    (\k.
         real_mul (real_pow (real_of_num (binom (n + 2,k))) 2)
         (real_of_num (binom (2 * k,n + 2))))))) =
    (real_of_num 0) [1] by exec_tactic "ACCEPT_TAC (let ntm = parse_term \"n:num\"\nand stm =\n  parse_term\n    \"sum (0..n)\\n         (\\\\k. &(binom (n,k)) pow 2 * &(binom (2 * k,n)))\"\nand atm = [] in\nWZ_PROVE ntm stm\n  (parse_term\n     \"--(&k pow 2 *\\n   (&n + &1) *\\n   (&n - &2 * &k) *\\n   (&n - &2 * &k + &1) *\\n   (&3 * &n - &2 * &k + &6)) /\\n((&n - &k + &1) pow 2 * (&n - &k + &2) pow 2)\")\n  [parse_term \"-- &8 * (&n + &1) pow 2\";\n  parse_term \"--(&7 * &n pow 2 + &21 * &n + &16)\";\n  parse_term \"(&n + &2) pow 2\"] atm)";
|miz});;

(* ------------------------------------------------------------------------- *)
(* Example 19. Koepf, Exercise 6.7(g), p. 91.                                *)
(* ------------------------------------------------------------------------- *)

let WZ_EXAMPLE_19 =
  (Miz3_inline.theorem "@binding:WZ/examples.ml:397:4:WZ_EXAMPLE_19:0" {miz|parameter x be num;
!n.
    ~((real_of_num x) = (real_of_num 0))
    ==> real_add
        (real_mul (real_add (real_of_num n) (real_of_num 1))
        (sum (0..n)
        (\k.
             real_mul (real_neg (real_of_num 1) spow (real_of_num k))
             (real_mul (real_of_num (binom (n,k)))
             (real_mul (real_of_num (binom (n + x,n)))
             (real_mul (real_of_num x)
             (real_inv (real_add (real_of_num k) (real_of_num x)))))))))
        (real_mul (real_neg (real_add (real_of_num n) (real_of_num 1)))
        (sum (0..n + 1)
        (\k.
             real_mul (real_neg (real_of_num 1) spow (real_of_num k))
             (real_mul (real_of_num (binom (n + 1,k)))
             (real_mul (real_of_num (binom ((n + 1) + x,n + 1)))
             (real_mul (real_of_num x)
             (real_inv (real_add (real_of_num k) (real_of_num x))))))))) =
        (real_of_num 0) [1] by exec_tactic "ACCEPT_TAC (let ntm = parse_term \"n:num\"\nand stm =\n  parse_term\n    \"sum (0..n)\\n         (\\\\k. -- &1 spow &k * &(binom (n,k)) *\\n              &(binom (n + x,n)) * &x / (&k + &x))\"\nand atm = [parse_term \"~(&x = &0)\"] in\nWZ_PROVE ntm stm (parse_term \"(&k * (&x + &k)) / (&n - &k + &1)\")\n  [parse_term \"&n + &1\"; parse_term \"--(&n + &1)\"] atm)";
|miz});;

(* ------------------------------------------------------------------------- *)
(* Example 20. Factorial-binomial recurrence.                                *)
(* ------------------------------------------------------------------------- *)

let WZ_EXAMPLE_20 =
  (Miz3_inline.theorem "@binding:WZ/examples.ml:416:4:WZ_EXAMPLE_20:0" {miz|!n.
    real_add
    (real_mul
     (real_mul (real_add (real_of_num n) (real_of_num 1))
     (real_add (real_of_num n) (real_of_num 2)))
    (sum (0..n)
    (\k.
         real_mul (real_of_num (binom (n,k)))
         (real_mul (real_of_num (FACT k)) (real_of_num (FACT k))))))
    (real_add
     (real_mul
      (real_neg
      (real_pow (real_add (real_of_num n) (real_of_num 2)) 2))
     (sum (0..n + 1)
     (\k.
          real_mul (real_of_num (binom (n + 1,k)))
          (real_mul (real_of_num (FACT k)) (real_of_num (FACT k))))))
    (real_mul (real_of_num 1)
    (sum (0..n + 2)
    (\k.
         real_mul (real_of_num (binom (n + 2,k)))
         (real_mul (real_of_num (FACT k)) (real_of_num (FACT k))))))) =
    real_neg
    (real_mul
     (real_mul
      (real_neg
      (real_mul (real_add (real_of_num n) (real_of_num 1))
      (real_add (real_of_num n) (real_of_num 2))))
     (real_mul
      (real_inv
      (real_add (real_sub (real_of_num n) (real_of_num 0))
      (real_of_num 1)))
     (real_inv
     (real_add (real_sub (real_of_num n) (real_of_num 0))
     (real_of_num 2)))))
    (real_of_num 1)) [1] by exec_tactic "ACCEPT_TAC (let ntm = parse_term \"n:num\"\nand stm =\n  parse_term\n    \"sum (0..n)\\n         (\\\\k. &(binom (n,k)) * &(FACT k) * &(FACT k))\"\nand atm = [] in\nWZ_PROVE ntm stm\n  (parse_term \"--((&n + &1) * (&n + &2)) / ((&n - &k + &1) * (&n - &k + &2))\")\n  [parse_term \"(&n + &1) * (&n + &2)\";\n  parse_term \"--((&n + &2) pow 2)\";\n  parse_term \"&1\"] atm)";
|miz});;

(* ------------------------------------------------------------------------- *)
(* Example 21. Generalized binomial theorem.                                 *)
(* ------------------------------------------------------------------------- *)

let WZ_EXAMPLE_21 =
  (Miz3_inline.theorem "@binding:WZ/examples.ml:438:4:WZ_EXAMPLE_21:0" {miz|parameter x be real;
!n.
    ~(real_add x (real_of_num 1) = (real_of_num 0))
    ==> real_add
        (real_mul (real_of_num 1)
        (sum (0..n)
        (\k.
             real_mul (real_of_num (binom (n,k)))
             (real_mul (x spow (real_of_num k))
             (real_inv
             (real_add x (real_of_num 1) spow (real_of_num n)))))))
        (real_mul (real_neg (real_of_num 1))
        (sum (0..n + 1)
        (\k.
             real_mul (real_of_num (binom (n + 1,k)))
             (real_mul (x spow (real_of_num k))
             (real_inv
             (real_add x (real_of_num 1) spow (real_of_num (n + 1)))))))) =
        (real_of_num 0) [1] by exec_tactic "ACCEPT_TAC (let ntm = parse_term \"n:num\"\nand stm =\n  parse_term\n    \"sum (0..n)\\n         (\\\\k. &(binom (n,k)) * x spow &k / (x + &1) spow &n)\"\nand atm = [parse_term \"~(x + &1 = &0)\"] in\nWZ_PROVE ntm stm (parse_term \"&k / ((&n - &k + &1) * (x + &1))\")\n  [parse_term \"&1\"; parse_term \"-- &1\"] atm)";
|miz});;

(* ------------------------------------------------------------------------- *)
(* Example 22. Gould, identity 1.89.                                         *)
(* ------------------------------------------------------------------------- *)

let WZ_EXAMPLE_22 =
  (Miz3_inline.theorem "@binding:WZ/examples.ml:455:4:WZ_EXAMPLE_22:0" {miz|!n.
    ~(n = 0)
    ==> real_add
        (real_mul (real_of_num n)
        (sum (0..n)
        (\k.
             real_mul (real_of_num (binom (n,2 * k)))
             (real_mul (real_of_num 2)
             (real_inv ((real_of_num 2) spow (real_of_num n)))))))
        (real_mul (real_neg (real_of_num n))
        (sum (0..n + 1)
        (\k.
             real_mul (real_of_num (binom (n + 1,2 * k)))
             (real_mul (real_of_num 2)
             (real_inv ((real_of_num 2) spow (real_of_num (n + 1)))))))) =
        (real_of_num 0) [1] by exec_tactic "ACCEPT_TAC (let ntm = parse_term \"n:num\"\nand stm = parse_term \"sum (0..n) (\\\\k. &(binom (n,2 * k)) * &2 / &2 spow &n)\"\nand atm = [parse_term \"~(n = 0)\"] in\nWZ_PROVE ntm stm (parse_term \"(&k * (&2 * &k - &1)) / (&n - &2 * &k + &1)\")\n  [parse_term \"&n\"; parse_term \"-- &n\"] atm)";
|miz});;

(* ------------------------------------------------------------------------- *)
(* Example 23. Gould, identity 1.91.                                         *)
(* ------------------------------------------------------------------------- *)

let WZ_EXAMPLE_23 =
  (Miz3_inline.theorem "@binding:WZ/examples.ml:472:4:WZ_EXAMPLE_23:0" {miz|!n.
    real_add
    (real_mul
     (real_neg
     (real_add (real_mul (real_of_num 2) (real_of_num n))
     (real_of_num 1)))
    (sum (0..n)
    (\k.
         real_div (real_of_num (binom (2 * n + 1,2 * k + 1)))
         ((real_of_num 2) spow
          real_add (real_mul (real_of_num 2) (real_of_num n))
          (real_of_num 1)))))
    (real_mul
     (real_add (real_mul (real_of_num 2) (real_of_num n))
     (real_of_num 1))
    (sum (0..n + 1)
    (\k.
         real_div (real_of_num (binom (2 * (n + 1) + 1,2 * k + 1)))
         ((real_of_num 2) spow
          real_add (real_mul (real_of_num 2) (real_of_num (n + 1)))
          (real_of_num 1))))) =
    (real_of_num 0) [1] by exec_tactic "ACCEPT_TAC (let ntm = parse_term \"n:num\"\nand stm =\n  parse_term\n    \"sum (0..n)\\n         (\\\\k. &(binom (2 * n + 1,2 * k + 1)) /\\n              &2 spow (&2 * &n + &1))\"\nand atm = [] in\nWZ_PROVE ntm stm\n  (parse_term\n     \"--(&k * (&2 * &k + &1) * (&6 * &n - &4 * &k + &5)) /\\n(&4 * (&n - &k + &1) * (&2 * &n - &2 * &k + &1))\")\n  [parse_term \"--(&2 * &n + &1)\"; parse_term \"&2 * &n + &1\"] atm)";
|miz});;

(* ------------------------------------------------------------------------- *)
(* Example 24. Gould, identity 3.99.                                         *)
(* ------------------------------------------------------------------------- *)

let WZ_EXAMPLE_24 =
  (Miz3_inline.theorem "@binding:WZ/examples.ml:493:4:WZ_EXAMPLE_24:0" {miz|!n.
    real_add
    (real_mul (real_of_num 1)
    (sum (0..n)
    (\k.
         real_div
         (real_mul (real_of_num (binom (n,2 * k)))
         (real_mul (real_of_num (binom (2 * k,k)))
         ((real_of_num 2) spow (real_of_num n))))
         (real_mul ((real_of_num 4) spow (real_of_num k))
         (real_of_num (binom (2 * n,n)))))))
    (real_mul (real_neg (real_of_num 1))
    (sum (0..n + 1)
    (\k.
         real_div
         (real_mul (real_of_num (binom (n + 1,2 * k)))
         (real_mul (real_of_num (binom (2 * k,k)))
         ((real_of_num 2) spow (real_of_num (n + 1)))))
         (real_mul ((real_of_num 4) spow (real_of_num k))
         (real_of_num (binom (2 * (n + 1),n + 1))))))) =
    (real_of_num 0) [1] by exec_tactic "ACCEPT_TAC (let ntm = parse_term \"n:num\"\nand stm =\n  parse_term\n    \"sum (0..n)\\n         (\\\\k. (&(binom (n,2 * k)) * &(binom (2 * k,k)) *\\n               &2 spow &n) /\\n              (&4 spow &k * &(binom (2 * n,n))))\"\nand atm = [] in\nWZ_PROVE ntm stm\n  (parse_term \"(&4 * &k pow 2) / ((&n - &2 * &k + &1) * (&2 * &n + &1))\")\n  [parse_term \"&1\"; parse_term \"-- &1\"] atm)";
|miz});;

(* ------------------------------------------------------------------------- *)
(* Example 25. Gould, identity 6.30.                                         *)
(* ------------------------------------------------------------------------- *)

let WZ_EXAMPLE_25 =
  (Miz3_inline.theorem "@binding:WZ/examples.ml:514:4:WZ_EXAMPLE_25:0" {miz|parameter p be num;
!n.
    n < p
    ==> real_add
        (real_mul (real_neg (real_of_num 1))
        (sum (0..n)
        (\k.
             real_mul (real_pow (real_of_num (binom (n,k))) 2)
             (real_mul (real_of_num (binom (p + k,2 * n)))
             (real_pow
              (real_div (real_of_num 1) (real_of_num (binom (p,n))))
             2)))))
        (real_mul (real_of_num 1)
        (sum (0..n + 1)
        (\k.
             real_mul (real_pow (real_of_num (binom (n + 1,k))) 2)
             (real_mul (real_of_num (binom (p + k,2 * (n + 1))))
             (real_pow
              (real_div (real_of_num 1)
              (real_of_num (binom (p,n + 1))))
             2))))) =
        (real_of_num 0) [1] by exec_tactic "ACCEPT_TAC (let ntm = parse_term \"n:num\"\nand stm =\n  parse_term\n    \"sum (0..n)\\n         (\\\\k. &(binom (n,k)) pow 2 * &(binom (p + k,2 * n)) /\\n              &(binom (p,n)) pow 2)\"\nand atm = [parse_term \"n:num < p\"] in\nWZ_PROVE ntm stm\n  (parse_term\n     \"--(&k pow 2 *\\n   (&p - &2 * &n + &k) *\\n   (&3 * &n * &p - &2 * &k * &p +\\n    &3 * &p - &4 * &n pow 2 +\\n    &3 * &k * &n - &5 * &n +\\n    &k - &1)) /\\n(&2 * (&n - &k + &1) pow 2 * (&2 * &n + &1) * (&p - &n) pow 2)\")\n  [parse_term \"-- &1\"; parse_term \"&1\"] atm)";
|miz});;

(* ------------------------------------------------------------------------- *)
(* Example 26. Fourth-order Franel recurrence; Gould X.14.                   *)
(* ------------------------------------------------------------------------- *)

let WZ_EXAMPLE_26 =
  (Miz3_inline.theorem "@binding:WZ/examples.ml:537:4:WZ_EXAMPLE_26:0" {miz|!n.
    real_add
    (real_mul
     (real_mul (real_neg (real_of_num 4))
     (real_mul (real_add (real_of_num n) (real_of_num 1))
     (real_mul
      (real_add (real_mul (real_of_num 4) (real_of_num n))
      (real_of_num 3))
     (real_add (real_mul (real_of_num 4) (real_of_num n))
     (real_of_num 5)))))
    (sum (0..n) (\k. real_pow (real_of_num (binom (n,k))) 4)))
    (real_add
     (real_mul
      (real_mul (real_neg (real_of_num 2))
      (real_mul
       (real_add (real_mul (real_of_num 2) (real_of_num n))
       (real_of_num 3))
      (real_add (real_mul (real_of_num 3) (real_pow (real_of_num n) 2))
      (real_add (real_mul (real_of_num 9) (real_of_num n))
      (real_of_num 7)))))
     (sum (0..n + 1) (\k. real_pow (real_of_num (binom (n + 1,k))) 4)))
    (real_mul (real_pow (real_add (real_of_num n) (real_of_num 2)) 3)
    (sum (0..n + 2) (\k. real_pow (real_of_num (binom (n + 2,k))) 4)))) =
    (real_of_num 0) [1] by exec_tactic "ACCEPT_TAC (let ntm = parse_term \"n:num\"\nand stm = parse_term \"sum (0..n) (\\\\k. &(binom (n,k)) pow 4)\"\nand atm = [] in\nWZ_PROVE ntm stm\n  (parse_term\n     \"--(&k pow 4 *\\n   (&n + &1) *\\n   (&75 * &n pow 6 - &260 * &k * &n pow 5 +\\n    &725 * &n pow 5 +\\n    &374 * &k pow 2 * &n pow 4 - &2056 * &k * &n pow 4 +\\n    &2885 * &n pow 4 - &276 * &k pow 3 * &n pow 3 +\\n    &2314 * &k pow 2 * &n pow 3 - &6420 * &k * &n pow 3 +\\n    &6045 * &n pow 3 +\\n    &104 * &k pow 4 * &n pow 2 - &1244 * &k pow 3 * &n pow 2 +\\n    &5298 * &k pow 2 * &n pow 2 - &9892 * &k * &n pow 2 +\\n    &7030 * &n pow 2 - &16 * &k pow 5 * &n +\\n    &298 * &k pow 4 * &n - &1844 * &k pow 3 * &n +\\n    &5322 * &k pow 2 * &n - &7520 * &k * &n +\\n    &4300 * &n - &20 * &k pow 5 +\\n    &210 * &k pow 4 - &900 * &k pow 3 +\\n    &1980 * &k pow 2 - &2256 * &k +\\n    &1080)) /\\n((&n - &k + &1) pow 4 * (&n - &k + &2) pow 4)\")\n  [parse_term \"-- &4 * (&n + &1) * (&4 * &n + &3) * (&4 * &n + &5)\";\n  parse_term \"-- &2 * (&2 * &n + &3) * (&3 * &n pow 2 + &9 * &n + &7)\";\n  parse_term \"(&n + &2) pow 3\"] atm)";
|miz});;

(* ------------------------------------------------------------------------- *)
(* Example 27. Bruckman identity, following Gould.                           *)
(* ------------------------------------------------------------------------- *)

let WZ_EXAMPLE_27 =
  (Miz3_inline.theorem "@binding:WZ/examples.ml:570:4:WZ_EXAMPLE_27:0" {miz|!n.
    real_add
    (real_mul
     (real_add (real_mul (real_of_num 2) (real_of_num n))
     (real_of_num 3))
    (sum (0..n)
    (\k.
         real_mul
         (real_div
          (real_add (real_mul (real_of_num 2) (real_of_num n))
          (real_of_num 1))
         ((real_of_num 4) spow (real_of_num n)))
         (real_mul (real_of_num (binom (2 * n,n)))
         (real_mul (real_neg (real_of_num 1) spow (real_of_num k))
         (real_mul (real_of_num (binom (n,k)))
         (real_div ((real_of_num 2) spow (real_of_num k))
         (real_add (real_mul (real_of_num 2) (real_of_num k))
         (real_of_num 1)))))))))
    (real_add
     (real_mul (real_of_num 1)
     (sum (0..n + 1)
     (\k.
          real_mul
          (real_div
           (real_add (real_mul (real_of_num 2) (real_of_num (n + 1)))
           (real_of_num 1))
          ((real_of_num 4) spow (real_of_num (n + 1))))
          (real_mul (real_of_num (binom (2 * (n + 1),n + 1)))
          (real_mul (real_neg (real_of_num 1) spow (real_of_num k))
          (real_mul (real_of_num (binom (n + 1,k)))
          (real_div ((real_of_num 2) spow (real_of_num k))
          (real_add (real_mul (real_of_num 2) (real_of_num k))
          (real_of_num 1)))))))))
    (real_mul
     (real_mul (real_neg (real_of_num 2))
     (real_add (real_of_num n) (real_of_num 2)))
    (sum (0..n + 2)
    (\k.
         real_mul
         (real_div
          (real_add (real_mul (real_of_num 2) (real_of_num (n + 2)))
          (real_of_num 1))
         ((real_of_num 4) spow (real_of_num (n + 2))))
         (real_mul (real_of_num (binom (2 * (n + 2),n + 2)))
         (real_mul (real_neg (real_of_num 1) spow (real_of_num k))
         (real_mul (real_of_num (binom (n + 2,k)))
         (real_div ((real_of_num 2) spow (real_of_num k))
         (real_add (real_mul (real_of_num 2) (real_of_num k))
         (real_of_num 1)))))))))) =
    (real_of_num 0) [1] by exec_tactic "ACCEPT_TAC (let ntm = parse_term \"n:num\"\nand stm =\n  parse_term\n    \"sum (0..n)\\n         (\\\\k. ((&2 * &n + &1) / &4 spow &n) *\\n              &(binom (2 * n,n)) * -- &1 spow &k *\\n              &(binom (n,k)) * &2 spow &k / (&2 * &k + &1))\"\nand atm = [] in\nWZ_PROVE ntm stm\n  (parse_term\n     \"(&k * (&2 * &k + &1) * (&2 * &n + &3)) /\\n(&2 * (&n - &k + &1) * (&n - &k + &2))\")\n  [parse_term \"&2 * &n + &3\";\n  parse_term \"&1\";\n  parse_term \"-- &2 * (&n + &2)\"] atm)";
|miz});;

(* ------------------------------------------------------------------------- *)
(* Example 28. Sury, Corollary 2.2.                                          *)
(* ------------------------------------------------------------------------- *)

let WZ_EXAMPLE_28 =
  (Miz3_inline.theorem "@binding:WZ/examples.ml:591:4:WZ_EXAMPLE_28:0" {miz|parameter m be num;
!n.
    real_add
    (real_mul (real_add (real_of_num n) (real_of_num 1))
    (sum (0..n)
    (\k.
         real_mul
         (real_add (real_of_num n)
         (real_add (real_of_num m) (real_of_num 1)))
         (real_mul (real_of_num (binom (n + m,m)))
         (real_mul (real_neg (real_of_num 1) spow (real_of_num k))
         (real_div (real_of_num (binom (n,k)))
         (real_add (real_of_num m)
         (real_add (real_of_num k) (real_of_num 1)))))))))
    (real_mul (real_neg (real_add (real_of_num n) (real_of_num 1)))
    (sum (0..n + 1)
    (\k.
         real_mul
         (real_add (real_of_num (n + 1))
         (real_add (real_of_num m) (real_of_num 1)))
         (real_mul (real_of_num (binom ((n + 1) + m,m)))
         (real_mul (real_neg (real_of_num 1) spow (real_of_num k))
         (real_div (real_of_num (binom (n + 1,k)))
         (real_add (real_of_num m)
         (real_add (real_of_num k) (real_of_num 1))))))))) =
    (real_of_num 0) [1] by exec_tactic "ACCEPT_TAC (let ntm = parse_term \"n:num\"\nand stm =\n  parse_term\n    \"sum (0..n)\\n         (\\\\k. (&n + &m + &1) * &(binom (n + m,m)) *\\n              -- &1 spow &k * &(binom (n,k)) / (&m + &k + &1))\"\nand atm = [] in\nWZ_PROVE ntm stm (parse_term \"(&k * (&m + &k + &1)) / (&n - &k + &1)\")\n  [parse_term \"&n + &1\"; parse_term \"--(&n + &1)\"] atm)";
|miz});;

(* ------------------------------------------------------------------------- *)
(* Example 29. Amdeberhan and De Angelis identity.                           *)
(* ------------------------------------------------------------------------- *)

let WZ_EXAMPLE_29 =
  (Miz3_inline.theorem "@binding:WZ/examples.ml:611:4:WZ_EXAMPLE_29:0" {miz|!n.
    real_add
    (real_mul (real_neg (real_of_num 1))
    (sum (0..n)
    (\k.
         real_div
         (real_mul (real_of_num (binom (2 * n + 1,2 * k)))
         (real_div (real_of_num (binom (2 * k,k)))
         ((real_of_num 4) spow (real_of_num k))))
         (real_div (real_of_num (binom (4 * n + 1,2 * n)))
         ((real_of_num 4) spow (real_of_num n))))))
    (real_mul (real_of_num 1)
    (sum (0..n + 1)
    (\k.
         real_div
         (real_mul (real_of_num (binom (2 * (n + 1) + 1,2 * k)))
         (real_div (real_of_num (binom (2 * k,k)))
         ((real_of_num 4) spow (real_of_num k))))
         (real_div (real_of_num (binom (4 * (n + 1) + 1,2 * (n + 1))))
         ((real_of_num 4) spow (real_of_num (n + 1))))))) =
    (real_of_num 0) [1] by exec_tactic "ACCEPT_TAC (let ntm = parse_term \"n:num\"\nand stm =\n  parse_term\n    \"sum (0..n)\\n         (\\\\k. (&(binom (2 * n + 1,2 * k)) *\\n               &(binom (2 * k,k)) / &4 spow &k) /\\n              (&(binom (4 * n + 1,2 * n)) / &4 spow &n))\"\nand atm = [] in\nWZ_PROVE ntm stm\n  (parse_term\n     \"--(&2 *\\n   &k pow 2 *\\n   (&12 * &n pow 2 - &8 * &k * &n + &30 * &n - &10 * &k + &19)) /\\n((&n - &k + &1) * (&2 * &n - &2 * &k + &3) * (&4 * &n + &3) * (&4 * &n + &5))\")\n  [parse_term \"-- &1\"; parse_term \"&1\"] atm)";
|miz});;

(* ------------------------------------------------------------------------- *)
(* Example 30. Binomial convolution.                                         *)
(* ------------------------------------------------------------------------- *)

let WZ_EXAMPLE_30 =
  (Miz3_inline.theorem "@binding:WZ/examples.ml:635:4:WZ_EXAMPLE_30:0" {miz|parameter j be num;
!n.
    j <= n
    ==> real_add
        (real_mul (real_of_num 1)
        (sum (0..n)
        (\k.
             real_mul (real_of_num (binom (n,k)))
             (real_mul (real_of_num (binom (k,j)))
             (real_mul
              (real_div (real_of_num 1) (real_of_num (binom (n,j))))
             (real_inv
             ((real_of_num 2) spow
              real_sub (real_of_num n) (real_of_num j))))))))
        (real_mul (real_neg (real_of_num 1))
        (sum (0..n + 1)
        (\k.
             real_mul (real_of_num (binom (n + 1,k)))
             (real_mul (real_of_num (binom (k,j)))
             (real_mul
              (real_div (real_of_num 1)
              (real_of_num (binom (n + 1,j))))
             (real_inv
             ((real_of_num 2) spow
              real_sub (real_of_num (n + 1)) (real_of_num j)))))))) =
        real_neg
        (real_mul
         (real_mul (real_sub (real_of_num 0) (real_of_num j))
         (real_mul (real_div (real_of_num 1) (real_of_num 2))
         (real_inv
         (real_add (real_sub (real_of_num n) (real_of_num 0))
         (real_of_num 1)))))
        (real_mul (real_of_num 1)
        (real_mul (real_of_num (binom (0,j)))
        (real_mul
         (real_div (real_of_num 1) (real_of_num (binom (n,j))))
        (real_inv
        ((real_of_num 2) spow real_sub (real_of_num n) (real_of_num j))))))) [1] by exec_tactic "ACCEPT_TAC (let ntm = parse_term \"n:num\"\nand stm =\n  parse_term\n    \"sum (0..n)\\n         (\\\\k. &(binom (n,k)) * &(binom (k,j)) /\\n              (&(binom (n,j)) * &2 spow (&n - &j)))\"\nand atm = [parse_term \"j:num <= n\"] in\nWZ_PROVE ntm stm (parse_term \"(&k - &j) / (&2 * (&n - &k + &1))\")\n  [parse_term \"&1\"; parse_term \"-- &1\"] atm)";
|miz});;

(* ------------------------------------------------------------------------- *)
(* Example 31. Polya-Szego identity; Riordan, p. 5.                          *)
(* ------------------------------------------------------------------------- *)

let WZ_EXAMPLE_31 =
  (Miz3_inline.theorem "@binding:WZ/examples.ml:653:4:WZ_EXAMPLE_31:0" {miz|!n.
    real_add
    (real_mul (real_neg (real_of_num 1))
    (sum (0..n)
    (\k.
         real_div
         (real_mul
          (real_neg (real_of_num 1) spow
           real_sub (real_of_num n) (real_of_num k))
         (real_mul ((real_of_num 4) spow (real_of_num k))
         (real_of_num (binom (n + k + 1,2 * k + 1)))))
         (real_add (real_of_num n) (real_of_num 1)))))
    (real_mul (real_of_num 1)
    (sum (0..n + 1)
    (\k.
         real_div
         (real_mul
          (real_neg (real_of_num 1) spow
           real_sub (real_of_num (n + 1)) (real_of_num k))
         (real_mul ((real_of_num 4) spow (real_of_num k))
         (real_of_num (binom ((n + 1) + k + 1,2 * k + 1)))))
         (real_add (real_of_num (n + 1)) (real_of_num 1))))) =
    (real_of_num 0) [1] by exec_tactic "ACCEPT_TAC (let ntm = parse_term \"n:num\"\nand stm =\n  parse_term\n    \"sum (0..n)\\n         (\\\\k. (-- &1 spow (&n - &k) * &4 spow &k *\\n               &(binom (n + k + 1,2 * k + 1))) / (&n + &1))\"\nand atm = [] in\nWZ_PROVE ntm stm\n  (parse_term \"(&k * (&2 * &k + &1)) / ((&n + &2) * (&n - &k + &1))\")\n  [parse_term \"-- &1\"; parse_term \"&1\"] atm)";
|miz});;

(* ------------------------------------------------------------------------- *)
(* Example 32. Riordan, p. 10.                                               *)
(* ------------------------------------------------------------------------- *)

let WZ_EXAMPLE_32 =
  (Miz3_inline.theorem "@binding:WZ/examples.ml:673:4:WZ_EXAMPLE_32:0" {miz|parameter p d be num;
!n.
    p + d <= n
    ==> real_add
        (real_mul (real_neg (real_of_num 1))
        (sum (0..n)
        (\k.
             real_mul
             (real_neg (real_of_num 1) spow
              real_add (real_of_num k) (real_of_num d))
             (real_mul (real_of_num (binom (d,k)))
             (real_mul (real_of_num (binom (n + k,p + k)))
             (real_div (real_of_num 1) (real_of_num (binom (n,p + d)))))))))
        (real_mul (real_of_num 1)
        (sum (0..n + 1)
        (\k.
             real_mul
             (real_neg (real_of_num 1) spow
              real_add (real_of_num k) (real_of_num d))
             (real_mul (real_of_num (binom (d,k)))
             (real_mul (real_of_num (binom ((n + 1) + k,p + k)))
             (real_div (real_of_num 1)
             (real_of_num (binom (n + 1,p + d))))))))) =
        (real_of_num 0) [1] by exec_tactic "ACCEPT_TAC (let ntm = parse_term \"n:num\"\nand stm =\n  parse_term\n    \"sum (0..n)\\n         (\\\\k. -- &1 spow (&k + &d) * &(binom (d,k)) *\\n              &(binom (n + k,p + k)) / &(binom (n,p + d)))\"\nand atm = [parse_term \"p + d:num <= n\"] in\nWZ_PROVE ntm stm\n  (parse_term \"--(&k * (&p + &k)) / ((&n + &1) * (&p - &n - &1))\")\n  [parse_term \"-- &1\"; parse_term \"&1\"] atm)";
|miz});;

(* ------------------------------------------------------------------------- *)
(* Example 33. Riordan, p. 15, identity (10).                                *)
(* ------------------------------------------------------------------------- *)

let WZ_EXAMPLE_33 =
  (Miz3_inline.theorem "@binding:WZ/examples.ml:692:4:WZ_EXAMPLE_33:0" {miz|parameter p q be num;
!n.
    p <= n /\ q <= n
    ==> real_add
        (real_mul (real_neg (real_of_num 1))
        (sum (:num)
        (\k.
             real_mul (real_of_num (binom (p,k)))
             (real_mul (real_of_num (binom (q,k)))
             (real_mul (real_of_num (binom (n + k,p + q)))
             (real_mul
              (real_div (real_of_num 1) (real_of_num (binom (n,p))))
             (real_div (real_of_num 1) (real_of_num (binom (n,q))))))))))
        (real_mul (real_of_num 1)
        (sum (:num)
        (\k.
             real_mul (real_of_num (binom (p,k)))
             (real_mul (real_of_num (binom (q,k)))
             (real_mul (real_of_num (binom ((n + 1) + k,p + q)))
             (real_mul
              (real_div (real_of_num 1)
              (real_of_num (binom (n + 1,p))))
             (real_div (real_of_num 1) (real_of_num (binom (n + 1,q)))))))))) =
        (real_of_num 0) [1] by exec_tactic "ACCEPT_TAC (let ntm = parse_term \"n:num\"\nand stm =\n  parse_term\n    \"sum UNIV\\n         (\\\\k. &(binom (p,k)) * &(binom (q,k)) *\\n              &(binom (n + k,p + q)) /\\n              (&(binom (n,p)) * &(binom (n,q))))\"\nand atm = [parse_term \"p:num <= n\"; parse_term \"q:num <= n\"] in\nWZ_PROVE ntm stm (parse_term \"&k pow 2 / (&n + &1) pow 2\")\n  [parse_term \"-- &1\"; parse_term \"&1\"] atm)";
|miz});;

(* ------------------------------------------------------------------------- *)
(* Example 34. Riordan, p. 36.                                               *)
(* ------------------------------------------------------------------------- *)

let WZ_EXAMPLE_34 =
  (Miz3_inline.theorem "@binding:WZ/examples.ml:711:4:WZ_EXAMPLE_34:0" {miz|parameter m be num;
!n.
    n < m
    ==> real_add
        (real_mul
         (real_add (real_mul (real_of_num 2) (real_of_num n))
         (real_of_num 1))
        (sum (0..n)
        (\k.
             real_mul (real_of_num (binom (2 * n + 1,2 * k)))
             (real_mul (real_of_num (binom (m + k,2 * n)))
             (real_div (real_of_num 1)
             (real_of_num (binom (2 * m + 1,2 * n))))))))
        (real_mul
         (real_neg
         (real_add (real_mul (real_of_num 2) (real_of_num n))
         (real_of_num 1)))
        (sum (0..n + 1)
        (\k.
             real_mul (real_of_num (binom (2 * (n + 1) + 1,2 * k)))
             (real_mul (real_of_num (binom (m + k,2 * (n + 1))))
             (real_div (real_of_num 1)
             (real_of_num (binom (2 * m + 1,2 * (n + 1))))))))) =
        (real_of_num 0) [1] by exec_tactic "ACCEPT_TAC (let ntm = parse_term \"n:num\"\nand stm =\n  parse_term\n    \"sum (0..n)\\n         (\\\\k. &(binom (2 * n + 1,2 * k)) *\\n              &(binom (m + k,2 * n)) /\\n              &(binom (2 * m + 1,2 * n)))\"\nand atm = [parse_term \"n:num < m\"] in\nWZ_PROVE ntm stm\n  (parse_term\n     \"(&k *\\n (&2 * &k - &1) *\\n (&2 * &n - &m - &k) *\\n (&8 * &n pow 2 - &6 * &m * &n - &6 * &k * &n +\\n  &10 * &n +\\n  &4 * &k * &m - &7 * &m - &k +\\n  &1)) /\\n(&2 *\\n (&n - &k + &1) *\\n (&n - &m) *\\n (&2 * &n - &2 * &k + &3) *\\n (&2 * &n - &2 * &m - &1))\")\n  [parse_term \"&2 * &n + &1\"; parse_term \"--(&2 * &n + &1)\"] atm)";
|miz});;

(* ------------------------------------------------------------------------- *)
(* Example 35. Gould, identity 1.45.                                         *)
(* ------------------------------------------------------------------------- *)

let WZ_EXAMPLE_35 =
  (Miz3_inline.theorem "@binding:WZ/examples.ml:736:4:WZ_EXAMPLE_35:0" {miz|!n.
    ~((real_of_num n) = (real_of_num 0))
    ==> real_add
        (real_mul (real_add (real_of_num n) (real_of_num 1))
        (sum (:num)
        (\k.
             real_mul
             (real_neg (real_of_num 1) spow
              real_add (real_of_num k) (real_of_num 1))
             (real_mul (real_of_num (binom (n,k + 1)))
             (real_inv (real_add (real_of_num k) (real_of_num 1)))))))
        (real_mul (real_neg (real_add (real_of_num n) (real_of_num 1)))
        (sum (:num)
        (\k.
             real_mul
             (real_neg (real_of_num 1) spow
              real_add (real_of_num k) (real_of_num 1))
             (real_mul (real_of_num (binom (n + 1,k + 1)))
             (real_inv (real_add (real_of_num k) (real_of_num 1))))))) =
        real_neg
        (real_mul
         (real_mul (real_of_num 1)
         (real_inv (real_sub (real_of_num n) (real_of_num 0))))
        (real_mul (real_neg (real_of_num 1) spow (real_of_num 1))
        (real_mul (real_of_num (binom (n,1))) (real_of_num 1)))) [1] by exec_tactic "ACCEPT_TAC (let ntm = parse_term \"n:num\"\nand stm =\n  parse_term\n    \"sum UNIV\\n         (\\\\k. -- &1 spow (&k + &1) *\\n              &(binom (n,k + 1)) / (&k + &1))\"\nand atm = [parse_term \"~(&n = &0)\"] in\nWZ_PROVE ntm stm (parse_term \"(&k + &1) pow 2 / (&n - &k)\")\n  [parse_term \"&n + &1\"; parse_term \"--(&n + &1)\"] atm)";
|miz});;

(* ------------------------------------------------------------------------- *)
(* Example 36. Gould, identity 1.94.                                         *)
(* ------------------------------------------------------------------------- *)

let WZ_EXAMPLE_36 =
  (Miz3_inline.theorem "@binding:WZ/examples.ml:754:4:WZ_EXAMPLE_36:0" {miz|!n.
    real_add
    (real_mul (real_pow (real_of_num 2) 2)
    (sum (0..n)
    (\k.
         real_mul (real_neg (real_of_num 1) spow (real_of_num k))
         (real_of_num (binom (2 * n + 1,2 * k))))))
    (real_add
     (real_mul (real_of_num 0)
     (sum (0..n + 1)
     (\k.
          real_mul (real_neg (real_of_num 1) spow (real_of_num k))
          (real_of_num (binom (2 * (n + 1) + 1,2 * k))))))
    (real_mul (real_of_num 1)
    (sum (0..n + 2)
    (\k.
         real_mul (real_neg (real_of_num 1) spow (real_of_num k))
         (real_of_num (binom (2 * (n + 2) + 1,2 * k))))))) =
    (real_of_num 0) [1] by exec_tactic "ACCEPT_TAC (let ntm = parse_term \"n:num\"\nand stm =\n  parse_term\n    \"sum (0..n)\\n         (\\\\k. -- &1 spow &k * &(binom (2 * n + 1,2 * k)))\"\nand atm = [] in\nWZ_PROVE ntm stm\n  (parse_term\n     \"--(&k *\\n   (&2 * &k - &1) *\\n   (&10 * &n pow 2 - &12 * &k * &n +\\n    &37 * &n +\\n    &4 * &k pow 2 - &22 * &k +\\n    &33)) /\\n((&n - &k + &1) *\\n (&n - &k + &2) *\\n (&2 * &n - &2 * &k + &3) *\\n (&2 * &n - &2 * &k + &5))\")\n  [parse_term \"&2 pow 2\"; parse_term \"&0\"; parse_term \"&1\"] atm)";
|miz});;

(* ------------------------------------------------------------------------- *)
(* Example 37. Gould, identity 1.100.                                        *)
(* ------------------------------------------------------------------------- *)

let WZ_EXAMPLE_37 =
  (Miz3_inline.theorem "@binding:WZ/examples.ml:777:4:WZ_EXAMPLE_37:0" {miz|!n.
    real_add
    (real_mul (real_neg (real_of_num n))
    (sum (0..n)
    (\k.
         real_mul (real_of_num (binom (2 * n + 1,2 * k + 1)))
         (real_div (real_of_num k)
         (real_mul
          (real_sub (real_mul (real_of_num 2) (real_of_num n))
          (real_of_num 1))
         ((real_of_num 4) spow
          real_sub (real_of_num n) (real_of_num 1)))))))
    (real_mul (real_of_num n)
    (sum (0..n + 1)
    (\k.
         real_mul (real_of_num (binom (2 * (n + 1) + 1,2 * k + 1)))
         (real_div (real_of_num k)
         (real_mul
          (real_sub (real_mul (real_of_num 2) (real_of_num (n + 1)))
          (real_of_num 1))
         ((real_of_num 4) spow
          real_sub (real_of_num (n + 1)) (real_of_num 1))))))) =
    (real_of_num 0) [1] by exec_tactic "ACCEPT_TAC (let ntm = parse_term \"n:num\"\nand stm =\n  parse_term\n    \"sum (0..n)\\n         (\\\\k. &(binom (2 * n + 1,2 * k + 1)) * &k /\\n              ((&2 * &n - &1) * &4 spow (&n - &1)))\"\nand atm = [] in\nWZ_PROVE ntm stm\n  (parse_term\n     \"--((&k - &1) *\\n   (&2 * &k + &1) *\\n   (&6 * &n pow 2 - &4 * &k * &n + &7 * &n - &2 * &k + &1)) /\\n(&4 * (&n - &k + &1) * (&2 * &n + &1) * (&2 * &n - &2 * &k + &1))\")\n  [parse_term \"-- &n\"; parse_term \"&n\"] atm)";
|miz});;

(* ------------------------------------------------------------------------- *)
(* Example 38. Gould, identity 3.34.                                         *)
(* ------------------------------------------------------------------------- *)

let WZ_EXAMPLE_38 =
  (Miz3_inline.theorem "@binding:WZ/examples.ml:800:4:WZ_EXAMPLE_38:0" {miz|parameter x be num;
!n.
    n < x
    ==> real_add
        (real_mul (real_neg (real_of_num 2))
        (sum (:num)
        (\k.
             real_mul
             (real_mul (real_neg (real_of_num 1) spow (real_of_num k))
             (real_mul (real_of_num (binom (x,k)))
             (rbinom
             ((real_of_num x),
              real_sub (real_mul (real_of_num 2) (real_of_num n))
              (real_of_num k)))))
             (real_mul
              (real_inv
              (real_neg (real_of_num 1) spow (real_of_num n)))
             (real_div (real_of_num 1) (real_of_num (binom (x,n))))))))
        (real_mul (real_of_num 2)
        (sum (:num)
        (\k.
             real_mul
             (real_mul (real_neg (real_of_num 1) spow (real_of_num k))
             (real_mul (real_of_num (binom (x,k)))
             (rbinom
             ((real_of_num x),
              real_sub (real_mul (real_of_num 2) (real_of_num (n + 1)))
              (real_of_num k)))))
             (real_mul
              (real_inv
              (real_neg (real_of_num 1) spow (real_of_num (n + 1))))
             (real_div (real_of_num 1) (real_of_num (binom (x,n + 1)))))))) =
        (real_of_num 0) [1] by exec_tactic "ACCEPT_TAC (let ntm = parse_term \"n:num\"\nand stm =\n  parse_term\n    \"sum (:num)\\n         (\\\\k. (-- &1 spow &k * &(binom (x,k)) *\\n               rbinom (&x,&2 * &n - &k)) /\\n              (-- &1 spow &n * &(binom (x,n))))\"\nand atm = [parse_term \"n:num < x\"] in\nWZ_PROVE ntm stm\n  (parse_term\n     \"(&k * (&x + &1) * (&x - &2 * &n + &k)) /\\n((&2 * &n - &k + &1) * (&2 * &n - &k + &2) * (&x - &n))\")\n  [parse_term \"-- &2\"; parse_term \"&2\"] atm)";
|miz});;

(* ------------------------------------------------------------------------- *)
(* Example 39. Gould, identity 7.12.                                         *)
(* ------------------------------------------------------------------------- *)

let WZ_EXAMPLE_39 =
  (Miz3_inline.theorem "@binding:WZ/examples.ml:822:4:WZ_EXAMPLE_39:0" {miz|!n.
    0 < n
    ==> real_add
        (real_mul (real_neg (real_of_num 1))
        (sum (0..n)
        (\k.
             real_mul
             (real_mul (real_of_num n)
             (real_mul (real_neg (real_of_num 1) spow (real_of_num k))
             (real_mul (real_of_num (binom (n,k)))
             (real_mul (real_of_num (binom (n + k,k)))
             ((real_of_num 4) spow (real_of_num k))))))
             (real_mul
              (real_inv
              (real_neg (real_of_num 1) spow (real_of_num n)))
             (real_mul
              (real_div (real_of_num 1)
              (real_of_num (binom (2 * k,k))))
             (real_inv (real_add (real_of_num n) (real_of_num k))))))))
        (real_mul (real_of_num 1)
        (sum (0..n + 1)
        (\k.
             real_mul
             (real_mul (real_of_num (n + 1))
             (real_mul (real_neg (real_of_num 1) spow (real_of_num k))
             (real_mul (real_of_num (binom (n + 1,k)))
             (real_mul (real_of_num (binom ((n + 1) + k,k)))
             ((real_of_num 4) spow (real_of_num k))))))
             (real_mul
              (real_inv
              (real_neg (real_of_num 1) spow (real_of_num (n + 1))))
             (real_mul
              (real_div (real_of_num 1)
              (real_of_num (binom (2 * k,k))))
             (real_inv
             (real_add (real_of_num (n + 1)) (real_of_num k)))))))) =
        (real_of_num 0) [1] by exec_tactic "ACCEPT_TAC (let ntm = parse_term \"n:num\"\nand stm =\n  parse_term\n    \"sum (0..n)\\n         (\\\\k. (&n * -- &1 spow &k * &(binom (n,k)) *\\n               &(binom (n + k,k)) * &4 spow &k) /\\n              (-- &1 spow &n * &(binom (2 * k,k)) *\\n               (&n + &k)))\"\nand atm = [parse_term \"0 < n\"] in\nWZ_PROVE ntm stm (parse_term \"(&k * (&2 * &k - &1)) / (&n * (&n - &k + &1))\")\n  [parse_term \"-- &1\"; parse_term \"&1\"] atm)";
|miz});;

(* ------------------------------------------------------------------------- *)
(* Example 40. Gould, identity 3.106.                                        *)
(* ------------------------------------------------------------------------- *)

let WZ_EXAMPLE_40 =
  (Miz3_inline.theorem "@binding:WZ/examples.ml:843:4:WZ_EXAMPLE_40:0" {miz|!n.
    real_add
    (real_mul
     (real_mul (real_of_num 32)
     (real_mul (real_pow (real_add (real_of_num n) (real_of_num 1)) 2)
     (real_add (real_mul (real_of_num 5) (real_of_num n))
     (real_of_num 9))))
    (sum (0..2 * n)
    (\k.
         real_div
         (real_mul (real_neg (real_of_num 1) spow (real_of_num k))
         (real_mul (real_of_num (binom (2 * n,k)))
         (real_mul (real_of_num (binom (2 * n + 2 * k,n + k)))
         ((real_of_num 2) spow
          real_sub (real_mul (real_of_num 2) (real_of_num n))
          (real_of_num k)))))
         (real_of_num (binom (2 * n,n))))))
    (real_add
     (real_mul
      (real_mul (real_neg (real_of_num 4))
      (real_add
       (real_mul (real_of_num 145) (real_pow (real_of_num n) 3))
      (real_add
       (real_mul (real_of_num 551) (real_pow (real_of_num n) 2))
      (real_add (real_mul (real_of_num 665) (real_of_num n))
      (real_of_num 256)))))
     (sum (0..2 * (n + 1))
     (\k.
          real_div
          (real_mul (real_neg (real_of_num 1) spow (real_of_num k))
          (real_mul (real_of_num (binom (2 * (n + 1),k)))
          (real_mul
           (real_of_num (binom (2 * (n + 1) + 2 * k,(n + 1) + k)))
          ((real_of_num 2) spow
           real_sub (real_mul (real_of_num 2) (real_of_num (n + 1)))
           (real_of_num k)))))
          (real_of_num (binom (2 * (n + 1),n + 1))))))
    (real_mul
     (real_mul (real_of_num 3)
     (real_mul
      (real_add (real_mul (real_of_num 3) (real_of_num n))
      (real_of_num 4))
     (real_mul
      (real_add (real_mul (real_of_num 3) (real_of_num n))
      (real_of_num 5))
     (real_add (real_mul (real_of_num 5) (real_of_num n))
     (real_of_num 4)))))
    (sum (0..2 * (n + 2))
    (\k.
         real_div
         (real_mul (real_neg (real_of_num 1) spow (real_of_num k))
         (real_mul (real_of_num (binom (2 * (n + 2),k)))
         (real_mul
          (real_of_num (binom (2 * (n + 2) + 2 * k,(n + 2) + k)))
         ((real_of_num 2) spow
          real_sub (real_mul (real_of_num 2) (real_of_num (n + 2)))
          (real_of_num k)))))
         (real_of_num (binom (2 * (n + 2),n + 2))))))) =
    (real_of_num 0) [1] by exec_tactic "ACCEPT_TAC (let ntm = parse_term \"n:num\"\nand stm =\n  parse_term\n    \"sum (0..2 * n)\\n         (\\\\k. (-- &1 spow &k * &(binom (2 * n,k)) *\\n               &(binom (2 * n + 2 * k,n + k)) *\\n               &2 spow (&2 * &n - &k)) /\\n              &(binom (2 * n,n)))\"\nand atm = [] in\nWZ_PROVE ntm stm\n  (parse_term\n     \"--(&32 *\\n   &k *\\n   (&n + &1) pow 2 *\\n   (&250 * &k * &n pow 4 - &250 * &n pow 4 +\\n    &270 * &k pow 2 * &n pow 3 +\\n    &1015 * &k * &n pow 3 - &1275 * &n pow 3 +\\n    &15 * &k pow 3 * &n pow 2 +\\n    &1016 * &k pow 2 * &n pow 2 +\\n    &1393 * &k * &n pow 2 - &2385 * &n pow 2 - &5 * &k pow 4 * &n +\\n    &57 * &k pow 3 * &n +\\n    &1195 * &k pow 2 * &n +\\n    &737 * &k * &n - &1940 * &n - &9 * &k pow 4 +\\n    &54 * &k pow 3 +\\n    &431 * &k pow 2 +\\n    &112 * &k - &576)) /\\n((&n + &k + &1) *\\n (&2 * &n - &k + &1) *\\n (&2 * &n - &k + &2) *\\n (&2 * &n - &k + &3) *\\n (&2 * &n - &k + &4))\")\n  [parse_term \"&32 * (&n + &1) pow 2 * (&5 * &n + &9)\";\n  parse_term \"-- &4 * (&145 * &n pow 3 + &551 * &n pow 2 + &665 * &n + &256)\";\n  parse_term \"&3 * (&3 * &n + &4) * (&3 * &n + &5) * (&5 * &n + &4)\"] atm)";
|miz});;

(* ------------------------------------------------------------------------- *)
(* Example 41. Gould, identity 3.48.                                         *)
(* ------------------------------------------------------------------------- *)

let WZ_EXAMPLE_41 =
  (Miz3_inline.theorem "@binding:WZ/examples.ml:880:4:WZ_EXAMPLE_41:0" {miz|parameter x r be num;
!n.
    n + r < x
    ==> real_add
        (real_mul (real_neg (real_of_num 1))
        (sum (0..n)
        (\k.
             real_mul
             (real_mul (real_neg (real_of_num 1) spow (real_of_num k))
             (real_mul (real_of_num (binom (n,k)))
             (real_of_num (binom (x + k,r + k)))))
             (real_mul
              (real_inv
              (real_neg (real_of_num 1) spow (real_of_num n)))
             (real_div (real_of_num 1) (real_of_num (binom (x,n + r))))))))
        (real_mul (real_of_num 1)
        (sum (0..n + 1)
        (\k.
             real_mul
             (real_mul (real_neg (real_of_num 1) spow (real_of_num k))
             (real_mul (real_of_num (binom (n + 1,k)))
             (real_of_num (binom (x + k,r + k)))))
             (real_mul
              (real_inv
              (real_neg (real_of_num 1) spow (real_of_num (n + 1))))
             (real_div (real_of_num 1)
             (real_of_num (binom (x,(n + 1) + r)))))))) =
        (real_of_num 0) [1] by exec_tactic "ACCEPT_TAC (let ntm = parse_term \"n:num\"\nand stm =\n  parse_term\n    \"sum (0..n)\\n         (\\\\k. (-- &1 spow &k * &(binom (n,k)) *\\n               &(binom (x + k,r + k))) /\\n              (-- &1 spow &n * &(binom (x,n + r))))\"\nand atm = [parse_term \"n + r:num < x\"] in\nWZ_PROVE ntm stm\n  (parse_term \"(&k * (&r + &k)) / ((&n - &k + &1) * (&x - &r - &n))\")\n  [parse_term \"-- &1\"; parse_term \"&1\"] atm)";
|miz});;

(* ------------------------------------------------------------------------- *)
(* Example 42. Gould, identity 6.37.                                         *)
(* ------------------------------------------------------------------------- *)

let WZ_EXAMPLE_42 =
  (Miz3_inline.theorem "@binding:WZ/examples.ml:901:4:WZ_EXAMPLE_42:0" {miz|!n.
    real_add
    (real_mul (real_neg (real_of_num 1))
    (sum (0..n)
    (\k.
         real_div
         (real_mul (real_pow (real_of_num (binom (n,k))) 2)
         (real_of_num (binom (3 * n + k,2 * n))))
         (real_pow (real_of_num (binom (3 * n,n))) 2))))
    (real_mul (real_of_num 1)
    (sum (0..n + 1)
    (\k.
         real_div
         (real_mul (real_pow (real_of_num (binom (n + 1,k))) 2)
         (real_of_num (binom (3 * (n + 1) + k,2 * (n + 1)))))
         (real_pow (real_of_num (binom (3 * (n + 1),n + 1))) 2)))) =
    (real_of_num 0) [1] by exec_tactic "ACCEPT_TAC (let ntm = parse_term \"n:num\"\nand stm =\n  parse_term\n    \"sum (0..n)\\n         (\\\\k. (&(binom (n,k)) pow 2 *\\n               &(binom (3 * n + k,2 * n))) /\\n              &(binom (3 * n,n)) pow 2)\"\nand atm = [] in\nWZ_PROVE ntm stm\n  (parse_term\n     \"--(&k pow 2 *\\n   (&207 * &n pow 4 +\\n    &66 * &k * &n pow 3 +\\n    &468 * &n pow 3 - &145 * &k pow 2 * &n pow 2 +\\n    &294 * &k * &n pow 2 +\\n    &340 * &n pow 2 - &186 * &k pow 2 * &n +\\n    &294 * &k * &n +\\n    &78 * &n - &59 * &k pow 2 +\\n    &84 * &k - &1)) /\\n(&9 * (&n - &k + &1) pow 2 * (&3 * &n + &1) pow 2 * (&3 * &n + &2) pow 2)\")\n  [parse_term \"-- &1\"; parse_term \"&1\"] atm)";
|miz});;

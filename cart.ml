(* ========================================================================= *)
(* Definition of finite Cartesian product types.                             *)
(*                                                                           *)
(*              (c) Copyright, John Harrison 1998-2007                       *)
(*     (c) Copyright, Andrea Gabrielli, Marco Maggesi 2017-2018              *)
(* ========================================================================= *)

needs "iterate.ml";;

(* ------------------------------------------------------------------------- *)
(* Association of a number with an indexing type.                            *)
(* ------------------------------------------------------------------------- *)

let dimindex = new_definition
  `dimindex(s:A->bool) = if FINITE(:A) then CARD(:A) else 1`;;

let DIMINDEX_NONZERO = Miz3_inline.prove
 (`!s:A->bool. ~(dimindex(s) = 0)`,
  ("@binding:cart.ml:17:4:DIMINDEX_NONZERO:0", {miz|!(s:A->bool). (~(dimindex s = 0))
proof
  let s be A->bool;
  ~((if FINITE (:A) then CARD (:A) else 1) = 0) [sufficient]
  proof
    cases;
    suppose FINITE (:A) [case_hyp];
      ~(CARD (:A) = 0) [reduced] by (ASM_SIMP_TAC [CARD_EQ_0; ARITH] THEN SET_TAC []), case_hyp;
    qed by REWRITE_TAC, case_hyp, reduced;
    suppose ~FINITE (:A) [case_hyp2];
    qed by ASM_SIMP_TAC [CARD_EQ_0; ARITH], case_hyp2;
  end;
qed by REWRITE_TAC [dimindex], sufficient;
|miz}));;

let DIMINDEX_GE_1 = Miz3_inline.prove
 (`!s:A->bool. 1 <= dimindex(s)`,
  ("@binding:cart.ml:22:4:DIMINDEX_GE_1:0", {miz|!(s:A->bool). (1 <= dimindex s) by REWRITE_TAC [ARITH_RULE (parse_term "1 <= x <=> ~(x = 0)"); DIMINDEX_NONZERO];
|miz}));;

let DIMINDEX_UNIV = Miz3_inline.prove
 (`!s. dimindex(s:A->bool) = dimindex(:A)`,
  ("@binding:cart.ml:26:4:DIMINDEX_UNIV:0", {miz|!(s:A->bool). (dimindex s = dimindex (:A)) by REWRITE_TAC [dimindex];
|miz}));;

let DIMINDEX_UNIQUE = Miz3_inline.prove
 (`(:A) HAS_SIZE n ==> dimindex(:A) = n`,
  ("@binding:cart.ml:30:4:DIMINDEX_UNIQUE:0", {miz|parameter n be num;
(:A) HAS_SIZE n ==> dimindex (:A) = n by MESON_TAC [dimindex; HAS_SIZE];
|miz}));;

let UNIV_HAS_SIZE_DIMINDEX = Miz3_inline.prove
 (`(:N) HAS_SIZE dimindex (:N) <=> FINITE(:N)`,
  ("@binding:cart.ml:34:4:UNIV_HAS_SIZE_DIMINDEX:0", {miz|(:N) HAS_SIZE dimindex (:N) <=> FINITE (:N) by MESON_TAC [HAS_SIZE; dimindex];
|miz}));;

let HAS_SIZE_1 = Miz3_inline.prove
 (`(:1) HAS_SIZE 1`,
  ("@binding:cart.ml:38:4:HAS_SIZE_1:0", {miz|(:1) HAS_SIZE 1
proof
  (:1) = {one} [first] by (REWRITE_TAC [EXTENSION; IN_UNIV; IN_SING] THEN MESON_TAC [one]);
  {one} HAS_SIZE 1 [second] by SIMP_TAC [NOT_IN_EMPTY; HAS_SIZE; FINITE_RULES; CARD_CLAUSES; ARITH];
qed by SUBGOAL_THEN (parse_term "(:1) = {one}") SUBST1_TAC, first, second;
|miz}));;

let NUMSEG_LT_DIMINDEX = Miz3_inline.prove
 (`{i | i < dimindex(:N)} = 0..dimindex(:N)-1`,
  ("@binding:cart.ml:44:4:NUMSEG_LT_DIMINDEX:0", {miz|{i | i < dimindex (:N)} = 0..dimindex (:N) - 1 by REWRITE_TAC [NUMSEG_LT; DIMINDEX_NONZERO];
|miz}));;

let DIMINDEX_1 = (Miz3_inline.theorem "@binding:cart.ml:48:4:DIMINDEX_1:0" {miz|(dimindex:(1->bool)->num) (:1) = 1 [1] by ACCEPT_TAC (MATCH_MP DIMINDEX_UNIQUE HAS_SIZE_1);
|miz});;

(* ------------------------------------------------------------------------- *)
(* An indexing type with that size, parametrized by base type.               *)
(* ------------------------------------------------------------------------- *)

let finite_image_tybij =
  new_type_definition "finite_image" ("finite_index","dest_finite_image")
  (prove
   (`?x. x IN 1..dimindex(:A)`,
    EXISTS_TAC `1` THEN REWRITE_TAC[IN_NUMSEG; LE_REFL; DIMINDEX_GE_1]));;

let FINITE_IMAGE_IMAGE = Miz3_inline.prove
 (`UNIV:(A)finite_image->bool = IMAGE finite_index (1..dimindex(:A))`,
  ("@binding:cart.ml:60:4:FINITE_IMAGE_IMAGE:0", {miz|(:(A)finite_image) = IMAGE finite_index (1..dimindex (:A)) by (REWRITE_TAC [EXTENSION; IN_UNIV; IN_IMAGE] THEN MESON_TAC [finite_image_tybij]);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Dimension of such a type, and indexing over it.                           *)
(* ------------------------------------------------------------------------- *)

let HAS_SIZE_FINITE_IMAGE = Miz3_inline.prove
 (`!s. (UNIV:(A)finite_image->bool) HAS_SIZE dimindex(s:A->bool)`,
  ("@binding:cart.ml:69:4:HAS_SIZE_FINITE_IMAGE:0", {miz|!(s:A->bool). ((:(A)finite_image) HAS_SIZE dimindex s)
proof
  let s be A->bool;
  (forall x y.
       x IN 1..dimindex (:A) /\
       y IN 1..dimindex (:A) /\
       (finite_index :num->(A)finite_image) x =
       (finite_index :num->(A)finite_image) y
       ==> x = y) /\
  1..dimindex (:A) HAS_SIZE dimindex (:A) [sufficient3] by (REWRITE_TAC [HAS_SIZE_NUMSEG_1] THEN MESON_TAC [finite_image_tybij]);
  (forall x y.
       x IN 1..dimindex (:A) /\
       y IN 1..dimindex (:A) /\
       (finite_index :num->(A)finite_image) x =
       (finite_index :num->(A)finite_image) y
       ==> x = y) /\
  1..dimindex (:A) HAS_SIZE dimindex s [sufficient2] by ONCE_REWRITE_TAC [DIMINDEX_UNIV], sufficient3;
  (IMAGE :(num->(A)finite_image)->(num->bool)->(A)finite_image->bool)
  finite_index
  (1..dimindex (:A)) HAS_SIZE
  dimindex s [sufficient] by MATCH_MP_TAC HAS_SIZE_IMAGE_INJ, sufficient2;
qed by SIMP_TAC [FINITE_IMAGE_IMAGE], sufficient;
|miz}));;

let CARD_FINITE_IMAGE = Miz3_inline.prove
 (`!s. CARD(UNIV:(A)finite_image->bool) = dimindex(s:A->bool)`,
  ("@binding:cart.ml:76:4:CARD_FINITE_IMAGE:0", {miz|!(s:A->bool). (CARD (:(A)finite_image) = dimindex s) by MESON_TAC [HAS_SIZE_FINITE_IMAGE; HAS_SIZE];
|miz}));;

let FINITE_FINITE_IMAGE = Miz3_inline.prove
 (`FINITE(UNIV:(A)finite_image->bool)`,
  ("@binding:cart.ml:80:4:FINITE_FINITE_IMAGE:0", {miz|FINITE (:(A)finite_image) by MESON_TAC [HAS_SIZE_FINITE_IMAGE; HAS_SIZE];
|miz}));;

let DIMINDEX_FINITE_IMAGE = Miz3_inline.prove
 (`!s t. dimindex(s:(A)finite_image->bool) = dimindex(t:A->bool)`,
  ("@binding:cart.ml:84:4:DIMINDEX_FINITE_IMAGE:0", {miz|!(s:(A)finite_image->bool) (t:A->bool). (dimindex s = dimindex t)
proof
  let s be (A)finite_image->bool;
  let t be A->bool;
  (if FINITE (:(A)finite_image) then CARD (:(A)finite_image) else 1) =
  dimindex t [sufficient] by (MP_TAC (ISPEC (parse_term "t:A->bool") HAS_SIZE_FINITE_IMAGE) THEN SIMP_TAC [FINITE_FINITE_IMAGE; HAS_SIZE]);
qed by GEN_REWRITE_TAC LAND_CONV [dimindex], sufficient;
|miz}));;

let FINITE_INDEX_WORKS = Miz3_inline.prove
 (`!i:(A)finite_image.
        ?!n. 1 <= n /\ n <= dimindex(:A) /\ (finite_index n = i)`,
  ("@binding:cart.ml:90:4:FINITE_INDEX_WORKS:0", {miz|!(i:(A)finite_image). (existsunique n. 1 <= n /\ n <= dimindex (:A) /\ finite_index n = i) by (REWRITE_TAC [CONJ_ASSOC; GSYM IN_NUMSEG] THEN MESON_TAC [finite_image_tybij]);
|miz}));;

let FINITE_INDEX_INJ = Miz3_inline.prove
 (`!i j. 1 <= i /\ i <= dimindex(:A) /\
         1 <= j /\ j <= dimindex(:A)
         ==> ((finite_index i :A finite_image = finite_index j) <=>
              (i = j))`,
  ("@binding:cart.ml:95:4:FINITE_INDEX_INJ:0", {miz|!i j. (1 <= i /\ i <= dimindex (:A) /\ 1 <= j /\ j <= dimindex (:A)
==> ((finite_index :num->(A)finite_image) i =
     (finite_index :num->(A)finite_image) j <=>
     i = j)) by MESON_TAC [FINITE_INDEX_WORKS];
|miz}));;

let FORALL_FINITE_INDEX = Miz3_inline.prove
 (`(!k:(N)finite_image. P k) =
   (!i. 1 <= i /\ i <= dimindex(:N) ==> P(finite_index i))`,
  ("@binding:cart.ml:102:4:FORALL_FINITE_INDEX:0", {miz|parameter P be (N)finite_image->bool;
(forall k. P k) <=>
(forall i. 1 <= i /\ i <= dimindex (:N) ==> P (finite_index i)) by MESON_TAC [FINITE_INDEX_WORKS];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence finite Cartesian products, with indexing and lambdas.               *)
(* ------------------------------------------------------------------------- *)

let cart_tybij =
  new_type_definition "cart" ("mk_cart","dest_cart")
   (prove(`?f:(B)finite_image->A. T`,REWRITE_TAC[]));;

parse_as_infix("$",(25,"left"));;

let finite_index = new_definition
  `(x:A^N)$i = dest_cart x (finite_index i)`;;

let CART_EQ = Miz3_inline.prove
 (`!x:A^B y.
    (x = y) <=> !i. 1 <= i /\ i <= dimindex(:B) ==> (x$i = y$i)`,
  ("@binding:cart.ml:120:4:CART_EQ:0", {miz|!(x:A^B) y. (x = y <=> (forall i. 1 <= i /\ i <= dimindex (:B) ==> x$i = y$i))
proof
  let x y be A^B;
  x = y <=> (forall k. dest_cart x k = dest_cart y k) [sufficient] by (REWRITE_TAC [GSYM FUN_EQ_THM; ETA_AX] THEN MESON_TAC [cart_tybij]);
qed by REWRITE_TAC [finite_index; GSYM FORALL_FINITE_INDEX], sufficient;
|miz}));;

parse_as_binder "lambda";;

let lambda = new_definition
  `(lambda) g =
     @f:A^B. !i. 1 <= i /\ i <= dimindex(:B) ==> (f$i = g i)`;;

let LAMBDA_BETA = Miz3_inline.prove
 (`!i. 1 <= i /\ i <= dimindex(:B)
       ==> (((lambda) g:A^B) $i = g i)`,
  ("@binding:cart.ml:132:4:LAMBDA_BETA:0", {miz|parameter g be num->A;
!i. (1 <= i /\ i <= dimindex (:B) ==> ((lambda) :(num->A)->A^B) g$i = g i)
proof
  forall i.
      1 <= i /\ i <= dimindex (:B)
      ==> (@(f :A^B).
               forall i.
                   1 <= i /\ i <= dimindex (:B) ==> (f :A^B)$i = g i)$
          i =
          g i [sufficient]
  proof
    exists (f :A^B).
        forall i. 1 <= i /\ i <= dimindex (:B) ==> (f :A^B)$i = g i [sufficient2]
    proof
      take mk_cart
      (\(k :(B)finite_image).
           g
           (@i.
                1 <= i /\
                i <= dimindex (:B) /\
                finite_index i = (k :(B)finite_image)));
      forall i.
          1 <= i /\ i <= dimindex (:B)
          ==> g
              (@i'.
                   1 <= i' /\
                   i' <= dimindex (:B) /\
                   (finite_index :num->(B)finite_image) i' =
                   (finite_index :num->(B)finite_image) i) =
              g i [sufficient3]
      proof
        let i be num;
        assume 1 <= i /\ i <= dimindex (:B) [hyp];
        (@i'.
             1 <= i' /\
             i' <= dimindex (:B) /\
             (finite_index :num->(B)finite_image) i' =
             (finite_index :num->(B)finite_image) i) =
        i [sufficient4]
        proof
          forall y.
              (\i'.
                   1 <= i' /\
                   i' <= dimindex (:B) /\
                   (finite_index :num->(B)finite_image) i' =
                   (finite_index :num->(B)finite_image) i)
              y <=>
              y = i [sufficient5]
          proof
            let y be num;
          qed by (REWRITE_TAC [] THEN ASM_MESON_TAC [FINITE_INDEX_INJ; DIMINDEX_FINITE_IMAGE]), hyp;
        qed by MATCH_MP_TAC SELECT_UNIQUE, sufficient5;
      qed by AP_TERM_TAC, sufficient4;
    qed by REWRITE_TAC [finite_index; REWRITE_RULE [] cart_tybij], sufficient3;
  qed by CONV_TAC SELECT_CONV, sufficient2;
qed by REWRITE_TAC [lambda], sufficient;
|miz}));;

let LAMBDA_UNIQUE = Miz3_inline.prove
 (`!f:A^B g.
        (!i. 1 <= i /\ i <= dimindex(:B) ==> (f$i = g i)) <=>
        ((lambda) g = f)`,
  ("@binding:cart.ml:143:4:LAMBDA_UNIQUE:0", {miz|!(f:A^B) g. ((forall i. 1 <= i /\ i <= dimindex (:B) ==> f$i = g i) <=>
(lambda) g = f) by (SIMP_TAC [CART_EQ; LAMBDA_BETA] THEN MESON_TAC []);
|miz}));;

let LAMBDA_ETA = Miz3_inline.prove
 (`!g. (lambda i. g$i):A^B = g`,
  ("@binding:cart.ml:149:4:LAMBDA_ETA:0", {miz|!(g:A^B). ((lambda i. g$i) = g) by REWRITE_TAC [CART_EQ; LAMBDA_BETA];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* For some purposes we can avoid side-conditions on the index.              *)
(* ------------------------------------------------------------------------- *)

let FINITE_INDEX_INRANGE = Miz3_inline.prove
 (`!i. ?k. 1 <= k /\ k <= dimindex(:N) /\ !x:A^N. x$i = x$k`,
  ("@binding:cart.ml:157:4:FINITE_INDEX_INRANGE:0", {miz|!i. (exists k.
    1 <= k /\
    k <= dimindex (:N) /\
    (forall (x :A^N). (x :A^N)$i = (x :A^N)$k)) by (REWRITE_TAC [finite_index] THEN MESON_TAC [FINITE_INDEX_WORKS]);
|miz}));;

let FINITE_INDEX_INRANGE_2 = Miz3_inline.prove
 (`!i. ?k. 1 <= k /\ k <= dimindex(:N) /\
           (!x:A^N. x$i = x$k) /\ (!y:B^N. y$i = y$k)`,
  ("@binding:cart.ml:161:4:FINITE_INDEX_INRANGE_2:0", {miz|!i. (exists k.
    1 <= k /\
    k <= dimindex (:N) /\
    (forall (x :A^N). (x :A^N)$i = (x :A^N)$k) /\
    (forall (y :B^N). (y :B^N)$i = (y :B^N)$k)) by (REWRITE_TAC [finite_index] THEN MESON_TAC [FINITE_INDEX_WORKS]);
|miz}));;

let CART_EQ_FULL = Miz3_inline.prove
 (`!x y:A^N. x = y <=> !i. x$i = y$i`,
  ("@binding:cart.ml:166:4:CART_EQ_FULL:0", {miz|!(x:A^N) y. (x = y <=> (forall i. x$i = y$i))
proof
  let x y be A^N;
  x = y ==> (forall i. x$i = y$i) [forward] by SIMP_TAC [];
  (forall i. x$i = y$i) ==> x = y [backward] by SIMP_TAC [CART_EQ];
qed by EQ_TAC, forward, backward;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* We need a non-standard sum to "paste" together Cartesian products.        *)
(* ------------------------------------------------------------------------- *)

let finite_sum_tybij =
  let th = Miz3_inline.prove
   (`?x. x IN 1..(dimindex(:A) + dimindex(:B))`,
    ("@binding:cart.ml:175:11:__miz3_local_6869:0", {miz|?(x:num).
    (x:num) IN
    1..(dimindex:(A->bool)->num) (:A) + (dimindex:(B->bool)->num) (:B) [1]
proof
  1 IN
  1..(dimindex:(A->bool)->num) (:A) + (dimindex:(B->bool)->num) (:B) [2] by SIMP_TAC
  [IN_NUMSEG;
  LE_REFL;
  DIMINDEX_GE_1;
  ARITH_RULE (parse_term "1 <= a ==> 1 <= a + b")];
qed by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "1")),2;
|miz})) in
  new_type_definition "finite_sum" ("mk_finite_sum","dest_finite_sum") th;;

let pastecart = new_definition
  `(pastecart:A^M->A^N->A^(M,N)finite_sum) f g =
        lambda i. if i <= dimindex(:M) then f$i
                  else g$(i - dimindex(:M))`;;

let fstcart = new_definition
  `(fstcart:A^(M,N)finite_sum->A^M) f = lambda i. f$i`;;

let sndcart = new_definition
  `(sndcart:A^(M,N)finite_sum->A^N) f =
        lambda i. f$(i + dimindex(:M))`;;

let FINITE_SUM_IMAGE = Miz3_inline.prove
 (`UNIV:(A,B)finite_sum->bool =
       IMAGE mk_finite_sum (1..(dimindex(:A)+dimindex(:B)))`,
  ("@binding:cart.ml:193:4:FINITE_SUM_IMAGE:0", {miz|(:(A,B)finite_sum) =
IMAGE mk_finite_sum (1..dimindex (:A) + dimindex (:B)) by (REWRITE_TAC [EXTENSION; IN_UNIV; IN_IMAGE] THEN MESON_TAC [finite_sum_tybij]);
|miz}));;

let DIMINDEX_HAS_SIZE_FINITE_SUM = Miz3_inline.prove
 (`(UNIV:(M,N)finite_sum->bool) HAS_SIZE (dimindex(:M) + dimindex(:N))`,
  ("@binding:cart.ml:199:4:DIMINDEX_HAS_SIZE_FINITE_SUM:0", {miz|(:(M,N)finite_sum) HAS_SIZE dimindex (:M) + dimindex (:N)
proof
  (forall x y.
       x IN 1..dimindex (:M) + dimindex (:N) /\
       y IN 1..dimindex (:M) + dimindex (:N) /\
       (mk_finite_sum :num->(M,N)finite_sum) x =
       (mk_finite_sum :num->(M,N)finite_sum) y
       ==> x = y) /\
  1..dimindex (:M) + dimindex (:N) HAS_SIZE dimindex (:M) + dimindex (:N) [sufficient2] by (REWRITE_TAC [HAS_SIZE_NUMSEG_1] THEN MESON_TAC [finite_sum_tybij]);
  (IMAGE :(num->(M,N)finite_sum)->(num->bool)->(M,N)finite_sum->bool)
  mk_finite_sum
  (1..dimindex (:M) + dimindex (:N)) HAS_SIZE
  dimindex (:M) + dimindex (:N) [sufficient] by MATCH_MP_TAC HAS_SIZE_IMAGE_INJ, sufficient2;
qed by SIMP_TAC [FINITE_SUM_IMAGE], sufficient;
|miz}));;

let DIMINDEX_FINITE_SUM = Miz3_inline.prove
 (`dimindex(:(M,N)finite_sum) = dimindex(:M) + dimindex(:N)`,
  ("@binding:cart.ml:206:4:DIMINDEX_FINITE_SUM:0", {miz|dimindex (:(M,N)finite_sum) = dimindex (:M) + dimindex (:N) by (GEN_REWRITE_TAC LAND_CONV [dimindex] THEN REWRITE_TAC [REWRITE_RULE [HAS_SIZE] DIMINDEX_HAS_SIZE_FINITE_SUM]);
|miz}));;

let FSTCART_PASTECART = Miz3_inline.prove
 (`!x y. fstcart(pastecart (x:A^M) (y:A^N)) = x`,
  ("@binding:cart.ml:211:4:FSTCART_PASTECART:0", {miz|!(x:A^M) (y:A^N). (fstcart (pastecart x y) = x) by SIMP_TAC
  [pastecart;
  fstcart;
  CART_EQ;
  LAMBDA_BETA;
  DIMINDEX_FINITE_SUM;
  ARITH_RULE (parse_term "a <= b ==> a <= b + c")];
|miz}));;

let SNDCART_PASTECART = Miz3_inline.prove
 (`!x y. sndcart(pastecart (x:A^M) (y:A^N)) = y`,
  ("@binding:cart.ml:216:4:SNDCART_PASTECART:0", {miz|!(x:A^M) (y:A^N). (sndcart (pastecart x y) = y)
proof
  (((!) :(A^M->bool)->bool)
   (\(x :A^M).
    (((!) :(A^N->bool)->bool)
     (\(y :A^N).
      (((!) :(num->bool)->bool)
       (\(i :num).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((<=) :num->num->bool)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
             (i :num)))
           ((((<=) :num->num->bool) (i :num))
            ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
         ((((=) :A->A->bool)
           (((($) :A^(M,N)finite_sum->num->A)
             (((lambda) :(num->A)->A^(M,N)finite_sum)
              (\(i :num).
               ((((COND :bool->A->A->A)
                  ((((<=) :num->num->bool) (i :num))
                   ((dimindex :(M->bool)->num) (UNIV :M->bool))))
                 (((($) :A^M->num->A) (x :A^M)) (i :num)))
                (((($) :A^N->num->A) (y :A^N))
                 ((((-) :num->num->num) (i :num))
                  ((dimindex :(M->bool)->num) (UNIV :M->bool))))))))
            ((((+) :num->num->num) (i :num))
             ((dimindex :(M->bool)->num) (UNIV :M->bool)))))
          (((($) :A^N->num->A) (y :A^N)) (i :num)))))))))) [sufficient]
  proof
    let x be A^M;
    let y be A^N;
    let i be num;
    assume 1 <= i /\ i <= dimindex (:N) [hyp];
    ((((==>) :bool->bool->bool)
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((((<=) :num->num->bool)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
           ((((+) :num->num->num) (i :num))
            ((dimindex :(M->bool)->num) (UNIV :M->bool)))))
         ((((<=) :num->num->bool)
           ((((+) :num->num->num) (i :num))
            ((dimindex :(M->bool)->num) (UNIV :M->bool))))
          ((dimindex :((M,N)finite_sum->bool)->num)
           (UNIV :(M,N)finite_sum->bool)))))
       ((((=) :A->A->bool)
         (((($) :A^(M,N)finite_sum->num->A)
           (((lambda) :(num->A)->A^(M,N)finite_sum)
            (\(i :num).
             ((((COND :bool->A->A->A)
                ((((<=) :num->num->bool) (i :num))
                 ((dimindex :(M->bool)->num) (UNIV :M->bool))))
               (((($) :A^M->num->A) (x :A^M)) (i :num)))
              (((($) :A^N->num->A) (y :A^N))
               ((((-) :num->num->num) (i :num))
                ((dimindex :(M->bool)->num) (UNIV :M->bool))))))))
          ((((+) :num->num->num) (i :num))
           ((dimindex :(M->bool)->num) (UNIV :M->bool)))))
        ((\(i :num).
          ((((COND :bool->A->A->A)
             ((((<=) :num->num->bool) (i :num))
              ((dimindex :(M->bool)->num) (UNIV :M->bool))))
            (((($) :A^M->num->A) (x :A^M)) (i :num)))
           (((($) :A^N->num->A) (y :A^N))
            ((((-) :num->num->num) (i :num))
             ((dimindex :(M->bool)->num) (UNIV :M->bool))))))
         ((((+) :num->num->num) (i :num))
          ((dimindex :(M->bool)->num) (UNIV :M->bool)))))))
     ((((=) :A->A->bool)
       (((($) :A^(M,N)finite_sum->num->A)
         (((lambda) :(num->A)->A^(M,N)finite_sum)
          (\(i :num).
           ((((COND :bool->A->A->A)
              ((((<=) :num->num->bool) (i :num))
               ((dimindex :(M->bool)->num) (UNIV :M->bool))))
             (((($) :A^M->num->A) (x :A^M)) (i :num)))
            (((($) :A^N->num->A) (y :A^N))
             ((((-) :num->num->num) (i :num))
              ((dimindex :(M->bool)->num) (UNIV :M->bool))))))))
        ((((+) :num->num->num) (i :num))
         ((dimindex :(M->bool)->num) (UNIV :M->bool)))))
      (((($) :A^N->num->A) (y :A^N)) (i :num)))) [sufficient2]
    proof
      1 <= i + dimindex (:M) /\
      i + dimindex (:M) <= dimindex (:(M,N)finite_sum) [first]
      proof
        1 <= i + dimindex (:M) /\
        i + dimindex (:M) <= dimindex (:M) + dimindex (:N) [sufficient3] by (MATCH_MP_TAC
          (ARITH_RULE
             (parse_term "1 <= i /\\ i <= b ==> 1 <= i + a /\\ i + a <= a + b")) THEN ASM_REWRITE_TAC []), hyp;
      qed by REWRITE_TAC [DIMINDEX_FINITE_SUM], sufficient3;
      ((((==>) :bool->bool->bool)
        ((((=) :A->A->bool)
          (((($) :A^(M,N)finite_sum->num->A)
            (((lambda) :(num->A)->A^(M,N)finite_sum)
             (\(i :num).
              ((((COND :bool->A->A->A)
                 ((((<=) :num->num->bool) (i :num))
                  ((dimindex :(M->bool)->num) (UNIV :M->bool))))
                (((($) :A^M->num->A) (x :A^M)) (i :num)))
               (((($) :A^N->num->A) (y :A^N))
                ((((-) :num->num->num) (i :num))
                 ((dimindex :(M->bool)->num) (UNIV :M->bool))))))))
           ((((+) :num->num->num) (i :num))
            ((dimindex :(M->bool)->num) (UNIV :M->bool)))))
         ((\(i :num).
           ((((COND :bool->A->A->A)
              ((((<=) :num->num->bool) (i :num))
               ((dimindex :(M->bool)->num) (UNIV :M->bool))))
             (((($) :A^M->num->A) (x :A^M)) (i :num)))
            (((($) :A^N->num->A) (y :A^N))
             ((((-) :num->num->num) (i :num))
              ((dimindex :(M->bool)->num) (UNIV :M->bool))))))
          ((((+) :num->num->num) (i :num))
           ((dimindex :(M->bool)->num) (UNIV :M->bool))))))
       ((((=) :A->A->bool)
         (((($) :A^(M,N)finite_sum->num->A)
           (((lambda) :(num->A)->A^(M,N)finite_sum)
            (\(i :num).
             ((((COND :bool->A->A->A)
                ((((<=) :num->num->bool) (i :num))
                 ((dimindex :(M->bool)->num) (UNIV :M->bool))))
               (((($) :A^M->num->A) (x :A^M)) (i :num)))
              (((($) :A^N->num->A) (y :A^N))
               ((((-) :num->num->num) (i :num))
                ((dimindex :(M->bool)->num) (UNIV :M->bool))))))))
          ((((+) :num->num->num) (i :num))
           ((dimindex :(M->bool)->num) (UNIV :M->bool)))))
        (((($) :A^N->num->A) (y :A^N)) (i :num)))) [second]
      proof
        (\i. if i <= dimindex (:M) then x$i else y$(i - dimindex (:M)))
        (i + dimindex (:M)) =
        y$i [sufficient4] by (REWRITE_TAC [] THEN ASM_SIMP_TAC [ADD_SUB; ARITH_RULE (parse_term "1 <= i ==> ~(i + a <= a)")]), hyp;
      qed by DISCH_THEN SUBST1_TAC, hyp, sufficient4;
    qed by ANTS_TAC, hyp, first, second;
  qed by W (fun (_, w) -> MP_TAC (PART_MATCH ((o) lhs rand) LAMBDA_BETA (lhand w))), hyp, sufficient2;
qed by SIMP_TAC [pastecart; sndcart; CART_EQ; LAMBDA_BETA], sufficient;
|miz}));;

let PASTECART_FST_SND = Miz3_inline.prove
 (`!z. pastecart (fstcart z) (sndcart z):A^(M,N)finite_sum = z`,
  ("@binding:cart.ml:227:4:PASTECART_FST_SND:0", {miz|!(z:A^(M,N)finite_sum). (pastecart (fstcart z) (sndcart z) = z)
proof
  (((!) :(A^(M,N)finite_sum->bool)->bool)
   (\(z :A^(M,N)finite_sum).
    (((!) :(num->bool)->bool)
     (\(i :num).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((((<=) :num->num->bool)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))) (i :num)))
         ((((<=) :num->num->bool) (i :num))
          ((dimindex :((M,N)finite_sum->bool)->num)
           (UNIV :(M,N)finite_sum->bool)))))
       ((((=) :A->A->bool)
         ((((COND :bool->A->A->A)
            ((((<=) :num->num->bool) (i :num))
             ((dimindex :(M->bool)->num) (UNIV :M->bool))))
           (((($) :A^(M,N)finite_sum->num->A) (z :A^(M,N)finite_sum))
            (i :num)))
          (((($) :A^N->num->A)
            (((lambda) :(num->A)->A^N)
             (\(i :num).
              (((($) :A^(M,N)finite_sum->num->A) (z :A^(M,N)finite_sum))
               ((((+) :num->num->num) (i :num))
                ((dimindex :(M->bool)->num) (UNIV :M->bool)))))))
           ((((-) :num->num->num) (i :num))
            ((dimindex :(M->bool)->num) (UNIV :M->bool))))))
        (((($) :A^(M,N)finite_sum->num->A) (z :A^(M,N)finite_sum))
         (i :num)))))))) [sufficient]
  proof
    let z be A^(M,N)finite_sum;
    let i be num;
    cases;
    suppose i <= dimindex (:M) [case_hyp];
    qed by REWRITE_TAC, case_hyp;
    suppose ~(i <= dimindex (:M)) [case_hyp2];
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((((<=) :num->num->bool)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))) (i :num)))
         ((((<=) :num->num->bool) (i :num))
          ((dimindex :((M,N)finite_sum->bool)->num)
           (UNIV :(M,N)finite_sum->bool)))))
       ((((=) :A->A->bool)
         (((($) :A^N->num->A)
           (((lambda) :(num->A)->A^N)
            (\(i :num).
             (((($) :A^(M,N)finite_sum->num->A) (z :A^(M,N)finite_sum))
              ((((+) :num->num->num) (i :num))
               ((dimindex :(M->bool)->num) (UNIV :M->bool)))))))
          ((((-) :num->num->num) (i :num))
           ((dimindex :(M->bool)->num) (UNIV :M->bool)))))
        (((($) :A^(M,N)finite_sum->num->A) (z :A^(M,N)finite_sum)) (i :num)))) [reduced] by ASM_SIMP_TAC
        [DIMINDEX_FINITE_SUM;
        LAMBDA_BETA;
        ARITH_RULE (parse_term "i <= a + b ==> i - a <= b");
        ARITH_RULE (parse_term "~(i <= a) ==> 1 <= i - a");
        ARITH_RULE (parse_term "~(i <= a) ==> ((i - a) + a = i)")], case_hyp2;
    qed by REWRITE_TAC, case_hyp2, reduced;
  end;
qed by SIMP_TAC [pastecart; fstcart; sndcart; CART_EQ; LAMBDA_BETA], sufficient;
|miz}));;

let PASTECART_EQ = Miz3_inline.prove
 (`!x y:A^(M,N)finite_sum.
        x = y <=> fstcart x = fstcart y /\ sndcart x = sndcart y`,
  ("@binding:cart.ml:236:4:PASTECART_EQ:0", {miz|!(x:A^(M,N)finite_sum) y. (x = y <=> fstcart x = fstcart y /\ sndcart x = sndcart y) by MESON_TAC [PASTECART_FST_SND];
|miz}));;

let FORALL_PASTECART = Miz3_inline.prove
 (`(!p:A^(M,N)finite_sum. P p) <=> !x y. P (pastecart x y)`,
  ("@binding:cart.ml:241:4:FORALL_PASTECART:0", {miz|parameter P be A^(M,N)finite_sum->bool;
(forall p. P p) <=> (forall x y. P (pastecart x y)) by MESON_TAC [PASTECART_FST_SND; FSTCART_PASTECART; SNDCART_PASTECART];
|miz}));;

let EXISTS_PASTECART = Miz3_inline.prove
 (`(?p:A^(M,N)finite_sum. P p) <=> ?x y. P (pastecart x y)`,
  ("@binding:cart.ml:245:4:EXISTS_PASTECART:0", {miz|parameter P be A^(M,N)finite_sum->bool;
(exists p. P p) <=> (exists x y. P (pastecart x y)) by MESON_TAC [PASTECART_FST_SND; FSTCART_PASTECART; SNDCART_PASTECART];
|miz}));;

let PASTECART_INJ = Miz3_inline.prove
 (`!x:A^M y:A^N w z. pastecart x y = pastecart w z <=> x = w /\ y = z`,
  ("@binding:cart.ml:249:4:PASTECART_INJ:0", {miz|!(x:A^M) (y:A^N) w z. (pastecart x y = pastecart w z <=> x = w /\ y = z) by REWRITE_TAC [PASTECART_EQ; FSTCART_PASTECART; SNDCART_PASTECART];
|miz}));;

let FSTCART_COMPONENT = Miz3_inline.prove
 (`!x:A^(M,N)finite_sum i. 1 <= i /\ i <= dimindex(:M)
                           ==> fstcart x$i = x$i`,
  ("@binding:cart.ml:253:4:FSTCART_COMPONENT:0", {miz|!(x:A^(M,N)finite_sum) i. (1 <= i /\ i <= dimindex (:M) ==> fstcart x$i = x$i) by SIMP_TAC [fstcart; LAMBDA_BETA];
|miz}));;

let SNDCART_COMPONENT = Miz3_inline.prove
 (`!x:A^(M,N)finite_sum i. 1 <= i /\ i <= dimindex(:N)
                           ==> sndcart x$i = x$(i + dimindex(:M))`,
  ("@binding:cart.ml:258:4:SNDCART_COMPONENT:0", {miz|!(x:A^(M,N)finite_sum) i. (1 <= i /\ i <= dimindex (:N) ==> sndcart x$i = x$(i + dimindex (:M))) by SIMP_TAC [sndcart; LAMBDA_BETA];
|miz}));;

let PASTECART_COMPONENT = Miz3_inline.prove
 (`(!u:A^M v:A^N i. 1 <= i /\ i <= dimindex(:M) ==> pastecart u v$i = u$i) /\
   (!u:A^M v:A^N i. dimindex(:M) + 1 <= i /\ i <= dimindex(:M) + dimindex(:N)
                    ==> pastecart u v$i = v$(i - dimindex(:M)))`,
  ("@binding:cart.ml:263:4:PASTECART_COMPONENT:0", {miz|((((/\) :bool->bool->bool)
  (((!) :(A^M->bool)->bool)
   (\(u :A^M).
    (((!) :(A^N->bool)->bool)
     (\(v :A^N).
      (((!) :(num->bool)->bool)
       (\(i :num).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((<=) :num->num->bool)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
             (i :num)))
           ((((<=) :num->num->bool) (i :num))
            ((dimindex :(M->bool)->num) (UNIV :M->bool)))))
         ((((=) :A->A->bool)
           (((($) :A^(M,N)finite_sum->num->A)
             (((pastecart :A^M->A^N->A^(M,N)finite_sum) (u :A^M))
              (v :A^N))) (i :num)))
          (((($) :A^M->num->A) (u :A^M)) (i :num)))))))))))
 (((!) :(A^M->bool)->bool)
  (\(u :A^M).
   (((!) :(A^N->bool)->bool)
    (\(v :A^N).
     (((!) :(num->bool)->bool)
      (\(i :num).
       ((((==>) :bool->bool->bool)
         ((((/\) :bool->bool->bool)
           ((((<=) :num->num->bool)
             ((((+) :num->num->num)
               ((dimindex :(M->bool)->num) (UNIV :M->bool)))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
            (i :num)))
          ((((<=) :num->num->bool) (i :num))
           ((((+) :num->num->num)
             ((dimindex :(M->bool)->num) (UNIV :M->bool)))
            ((dimindex :(N->bool)->num) (UNIV :N->bool))))))
        ((((=) :A->A->bool)
          (((($) :A^(M,N)finite_sum->num->A)
            (((pastecart :A^M->A^N->A^(M,N)finite_sum) (u :A^M))
             (v :A^N))) (i :num)))
         (((($) :A^N->num->A) (v :A^N))
          ((((-) :num->num->num) (i :num))
           ((dimindex :(M->bool)->num) (UNIV :M->bool)))))))))))))
proof
  ((((/\) :bool->bool->bool)
    (((!) :(A^M->bool)->bool)
     (\(u :A^M).
      (((!) :(A^N->bool)->bool)
       (\(v :A^N).
        (((!) :(num->bool)->bool)
         (\(i :num).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((<=) :num->num->bool)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
               (i :num)))
             ((((<=) :num->num->bool) (i :num))
              ((dimindex :(M->bool)->num) (UNIV :M->bool)))))
           ((((=) :A->A->bool)
             (((($) :A^(M,N)finite_sum->num->A)
               (((lambda) :(num->A)->A^(M,N)finite_sum)
                (\(i :num).
                 ((((COND :bool->A->A->A)
                    ((((<=) :num->num->bool) (i :num))
                     ((dimindex :(M->bool)->num) (UNIV :M->bool))))
                   (((($) :A^M->num->A) (u :A^M)) (i :num)))
                  (((($) :A^N->num->A) (v :A^N))
                   ((((-) :num->num->num) (i :num))
                    ((dimindex :(M->bool)->num) (UNIV :M->bool))))))))
              (i :num))) (((($) :A^M->num->A) (u :A^M)) (i :num)))))))))))
   (((!) :(A^M->bool)->bool)
    (\(u :A^M).
     (((!) :(A^N->bool)->bool)
      (\(v :A^N).
       (((!) :(num->bool)->bool)
        (\(i :num).
         ((((==>) :bool->bool->bool)
           ((((/\) :bool->bool->bool)
             ((((<=) :num->num->bool)
               ((((+) :num->num->num)
                 ((dimindex :(M->bool)->num) (UNIV :M->bool)))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
              (i :num)))
            ((((<=) :num->num->bool) (i :num))
             ((((+) :num->num->num)
               ((dimindex :(M->bool)->num) (UNIV :M->bool)))
              ((dimindex :(N->bool)->num) (UNIV :N->bool))))))
          ((((=) :A->A->bool)
            (((($) :A^(M,N)finite_sum->num->A)
              (((lambda) :(num->A)->A^(M,N)finite_sum)
               (\(i :num).
                ((((COND :bool->A->A->A)
                   ((((<=) :num->num->bool) (i :num))
                    ((dimindex :(M->bool)->num) (UNIV :M->bool))))
                  (((($) :A^M->num->A) (u :A^M)) (i :num)))
                 (((($) :A^N->num->A) (v :A^N))
                  ((((-) :num->num->num) (i :num))
                   ((dimindex :(M->bool)->num) (UNIV :M->bool))))))))
             (i :num)))
           (((($) :A^N->num->A) (v :A^N))
            ((((-) :num->num->num) (i :num))
             ((dimindex :(M->bool)->num) (UNIV :M->bool))))))))))))) [sufficient]
  proof
    thus (((!) :(A^M->bool)->bool)
     (\(u :A^M).
      (((!) :(A^N->bool)->bool)
       (\(v :A^N).
        (((!) :(num->bool)->bool)
         (\(i :num).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((<=) :num->num->bool)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
               (i :num)))
             ((((<=) :num->num->bool) (i :num))
              ((dimindex :(M->bool)->num) (UNIV :M->bool)))))
           ((((=) :A->A->bool)
             (((($) :A^(M,N)finite_sum->num->A)
               (((lambda) :(num->A)->A^(M,N)finite_sum)
                (\(i :num).
                 ((((COND :bool->A->A->A)
                    ((((<=) :num->num->bool) (i :num))
                     ((dimindex :(M->bool)->num) (UNIV :M->bool))))
                   (((($) :A^M->num->A) (u :A^M)) (i :num)))
                  (((($) :A^N->num->A) (v :A^N))
                   ((((-) :num->num->num) (i :num))
                    ((dimindex :(M->bool)->num) (UNIV :M->bool))))))))
              (i :num))) (((($) :A^M->num->A) (u :A^M)) (i :num))))))))))
    proof
      let u be A^M;
      let v be A^N;
      let i be num;
      assume 1 <= i /\ i <= dimindex (:M) [hyp2];
      i <= dimindex (:(M,N)finite_sum) [sufficient3] by (REWRITE_TAC [DIMINDEX_FINITE_SUM] THEN ASM_ARITH_TAC), hyp2;
    qed by SUBGOAL_THEN (parse_term "i <= dimindex(:(M,N)finite_sum)")
      (fun th -> ASM_SIMP_TAC [LAMBDA_BETA; th]), hyp2, sufficient3;
    thus (((!) :(A^M->bool)->bool)
     (\(u :A^M).
      (((!) :(A^N->bool)->bool)
       (\(v :A^N).
        (((!) :(num->bool)->bool)
         (\(i :num).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((<=) :num->num->bool)
                ((((+) :num->num->num)
                  ((dimindex :(M->bool)->num) (UNIV :M->bool)))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
               (i :num)))
             ((((<=) :num->num->bool) (i :num))
              ((((+) :num->num->num)
                ((dimindex :(M->bool)->num) (UNIV :M->bool)))
               ((dimindex :(N->bool)->num) (UNIV :N->bool))))))
           ((((=) :A->A->bool)
             (((($) :A^(M,N)finite_sum->num->A)
               (((lambda) :(num->A)->A^(M,N)finite_sum)
                (\(i :num).
                 ((((COND :bool->A->A->A)
                    ((((<=) :num->num->bool) (i :num))
                     ((dimindex :(M->bool)->num) (UNIV :M->bool))))
                   (((($) :A^M->num->A) (u :A^M)) (i :num)))
                  (((($) :A^N->num->A) (v :A^N))
                   ((((-) :num->num->num) (i :num))
                    ((dimindex :(M->bool)->num) (UNIV :M->bool))))))))
              (i :num)))
            (((($) :A^N->num->A) (v :A^N))
             ((((-) :num->num->num) (i :num))
              ((dimindex :(M->bool)->num) (UNIV :M->bool))))))))))))
    proof
      let u be A^M;
      let v be A^N;
      let i be num;
      assume dimindex (:M) + 1 <= i /\ i <= dimindex (:M) + dimindex (:N) [hyp];
      (if i <= dimindex (:M) then u$i else v$(i - dimindex (:M))) =
      v$(i - dimindex (:M)) [sufficient2]
      proof
        cases;
        suppose i <= dimindex (:M) [case_hyp];
          u$i = v$(i - dimindex (:M)) [reduced] by ASM_ARITH_TAC, hyp, case_hyp;
        qed by REWRITE_TAC, case_hyp, reduced;
        suppose ~(i <= dimindex (:M)) [case_hyp2];
        qed by REWRITE_TAC, case_hyp2;
      end;
    qed by ASM_SIMP_TAC
      [LAMBDA_BETA;
      DIMINDEX_FINITE_SUM;
      ARITH_RULE (parse_term "dimindex(:M) + 1 <= i ==> 1 <= i")], hyp, sufficient2;
  end;
qed by REWRITE_TAC [pastecart], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Likewise a "subtraction" function on type indices.                        *)
(* ------------------------------------------------------------------------- *)

let finite_diff_tybij =
  let th = Miz3_inline.prove
   (`?x. x IN 1..(if dimindex(:B) < dimindex(:A)
                  then dimindex(:A) - dimindex(:B) else 1)`,
    ("@binding:cart.ml:280:11:__miz3_local_11312:0", {miz|?(x:num).
    (x:num) IN
    1..
    (if (dimindex:(B->bool)->num) (:B) < (dimindex:(A->bool)->num) (:A)
     then (dimindex:(A->bool)->num) (:A) -
          (dimindex:(B->bool)->num) (:B)
     else 1) [1]
proof
  1 <= 1 /\
  1 <=
  (if (dimindex:(B->bool)->num) (:B) < (dimindex:(A->bool)->num) (:A)
   then (dimindex:(A->bool)->num) (:A) - (dimindex:(B->bool)->num) (:B)
   else 1) [2] by ARITH_TAC;
  1 IN
  1..
  (if (dimindex:(B->bool)->num) (:B) < (dimindex:(A->bool)->num) (:A)
   then (dimindex:(A->bool)->num) (:A) - (dimindex:(B->bool)->num) (:B)
   else 1) [3] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_NUMSEG]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "1")),3;
|miz})) in
  new_type_definition "finite_diff" ("mk_finite_diff","dest_finite_diff") th;;

let FINITE_DIFF_IMAGE = Miz3_inline.prove
 (`UNIV:(A,B)finite_diff->bool =
       IMAGE mk_finite_diff
       (1..(if dimindex(:B) < dimindex(:A)
                  then dimindex(:A) - dimindex(:B) else 1))`,
  ("@binding:cart.ml:286:4:FINITE_DIFF_IMAGE:0", {miz|(:(A,B)finite_diff) =
IMAGE mk_finite_diff
(1..
 (if dimindex (:B) < dimindex (:A)
  then dimindex (:A) - dimindex (:B)
  else 1)) by (REWRITE_TAC [EXTENSION; IN_UNIV; IN_IMAGE] THEN MESON_TAC [finite_diff_tybij]);
|miz}));;

let DIMINDEX_HAS_SIZE_FINITE_DIFF = Miz3_inline.prove
 (`(UNIV:(M,N)finite_diff->bool) HAS_SIZE
   (if dimindex(:N) < dimindex(:M) then dimindex(:M) - dimindex(:N) else 1)`,
  ("@binding:cart.ml:294:4:DIMINDEX_HAS_SIZE_FINITE_DIFF:0", {miz|(:(M,N)finite_diff) HAS_SIZE
(if (dimindex:(N->bool)->num) (:N) < (dimindex:(M->bool)->num) (:M)
 then (dimindex:(M->bool)->num) (:M) - (dimindex:(N->bool)->num) (:N)
 else 1) [1]
proof
  !(x:num) (y:num).
      (x:num) IN
      1..
      (if (dimindex:(N->bool)->num) (:N) <
          (dimindex:(M->bool)->num) (:M)
       then (dimindex:(M->bool)->num) (:M) -
            (dimindex:(N->bool)->num) (:N)
       else 1) /\
      (y:num) IN
      1..
      (if (dimindex:(N->bool)->num) (:N) <
          (dimindex:(M->bool)->num) (:M)
       then (dimindex:(M->bool)->num) (:M) -
            (dimindex:(N->bool)->num) (:N)
       else 1) /\
      (mk_finite_diff:num->(M,N)finite_diff) (x:num) =
      (mk_finite_diff:num->(M,N)finite_diff) (y:num)
      ==> (x:num) = (y:num) [2] by MESON_TAC [finite_diff_tybij];
  (!(x:num) (y:num).
       (x:num) IN
       1..
       (if (dimindex:(N->bool)->num) (:N) <
           (dimindex:(M->bool)->num) (:M)
        then (dimindex:(M->bool)->num) (:M) -
             (dimindex:(N->bool)->num) (:N)
        else 1) /\
       (y:num) IN
       1..
       (if (dimindex:(N->bool)->num) (:N) <
           (dimindex:(M->bool)->num) (:M)
        then (dimindex:(M->bool)->num) (:M) -
             (dimindex:(N->bool)->num) (:N)
        else 1) /\
       (mk_finite_diff:num->(M,N)finite_diff) (x:num) =
       (mk_finite_diff:num->(M,N)finite_diff) (y:num)
       ==> (x:num) = (y:num)) /\
  1..
  (if (dimindex:(N->bool)->num) (:N) < (dimindex:(M->bool)->num) (:M)
   then (dimindex:(M->bool)->num) (:M) - (dimindex:(N->bool)->num) (:N)
   else 1) HAS_SIZE
  (if (dimindex:(N->bool)->num) (:N) < (dimindex:(M->bool)->num) (:M)
   then (dimindex:(M->bool)->num) (:M) - (dimindex:(N->bool)->num) (:N)
   else 1) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [HAS_SIZE_NUMSEG_1]),2;
  (IMAGE:(num->(M,N)finite_diff)->(num->bool)->(M,N)finite_diff->bool)
  (mk_finite_diff:num->(M,N)finite_diff)
  (1..
   (if (dimindex:(N->bool)->num) (:N) < (dimindex:(M->bool)->num) (:M)
    then (dimindex:(M->bool)->num) (:M) -
         (dimindex:(N->bool)->num) (:N)
    else 1)) HAS_SIZE
  (if (dimindex:(N->bool)->num) (:N) < (dimindex:(M->bool)->num) (:M)
   then (dimindex:(M->bool)->num) (:M) - (dimindex:(N->bool)->num) (:N)
   else 1) [4]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC HAS_SIZE_IMAGE_INJ),3;
qed by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [FINITE_DIFF_IMAGE]),4;
|miz}));;

let DIMINDEX_FINITE_DIFF = Miz3_inline.prove
 (`dimindex(:(M,N)finite_diff) =
     if dimindex(:N) < dimindex(:M) then dimindex(:M) - dimindex(:N) else 1`,
  ("@binding:cart.ml:302:4:DIMINDEX_FINITE_DIFF:0", {miz|dimindex (:(M,N)finite_diff) =
(if dimindex (:N) < dimindex (:M)
 then dimindex (:M) - dimindex (:N)
 else 1) by (GEN_REWRITE_TAC LAND_CONV [dimindex] THEN REWRITE_TAC [REWRITE_RULE [HAS_SIZE] DIMINDEX_HAS_SIZE_FINITE_DIFF]);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* And a finite-forcing "multiplication" on type indices.                    *)
(* ------------------------------------------------------------------------- *)

let finite_prod_tybij =
  let th = Miz3_inline.prove
   (`?x. x IN 1..(dimindex(:A) * dimindex(:B))`,
     ("@binding:cart.ml:313:11:__miz3_local_12736:0", {miz|?(x:num).
    (x:num) IN
    1..(dimindex:(A->bool)->num) (:A) * (dimindex:(B->bool)->num) (:B) [1]
proof
  1 <= (dimindex:(A->bool)->num) (:A) * (dimindex:(B->bool)->num) (:B) [2]
    by MESON_TAC [LE_1; DIMINDEX_GE_1; MULT_EQ_0];
  1 IN
  1..(dimindex:(A->bool)->num) (:A) * (dimindex:(B->bool)->num) (:B) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_NUMSEG; LE_REFL]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "1")),3;
|miz})) in
  new_type_definition "finite_prod" ("mk_finite_prod","dest_finite_prod") th;;

let FINITE_PROD_IMAGE = Miz3_inline.prove
 (`UNIV:(A,B)finite_prod->bool =
       IMAGE mk_finite_prod (1..(dimindex(:A)*dimindex(:B)))`,
  ("@binding:cart.ml:319:4:FINITE_PROD_IMAGE:0", {miz|(:(A,B)finite_prod) =
IMAGE mk_finite_prod (1..dimindex (:A) * dimindex (:B)) by (REWRITE_TAC [EXTENSION; IN_UNIV; IN_IMAGE] THEN MESON_TAC [finite_prod_tybij]);
|miz}));;

let DIMINDEX_HAS_SIZE_FINITE_PROD = Miz3_inline.prove
 (`(UNIV:(M,N)finite_prod->bool) HAS_SIZE (dimindex(:M) * dimindex(:N))`,
  ("@binding:cart.ml:325:4:DIMINDEX_HAS_SIZE_FINITE_PROD:0", {miz|(:(M,N)finite_prod) HAS_SIZE dimindex (:M) * dimindex (:N)
proof
  (forall x y.
       x IN 1..dimindex (:M) * dimindex (:N) /\
       y IN 1..dimindex (:M) * dimindex (:N) /\
       (mk_finite_prod :num->(M,N)finite_prod) x =
       (mk_finite_prod :num->(M,N)finite_prod) y
       ==> x = y) /\
  1..dimindex (:M) * dimindex (:N) HAS_SIZE dimindex (:M) * dimindex (:N) [sufficient2] by (REWRITE_TAC [HAS_SIZE_NUMSEG_1] THEN MESON_TAC [finite_prod_tybij]);
  (IMAGE :(num->(M,N)finite_prod)->(num->bool)->(M,N)finite_prod->bool)
  mk_finite_prod
  (1..dimindex (:M) * dimindex (:N)) HAS_SIZE
  dimindex (:M) * dimindex (:N) [sufficient] by MATCH_MP_TAC HAS_SIZE_IMAGE_INJ, sufficient2;
qed by SIMP_TAC [FINITE_PROD_IMAGE], sufficient;
|miz}));;

let DIMINDEX_FINITE_PROD = Miz3_inline.prove
 (`dimindex(:(M,N)finite_prod) = dimindex(:M) * dimindex(:N)`,
  ("@binding:cart.ml:332:4:DIMINDEX_FINITE_PROD:0", {miz|dimindex (:(M,N)finite_prod) = dimindex (:M) * dimindex (:N) by (GEN_REWRITE_TAC LAND_CONV [dimindex] THEN REWRITE_TAC [REWRITE_RULE [HAS_SIZE] DIMINDEX_HAS_SIZE_FINITE_PROD]);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Type constructors for setting up finite types indexed by binary numbers.  *)
(* ------------------------------------------------------------------------- *)

let tybit0_INDUCT,tybit0_RECURSION = define_type
  "tybit0 = mktybit0((A,A)finite_sum)";;

let tybit1_INDUCT,tybit1_RECURSION = define_type
  "tybit1 = mktybit1(((A,A)finite_sum,1)finite_sum)";;

let HAS_SIZE_TYBIT0 = Miz3_inline.prove
 (`(:(A)tybit0) HAS_SIZE 2 * dimindex(:A)`,
  ("@binding:cart.ml:347:4:HAS_SIZE_TYBIT0:0", {miz|(:(A)tybit0) HAS_SIZE 2 * (dimindex:(A->bool)->num) (:A) [1]
proof
  !(y:(A)tybit0).
      ?(x:(A,A)finite_sum).
          (mktybit0:(A,A)finite_sum->(A)tybit0) (x:(A,A)finite_sum) =
          (y:(A)tybit0) [2]
    by exec_tactic "MESON_TAC [cases \"tybit0\"]";
  (!(y:(A)tybit0).
       (y:(A)tybit0) IN (:(A)tybit0)
       ==> (?(x:(A,A)finite_sum).
                (mktybit0:(A,A)finite_sum->(A)tybit0)
                (x:(A,A)finite_sum) =
                (y:(A)tybit0))) /\
  (!(x:(A,A)finite_sum).
       ((mktybit0:(A,A)finite_sum->(A)tybit0) (x:(A,A)finite_sum) IN
        (:(A)tybit0)) =
       ((x:(A,A)finite_sum) IN (:(A,A)finite_sum))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_UNIV]),2;
  (IMAGE:((A,A)finite_sum->(A)tybit0)->((A,A)finite_sum->bool)->(A)tybit0->bool)
  (mktybit0:(A,A)finite_sum->(A)tybit0)
  (:(A,A)finite_sum) =
  (:(A)tybit0) [4]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC SURJECTIVE_IMAGE_EQ),3;
  (:(A)tybit0) =
  (IMAGE:((A,A)finite_sum->(A)tybit0)->((A,A)finite_sum->bool)->(A)tybit0->bool)
  (mktybit0:(A,A)finite_sum->(A)tybit0)
  (:(A,A)finite_sum) [5] by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC SYM_CONV),4;
  (:(A,A)finite_sum) HAS_SIZE
  (dimindex:(A->bool)->num) (:A) + (dimindex:(A->bool)->num) (:A)
  ==> (:(A,A)finite_sum) HAS_SIZE 2 * (dimindex:(A->bool)->num) (:A) [6]
    from REWRITE_TAC [DIMINDEX_FINITE_SUM; GSYM MULT_2];
  (:(A,A)finite_sum) HAS_SIZE 2 * (dimindex:(A->bool)->num) (:A) [7] by MIZ3_HOL_BRANCHES [] 1 (W
  ((o)
     ((o) ((o) MP_TAC (PART_MATCH lhand DIMINDEX_HAS_SIZE_FINITE_SUM)) lhand)
     snd)),6;
  (!(x:(A,A)finite_sum) (y:(A,A)finite_sum).
       (x:(A,A)finite_sum) IN (:(A,A)finite_sum) /\
       (y:(A,A)finite_sum) IN (:(A,A)finite_sum) /\
       (mktybit0:(A,A)finite_sum->(A)tybit0) (x:(A,A)finite_sum) =
       (mktybit0:(A,A)finite_sum->(A)tybit0) (y:(A,A)finite_sum)
       ==> (x:(A,A)finite_sum) = (y:(A,A)finite_sum)) /\
  (:(A,A)finite_sum) HAS_SIZE 2 * (dimindex:(A->bool)->num) (:A) [8]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_UNIV; injectivity "tybit0"]),7;
  (IMAGE:((A,A)finite_sum->(A)tybit0)->((A,A)finite_sum->bool)->(A)tybit0->bool)
  (mktybit0:(A,A)finite_sum->(A)tybit0)
  (:(A,A)finite_sum) HAS_SIZE
  2 * (dimindex:(A->bool)->num) (:A) [9]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC HAS_SIZE_IMAGE_INJ),8;
qed by MIZ3_HOL_BRANCHES [] 2 (SUBGOAL_THEN (parse_term "(:(A)tybit0) = IMAGE mktybit0 (:(A,A)finite_sum)")
  SUBST1_TAC),5,9;
|miz}));;

let HAS_SIZE_TYBIT1 = Miz3_inline.prove
 (`(:(A)tybit1) HAS_SIZE 2 * dimindex(:A) + 1`,
  ("@binding:cart.ml:360:4:HAS_SIZE_TYBIT1:0", {miz|(:(A)tybit1) HAS_SIZE 2 * (dimindex:(A->bool)->num) (:A) + 1 [1]
proof
  !(y:(A)tybit1).
      ?(x:((A,A)finite_sum,1)finite_sum).
          (mktybit1:((A,A)finite_sum,1)finite_sum->(A)tybit1)
          (x:((A,A)finite_sum,1)finite_sum) =
          (y:(A)tybit1) [2]
    by exec_tactic "MESON_TAC [cases \"tybit1\"]";
  (!(y:(A)tybit1).
       (y:(A)tybit1) IN (:(A)tybit1)
       ==> (?(x:((A,A)finite_sum,1)finite_sum).
                (mktybit1:((A,A)finite_sum,1)finite_sum->(A)tybit1)
                (x:((A,A)finite_sum,1)finite_sum) =
                (y:(A)tybit1))) /\
  (!(x:((A,A)finite_sum,1)finite_sum).
       ((mktybit1:((A,A)finite_sum,1)finite_sum->(A)tybit1)
        (x:((A,A)finite_sum,1)finite_sum) IN
        (:(A)tybit1)) =
       ((x:((A,A)finite_sum,1)finite_sum) IN
        (:((A,A)finite_sum,1)finite_sum))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_UNIV]),2;
  (IMAGE:(((A,A)finite_sum,1)finite_sum->(A)tybit1)->(((A,A)finite_sum,1)finite_sum->bool)->(A)tybit1->bool)
  (mktybit1:((A,A)finite_sum,1)finite_sum->(A)tybit1)
  (:((A,A)finite_sum,1)finite_sum) =
  (:(A)tybit1) [4]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC SURJECTIVE_IMAGE_EQ),3;
  (:(A)tybit1) =
  (IMAGE:(((A,A)finite_sum,1)finite_sum->(A)tybit1)->(((A,A)finite_sum,1)finite_sum->bool)->(A)tybit1->bool)
  (mktybit1:((A,A)finite_sum,1)finite_sum->(A)tybit1)
  (:((A,A)finite_sum,1)finite_sum) [5]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC SYM_CONV),4;
  (:((A,A)finite_sum,1)finite_sum) HAS_SIZE
  (dimindex:((A,A)finite_sum->bool)->num) (:(A,A)finite_sum) +
  (dimindex:(1->bool)->num) (:1)
  ==> (:((A,A)finite_sum,1)finite_sum) HAS_SIZE
      2 * (dimindex:(A->bool)->num) (:A) + 1 [6]
    from REWRITE_TAC [DIMINDEX_FINITE_SUM; DIMINDEX_1; GSYM MULT_2];
  (:((A,A)finite_sum,1)finite_sum) HAS_SIZE
  2 * (dimindex:(A->bool)->num) (:A) + 1 [7] by MIZ3_HOL_BRANCHES [] 1 (W
  ((o)
     ((o) ((o) MP_TAC (PART_MATCH lhand DIMINDEX_HAS_SIZE_FINITE_SUM)) lhand)
     snd)),6;
  (!(x:((A,A)finite_sum,1)finite_sum) (y:((A,A)finite_sum,1)finite_sum).
       (x:((A,A)finite_sum,1)finite_sum) IN
       (:((A,A)finite_sum,1)finite_sum) /\
       (y:((A,A)finite_sum,1)finite_sum) IN
       (:((A,A)finite_sum,1)finite_sum) /\
       (mktybit1:((A,A)finite_sum,1)finite_sum->(A)tybit1)
       (x:((A,A)finite_sum,1)finite_sum) =
       (mktybit1:((A,A)finite_sum,1)finite_sum->(A)tybit1)
       (y:((A,A)finite_sum,1)finite_sum)
       ==> (x:((A,A)finite_sum,1)finite_sum) =
           (y:((A,A)finite_sum,1)finite_sum)) /\
  (:((A,A)finite_sum,1)finite_sum) HAS_SIZE
  2 * (dimindex:(A->bool)->num) (:A) + 1 [8]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_UNIV; injectivity "tybit1"]),7;
  (IMAGE:(((A,A)finite_sum,1)finite_sum->(A)tybit1)->(((A,A)finite_sum,1)finite_sum->bool)->(A)tybit1->bool)
  (mktybit1:((A,A)finite_sum,1)finite_sum->(A)tybit1)
  (:((A,A)finite_sum,1)finite_sum) HAS_SIZE
  2 * (dimindex:(A->bool)->num) (:A) + 1 [9]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC HAS_SIZE_IMAGE_INJ),8;
qed by MIZ3_HOL_BRANCHES [] 2 (SUBGOAL_THEN
  (parse_term
     "(:(A)tybit1) = IMAGE mktybit1 (:((A,A)finite_sum,1)finite_sum)")
  SUBST1_TAC),5,9;
|miz}));;

let DIMINDEX_TYBIT0 = Miz3_inline.prove
 (`dimindex(:(A)tybit0) = 2 * dimindex(:A)`,
  ("@binding:cart.ml:373:4:DIMINDEX_TYBIT0:0", {miz|dimindex (:(A)tybit0) = 2 * dimindex (:A)
proof
  (:(A)tybit0) HAS_SIZE 2 * dimindex (:A) [sufficient] by MATCH_ACCEPT_TAC HAS_SIZE_TYBIT0;
qed by MATCH_MP_TAC DIMINDEX_UNIQUE, sufficient;
|miz}));;

let DIMINDEX_TYBIT1 = Miz3_inline.prove
 (`dimindex(:(A)tybit1) = 2 * dimindex(:A) + 1`,
  ("@binding:cart.ml:377:4:DIMINDEX_TYBIT1:0", {miz|dimindex (:(A)tybit1) = 2 * dimindex (:A) + 1
proof
  (:(A)tybit1) HAS_SIZE 2 * dimindex (:A) + 1 [sufficient] by MATCH_ACCEPT_TAC HAS_SIZE_TYBIT1;
qed by MATCH_MP_TAC DIMINDEX_UNIQUE, sufficient;
|miz}));;

let DIMINDEX_CLAUSES = Miz3_inline.prove
 (`dimindex(:1) = 1 /\
   dimindex(:(A)tybit0) = 2 * dimindex(:A) /\
   dimindex(:(A)tybit1) = 2 * dimindex(:A) + 1`,
 ("@binding:cart.ml:381:4:DIMINDEX_CLAUSES:0", {miz|dimindex (:1) = 1 /\
dimindex (:(A)tybit0) = 2 * dimindex (:A) /\
dimindex (:(A)tybit1) = 2 * dimindex (:A) + 1
proof
  dimindex (:(A)tybit0) = 2 * dimindex (:A) /\
  dimindex (:(A)tybit1) = 2 * dimindex (:A) + 1 [sufficient]
  proof
    thus dimindex (:(A)tybit0) = 2 * dimindex (:A)
    proof
      (:(A)tybit0) HAS_SIZE 2 * dimindex (:A) [sufficient3] by REWRITE_TAC [HAS_SIZE_TYBIT0; HAS_SIZE_TYBIT1];
    qed by MATCH_MP_TAC DIMINDEX_UNIQUE, sufficient3;
    thus dimindex (:(A)tybit1) = 2 * dimindex (:A) + 1
    proof
      (:(A)tybit1) HAS_SIZE 2 * dimindex (:A) + 1 [sufficient2] by REWRITE_TAC [HAS_SIZE_TYBIT0; HAS_SIZE_TYBIT1];
    qed by MATCH_MP_TAC DIMINDEX_UNIQUE, sufficient2;
  end;
qed by REWRITE_TAC [DIMINDEX_1], sufficient;
|miz}));;

let FINITE_1 = Miz3_inline.prove
 (`FINITE (:1)`,
  ("@binding:cart.ml:389:4:FINITE_1:0", {miz|FINITE (:1) by MESON_TAC [HAS_SIZE_1; HAS_SIZE];
|miz}));;

let FINITE_TYBIT0 = Miz3_inline.prove
 (`FINITE (:A tybit0)`,
  ("@binding:cart.ml:393:4:FINITE_TYBIT0:0", {miz|FINITE (:(A)tybit0) by MESON_TAC [HAS_SIZE_TYBIT0; HAS_SIZE];
|miz}));;

let FINITE_TYBIT1 = Miz3_inline.prove
 (`FINITE (:A tybit1)`,
  ("@binding:cart.ml:397:4:FINITE_TYBIT1:0", {miz|FINITE (:(A)tybit1) by MESON_TAC [HAS_SIZE_TYBIT1; HAS_SIZE];
|miz}));;

let FINITE_CLAUSES = Miz3_inline.prove
 (`FINITE(:1) /\ FINITE(:A tybit0) /\ FINITE(:A tybit1)`,
  ("@binding:cart.ml:401:4:FINITE_CLAUSES:0", {miz|FINITE (:1) /\ FINITE (:(A)tybit0) /\ FINITE (:(A)tybit1) by REWRITE_TAC [FINITE_1; FINITE_TYBIT0; FINITE_TYBIT1];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Computing dimindex of fintypes.                                           *)
(* ------------------------------------------------------------------------- *)

let DIMINDEX_CONV : conv =
  let [pth_num;pth0;pth1;pth_one] = (CONJUNCTS o prove)
   (`(dimindex(:A) = n <=> dimindex(s:A->bool) = NUMERAL n) /\
     (dimindex(:A) = n <=> dimindex(:A tybit0) = BIT0 n) /\
     (dimindex(:A) = n <=> dimindex(:A tybit1) = BIT1 n) /\
     dimindex(:1) = BIT1 _0`,
    CONJ_TAC THENL [REWRITE_TAC[NUMERAL; dimindex]; ALL_TAC] THEN
    REWRITE_TAC[DIMINDEX_CLAUSES] THEN CONV_TAC BITS_ELIM_CONV THEN
    ARITH_TAC) in
  let nvar = `n:num` in
  let rec calc_dimindex ty =
    match ty with
      Tyapp("1",_) -> pth_one
    | Tyapp("tybit0",ty'::_) ->
        let th = calc_dimindex ty' in
        let n = rand(concl th) in
        EQ_MP (INST [n,nvar] (INST_TYPE [ty',aty] pth0)) th
    | Tyapp("tybit1",ty'::_) ->
        let th = calc_dimindex ty' in
        let n = rand(concl th) in
        EQ_MP (INST [n,nvar] (INST_TYPE [ty',aty] pth1)) th
    | _ -> fail() in
  function
    Comb(Const("dimindex",_),tm) ->
      let uty = type_of tm in
      let _,(sty::_) = dest_type uty in
      let th = calc_dimindex sty in
      let svar = mk_var("s",uty)
      and ntm = rand(concl th) in
      let pth = INST [tm,svar;ntm,nvar] (INST_TYPE [sty,aty] pth_num) in
      EQ_MP pth th
   | _ -> failwith "DIMINDEX_CONV";;

let HAS_SIZE_DIMINDEX_RULE =
  let pth = Miz3_inline.prove
   (`(:A) HAS_SIZE n <=> FINITE(:A) /\ dimindex(:A) = n`,
    ("@binding:cart.ml:443:12:__miz3_local_17716:0", {miz|parameter n be num;
(:A) HAS_SIZE n <=> FINITE (:A) /\ dimindex (:A) = n by MESON_TAC [UNIV_HAS_SIZE_DIMINDEX; HAS_SIZE];
|miz})) in
  let htm = `(HAS_SIZE) (:A)`
  and conv = GEN_REWRITE_CONV I [pth]
  and rule = EQT_ELIM o GEN_REWRITE_CONV I [FINITE_CLAUSES] in
  fun nty ->
    let tm = mk_comb(inst[nty,aty] htm,mk_numeral (dest_finty nty)) in
    let th1 = conv tm in
    EQ_MP (SYM th1)
          (CONJ (rule (lhand(rand(concl th1))))
                (DIMINDEX_CONV (lhand(rand(rand(concl th1))))));;

let DIMINDEX_TAC : tactic =
  CONV_TAC (ONCE_DEPTH_CONV DIMINDEX_CONV);;

(* ------------------------------------------------------------------------- *)
(* Remember cases 2, 3 and 4, which are especially useful for real^N.        *)
(* ------------------------------------------------------------------------- *)

let DIMINDEX_2 = Miz3_inline.prove
 (`dimindex (:2) = 2`,
  ("@binding:cart.ml:463:4:DIMINDEX_2:0", {miz|dimindex (:2) = 2 by (DIMINDEX_TAC THEN REFL_TAC);
|miz}));;

let DIMINDEX_3 = Miz3_inline.prove
 (`dimindex (:3) = 3`,
  ("@binding:cart.ml:467:4:DIMINDEX_3:0", {miz|dimindex (:3) = 3 by (DIMINDEX_TAC THEN REFL_TAC);
|miz}));;

let DIMINDEX_4 = Miz3_inline.prove
 (`dimindex (:4) = 4`,
  ("@binding:cart.ml:471:4:DIMINDEX_4:0", {miz|dimindex (:4) = 4 by (DIMINDEX_TAC THEN REFL_TAC);
|miz}));;

let HAS_SIZE_2 = (Miz3_inline.theorem "@binding:cart.ml:475:4:HAS_SIZE_2:0" {miz|(:2) HAS_SIZE 2 [1] by ACCEPT_TAC (HAS_SIZE_DIMINDEX_RULE (parse_type "2"));
|miz});;
let HAS_SIZE_3 = (Miz3_inline.theorem "@binding:cart.ml:476:4:HAS_SIZE_3:0" {miz|(:3) HAS_SIZE 3 [1] by ACCEPT_TAC (HAS_SIZE_DIMINDEX_RULE (parse_type "3"));
|miz});;
let HAS_SIZE_4 = (Miz3_inline.theorem "@binding:cart.ml:477:4:HAS_SIZE_4:0" {miz|(:4) HAS_SIZE 4 [1] by ACCEPT_TAC (HAS_SIZE_DIMINDEX_RULE (parse_type "4"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Finiteness lemma.                                                         *)
(* ------------------------------------------------------------------------- *)

let FINITE_CART = Miz3_inline.prove
 (`!P. (!i. 1 <= i /\ i <= dimindex(:N) ==> FINITE {x | P i x})
       ==> FINITE {v:A^N | !i. 1 <= i /\ i <= dimindex(:N) ==> P i (v$i)}`,
  ("@binding:cart.ml:483:4:FINITE_CART:0", {miz|!P. (((((==>) :bool->bool->bool)
  (((!) :(num->bool)->bool)
   (\(i :num).
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        ((((<=) :num->num->bool)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))) (i :num)))
       ((((<=) :num->num->bool) (i :num))
        ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
     ((FINITE :(A->bool)->bool)
      ((GSPEC :(A->bool)->A->bool)
       (\(v :A).
        (((?) :(A->bool)->bool)
         (\(x :A).
          ((((SETSPEC :A->bool->A->bool) (v :A))
            (((P :num->A->bool) (i :num)) (x :A))) (x :A)))))))))))
 ((FINITE :(A^N->bool)->bool)
  ((GSPEC :(A^N->bool)->A^N->bool)
   (\(v :A^N).
    (((?) :(A^N->bool)->bool)
     (\(v' :A^N).
      ((((SETSPEC :A^N->bool->A^N->bool) (v :A^N))
        (((!) :(num->bool)->bool)
         (\(i :num).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((<=) :num->num->bool)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
               (i :num)))
             ((((<=) :num->num->bool) (i :num))
              ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
           (((P :num->A->bool) (i :num))
            (((($) :A^N->num->A) (v' :A^N)) (i :num))))))) (v' :A^N)))))))))
proof
  let P be num->A->bool;
  assume forall i. 1 <= i /\ i <= dimindex (:N) ==> FINITE {x | P i x} [hyp];
  (((!) :(num->bool)->bool)
   (\(n :num).
    ((((==>) :bool->bool->bool)
      ((((<=) :num->num->bool) (n :num))
       ((dimindex :(N->bool)->num) (UNIV :N->bool))))
     ((FINITE :(A^N->bool)->bool)
      ((GSPEC :(A^N->bool)->A^N->bool)
       (\(v :A^N).
        (((?) :(A^N->bool)->bool)
         (\(v' :A^N).
          ((((SETSPEC :A^N->bool->A^N->bool) (v :A^N))
            ((((/\) :bool->bool->bool)
              (((!) :(num->bool)->bool)
               (\(i :num).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((<=) :num->num->bool)
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                     (i :num)))
                   ((((/\) :bool->bool->bool)
                     ((((<=) :num->num->bool) (i :num))
                      ((dimindex :(N->bool)->num) (UNIV :N->bool))))
                    ((((<=) :num->num->bool) (i :num)) (n :num)))))
                 (((P :num->A->bool) (i :num))
                  (((($) :A^N->num->A) (v' :A^N)) (i :num)))))))
             (((!) :(num->bool)->bool)
              (\(i :num).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((<=) :num->num->bool)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                    (i :num)))
                  ((((/\) :bool->bool->bool)
                    ((((<=) :num->num->bool) (i :num))
                     ((dimindex :(N->bool)->num) (UNIV :N->bool))))
                   ((((<) :num->num->bool) (n :num)) (i :num)))))
                ((((=) :A->A->bool)
                  (((($) :A^N->num->A) (v' :A^N)) (i :num)))
                 (((@) :(A->bool)->A) (\(x :A). (F :bool)))))))))
           (v' :A^N)))))))))) [first]
  proof
    ((((==>) :bool->bool->bool)
      ((((<=) :num->num->bool) ((NUMERAL :num->num) (_0 :num)))
       ((dimindex :(N->bool)->num) (UNIV :N->bool))))
     ((FINITE :(A^N->bool)->bool)
      ((GSPEC :(A^N->bool)->A^N->bool)
       (\(v :A^N).
        (((?) :(A^N->bool)->bool)
         (\(v' :A^N).
          ((((SETSPEC :A^N->bool->A^N->bool) (v :A^N))
            ((((/\) :bool->bool->bool)
              (((!) :(num->bool)->bool)
               (\(i :num).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((<=) :num->num->bool)
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                     (i :num)))
                   ((((/\) :bool->bool->bool)
                     ((((<=) :num->num->bool) (i :num))
                      ((dimindex :(N->bool)->num) (UNIV :N->bool))))
                    ((((<=) :num->num->bool) (i :num))
                     ((NUMERAL :num->num) (_0 :num))))))
                 (((P :num->A->bool) (i :num))
                  (((($) :A^N->num->A) (v' :A^N)) (i :num)))))))
             (((!) :(num->bool)->bool)
              (\(i :num).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((<=) :num->num->bool)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                    (i :num)))
                  ((((/\) :bool->bool->bool)
                    ((((<=) :num->num->bool) (i :num))
                     ((dimindex :(N->bool)->num) (UNIV :N->bool))))
                   ((((<) :num->num->bool) ((NUMERAL :num->num) (_0 :num)))
                    (i :num)))))
                ((((=) :A->A->bool)
                  (((($) :A^N->num->A) (v' :A^N)) (i :num)))
                 (((@) :(A->bool)->A) (\(x :A). (F :bool)))))))))
           (v' :A^N)))))))) [base]
    proof
      ((((=) :(A^N->bool)->(A^N->bool)->bool)
        ((GSPEC :(A^N->bool)->A^N->bool)
         (\(v :A^N).
          (((?) :(A^N->bool)->bool)
           (\(v' :A^N).
            ((((SETSPEC :A^N->bool->A^N->bool) (v :A^N))
              (((!) :(num->bool)->bool)
               (\(i :num).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((<=) :num->num->bool)
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                     (i :num)))
                   ((((<=) :num->num->bool) (i :num))
                    ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
                 ((((=) :A->A->bool)
                   (((($) :A^N->num->A) (v' :A^N)) (i :num)))
                  (((@) :(A->bool)->A) (\(x :A). (F :bool)))))))) (v' :A^N)))))))
       ((((INSERT) :A^N->(A^N->bool)->A^N->bool)
         (((lambda) :(num->A)->A^N)
          (\(i :num). (((@) :(A->bool)->A) (\(x :A). (F :bool))))))
        (EMPTY :A^N->bool))) [sufficient3] by SIMP_TAC [EXTENSION; IN_SING; IN_ELIM_THM; CART_EQ; LAMBDA_BETA];
      0 <= dimindex (:N)
      ==> FINITE
          {(v' :A^N) | forall i.
                           1 <= i /\ i <= dimindex (:N)
                           ==> (v' :A^N)$i = (@x. false)} [sufficient2] by SUBGOAL_THEN
        (parse_term
           "{v | !i. 1 <= i /\\ i <= dimindex (:N) ==> v$i = (@x. F)} =\n      {(lambda i. @x. F):A^N}")
        (fun th -> SIMP_TAC [FINITE_RULES; th]), hyp, sufficient3;
      0 <= dimindex (:N)
      ==> FINITE
          {(v' :A^N) | forall i.
                           1 <= i /\ i <= dimindex (:N) /\ 0 < i
                           ==> (v' :A^N)$i = (@x. false)} [sufficient] by SIMP_TAC
        [ARITH_RULE
           (parse_term "1 <= i /\\ i <= n /\\ 0 < i <=> 1 <= i /\\ i <= n")], hyp, sufficient2;
    qed by REWRITE_TAC [ARITH_RULE (parse_term "1 <= i /\\ i <= n /\\ i <= 0 <=> F")], sufficient;
    now [step]
      let n be num;
      assume ((((==>) :bool->bool->bool)
        ((((<=) :num->num->bool) (n :num))
         ((dimindex :(N->bool)->num) (UNIV :N->bool))))
       ((FINITE :(A^N->bool)->bool)
        ((GSPEC :(A^N->bool)->A^N->bool)
         (\(v :A^N).
          (((?) :(A^N->bool)->bool)
           (\(v' :A^N).
            ((((SETSPEC :A^N->bool->A^N->bool) (v :A^N))
              ((((/\) :bool->bool->bool)
                (((!) :(num->bool)->bool)
                 (\(i :num).
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((<=) :num->num->bool)
                        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                       (i :num)))
                     ((((/\) :bool->bool->bool)
                       ((((<=) :num->num->bool) (i :num))
                        ((dimindex :(N->bool)->num) (UNIV :N->bool))))
                      ((((<=) :num->num->bool) (i :num)) (n :num)))))
                   (((P :num->A->bool) (i :num))
                    (((($) :A^N->num->A) (v' :A^N)) (i :num)))))))
               (((!) :(num->bool)->bool)
                (\(i :num).
                 ((((==>) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((<=) :num->num->bool)
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                      (i :num)))
                    ((((/\) :bool->bool->bool)
                      ((((<=) :num->num->bool) (i :num))
                       ((dimindex :(N->bool)->num) (UNIV :N->bool))))
                     ((((<) :num->num->bool) (n :num)) (i :num)))))
                  ((((=) :A->A->bool)
                    (((($) :A^N->num->A) (v' :A^N)) (i :num)))
                   (((@) :(A->bool)->A) (\(x :A). (F :bool)))))))))
             (v' :A^N)))))))) [hyp2];
      thus ((((==>) :bool->bool->bool)
        ((((<=) :num->num->bool) ((SUC :num->num) (n :num)))
         ((dimindex :(N->bool)->num) (UNIV :N->bool))))
       ((FINITE :(A^N->bool)->bool)
        ((GSPEC :(A^N->bool)->A^N->bool)
         (\(v :A^N).
          (((?) :(A^N->bool)->bool)
           (\(v' :A^N).
            ((((SETSPEC :A^N->bool->A^N->bool) (v :A^N))
              ((((/\) :bool->bool->bool)
                (((!) :(num->bool)->bool)
                 (\(i :num).
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((<=) :num->num->bool)
                        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                       (i :num)))
                     ((((/\) :bool->bool->bool)
                       ((((<=) :num->num->bool) (i :num))
                        ((dimindex :(N->bool)->num) (UNIV :N->bool))))
                      ((((<=) :num->num->bool) (i :num))
                       ((SUC :num->num) (n :num))))))
                   (((P :num->A->bool) (i :num))
                    (((($) :A^N->num->A) (v' :A^N)) (i :num)))))))
               (((!) :(num->bool)->bool)
                (\(i :num).
                 ((((==>) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((<=) :num->num->bool)
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                      (i :num)))
                    ((((/\) :bool->bool->bool)
                      ((((<=) :num->num->bool) (i :num))
                       ((dimindex :(N->bool)->num) (UNIV :N->bool))))
                     ((((<) :num->num->bool) ((SUC :num->num) (n :num)))
                      (i :num)))))
                  ((((=) :A->A->bool)
                    (((($) :A^N->num->A) (v' :A^N)) (i :num)))
                   (((@) :(A->bool)->A) (\(x :A). (F :bool)))))))))
             (v' :A^N))))))))
      proof
        assume SUC n <= dimindex (:N) [hyp3];
        (((?) :((A^N->bool)->bool)->bool)
         (\(t :A^N->bool).
          ((((/\) :bool->bool->bool)
            ((FINITE :(A^N->bool)->bool) (t :A^N->bool)))
           ((((SUBSET) :(A^N->bool)->(A^N->bool)->bool)
             ((GSPEC :(A^N->bool)->A^N->bool)
              (\(v :A^N).
               (((?) :(A^N->bool)->bool)
                (\(v' :A^N).
                 ((((SETSPEC :A^N->bool->A^N->bool) (v :A^N))
                   ((((/\) :bool->bool->bool)
                     (((!) :(num->bool)->bool)
                      (\(i :num).
                       ((((==>) :bool->bool->bool)
                         ((((/\) :bool->bool->bool)
                           ((((<=) :num->num->bool)
                             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                            (i :num)))
                          ((((/\) :bool->bool->bool)
                            ((((<=) :num->num->bool) (i :num))
                             ((dimindex :(N->bool)->num) (UNIV :N->bool))))
                           ((((<=) :num->num->bool) (i :num))
                            ((SUC :num->num) (n :num))))))
                        (((P :num->A->bool) (i :num))
                         (((($) :A^N->num->A) (v' :A^N)) (i :num)))))))
                    (((!) :(num->bool)->bool)
                     (\(i :num).
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((((<=) :num->num->bool)
                            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                           (i :num)))
                         ((((/\) :bool->bool->bool)
                           ((((<=) :num->num->bool) (i :num))
                            ((dimindex :(N->bool)->num) (UNIV :N->bool))))
                          ((((<) :num->num->bool) ((SUC :num->num) (n :num)))
                           (i :num)))))
                       ((((=) :A->A->bool)
                         (((($) :A^N->num->A) (v' :A^N)) (i :num)))
                        (((@) :(A->bool)->A) (\(x :A). (F :bool)))))))))
                  (v' :A^N))))))) (t :A^N->bool))))) [sufficient4]
        proof
          take (((IMAGE :(A#A^N->A^N)->(A#A^N->bool)->A^N->bool)
            ((GABS :((A#A^N->A^N)->bool)->A#A^N->A^N)
             (\(f :A#A^N->A^N).
              (((!) :(A->bool)->bool)
               (\(x :A).
                (((!) :(A^N->bool)->bool)
                 (\(v :A^N).
                  (((GEQ :A^N->A^N->bool)
                    ((f :A#A^N->A^N) ((((,) :A->A^N->A#A^N) (x :A)) (v :A^N))))
                   (((lambda) :(num->A)->A^N)
                    (\(i :num).
                     ((((COND :bool->A->A->A)
                        ((((=) :num->num->bool) (i :num))
                         ((SUC :num->num) (n :num)))) (x :A))
                      (((($) :A^N->num->A) (v :A^N)) (i :num)))))))))))))
           ((GSPEC :(A#A^N->bool)->A#A^N->bool)
            (\(v :A#A^N).
             (((?) :(A->bool)->bool)
              (\(x :A).
               (((?) :(A^N->bool)->bool)
                (\(v' :A^N).
                 ((((SETSPEC :A#A^N->bool->A#A^N->bool) (v :A#A^N))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :A->(A->bool)->bool) (x :A))
                      ((GSPEC :(A->bool)->A->bool)
                       (\(v :A).
                        (((?) :(A->bool)->bool)
                         (\(x :A).
                          ((((SETSPEC :A->bool->A->bool) (v :A))
                            (((P :num->A->bool) ((SUC :num->num) (n :num)))
                             (x :A))) (x :A))))))))
                    ((((IN) :A^N->(A^N->bool)->bool) (v' :A^N))
                     ((GSPEC :(A^N->bool)->A^N->bool)
                      (\(v :A^N).
                       (((?) :(A^N->bool)->bool)
                        (\(v' :A^N).
                         ((((SETSPEC :A^N->bool->A^N->bool) (v :A^N))
                           ((((/\) :bool->bool->bool)
                             (((!) :(num->bool)->bool)
                              (\(i :num).
                               ((((==>) :bool->bool->bool)
                                 ((((/\) :bool->bool->bool)
                                   ((((<=) :num->num->bool)
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num)))) (i :num)))
                                  ((((/\) :bool->bool->bool)
                                    ((((<=) :num->num->bool) (i :num))
                                     ((dimindex :(N->bool)->num) (UNIV :N->bool))))
                                   ((((<=) :num->num->bool) (i :num)) (n :num)))))
                                (((P :num->A->bool) (i :num))
                                 (((($) :A^N->num->A) (v' :A^N)) (i :num)))))))
                            (((!) :(num->bool)->bool)
                             (\(i :num).
                              ((((==>) :bool->bool->bool)
                                ((((/\) :bool->bool->bool)
                                  ((((<=) :num->num->bool)
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num)))) (i :num)))
                                 ((((/\) :bool->bool->bool)
                                   ((((<=) :num->num->bool) (i :num))
                                    ((dimindex :(N->bool)->num) (UNIV :N->bool))))
                                  ((((<) :num->num->bool) (n :num)) (i :num)))))
                               ((((=) :A->A->bool)
                                 (((($) :A^N->num->A) (v' :A^N)) (i :num)))
                                (((@) :(A->bool)->A) (\(x :A). (F :bool)))))))))
                          (v' :A^N)))))))))
                  ((((,) :A->A^N->A#A^N) (x :A)) (v' :A^N))))))))));
          thus ((FINITE :(A^N->bool)->bool)
           (((IMAGE :(A#A^N->A^N)->(A#A^N->bool)->A^N->bool)
             ((GABS :((A#A^N->A^N)->bool)->A#A^N->A^N)
              (\(f :A#A^N->A^N).
               (((!) :(A->bool)->bool)
                (\(x :A).
                 (((!) :(A^N->bool)->bool)
                  (\(v :A^N).
                   (((GEQ :A^N->A^N->bool)
                     ((f :A#A^N->A^N) ((((,) :A->A^N->A#A^N) (x :A)) (v :A^N))))
                    (((lambda) :(num->A)->A^N)
                     (\(i :num).
                      ((((COND :bool->A->A->A)
                         ((((=) :num->num->bool) (i :num))
                          ((SUC :num->num) (n :num)))) (x :A))
                       (((($) :A^N->num->A) (v :A^N)) (i :num)))))))))))))
            ((GSPEC :(A#A^N->bool)->A#A^N->bool)
             (\(v :A#A^N).
              (((?) :(A->bool)->bool)
               (\(x :A).
                (((?) :(A^N->bool)->bool)
                 (\(v' :A^N).
                  ((((SETSPEC :A#A^N->bool->A#A^N->bool) (v :A#A^N))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :A->(A->bool)->bool) (x :A))
                       ((GSPEC :(A->bool)->A->bool)
                        (\(v :A).
                         (((?) :(A->bool)->bool)
                          (\(x :A).
                           ((((SETSPEC :A->bool->A->bool) (v :A))
                             (((P :num->A->bool) ((SUC :num->num) (n :num)))
                              (x :A))) (x :A))))))))
                     ((((IN) :A^N->(A^N->bool)->bool) (v' :A^N))
                      ((GSPEC :(A^N->bool)->A^N->bool)
                       (\(v :A^N).
                        (((?) :(A^N->bool)->bool)
                         (\(v' :A^N).
                          ((((SETSPEC :A^N->bool->A^N->bool) (v :A^N))
                            ((((/\) :bool->bool->bool)
                              (((!) :(num->bool)->bool)
                               (\(i :num).
                                ((((==>) :bool->bool->bool)
                                  ((((/\) :bool->bool->bool)
                                    ((((<=) :num->num->bool)
                                      ((NUMERAL :num->num)
                                       ((BIT1 :num->num) (_0 :num)))) (i :num)))
                                   ((((/\) :bool->bool->bool)
                                     ((((<=) :num->num->bool) (i :num))
                                      ((dimindex :(N->bool)->num)
                                       (UNIV :N->bool))))
                                    ((((<=) :num->num->bool) (i :num)) (n :num)))))
                                 (((P :num->A->bool) (i :num))
                                  (((($) :A^N->num->A) (v' :A^N)) (i :num)))))))
                             (((!) :(num->bool)->bool)
                              (\(i :num).
                               ((((==>) :bool->bool->bool)
                                 ((((/\) :bool->bool->bool)
                                   ((((<=) :num->num->bool)
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num)))) (i :num)))
                                  ((((/\) :bool->bool->bool)
                                    ((((<=) :num->num->bool) (i :num))
                                     ((dimindex :(N->bool)->num) (UNIV :N->bool))))
                                   ((((<) :num->num->bool) (n :num)) (i :num)))))
                                ((((=) :A->A->bool)
                                  (((($) :A^N->num->A) (v' :A^N)) (i :num)))
                                 (((@) :(A->bool)->A) (\(x :A). (F :bool)))))))))
                           (v' :A^N)))))))))
                   ((((,) :A->A^N->A#A^N) (x :A)) (v' :A^N)))))))))))
          proof
            ((FINITE :(A#A^N->bool)->bool)
             ((GSPEC :(A#A^N->bool)->A#A^N->bool)
              (\(v :A#A^N).
               (((?) :(A->bool)->bool)
                (\(x :A).
                 (((?) :(A^N->bool)->bool)
                  (\(v' :A^N).
                   ((((SETSPEC :A#A^N->bool->A#A^N->bool) (v :A#A^N))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :A->(A->bool)->bool) (x :A))
                        ((GSPEC :(A->bool)->A->bool)
                         (\(v :A).
                          (((?) :(A->bool)->bool)
                           (\(x :A).
                            ((((SETSPEC :A->bool->A->bool) (v :A))
                              (((P :num->A->bool) ((SUC :num->num) (n :num)))
                               (x :A))) (x :A))))))))
                      ((((IN) :A^N->(A^N->bool)->bool) (v' :A^N))
                       ((GSPEC :(A^N->bool)->A^N->bool)
                        (\(v :A^N).
                         (((?) :(A^N->bool)->bool)
                          (\(v' :A^N).
                           ((((SETSPEC :A^N->bool->A^N->bool) (v :A^N))
                             ((((/\) :bool->bool->bool)
                               (((!) :(num->bool)->bool)
                                (\(i :num).
                                 ((((==>) :bool->bool->bool)
                                   ((((/\) :bool->bool->bool)
                                     ((((<=) :num->num->bool)
                                       ((NUMERAL :num->num)
                                        ((BIT1 :num->num) (_0 :num)))) (i :num)))
                                    ((((/\) :bool->bool->bool)
                                      ((((<=) :num->num->bool) (i :num))
                                       ((dimindex :(N->bool)->num) (UNIV :N->bool))))
                                     ((((<=) :num->num->bool) (i :num)) (n :num)))))
                                  (((P :num->A->bool) (i :num))
                                   (((($) :A^N->num->A) (v' :A^N)) (i :num)))))))
                              (((!) :(num->bool)->bool)
                               (\(i :num).
                                ((((==>) :bool->bool->bool)
                                  ((((/\) :bool->bool->bool)
                                    ((((<=) :num->num->bool)
                                      ((NUMERAL :num->num)
                                       ((BIT1 :num->num) (_0 :num)))) (i :num)))
                                   ((((/\) :bool->bool->bool)
                                     ((((<=) :num->num->bool) (i :num))
                                      ((dimindex :(N->bool)->num) (UNIV :N->bool))))
                                    ((((<) :num->num->bool) (n :num)) (i :num)))))
                                 ((((=) :A->A->bool)
                                   (((($) :A^N->num->A) (v' :A^N)) (i :num)))
                                  (((@) :(A->bool)->A) (\(x :A). (F :bool)))))))))
                            (v' :A^N)))))))))
                    ((((,) :A->A^N->A#A^N) (x :A)) (v' :A^N)))))))))) [sufficient9] by ASM_SIMP_TAC
              [FINITE_PRODUCT;
              ARITH_RULE (parse_term "1 <= SUC n");
              ARITH_RULE (parse_term "SUC n <= m ==> n <= m")], hyp, hyp2, hyp3;
          qed by MATCH_MP_TAC FINITE_IMAGE, sufficient9;
          thus ((((SUBSET) :(A^N->bool)->(A^N->bool)->bool)
            ((GSPEC :(A^N->bool)->A^N->bool)
             (\(v :A^N).
              (((?) :(A^N->bool)->bool)
               (\(v' :A^N).
                ((((SETSPEC :A^N->bool->A^N->bool) (v :A^N))
                  ((((/\) :bool->bool->bool)
                    (((!) :(num->bool)->bool)
                     (\(i :num).
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((((<=) :num->num->bool)
                            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                           (i :num)))
                         ((((/\) :bool->bool->bool)
                           ((((<=) :num->num->bool) (i :num))
                            ((dimindex :(N->bool)->num) (UNIV :N->bool))))
                          ((((<=) :num->num->bool) (i :num))
                           ((SUC :num->num) (n :num))))))
                       (((P :num->A->bool) (i :num))
                        (((($) :A^N->num->A) (v' :A^N)) (i :num)))))))
                   (((!) :(num->bool)->bool)
                    (\(i :num).
                     ((((==>) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((((<=) :num->num->bool)
                           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                          (i :num)))
                        ((((/\) :bool->bool->bool)
                          ((((<=) :num->num->bool) (i :num))
                           ((dimindex :(N->bool)->num) (UNIV :N->bool))))
                         ((((<) :num->num->bool) ((SUC :num->num) (n :num)))
                          (i :num)))))
                      ((((=) :A->A->bool)
                        (((($) :A^N->num->A) (v' :A^N)) (i :num)))
                       (((@) :(A->bool)->A) (\(x :A). (F :bool)))))))))
                 (v' :A^N)))))))
           (((IMAGE :(A#A^N->A^N)->(A#A^N->bool)->A^N->bool)
             ((GABS :((A#A^N->A^N)->bool)->A#A^N->A^N)
              (\(f :A#A^N->A^N).
               (((!) :(A->bool)->bool)
                (\(x :A).
                 (((!) :(A^N->bool)->bool)
                  (\(v :A^N).
                   (((GEQ :A^N->A^N->bool)
                     ((f :A#A^N->A^N) ((((,) :A->A^N->A#A^N) (x :A)) (v :A^N))))
                    (((lambda) :(num->A)->A^N)
                     (\(i :num).
                      ((((COND :bool->A->A->A)
                         ((((=) :num->num->bool) (i :num))
                          ((SUC :num->num) (n :num)))) (x :A))
                       (((($) :A^N->num->A) (v :A^N)) (i :num)))))))))))))
            ((GSPEC :(A#A^N->bool)->A#A^N->bool)
             (\(v :A#A^N).
              (((?) :(A->bool)->bool)
               (\(x :A).
                (((?) :(A^N->bool)->bool)
                 (\(v' :A^N).
                  ((((SETSPEC :A#A^N->bool->A#A^N->bool) (v :A#A^N))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :A->(A->bool)->bool) (x :A))
                       ((GSPEC :(A->bool)->A->bool)
                        (\(v :A).
                         (((?) :(A->bool)->bool)
                          (\(x :A).
                           ((((SETSPEC :A->bool->A->bool) (v :A))
                             (((P :num->A->bool) ((SUC :num->num) (n :num)))
                              (x :A))) (x :A))))))))
                     ((((IN) :A^N->(A^N->bool)->bool) (v' :A^N))
                      ((GSPEC :(A^N->bool)->A^N->bool)
                       (\(v :A^N).
                        (((?) :(A^N->bool)->bool)
                         (\(v' :A^N).
                          ((((SETSPEC :A^N->bool->A^N->bool) (v :A^N))
                            ((((/\) :bool->bool->bool)
                              (((!) :(num->bool)->bool)
                               (\(i :num).
                                ((((==>) :bool->bool->bool)
                                  ((((/\) :bool->bool->bool)
                                    ((((<=) :num->num->bool)
                                      ((NUMERAL :num->num)
                                       ((BIT1 :num->num) (_0 :num)))) (i :num)))
                                   ((((/\) :bool->bool->bool)
                                     ((((<=) :num->num->bool) (i :num))
                                      ((dimindex :(N->bool)->num)
                                       (UNIV :N->bool))))
                                    ((((<=) :num->num->bool) (i :num)) (n :num)))))
                                 (((P :num->A->bool) (i :num))
                                  (((($) :A^N->num->A) (v' :A^N)) (i :num)))))))
                             (((!) :(num->bool)->bool)
                              (\(i :num).
                               ((((==>) :bool->bool->bool)
                                 ((((/\) :bool->bool->bool)
                                   ((((<=) :num->num->bool)
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num)))) (i :num)))
                                  ((((/\) :bool->bool->bool)
                                    ((((<=) :num->num->bool) (i :num))
                                     ((dimindex :(N->bool)->num) (UNIV :N->bool))))
                                   ((((<) :num->num->bool) (n :num)) (i :num)))))
                                ((((=) :A->A->bool)
                                  (((($) :A^N->num->A) (v' :A^N)) (i :num)))
                                 (((@) :(A->bool)->A) (\(x :A). (F :bool)))))))))
                           (v' :A^N)))))))))
                   ((((,) :A->A^N->A#A^N) (x :A)) (v' :A^N)))))))))))
          proof
            (((!) :(A^N->bool)->bool)
             (\(x :A^N).
              ((((==>) :bool->bool->bool)
                ((((IN) :A^N->(A^N->bool)->bool) (x :A^N))
                 ((GSPEC :(A^N->bool)->A^N->bool)
                  (\(v :A^N).
                   (((?) :(A^N->bool)->bool)
                    (\(v' :A^N).
                     ((((SETSPEC :A^N->bool->A^N->bool) (v :A^N))
                       ((((/\) :bool->bool->bool)
                         (((!) :(num->bool)->bool)
                          (\(i :num).
                           ((((==>) :bool->bool->bool)
                             ((((/\) :bool->bool->bool)
                               ((((<=) :num->num->bool)
                                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                                (i :num)))
                              ((((/\) :bool->bool->bool)
                                ((((<=) :num->num->bool) (i :num))
                                 ((dimindex :(N->bool)->num) (UNIV :N->bool))))
                               ((((<=) :num->num->bool) (i :num))
                                ((SUC :num->num) (n :num))))))
                            (((P :num->A->bool) (i :num))
                             (((($) :A^N->num->A) (v' :A^N)) (i :num)))))))
                        (((!) :(num->bool)->bool)
                         (\(i :num).
                          ((((==>) :bool->bool->bool)
                            ((((/\) :bool->bool->bool)
                              ((((<=) :num->num->bool)
                                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                               (i :num)))
                             ((((/\) :bool->bool->bool)
                               ((((<=) :num->num->bool) (i :num))
                                ((dimindex :(N->bool)->num) (UNIV :N->bool))))
                              ((((<) :num->num->bool) ((SUC :num->num) (n :num)))
                               (i :num)))))
                           ((((=) :A->A->bool)
                             (((($) :A^N->num->A) (v' :A^N)) (i :num)))
                            (((@) :(A->bool)->A) (\(x :A). (F :bool)))))))))
                      (v' :A^N))))))))
               (((?) :(A->bool)->bool)
                (\(p1 :A).
                 (((?) :(A^N->bool)->bool)
                  (\(p2 :A^N).
                   ((((/\) :bool->bool->bool)
                     ((((=) :A^N->A^N->bool) (x :A^N))
                      (((lambda) :(num->A)->A^N)
                       (\(i :num).
                        ((((COND :bool->A->A->A)
                           ((((=) :num->num->bool) (i :num))
                            ((SUC :num->num) (n :num)))) (p1 :A))
                         (((($) :A^N->num->A) (p2 :A^N)) (i :num)))))))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :A->(A->bool)->bool) (p1 :A))
                       ((GSPEC :(A->bool)->A->bool)
                        (\(v :A).
                         (((?) :(A->bool)->bool)
                          (\(x :A).
                           ((((SETSPEC :A->bool->A->bool) (v :A))
                             (((P :num->A->bool) ((SUC :num->num) (n :num)))
                              (x :A))) (x :A))))))))
                     ((((IN) :A^N->(A^N->bool)->bool) (p2 :A^N))
                      ((GSPEC :(A^N->bool)->A^N->bool)
                       (\(v :A^N).
                        (((?) :(A^N->bool)->bool)
                         (\(v' :A^N).
                          ((((SETSPEC :A^N->bool->A^N->bool) (v :A^N))
                            ((((/\) :bool->bool->bool)
                              (((!) :(num->bool)->bool)
                               (\(i :num).
                                ((((==>) :bool->bool->bool)
                                  ((((/\) :bool->bool->bool)
                                    ((((<=) :num->num->bool)
                                      ((NUMERAL :num->num)
                                       ((BIT1 :num->num) (_0 :num)))) (i :num)))
                                   ((((/\) :bool->bool->bool)
                                     ((((<=) :num->num->bool) (i :num))
                                      ((dimindex :(N->bool)->num) (UNIV :N->bool))))
                                    ((((<=) :num->num->bool) (i :num)) (n :num)))))
                                 (((P :num->A->bool) (i :num))
                                  (((($) :A^N->num->A) (v' :A^N)) (i :num)))))))
                             (((!) :(num->bool)->bool)
                              (\(i :num).
                               ((((==>) :bool->bool->bool)
                                 ((((/\) :bool->bool->bool)
                                   ((((<=) :num->num->bool)
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num)))) (i :num)))
                                  ((((/\) :bool->bool->bool)
                                    ((((<=) :num->num->bool) (i :num))
                                     ((dimindex :(N->bool)->num) (UNIV :N->bool))))
                                   ((((<) :num->num->bool) (n :num)) (i :num)))))
                                ((((=) :A->A->bool)
                                  (((($) :A^N->num->A) (v' :A^N)) (i :num)))
                                 (((@) :(A->bool)->A) (\(x :A). (F :bool)))))))))
                           (v' :A^N)))))))))))))))) [sufficient5]
            proof
              now [sufficient6]
                let v be A^N;
                thus ((((==>) :bool->bool->bool)
                  ((((IN) :A^N->(A^N->bool)->bool) (v :A^N))
                   ((GSPEC :(A^N->bool)->A^N->bool)
                    (\(v :A^N).
                     (((?) :(A^N->bool)->bool)
                      (\(v' :A^N).
                       ((((SETSPEC :A^N->bool->A^N->bool) (v :A^N))
                         ((((/\) :bool->bool->bool)
                           (((!) :(num->bool)->bool)
                            (\(i :num).
                             ((((==>) :bool->bool->bool)
                               ((((/\) :bool->bool->bool)
                                 ((((<=) :num->num->bool)
                                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                                  (i :num)))
                                ((((/\) :bool->bool->bool)
                                  ((((<=) :num->num->bool) (i :num))
                                   ((dimindex :(N->bool)->num) (UNIV :N->bool))))
                                 ((((<=) :num->num->bool) (i :num))
                                  ((SUC :num->num) (n :num))))))
                              (((P :num->A->bool) (i :num))
                               (((($) :A^N->num->A) (v' :A^N)) (i :num)))))))
                          (((!) :(num->bool)->bool)
                           (\(i :num).
                            ((((==>) :bool->bool->bool)
                              ((((/\) :bool->bool->bool)
                                ((((<=) :num->num->bool)
                                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                                 (i :num)))
                               ((((/\) :bool->bool->bool)
                                 ((((<=) :num->num->bool) (i :num))
                                  ((dimindex :(N->bool)->num) (UNIV :N->bool))))
                                ((((<) :num->num->bool) ((SUC :num->num) (n :num)))
                                 (i :num)))))
                             ((((=) :A->A->bool)
                               (((($) :A^N->num->A) (v' :A^N)) (i :num)))
                              (((@) :(A->bool)->A) (\(x :A). (F :bool)))))))))
                        (v' :A^N))))))))
                 (((?) :(A->bool)->bool)
                  (\(p1 :A).
                   (((?) :(A^N->bool)->bool)
                    (\(p2 :A^N).
                     ((((/\) :bool->bool->bool)
                       ((((=) :A^N->A^N->bool) (v :A^N))
                        (((lambda) :(num->A)->A^N)
                         (\(i :num).
                          ((((COND :bool->A->A->A)
                             ((((=) :num->num->bool) (i :num))
                              ((SUC :num->num) (n :num)))) (p1 :A))
                           (((($) :A^N->num->A) (p2 :A^N)) (i :num)))))))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :A->(A->bool)->bool) (p1 :A))
                         ((GSPEC :(A->bool)->A->bool)
                          (\(v :A).
                           (((?) :(A->bool)->bool)
                            (\(x :A).
                             ((((SETSPEC :A->bool->A->bool) (v :A))
                               (((P :num->A->bool) ((SUC :num->num) (n :num))) (x :A)))
                              (x :A))))))))
                       ((((IN) :A^N->(A^N->bool)->bool) (p2 :A^N))
                        ((GSPEC :(A^N->bool)->A^N->bool)
                         (\(v :A^N).
                          (((?) :(A^N->bool)->bool)
                           (\(v' :A^N).
                            ((((SETSPEC :A^N->bool->A^N->bool) (v :A^N))
                              ((((/\) :bool->bool->bool)
                                (((!) :(num->bool)->bool)
                                 (\(i :num).
                                  ((((==>) :bool->bool->bool)
                                    ((((/\) :bool->bool->bool)
                                      ((((<=) :num->num->bool)
                                        ((NUMERAL :num->num)
                                         ((BIT1 :num->num) (_0 :num)))) (i :num)))
                                     ((((/\) :bool->bool->bool)
                                       ((((<=) :num->num->bool) (i :num))
                                        ((dimindex :(N->bool)->num) (UNIV :N->bool))))
                                      ((((<=) :num->num->bool) (i :num)) (n :num)))))
                                   (((P :num->A->bool) (i :num))
                                    (((($) :A^N->num->A) (v' :A^N)) (i :num)))))))
                               (((!) :(num->bool)->bool)
                                (\(i :num).
                                 ((((==>) :bool->bool->bool)
                                   ((((/\) :bool->bool->bool)
                                     ((((<=) :num->num->bool)
                                       ((NUMERAL :num->num)
                                        ((BIT1 :num->num) (_0 :num)))) (i :num)))
                                    ((((/\) :bool->bool->bool)
                                      ((((<=) :num->num->bool) (i :num))
                                       ((dimindex :(N->bool)->num) (UNIV :N->bool))))
                                     ((((<) :num->num->bool) (n :num)) (i :num)))))
                                  ((((=) :A->A->bool)
                                    (((($) :A^N->num->A) (v' :A^N)) (i :num)))
                                   (((@) :(A->bool)->A) (\(x :A). (F :bool)))))))))
                             (v' :A^N))))))))))))))
                proof
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      (((!) :(num->bool)->bool)
                       (\(i :num).
                        ((((==>) :bool->bool->bool)
                          ((((/\) :bool->bool->bool)
                            ((((<=) :num->num->bool)
                              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                             (i :num)))
                           ((((/\) :bool->bool->bool)
                             ((((<=) :num->num->bool) (i :num))
                              ((dimindex :(N->bool)->num) (UNIV :N->bool))))
                            ((((<=) :num->num->bool) (i :num))
                             ((SUC :num->num) (n :num))))))
                         (((P :num->A->bool) (i :num))
                          (((($) :A^N->num->A) (v :A^N)) (i :num)))))))
                     (((!) :(num->bool)->bool)
                      (\(i :num).
                       ((((==>) :bool->bool->bool)
                         ((((/\) :bool->bool->bool)
                           ((((<=) :num->num->bool)
                             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                            (i :num)))
                          ((((/\) :bool->bool->bool)
                            ((((<=) :num->num->bool) (i :num))
                             ((dimindex :(N->bool)->num) (UNIV :N->bool))))
                           ((((<) :num->num->bool) ((SUC :num->num) (n :num))) (i :num)))))
                        ((((=) :A->A->bool) (((($) :A^N->num->A) (v :A^N)) (i :num)))
                         (((@) :(A->bool)->A) (\(x :A). (F :bool)))))))))
                   (((?) :(A->bool)->bool)
                    (\(p1 :A).
                     (((?) :(A^N->bool)->bool)
                      (\(p2 :A^N).
                       ((((/\) :bool->bool->bool)
                         ((((=) :A^N->A^N->bool) (v :A^N))
                          (((lambda) :(num->A)->A^N)
                           (\(i :num).
                            ((((COND :bool->A->A->A)
                               ((((=) :num->num->bool) (i :num))
                                ((SUC :num->num) (n :num)))) (p1 :A))
                             (((($) :A^N->num->A) (p2 :A^N)) (i :num)))))))
                        ((((/\) :bool->bool->bool)
                          (((P :num->A->bool) ((SUC :num->num) (n :num))) (p1 :A)))
                         ((((/\) :bool->bool->bool)
                           (((!) :(num->bool)->bool)
                            (\(i :num).
                             ((((==>) :bool->bool->bool)
                               ((((/\) :bool->bool->bool)
                                 ((((<=) :num->num->bool)
                                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                                  (i :num)))
                                ((((/\) :bool->bool->bool)
                                  ((((<=) :num->num->bool) (i :num))
                                   ((dimindex :(N->bool)->num) (UNIV :N->bool))))
                                 ((((<=) :num->num->bool) (i :num)) (n :num)))))
                              (((P :num->A->bool) (i :num))
                               (((($) :A^N->num->A) (p2 :A^N)) (i :num)))))))
                          (((!) :(num->bool)->bool)
                           (\(i :num).
                            ((((==>) :bool->bool->bool)
                              ((((/\) :bool->bool->bool)
                                ((((<=) :num->num->bool)
                                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                                 (i :num)))
                               ((((/\) :bool->bool->bool)
                                 ((((<=) :num->num->bool) (i :num))
                                  ((dimindex :(N->bool)->num) (UNIV :N->bool))))
                                ((((<) :num->num->bool) (n :num)) (i :num)))))
                             ((((=) :A->A->bool)
                               (((($) :A^N->num->A) (p2 :A^N)) (i :num)))
                              (((@) :(A->bool)->A) (\(x :A). (F :bool))))))))))))))) [sufficient7]
                  proof
                    assume (forall i. 1 <= i /\ i <= dimindex (:N) /\ i <= SUC n ==> P i (v$i)) /\
                    (forall i.
                         1 <= i /\ i <= dimindex (:N) /\ SUC n < i ==> v$i = (@x. false)) [hyp4];
                    take v$SUC n;
                    take (((lambda) :(num->A)->A^N)
                     (\(i :num).
                      ((((COND :bool->A->A->A)
                         ((((=) :num->num->bool) (i :num)) ((SUC :num->num) (n :num))))
                        (((@) :(A->bool)->A) (\(x :A). (F :bool))))
                       (((($) :A^N->num->A) (v :A^N)) (i :num)))));
                    (forall i.
                         1 <= i /\ i <= dimindex (:N)
                         ==> v$i = (if i = SUC n then v$SUC n else v$i)) /\
                    P (SUC n) (v$SUC n) /\
                    (forall i. 1 <= i /\ i <= dimindex (:N) /\ i <= n ==> P i (v$i)) /\
                    (forall i.
                         1 <= i /\ i <= dimindex (:N) /\ n < i
                         ==> (if i = SUC n then @x. false else v$i) = (@x. false)) [sufficient8] by ASM_MESON_TAC
                      [LE;
                      ARITH_RULE (parse_term "1 <= SUC n");
                      ARITH_RULE (parse_term "n < i /\\ ~(i = SUC n) ==> SUC n < i")], hyp, hyp2, hyp3, hyp4;
                  qed by SIMP_TAC
                    [CART_EQ; LAMBDA_BETA; ARITH_RULE (parse_term "i <= n ==> ~(i = SUC n)")], hyp, hyp2, hyp3, hyp4, sufficient8;
                qed by REWRITE_TAC [IN_ELIM_THM], sufficient7;
              end;
            qed by X_GEN_TAC (parse_term "v:A^N"), hyp, hyp2, hyp3, sufficient6;
          qed by REWRITE_TAC [SUBSET; IN_IMAGE; IN_ELIM_PAIR_THM; EXISTS_PAIR_THM], sufficient5;
        end;
      qed by MATCH_MP_TAC FINITE_SUBSET, sufficient4;
    end;
  qed by INDUCT_TAC, base, step;
  ((((==>) :bool->bool->bool)
    ((((==>) :bool->bool->bool)
      ((((<=) :num->num->bool)
        ((dimindex :(N->bool)->num) (UNIV :N->bool)))
       ((dimindex :(N->bool)->num) (UNIV :N->bool))))
     ((FINITE :(A^N->bool)->bool)
      ((GSPEC :(A^N->bool)->A^N->bool)
       (\(v :A^N).
        (((?) :(A^N->bool)->bool)
         (\(v' :A^N).
          ((((SETSPEC :A^N->bool->A^N->bool) (v :A^N))
            ((((/\) :bool->bool->bool)
              (((!) :(num->bool)->bool)
               (\(i :num).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((<=) :num->num->bool)
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                     (i :num)))
                   ((((/\) :bool->bool->bool)
                     ((((<=) :num->num->bool) (i :num))
                      ((dimindex :(N->bool)->num) (UNIV :N->bool))))
                    ((((<=) :num->num->bool) (i :num))
                     ((dimindex :(N->bool)->num) (UNIV :N->bool))))))
                 (((P :num->A->bool) (i :num))
                  (((($) :A^N->num->A) (v' :A^N)) (i :num)))))))
             (((!) :(num->bool)->bool)
              (\(i :num).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((<=) :num->num->bool)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                    (i :num)))
                  ((((/\) :bool->bool->bool)
                    ((((<=) :num->num->bool) (i :num))
                     ((dimindex :(N->bool)->num) (UNIV :N->bool))))
                   ((((<) :num->num->bool)
                     ((dimindex :(N->bool)->num) (UNIV :N->bool)))
                    (i :num)))))
                ((((=) :A->A->bool)
                  (((($) :A^N->num->A) (v' :A^N)) (i :num)))
                 (((@) :(A->bool)->A) (\(x :A). (F :bool)))))))))
           (v' :A^N)))))))))
   ((FINITE :(A^N->bool)->bool)
    ((GSPEC :(A^N->bool)->A^N->bool)
     (\(v :A^N).
      (((?) :(A^N->bool)->bool)
       (\(v' :A^N).
        ((((SETSPEC :A^N->bool->A^N->bool) (v :A^N))
          (((!) :(num->bool)->bool)
           (\(i :num).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((((<=) :num->num->bool)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                 (i :num)))
               ((((<=) :num->num->bool) (i :num))
                ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
             (((P :num->A->bool) (i :num))
              (((($) :A^N->num->A) (v' :A^N)) (i :num))))))) (v' :A^N)))))))) [second] by REWRITE_TAC [LE_REFL; LET_ANTISYM];
qed by SUBGOAL_THEN
  (parse_term
     "!n. n <= dimindex(:N)\n        ==> FINITE {v:A^N | (!i. 1 <= i /\\ i <= dimindex(:N) /\\ i <= n\n                                 ==> P i (v$i)) /\\\n                            (!i. 1 <= i /\\ i <= dimindex(:N) /\\ n < i\n                                 ==> v$i = @x. F)}")
  ((o) MP_TAC (SPEC (parse_term "dimindex(:N)"))), hyp, first, second;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* More cardinality results for whole universe.                              *)
(* ------------------------------------------------------------------------- *)

let HAS_SIZE_CART_UNIV = Miz3_inline.prove
 (`!m. (:A) HAS_SIZE m ==> (:A^N) HAS_SIZE m EXP (dimindex(:N))`,
  ("@binding:cart.ml:528:4:HAS_SIZE_CART_UNIV:0", {miz|!m. ((:A) HAS_SIZE m ==> (:A^N) HAS_SIZE m EXP dimindex (:N))
proof
  let m be num;
  assume (:A) HAS_SIZE m [hyp];
  (:(N)finite_image->A) HAS_SIZE m EXP dimindex (:N) [first] by ASM_SIMP_TAC [HAS_SIZE_FUNSPACE_UNIV; HAS_SIZE_FINITE_IMAGE], hyp;
  (:(N)finite_image->A) HAS_SIZE m EXP dimindex (:N)
  ==> (:A^N) HAS_SIZE m EXP dimindex (:N) [second]
  proof
    ((forall x y.
          mk_cart x = mk_cart y
          ==> y IN (:(N)finite_image->A)
          ==> x IN (:(N)finite_image->A)
          ==> x = y)
     ==> IMAGE mk_cart (:(N)finite_image->A) HAS_SIZE m EXP dimindex (:N))
    ==> (:A^N) HAS_SIZE m EXP dimindex (:N) [sufficient]
    proof
      ((forall x y.
            (mk_cart :((N)finite_image->A)->A^N) x =
            (mk_cart :((N)finite_image->A)->A^N) y
            ==> x = y)
       ==> IMAGE (mk_cart :((N)finite_image->A)->A^N) (:(N)finite_image->A) HAS_SIZE
           m EXP dimindex (:N))
      ==> (:A^N) HAS_SIZE m EXP dimindex (:N) [sufficient2]
      proof
        forall x y.
            (mk_cart :((N)finite_image->A)->A^N) x =
            (mk_cart :((N)finite_image->A)->A^N) y
            ==> x = y [first2] by MESON_TAC [cart_tybij], hyp;
        IMAGE mk_cart (:(N)finite_image->A) HAS_SIZE m EXP dimindex (:N)
        ==> (:A^N) HAS_SIZE m EXP dimindex (:N) [second2]
        proof
          (forall y. y IN (:A^N) ==> (exists x. mk_cart x = y)) /\
          (forall x. mk_cart x IN (:A^N) <=> x IN (:(N)finite_image->A)) [sufficient6] by (REWRITE_TAC [IN_UNIV] THEN MESON_TAC [cart_tybij]), hyp;
          IMAGE mk_cart (:(N)finite_image->A) = (:A^N) [sufficient5] by MATCH_MP_TAC SURJECTIVE_IMAGE_EQ, sufficient6;
          (HAS_SIZE) (IMAGE mk_cart (:(N)finite_image->A)) = (HAS_SIZE) (:A^N) [sufficient4] by AP_TERM_TAC, sufficient5;
          IMAGE mk_cart (:(N)finite_image->A) HAS_SIZE m EXP dimindex (:N) <=>
          (:A^N) HAS_SIZE m EXP dimindex (:N) [sufficient3] by AP_THM_TAC, hyp, sufficient4;
        qed by MATCH_MP_TAC EQ_IMP, sufficient3;
      qed by ANTS_TAC, hyp, first2, second2;
    qed by REWRITE_TAC [IN_UNIV], sufficient2;
  qed by DISCH_THEN
    ((o) ((o) MP_TAC (ISPEC (parse_term "mk_cart:((N)finite_image->A)->A^N")))
       (MATCH_MP (REWRITE_RULE [IMP_CONJ_ALT] HAS_SIZE_IMAGE_INJ))), hyp, sufficient;
qed by SUBGOAL_THEN
  (parse_term "(:(N)finite_image->A) HAS_SIZE m EXP (dimindex(:N))") MP_TAC, hyp, first, second;
|miz}));;

let CARD_CART_UNIV = Miz3_inline.prove
 (`FINITE(:A) ==> CARD(:A^N) = CARD(:A) EXP dimindex(:N)`,
  ("@binding:cart.ml:542:4:CARD_CART_UNIV:0", {miz|FINITE (:A) ==> CARD (:A^N) = CARD (:A) EXP dimindex (:N) by MESON_TAC [HAS_SIZE_CART_UNIV; HAS_SIZE];
|miz}));;

let FINITE_CART_UNIV = Miz3_inline.prove
 (`FINITE(:A) ==> FINITE(:A^N)`,
  ("@binding:cart.ml:546:4:FINITE_CART_UNIV:0", {miz|FINITE (:A) ==> FINITE (:A^N) by MESON_TAC [HAS_SIZE_CART_UNIV; HAS_SIZE];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Explicit construction of a vector from a list of components.              *)
(* ------------------------------------------------------------------------- *)

let vector = new_definition
  `(vector l):A^N = lambda i. EL (i - 1) l`;;

(* ------------------------------------------------------------------------- *)
(* Convenient set membership elimination theorem.                            *)
(* ------------------------------------------------------------------------- *)

let IN_ELIM_PASTECART_THM = Miz3_inline.prove
 (`!P (a:A^M) (b:A^N). pastecart a b IN {pastecart x y | P x y} <=> P a b`,
  ("@binding:cart.ml:561:4:IN_ELIM_PASTECART_THM:0", {miz|!(P:A^M->A^N->bool) a b. (pastecart a b IN {pastecart x y | P x y} <=> P a b) by (REWRITE_TAC [IN_ELIM_THM; PASTECART_EQ; FSTCART_PASTECART; SNDCART_PASTECART] THEN MESON_TAC []);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Variant of product types using pasting of vectors.                        *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("PCROSS",(22,"right"));;

let PCROSS = new_definition
 `s PCROSS t = {pastecart (x:A^M) (y:A^N) | x IN s /\ y IN t}`;;

let FORALL_IN_PCROSS = Miz3_inline.prove
 (`(!z:A^(M,N)finite_sum. z IN s PCROSS t ==> P z) <=>
   (!x y. x IN s /\ y IN t ==> P(pastecart x y))`,
  ("@binding:cart.ml:576:4:FORALL_IN_PCROSS:0", {miz|parameter s be A^M->bool;
parameter t be A^N->bool;
parameter P be A^(M,N)finite_sum->bool;
(forall z. z IN s PCROSS t ==> P z) <=>
(forall x y. x IN s /\ y IN t ==> P (pastecart x y)) by REWRITE_TAC [PCROSS; FORALL_IN_GSPEC];
|miz}));;

let EXISTS_IN_PCROSS = Miz3_inline.prove
 (`(?z:A^(M,N)finite_sum. z IN s PCROSS t /\ P z) <=>
   (?x y. x IN s /\ y IN t /\ P(pastecart x y))`,
  ("@binding:cart.ml:581:4:EXISTS_IN_PCROSS:0", {miz|parameter s be A^M->bool;
parameter t be A^N->bool;
parameter P be A^(M,N)finite_sum->bool;
(exists z. z IN s PCROSS t /\ P z) <=>
(exists x y. x IN s /\ y IN t /\ P (pastecart x y)) by REWRITE_TAC [PCROSS; EXISTS_IN_GSPEC; CONJ_ASSOC];
|miz}));;

let PASTECART_IN_PCROSS = Miz3_inline.prove
 (`!s t (x:A^M) (y:A^N). (pastecart x y) IN (s PCROSS t) <=> x IN s /\ y IN t`,
  ("@binding:cart.ml:586:4:PASTECART_IN_PCROSS:0", {miz|!(s:A^M->bool) (t:A^N->bool) x y. (pastecart x y IN s PCROSS t <=> x IN s /\ y IN t) by REWRITE_TAC [PCROSS; IN_ELIM_PASTECART_THM];
|miz}));;

let PCROSS_EQ_EMPTY = Miz3_inline.prove
 (`!(s:A^M->bool) (t:A^N->bool). s PCROSS t = {} <=> s = {} \/ t = {}`,
  ("@binding:cart.ml:590:4:PCROSS_EQ_EMPTY:0", {miz|!(s:A^M->bool) (t:A^N->bool). (s PCROSS t = {} <=> s = {} \/ t = {}) by (REWRITE_TAC [PCROSS] THEN SET_TAC []);
|miz}));;

let PCROSS_EMPTY = Miz3_inline.prove
 (`(!s. (s PCROSS {}) :A^(M,N)finite_sum->bool = {}) /\
   (!t. ({} PCROSS t) :A^(M,N)finite_sum->bool = {})`,
  ("@binding:cart.ml:594:4:PCROSS_EMPTY:0", {miz|(forall s. s PCROSS {} = ({} :A^(M,N)finite_sum->bool)) /\
(forall t. {} PCROSS t = ({} :A^(M,N)finite_sum->bool)) by REWRITE_TAC [PCROSS_EQ_EMPTY];
|miz}));;

let PCROSS_SING = Miz3_inline.prove
 (`!(x:A^M) (y:A^N). {x} PCROSS {y} = {pastecart x y}`,
  ("@binding:cart.ml:599:4:PCROSS_SING:0", {miz|!(x:A^M) (y:A^N). ({x} PCROSS {y} = {pastecart x y}) by REWRITE_TAC
  [EXTENSION; FORALL_PASTECART; IN_SING; PASTECART_IN_PCROSS; PASTECART_INJ];
|miz}));;

let SUBSET_PCROSS = Miz3_inline.prove
 (`!(s:A^M->bool) (t:A^N->bool) s' t'.
        s PCROSS t SUBSET s' PCROSS t' <=>
        s = {} \/ t = {} \/ s SUBSET s' /\ t SUBSET t'`,
  ("@binding:cart.ml:604:4:SUBSET_PCROSS:0", {miz|!(s:A^M->bool) (t:A^N->bool) s' t'. (s PCROSS t SUBSET s' PCROSS t' <=>
s = {} \/ t = {} \/ s SUBSET s' /\ t SUBSET t')
proof
  (((!) :((A^M->bool)->bool)->bool)
   (\(s :A^M->bool).
    (((!) :((A^N->bool)->bool)->bool)
     (\(t :A^N->bool).
      (((!) :((A^M->bool)->bool)->bool)
       (\(s' :A^M->bool).
        (((!) :((A^N->bool)->bool)->bool)
         (\(t' :A^N->bool).
          ((((=) :bool->bool->bool)
            (((!) :(A^M->bool)->bool)
             (\(x :A^M).
              (((!) :(A^N->bool)->bool)
               (\(y :A^N).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((IN) :A^M->(A^M->bool)->bool) (x :A^M))
                     (s :A^M->bool)))
                   ((((IN) :A^N->(A^N->bool)->bool) (y :A^N))
                    (t :A^N->bool))))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :A^M->(A^M->bool)->bool) (x :A^M))
                    (s' :A^M->bool)))
                  ((((IN) :A^N->(A^N->bool)->bool) (y :A^N))
                   (t' :A^N->bool)))))))))
           ((((\/) :bool->bool->bool)
             (((!) :(A^M->bool)->bool)
              (\(x :A^M).
               (((~) :bool->bool)
                ((((IN) :A^M->(A^M->bool)->bool) (x :A^M))
                 (s :A^M->bool))))))
            ((((\/) :bool->bool->bool)
              (((!) :(A^N->bool)->bool)
               (\(x :A^N).
                (((~) :bool->bool)
                 ((((IN) :A^N->(A^N->bool)->bool) (x :A^N))
                  (t :A^N->bool))))))
             ((((/\) :bool->bool->bool)
               (((!) :(A^M->bool)->bool)
                (\(x :A^M).
                 ((((==>) :bool->bool->bool)
                   ((((IN) :A^M->(A^M->bool)->bool) (x :A^M))
                    (s :A^M->bool)))
                  ((((IN) :A^M->(A^M->bool)->bool) (x :A^M))
                   (s' :A^M->bool))))))
              (((!) :(A^N->bool)->bool)
               (\(x :A^N).
                ((((==>) :bool->bool->bool)
                  ((((IN) :A^N->(A^N->bool)->bool) (x :A^N))
                   (t :A^N->bool)))
                 ((((IN) :A^N->(A^N->bool)->bool) (x :A^N))
                  (t' :A^N->bool))))))))))))))))) [sufficient] by MESON_TAC [];
qed by SIMP_TAC
  [PCROSS;
  EXTENSION;
  IN_ELIM_PASTECART_THM;
  SUBSET;
  FORALL_PASTECART;
  PASTECART_IN_PCROSS;
  NOT_IN_EMPTY], sufficient;
|miz}));;

let PCROSS_MONO = Miz3_inline.prove
 (`!(s:A^M->bool) (t:A^N->bool) s' t'.
        s SUBSET s' /\ t SUBSET t' ==> s PCROSS t SUBSET s' PCROSS t'`,
  ("@binding:cart.ml:611:4:PCROSS_MONO:0", {miz|!(s:A^M->bool) (t:A^N->bool) s' t'. (s SUBSET s' /\ t SUBSET t' ==> s PCROSS t SUBSET s' PCROSS t') by SIMP_TAC [SUBSET_PCROSS];
|miz}));;

let PCROSS_EQ = Miz3_inline.prove
 (`!s s':real^M->bool t t':real^N->bool.
        s PCROSS t = s' PCROSS t' <=>
        (s = {} \/ t = {}) /\ (s' = {} \/ t' = {}) \/ s = s' /\ t = t'`,
  ("@binding:cart.ml:616:4:PCROSS_EQ:0", {miz|!(s:real^M->bool) s' (t:real^N->bool) t'. (s PCROSS t = s' PCROSS t' <=>
(s = {} \/ t = {}) /\ (s' = {} \/ t' = {}) \/ s = s' /\ t = t') by (REWRITE_TAC [GSYM SUBSET_ANTISYM_EQ; SUBSET_PCROSS] THEN SET_TAC []);
|miz}));;

let UNIV_PCROSS_UNIV = Miz3_inline.prove
 (`(:A^M) PCROSS (:A^N) = (:A^(M,N)finite_sum)`,
  ("@binding:cart.ml:622:4:UNIV_PCROSS_UNIV:0", {miz|(:A^M) PCROSS (:A^N) = (:A^(M,N)finite_sum) by REWRITE_TAC [EXTENSION; FORALL_PASTECART; PASTECART_IN_PCROSS; IN_UNIV];
|miz}));;

let HAS_SIZE_PCROSS = Miz3_inline.prove
 (`!(s:A^M->bool) (t:A^N->bool) m n.
        s HAS_SIZE m /\ t HAS_SIZE n ==> (s PCROSS t) HAS_SIZE (m * n)`,
  ("@binding:cart.ml:626:4:HAS_SIZE_PCROSS:0", {miz|!(s:A^M->bool) (t:A^N->bool) m n. (s HAS_SIZE m /\ t HAS_SIZE n ==> s PCROSS t HAS_SIZE m * n)
proof
  let s be A^M->bool;
  let t be A^N->bool;
  let m n be num;
  assume s HAS_SIZE m /\ t HAS_SIZE n [hyp];
  {x,y | x IN s /\ y IN t} HAS_SIZE m * n ==> s PCROSS t HAS_SIZE m * n [sufficient]
  proof
    {x,y | x IN s /\ y IN t} HAS_SIZE m * n <=> s PCROSS t HAS_SIZE m * n [sufficient2]
    proof
      forall k. {x,y | x IN s /\ y IN t} HAS_SIZE k <=> s PCROSS t HAS_SIZE k [sufficient3]
      proof
        (((?) :((A^M#A^N->A^(M,N)finite_sum)->bool)->bool)
         (\(f :A^M#A^N->A^(M,N)finite_sum).
          (((?) :((A^(M,N)finite_sum->A^M#A^N)->bool)->bool)
           (\(g :A^(M,N)finite_sum->A^M#A^N).
            ((((/\) :bool->bool->bool)
              (((!) :(A^M#A^N->bool)->bool)
               (\(x :A^M#A^N).
                ((((==>) :bool->bool->bool)
                  ((((IN) :A^M#A^N->(A^M#A^N->bool)->bool) (x :A^M#A^N))
                   ((GSPEC :(A^M#A^N->bool)->A^M#A^N->bool)
                    (\(v :A^M#A^N).
                     (((?) :(A^M->bool)->bool)
                      (\(x :A^M).
                       (((?) :(A^N->bool)->bool)
                        (\(y :A^N).
                         ((((SETSPEC :A^M#A^N->bool->A^M#A^N->bool)
                            (v :A^M#A^N))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :A^M->(A^M->bool)->bool) (x :A^M))
                              (s :A^M->bool)))
                            ((((IN) :A^N->(A^N->bool)->bool) (y :A^N))
                             (t :A^N->bool))))
                          ((((,) :A^M->A^N->A^M#A^N) (x :A^M)) (y :A^N)))))))))))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :A^(M,N)finite_sum->(A^(M,N)finite_sum->bool)->bool)
                     ((f :A^M#A^N->A^(M,N)finite_sum) (x :A^M#A^N)))
                    ((((PCROSS) :(A^M->bool)->(A^N->bool)->A^(M,N)finite_sum->bool)
                      (s :A^M->bool)) (t :A^N->bool))))
                  ((((=) :A^M#A^N->A^M#A^N->bool)
                    ((g :A^(M,N)finite_sum->A^M#A^N)
                     ((f :A^M#A^N->A^(M,N)finite_sum) (x :A^M#A^N))))
                   (x :A^M#A^N)))))))
             (((!) :(A^(M,N)finite_sum->bool)->bool)
              (\(y :A^(M,N)finite_sum).
               ((((==>) :bool->bool->bool)
                 ((((IN) :A^(M,N)finite_sum->(A^(M,N)finite_sum->bool)->bool)
                   (y :A^(M,N)finite_sum))
                  ((((PCROSS) :(A^M->bool)->(A^N->bool)->A^(M,N)finite_sum->bool)
                    (s :A^M->bool)) (t :A^N->bool))))
                ((((/\) :bool->bool->bool)
                  ((((IN) :A^M#A^N->(A^M#A^N->bool)->bool)
                    ((g :A^(M,N)finite_sum->A^M#A^N) (y :A^(M,N)finite_sum)))
                   ((GSPEC :(A^M#A^N->bool)->A^M#A^N->bool)
                    (\(v :A^M#A^N).
                     (((?) :(A^M->bool)->bool)
                      (\(x :A^M).
                       (((?) :(A^N->bool)->bool)
                        (\(y :A^N).
                         ((((SETSPEC :A^M#A^N->bool->A^M#A^N->bool)
                            (v :A^M#A^N))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :A^M->(A^M->bool)->bool) (x :A^M))
                              (s :A^M->bool)))
                            ((((IN) :A^N->(A^N->bool)->bool) (y :A^N))
                             (t :A^N->bool))))
                          ((((,) :A^M->A^N->A^M#A^N) (x :A^M)) (y :A^N)))))))))))
                 ((((=) :A^(M,N)finite_sum->A^(M,N)finite_sum->bool)
                   ((f :A^M#A^N->A^(M,N)finite_sum)
                    ((g :A^(M,N)finite_sum->A^M#A^N) (y :A^(M,N)finite_sum))))
                  (y :A^(M,N)finite_sum))))))))))) [sufficient4]
        proof
          (((?) :((A^(M,N)finite_sum->A^M#A^N)->bool)->bool)
           (\(g :A^(M,N)finite_sum->A^M#A^N).
            ((((/\) :bool->bool->bool)
              (((!) :(A^M#A^N->bool)->bool)
               (\(x :A^M#A^N).
                ((((==>) :bool->bool->bool)
                  ((((IN) :A^M#A^N->(A^M#A^N->bool)->bool) (x :A^M#A^N))
                   ((GSPEC :(A^M#A^N->bool)->A^M#A^N->bool)
                    (\(v :A^M#A^N).
                     (((?) :(A^M->bool)->bool)
                      (\(x :A^M).
                       (((?) :(A^N->bool)->bool)
                        (\(y :A^N).
                         ((((SETSPEC :A^M#A^N->bool->A^M#A^N->bool) (v :A^M#A^N))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :A^M->(A^M->bool)->bool) (x :A^M))
                              (s :A^M->bool)))
                            ((((IN) :A^N->(A^N->bool)->bool) (y :A^N))
                             (t :A^N->bool))))
                          ((((,) :A^M->A^N->A^M#A^N) (x :A^M)) (y :A^N)))))))))))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :A^(M,N)finite_sum->(A^(M,N)finite_sum->bool)->bool)
                     (((GABS :((A^M#A^N->A^(M,N)finite_sum)->bool)->A^M#A^N->A^(M,N)finite_sum)
                       (\(f :A^M#A^N->A^(M,N)finite_sum).
                        (((!) :(A^M->bool)->bool)
                         (\(x :A^M).
                          (((!) :(A^N->bool)->bool)
                           (\(y :A^N).
                            (((GEQ :A^(M,N)finite_sum->A^(M,N)finite_sum->bool)
                              ((f :A^M#A^N->A^(M,N)finite_sum)
                               ((((,) :A^M->A^N->A^M#A^N) (x :A^M)) (y :A^N))))
                             (((pastecart :A^M->A^N->A^(M,N)finite_sum) (x :A^M))
                              (y :A^N))))))))) (x :A^M#A^N)))
                    ((((PCROSS) :(A^M->bool)->(A^N->bool)->A^(M,N)finite_sum->bool)
                      (s :A^M->bool)) (t :A^N->bool))))
                  ((((=) :A^M#A^N->A^M#A^N->bool)
                    ((g :A^(M,N)finite_sum->A^M#A^N)
                     (((GABS :((A^M#A^N->A^(M,N)finite_sum)->bool)->A^M#A^N->A^(M,N)finite_sum)
                       (\(f :A^M#A^N->A^(M,N)finite_sum).
                        (((!) :(A^M->bool)->bool)
                         (\(x :A^M).
                          (((!) :(A^N->bool)->bool)
                           (\(y :A^N).
                            (((GEQ :A^(M,N)finite_sum->A^(M,N)finite_sum->bool)
                              ((f :A^M#A^N->A^(M,N)finite_sum)
                               ((((,) :A^M->A^N->A^M#A^N) (x :A^M)) (y :A^N))))
                             (((pastecart :A^M->A^N->A^(M,N)finite_sum) (x :A^M))
                              (y :A^N))))))))) (x :A^M#A^N)))) (x :A^M#A^N)))))))
             (((!) :(A^(M,N)finite_sum->bool)->bool)
              (\(y :A^(M,N)finite_sum).
               ((((==>) :bool->bool->bool)
                 ((((IN) :A^(M,N)finite_sum->(A^(M,N)finite_sum->bool)->bool)
                   (y :A^(M,N)finite_sum))
                  ((((PCROSS) :(A^M->bool)->(A^N->bool)->A^(M,N)finite_sum->bool)
                    (s :A^M->bool)) (t :A^N->bool))))
                ((((/\) :bool->bool->bool)
                  ((((IN) :A^M#A^N->(A^M#A^N->bool)->bool)
                    ((g :A^(M,N)finite_sum->A^M#A^N) (y :A^(M,N)finite_sum)))
                   ((GSPEC :(A^M#A^N->bool)->A^M#A^N->bool)
                    (\(v :A^M#A^N).
                     (((?) :(A^M->bool)->bool)
                      (\(x :A^M).
                       (((?) :(A^N->bool)->bool)
                        (\(y :A^N).
                         ((((SETSPEC :A^M#A^N->bool->A^M#A^N->bool) (v :A^M#A^N))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :A^M->(A^M->bool)->bool) (x :A^M))
                              (s :A^M->bool)))
                            ((((IN) :A^N->(A^N->bool)->bool) (y :A^N))
                             (t :A^N->bool))))
                          ((((,) :A^M->A^N->A^M#A^N) (x :A^M)) (y :A^N)))))))))))
                 ((((=) :A^(M,N)finite_sum->A^(M,N)finite_sum->bool)
                   (((GABS :((A^M#A^N->A^(M,N)finite_sum)->bool)->A^M#A^N->A^(M,N)finite_sum)
                     (\(f :A^M#A^N->A^(M,N)finite_sum).
                      (((!) :(A^M->bool)->bool)
                       (\(x :A^M).
                        (((!) :(A^N->bool)->bool)
                         (\(y :A^N).
                          (((GEQ :A^(M,N)finite_sum->A^(M,N)finite_sum->bool)
                            ((f :A^M#A^N->A^(M,N)finite_sum)
                             ((((,) :A^M->A^N->A^M#A^N) (x :A^M)) (y :A^N))))
                           (((pastecart :A^M->A^N->A^(M,N)finite_sum) (x :A^M))
                            (y :A^N)))))))))
                    ((g :A^(M,N)finite_sum->A^M#A^N) (y :A^(M,N)finite_sum))))
                  (y :A^(M,N)finite_sum))))))))) [sufficient5]
          proof
            take \(z :A^(M,N)finite_sum).
                fstcart (z :A^(M,N)finite_sum),sndcart (z :A^(M,N)finite_sum);
            (forall x y.
                 x IN s /\ y IN t
                 ==> (x IN s /\ y IN t) /\
                     fstcart (pastecart x y),sndcart (pastecart x y) = x,y) /\
            (forall y.
                 y IN s PCROSS t
                 ==> fstcart y,sndcart y IN {x,y | x IN s /\ y IN t} /\
                     pastecart (fstcart y) (sndcart y) = y) [sufficient6] by (REWRITE_TAC [IN_ELIM_PAIR_THM; PASTECART_FST_SND] THEN REWRITE_TAC [FORALL_IN_PCROSS; FSTCART_PASTECART; SNDCART_PASTECART]), hyp;
          qed by REWRITE_TAC [FORALL_IN_GSPEC; PASTECART_IN_PCROSS], sufficient6;
        qed by EXISTS_TAC (parse_term "\\(x:A^M,y:A^N). pastecart x y"), hyp, sufficient5;
      qed by MATCH_MP_TAC BIJECTIONS_HAS_SIZE_EQ, sufficient4;
    qed by SPEC_TAC ((parse_term "m * n:num"), (parse_term "k:num")), hyp, sufficient3;
  qed by MATCH_MP_TAC EQ_IMP, sufficient2;
qed by FIRST_ASSUM ((o) MP_TAC (MATCH_MP HAS_SIZE_PRODUCT)), hyp, sufficient;
|miz}));;

let FINITE_PCROSS = Miz3_inline.prove
 (`!(s:A^M->bool) (t:A^N->bool).
        FINITE s /\ FINITE t ==> FINITE(s PCROSS t)`,
  ("@binding:cart.ml:639:4:FINITE_PCROSS:0", {miz|!(s:A^M->bool) (t:A^N->bool). (FINITE s /\ FINITE t ==> FINITE (s PCROSS t)) by MESON_TAC [REWRITE_RULE [HAS_SIZE] HAS_SIZE_PCROSS];
|miz}));;

let FINITE_PCROSS_EQ = Miz3_inline.prove
 (`!(s:A^M->bool) (t:A^N->bool).
        FINITE(s PCROSS t) <=> s = {} \/ t = {} \/ FINITE s /\ FINITE t`,
  ("@binding:cart.ml:644:4:FINITE_PCROSS_EQ:0", {miz|!(s:A^M->bool) (t:A^N->bool). (FINITE (s PCROSS t) <=> s = {} \/ t = {} \/ FINITE s /\ FINITE t)
proof
  let s be A^M->bool;
  let t be A^N->bool;
  cases;
  suppose s = {} [case_hyp];
  qed by ASM_REWRITE_TAC [PCROSS_EMPTY; FINITE_EMPTY], case_hyp;
  suppose ~(s = {}) [case_hyp2];
    cases;
    suppose t = {} [case_hyp3];
    qed by ASM_REWRITE_TAC [PCROSS_EMPTY; FINITE_EMPTY], case_hyp3;
    suppose ~(t = {}) [case_hyp4];
      FINITE (s PCROSS t) <=> FINITE s /\ FINITE t [sufficient]
      proof
        FINITE (s PCROSS t) ==> FINITE s /\ FINITE t [forward]
        proof
          now [first]
            assume FINITE (s PCROSS t) [hyp];
            thus FINITE s
            proof
              exists t. FINITE t /\ s SUBSET t [sufficient2]
              proof
                take IMAGE fstcart (s PCROSS t);
                forall x.
                    x IN s
                    ==> (exists x' y.
                             x = fstcart (pastecart x' y) /\
                             pastecart x' y IN s PCROSS t) [sufficient3] by (REWRITE_TAC [PASTECART_IN_PCROSS; FSTCART_PASTECART; SNDCART_PASTECART] THEN ASM SET_TAC []), case_hyp2, case_hyp4, hyp;
              qed by ASM_SIMP_TAC [FINITE_IMAGE; SUBSET; IN_IMAGE; EXISTS_PASTECART], case_hyp2, case_hyp4, hyp, sufficient3;
            qed by MATCH_MP_TAC FINITE_SUBSET, sufficient2;
          end;
          now [second]
            assume FINITE (s PCROSS t) [hyp2];
            thus FINITE t
            proof
              exists t'. FINITE t' /\ t SUBSET t' [sufficient4]
              proof
                take IMAGE sndcart (s PCROSS t);
                forall x.
                    x IN t
                    ==> (exists x' y.
                             x = sndcart (pastecart x' y) /\
                             pastecart x' y IN s PCROSS t) [sufficient5] by (REWRITE_TAC [PASTECART_IN_PCROSS; FSTCART_PASTECART; SNDCART_PASTECART] THEN ASM SET_TAC []), case_hyp2, case_hyp4, hyp2;
              qed by ASM_SIMP_TAC [FINITE_IMAGE; SUBSET; IN_IMAGE; EXISTS_PASTECART], case_hyp2, case_hyp4, hyp2, sufficient5;
            qed by MATCH_MP_TAC FINITE_SUBSET, sufficient4;
          end;
        qed by REPEAT STRIP_TAC, case_hyp2, case_hyp4, first, second;
        FINITE s /\ FINITE t ==> FINITE (s PCROSS t) [backward] by SIMP_TAC [FINITE_PCROSS];
      qed by EQ_TAC, forward, backward;
    qed by ASM_REWRITE_TAC [PCROSS_EMPTY; FINITE_EMPTY], case_hyp2, case_hyp4, sufficient;
  end;
end;
|miz}));;

let IMAGE_FSTCART_PCROSS = Miz3_inline.prove
 (`!s:real^M->bool t:real^N->bool.
        IMAGE fstcart (s PCROSS t) = if t = {} then {} else s`,
  ("@binding:cart.ml:658:4:IMAGE_FSTCART_PCROSS:0", {miz|!(s:real^M->bool) (t:real^N->bool). (IMAGE fstcart (s PCROSS t) = (if t = {} then {} else s))
proof
  let s be real^M->bool;
  let t be real^N->bool;
  cases;
  suppose t = {} [case_hyp];
  qed by ASM_REWRITE_TAC [PCROSS_EMPTY; IMAGE_CLAUSES], case_hyp;
  suppose ~(t = {}) [case_hyp2];
    forall x. (exists x'. x' IN s PCROSS t /\ x = fstcart x') <=> x IN s [sufficient2] by (REWRITE_TAC [EXISTS_IN_PCROSS; FSTCART_PASTECART] THEN ASM SET_TAC []), case_hyp2;
    forall x. (exists x'. x = fstcart x' /\ x' IN s PCROSS t) <=> x IN s [sufficient] by ONCE_REWRITE_TAC [CONJ_SYM], sufficient2;
    IMAGE fstcart (s PCROSS t) = s [reduced] by REWRITE_TAC [EXTENSION; IN_IMAGE], sufficient;
  qed by REWRITE_TAC, case_hyp2, reduced;
end;
|miz}));;

let IMAGE_SNDCART_PCROSS = Miz3_inline.prove
 (`!s:real^M->bool t:real^N->bool.
        IMAGE sndcart (s PCROSS t) = if s = {} then {} else t`,
  ("@binding:cart.ml:666:4:IMAGE_SNDCART_PCROSS:0", {miz|!(s:real^M->bool) (t:real^N->bool). (IMAGE sndcart (s PCROSS t) = (if s = {} then {} else t))
proof
  let s be real^M->bool;
  let t be real^N->bool;
  cases;
  suppose s = {} [case_hyp];
  qed by ASM_REWRITE_TAC [PCROSS_EMPTY; IMAGE_CLAUSES], case_hyp;
  suppose ~(s = {}) [case_hyp2];
    forall x. (exists x'. x' IN s PCROSS t /\ x = sndcart x') <=> x IN t [sufficient2] by (REWRITE_TAC [EXISTS_IN_PCROSS; SNDCART_PASTECART] THEN ASM SET_TAC []), case_hyp2;
    forall x. (exists x'. x = sndcart x' /\ x' IN s PCROSS t) <=> x IN t [sufficient] by ONCE_REWRITE_TAC [CONJ_SYM], sufficient2;
    IMAGE sndcart (s PCROSS t) = t [reduced] by REWRITE_TAC [EXTENSION; IN_IMAGE], sufficient;
  qed by REWRITE_TAC, case_hyp2, reduced;
end;
|miz}));;

let PCROSS_INTER = Miz3_inline.prove
 (`(!(s:A^M->bool) (t:A^N->bool) u.
        s PCROSS (t INTER u) = (s PCROSS t) INTER (s PCROSS u)) /\
   (!(s:A^M->bool) t (u:A^N->bool).
        (s INTER t) PCROSS u = (s PCROSS u) INTER (t PCROSS u))`,
  ("@binding:cart.ml:674:4:PCROSS_INTER:0", {miz|(forall (s :A^M->bool) t (u :A^N->bool).
     (s :A^M->bool) PCROSS (t INTER (u :A^N->bool)) =
     (s :A^M->bool) PCROSS t INTER (s :A^M->bool) PCROSS (u :A^N->bool)) /\
(forall (s :A^M->bool) t (u :A^N->bool).
     ((s :A^M->bool) INTER t) PCROSS (u :A^N->bool) =
     (s :A^M->bool) PCROSS (u :A^N->bool) INTER t PCROSS (u :A^N->bool))
proof
  ((((/\) :bool->bool->bool)
    (((!) :((A^M->bool)->bool)->bool)
     (\(s :A^M->bool).
      (((!) :((A^N->bool)->bool)->bool)
       (\(t :A^N->bool).
        (((!) :((A^N->bool)->bool)->bool)
         (\(u :A^N->bool).
          (((!) :(A^M->bool)->bool)
           (\(x :A^M).
            (((!) :(A^N->bool)->bool)
             (\(y :A^N).
              ((((=) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((((IN) :A^M->(A^M->bool)->bool) (x :A^M))
                   (s :A^M->bool)))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :A^N->(A^N->bool)->bool) (y :A^N))
                    (t :A^N->bool)))
                  ((((IN) :A^N->(A^N->bool)->bool) (y :A^N))
                   (u :A^N->bool)))))
               ((((/\) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((IN) :A^M->(A^M->bool)->bool) (x :A^M))
                    (s :A^M->bool)))
                  ((((IN) :A^N->(A^N->bool)->bool) (y :A^N))
                   (t :A^N->bool))))
                ((((/\) :bool->bool->bool)
                  ((((IN) :A^M->(A^M->bool)->bool) (x :A^M))
                   (s :A^M->bool)))
                 ((((IN) :A^N->(A^N->bool)->bool) (y :A^N))
                  (u :A^N->bool))))))))))))))))
   (((!) :((A^M->bool)->bool)->bool)
    (\(s :A^M->bool).
     (((!) :((A^M->bool)->bool)->bool)
      (\(t :A^M->bool).
       (((!) :((A^N->bool)->bool)->bool)
        (\(u :A^N->bool).
         (((!) :(A^M->bool)->bool)
          (\(x :A^M).
           (((!) :(A^N->bool)->bool)
            (\(y :A^N).
             ((((=) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((IN) :A^M->(A^M->bool)->bool) (x :A^M))
                    (s :A^M->bool)))
                  ((((IN) :A^M->(A^M->bool)->bool) (x :A^M))
                   (t :A^M->bool))))
                ((((IN) :A^N->(A^N->bool)->bool) (y :A^N))
                 (u :A^N->bool))))
              ((((/\) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((((IN) :A^M->(A^M->bool)->bool) (x :A^M))
                   (s :A^M->bool)))
                 ((((IN) :A^N->(A^N->bool)->bool) (y :A^N))
                  (u :A^N->bool))))
               ((((/\) :bool->bool->bool)
                 ((((IN) :A^M->(A^M->bool)->bool) (x :A^M))
                  (t :A^M->bool)))
                ((((IN) :A^N->(A^N->bool)->bool) (y :A^N))
                 (u :A^N->bool)))))))))))))))) [sufficient]
  proof
    now [first]
      let t u be A^N->bool;
      let x be A^M;
      let s be A^M->bool;
      let y be A^N;
      thus x IN s /\ y IN t /\ y IN u <=> (x IN s /\ y IN t) /\ x IN s /\ y IN u by CONV_TAC TAUT;
    end;
    now [second]
      let s t be A^M->bool;
      let x be A^M;
      let y be A^N;
      let u be A^N->bool;
      thus (x IN s /\ x IN t) /\ y IN u <=> (x IN s /\ y IN u) /\ x IN t /\ y IN u by CONV_TAC TAUT;
    end;
  qed by REPEAT STRIP_TAC, first, second;
qed by REWRITE_TAC [EXTENSION; FORALL_PASTECART; IN_INTER; PASTECART_IN_PCROSS], sufficient;
|miz}));;

let PCROSS_UNION = Miz3_inline.prove
 (`(!(s:A^M->bool) (t:A^N->bool) u.
        s PCROSS (t UNION u) = (s PCROSS t) UNION (s PCROSS u)) /\
   (!(s:A^M->bool) t (u:A^N->bool).
        (s UNION t) PCROSS u = (s PCROSS u) UNION (t PCROSS u))`,
  ("@binding:cart.ml:682:4:PCROSS_UNION:0", {miz|(forall (s :A^M->bool) t (u :A^N->bool).
     (s :A^M->bool) PCROSS (t UNION (u :A^N->bool)) =
     (s :A^M->bool) PCROSS t UNION (s :A^M->bool) PCROSS (u :A^N->bool)) /\
(forall (s :A^M->bool) t (u :A^N->bool).
     ((s :A^M->bool) UNION t) PCROSS (u :A^N->bool) =
     (s :A^M->bool) PCROSS (u :A^N->bool) UNION t PCROSS (u :A^N->bool))
proof
  ((((/\) :bool->bool->bool)
    (((!) :((A^M->bool)->bool)->bool)
     (\(s :A^M->bool).
      (((!) :((A^N->bool)->bool)->bool)
       (\(t :A^N->bool).
        (((!) :((A^N->bool)->bool)->bool)
         (\(u :A^N->bool).
          (((!) :(A^M->bool)->bool)
           (\(x :A^M).
            (((!) :(A^N->bool)->bool)
             (\(y :A^N).
              ((((=) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((((IN) :A^M->(A^M->bool)->bool) (x :A^M))
                   (s :A^M->bool)))
                 ((((\/) :bool->bool->bool)
                   ((((IN) :A^N->(A^N->bool)->bool) (y :A^N))
                    (t :A^N->bool)))
                  ((((IN) :A^N->(A^N->bool)->bool) (y :A^N))
                   (u :A^N->bool)))))
               ((((\/) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((IN) :A^M->(A^M->bool)->bool) (x :A^M))
                    (s :A^M->bool)))
                  ((((IN) :A^N->(A^N->bool)->bool) (y :A^N))
                   (t :A^N->bool))))
                ((((/\) :bool->bool->bool)
                  ((((IN) :A^M->(A^M->bool)->bool) (x :A^M))
                   (s :A^M->bool)))
                 ((((IN) :A^N->(A^N->bool)->bool) (y :A^N))
                  (u :A^N->bool))))))))))))))))
   (((!) :((A^M->bool)->bool)->bool)
    (\(s :A^M->bool).
     (((!) :((A^M->bool)->bool)->bool)
      (\(t :A^M->bool).
       (((!) :((A^N->bool)->bool)->bool)
        (\(u :A^N->bool).
         (((!) :(A^M->bool)->bool)
          (\(x :A^M).
           (((!) :(A^N->bool)->bool)
            (\(y :A^N).
             ((((=) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 ((((\/) :bool->bool->bool)
                   ((((IN) :A^M->(A^M->bool)->bool) (x :A^M))
                    (s :A^M->bool)))
                  ((((IN) :A^M->(A^M->bool)->bool) (x :A^M))
                   (t :A^M->bool))))
                ((((IN) :A^N->(A^N->bool)->bool) (y :A^N))
                 (u :A^N->bool))))
              ((((\/) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((((IN) :A^M->(A^M->bool)->bool) (x :A^M))
                   (s :A^M->bool)))
                 ((((IN) :A^N->(A^N->bool)->bool) (y :A^N))
                  (u :A^N->bool))))
               ((((/\) :bool->bool->bool)
                 ((((IN) :A^M->(A^M->bool)->bool) (x :A^M))
                  (t :A^M->bool)))
                ((((IN) :A^N->(A^N->bool)->bool) (y :A^N))
                 (u :A^N->bool)))))))))))))))) [sufficient]
  proof
    now [first]
      let t u be A^N->bool;
      let x be A^M;
      let s be A^M->bool;
      let y be A^N;
      thus x IN s /\ (y IN t \/ y IN u) <=> x IN s /\ y IN t \/ x IN s /\ y IN u by CONV_TAC TAUT;
    end;
    now [second]
      let s t be A^M->bool;
      let x be A^M;
      let y be A^N;
      let u be A^N->bool;
      thus (x IN s \/ x IN t) /\ y IN u <=> x IN s /\ y IN u \/ x IN t /\ y IN u by CONV_TAC TAUT;
    end;
  qed by REPEAT STRIP_TAC, first, second;
qed by REWRITE_TAC [EXTENSION; FORALL_PASTECART; IN_UNION; PASTECART_IN_PCROSS], sufficient;
|miz}));;

let PCROSS_DIFF = Miz3_inline.prove
 (`(!(s:A^M->bool) (t:A^N->bool) u.
        s PCROSS (t DIFF u) = (s PCROSS t) DIFF (s PCROSS u)) /\
   (!(s:A^M->bool) t (u:A^N->bool).
        (s DIFF t) PCROSS u = (s PCROSS u) DIFF (t PCROSS u))`,
  ("@binding:cart.ml:690:4:PCROSS_DIFF:0", {miz|(forall (s :A^M->bool) t (u :A^N->bool).
     (s :A^M->bool) PCROSS (t DIFF (u :A^N->bool)) =
     (s :A^M->bool) PCROSS t DIFF (s :A^M->bool) PCROSS (u :A^N->bool)) /\
(forall (s :A^M->bool) t (u :A^N->bool).
     ((s :A^M->bool) DIFF t) PCROSS (u :A^N->bool) =
     (s :A^M->bool) PCROSS (u :A^N->bool) DIFF t PCROSS (u :A^N->bool))
proof
  ((((/\) :bool->bool->bool)
    (((!) :((A^M->bool)->bool)->bool)
     (\(s :A^M->bool).
      (((!) :((A^N->bool)->bool)->bool)
       (\(t :A^N->bool).
        (((!) :((A^N->bool)->bool)->bool)
         (\(u :A^N->bool).
          (((!) :(A^M->bool)->bool)
           (\(x :A^M).
            (((!) :(A^N->bool)->bool)
             (\(y :A^N).
              ((((=) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((((IN) :A^M->(A^M->bool)->bool) (x :A^M))
                   (s :A^M->bool)))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :A^N->(A^N->bool)->bool) (y :A^N))
                    (t :A^N->bool)))
                  (((~) :bool->bool)
                   ((((IN) :A^N->(A^N->bool)->bool) (y :A^N))
                    (u :A^N->bool))))))
               ((((/\) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((IN) :A^M->(A^M->bool)->bool) (x :A^M))
                    (s :A^M->bool)))
                  ((((IN) :A^N->(A^N->bool)->bool) (y :A^N))
                   (t :A^N->bool))))
                (((~) :bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((IN) :A^M->(A^M->bool)->bool) (x :A^M))
                    (s :A^M->bool)))
                  ((((IN) :A^N->(A^N->bool)->bool) (y :A^N))
                   (u :A^N->bool)))))))))))))))))
   (((!) :((A^M->bool)->bool)->bool)
    (\(s :A^M->bool).
     (((!) :((A^M->bool)->bool)->bool)
      (\(t :A^M->bool).
       (((!) :((A^N->bool)->bool)->bool)
        (\(u :A^N->bool).
         (((!) :(A^M->bool)->bool)
          (\(x :A^M).
           (((!) :(A^N->bool)->bool)
            (\(y :A^N).
             ((((=) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((IN) :A^M->(A^M->bool)->bool) (x :A^M))
                    (s :A^M->bool)))
                  (((~) :bool->bool)
                   ((((IN) :A^M->(A^M->bool)->bool) (x :A^M))
                    (t :A^M->bool)))))
                ((((IN) :A^N->(A^N->bool)->bool) (y :A^N))
                 (u :A^N->bool))))
              ((((/\) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((((IN) :A^M->(A^M->bool)->bool) (x :A^M))
                   (s :A^M->bool)))
                 ((((IN) :A^N->(A^N->bool)->bool) (y :A^N))
                  (u :A^N->bool))))
               (((~) :bool->bool)
                ((((/\) :bool->bool->bool)
                  ((((IN) :A^M->(A^M->bool)->bool) (x :A^M))
                   (t :A^M->bool)))
                 ((((IN) :A^N->(A^N->bool)->bool) (y :A^N))
                  (u :A^N->bool))))))))))))))))) [sufficient]
  proof
    now [first]
      let t u be A^N->bool;
      let x be A^M;
      let s be A^M->bool;
      let y be A^N;
      thus x IN s /\ y IN t /\ ~(y IN u) <=>
      (x IN s /\ y IN t) /\ ~(x IN s /\ y IN u) by CONV_TAC TAUT;
    end;
    now [second]
      let s t be A^M->bool;
      let x be A^M;
      let y be A^N;
      let u be A^N->bool;
      thus (x IN s /\ ~(x IN t)) /\ y IN u <=>
      (x IN s /\ y IN u) /\ ~(x IN t /\ y IN u) by CONV_TAC TAUT;
    end;
  qed by REPEAT STRIP_TAC, first, second;
qed by REWRITE_TAC [EXTENSION; FORALL_PASTECART; IN_DIFF; PASTECART_IN_PCROSS], sufficient;
|miz}));;

let INTER_PCROSS = Miz3_inline.prove
 (`!(s:A^M->bool) s' (t:A^N->bool) t'.
      (s PCROSS t) INTER (s' PCROSS t') = (s INTER s') PCROSS (t INTER t')`,
  ("@binding:cart.ml:698:4:INTER_PCROSS:0", {miz|!(s:A^M->bool) s' (t:A^N->bool) t'. (s PCROSS t INTER s' PCROSS t' = (s INTER s') PCROSS (t INTER t')) by (REWRITE_TAC [EXTENSION; IN_INTER; FORALL_PASTECART; PASTECART_IN_PCROSS] THEN CONV_TAC TAUT);
|miz}));;

let PCROSS_UNIONS_UNIONS,PCROSS_UNIONS = ((Miz3_inline.theorem "@binding:cart.ml:704:4:PCROSS_UNIONS_UNIONS:0" {miz|!(f:(A^M->bool)->bool) (g:(A^N->bool)->bool).
    (UNIONS:((A^M->bool)->bool)->A^M->bool) (f:(A^M->bool)->bool) PCROSS
    (UNIONS:((A^N->bool)->bool)->A^N->bool) (g:(A^N->bool)->bool) =
    (UNIONS:((A^(M,N)finite_sum->bool)->bool)->A^(M,N)finite_sum->bool)
    {(s:A^M->bool) PCROSS (t:A^N->bool) | (s:A^M->bool) IN
                                          (f:(A^M->bool)->bool) /\
                                          (t:A^N->bool) IN
                                          (g:(A^N->bool)->bool)} [1]
proof
  (!(f:(A^M->bool)->bool) (g:(A^N->bool)->bool) (x:A^M) (y:A^N).
       ((x:A^M) IN
        (UNIONS:((A^M->bool)->bool)->A^M->bool) (f:(A^M->bool)->bool) /\
        (y:A^N) IN
        (UNIONS:((A^N->bool)->bool)->A^N->bool) (g:(A^N->bool)->bool)) =
       (?(s:A^M->bool) (t:A^N->bool).
            ((s:A^M->bool) IN (f:(A^M->bool)->bool) /\
             (t:A^N->bool) IN (g:(A^N->bool)->bool)) /\
            (x:A^M) IN (s:A^M->bool) /\
            (y:A^N) IN (t:A^N->bool))) /\
  (!(s:A^M->bool) (f:(A^N->bool)->bool) (x:A^M) (y:A^N).
       ((x:A^M) IN (s:A^M->bool) /\
        (y:A^N) IN
        (UNIONS:((A^N->bool)->bool)->A^N->bool) (f:(A^N->bool)->bool)) =
       (?(t:A^N->bool).
            (t:A^N->bool) IN (f:(A^N->bool)->bool) /\
            (x:A^M) IN (s:A^M->bool) /\
            (y:A^N) IN (t:A^N->bool))) /\
  (!(f:(A^M->bool)->bool) (t:A^N->bool) (x:A^M) (y:A^N).
       ((x:A^M) IN
        (UNIONS:((A^M->bool)->bool)->A^M->bool) (f:(A^M->bool)->bool) /\
        (y:A^N) IN (t:A^N->bool)) =
       (?(s:A^M->bool).
            (s:A^M->bool) IN (f:(A^M->bool)->bool) /\
            (x:A^M) IN (s:A^M->bool) /\
            (y:A^N) IN (t:A^N->bool))) [2] by SET_TAC [];
  (!(f:(A^M->bool)->bool) (g:(A^N->bool)->bool).
       (UNIONS:((A^M->bool)->bool)->A^M->bool) (f:(A^M->bool)->bool) PCROSS
       (UNIONS:((A^N->bool)->bool)->A^N->bool) (g:(A^N->bool)->bool) =
       (UNIONS:((A^(M,N)finite_sum->bool)->bool)->A^(M,N)finite_sum->bool)
       {(s:A^M->bool) PCROSS (t:A^N->bool) | (s:A^M->bool) IN
                                             (f:(A^M->bool)->bool) /\
                                             (t:A^N->bool) IN
                                             (g:(A^N->bool)->bool)}) /\
  (!(s:A^M->bool) (f:(A^N->bool)->bool).
       (s:A^M->bool) PCROSS
       (UNIONS:((A^N->bool)->bool)->A^N->bool) (f:(A^N->bool)->bool) =
       (UNIONS:((A^(M,N)finite_sum->bool)->bool)->A^(M,N)finite_sum->bool)
       {(s:A^M->bool) PCROSS (t:A^N->bool) | (t:A^N->bool) IN
                                             (f:(A^N->bool)->bool)}) /\
  (!(f:(A^M->bool)->bool) (t:A^N->bool).
       (UNIONS:((A^M->bool)->bool)->A^M->bool) (f:(A^M->bool)->bool) PCROSS
       (t:A^N->bool) =
       (UNIONS:((A^(M,N)finite_sum->bool)->bool)->A^(M,N)finite_sum->bool)
       {(s:A^M->bool) PCROSS (t:A^N->bool) | (s:A^M->bool) IN
                                             (f:(A^M->bool)->bool)}) [3] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [UNIONS_GSPEC;
  EXTENSION;
  FORALL_PASTECART;
  IN_ELIM_THM;
  PASTECART_IN_PCROSS]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!f g. ((UNIONS f) PCROSS (UNIONS g)) :A^(M,N)finite_sum->bool =\n          UNIONS {s PCROSS t | s IN f /\\ t IN g}) /\\\n   (!s f. (s PCROSS (UNIONS f)) :A^(M,N)finite_sum->bool =\n          UNIONS {s PCROSS t | t IN f}) /\\\n   (!f t. ((UNIONS f) PCROSS t) :A^(M,N)finite_sum->bool =\n          UNIONS {s PCROSS t | s IN f})") (ACCEPT_TAC o CONJUNCT1)),3;
|miz}),(Miz3_inline.theorem "@binding:cart.ml:704:25:PCROSS_UNIONS:0" {miz|(!(s:A^M->bool) (f:(A^N->bool)->bool).
     (s:A^M->bool) PCROSS
     (UNIONS:((A^N->bool)->bool)->A^N->bool) (f:(A^N->bool)->bool) =
     (UNIONS:((A^(M,N)finite_sum->bool)->bool)->A^(M,N)finite_sum->bool)
     {(s:A^M->bool) PCROSS (t:A^N->bool) | (t:A^N->bool) IN
                                           (f:(A^N->bool)->bool)}) /\
(!(f:(A^M->bool)->bool) (t:A^N->bool).
     (UNIONS:((A^M->bool)->bool)->A^M->bool) (f:(A^M->bool)->bool) PCROSS
     (t:A^N->bool) =
     (UNIONS:((A^(M,N)finite_sum->bool)->bool)->A^(M,N)finite_sum->bool)
     {(s:A^M->bool) PCROSS (t:A^N->bool) | (s:A^M->bool) IN
                                           (f:(A^M->bool)->bool)}) [1]
proof
  (!(f:(A^M->bool)->bool) (g:(A^N->bool)->bool) (x:A^M) (y:A^N).
       ((x:A^M) IN
        (UNIONS:((A^M->bool)->bool)->A^M->bool) (f:(A^M->bool)->bool) /\
        (y:A^N) IN
        (UNIONS:((A^N->bool)->bool)->A^N->bool) (g:(A^N->bool)->bool)) =
       (?(s:A^M->bool) (t:A^N->bool).
            ((s:A^M->bool) IN (f:(A^M->bool)->bool) /\
             (t:A^N->bool) IN (g:(A^N->bool)->bool)) /\
            (x:A^M) IN (s:A^M->bool) /\
            (y:A^N) IN (t:A^N->bool))) /\
  (!(s:A^M->bool) (f:(A^N->bool)->bool) (x:A^M) (y:A^N).
       ((x:A^M) IN (s:A^M->bool) /\
        (y:A^N) IN
        (UNIONS:((A^N->bool)->bool)->A^N->bool) (f:(A^N->bool)->bool)) =
       (?(t:A^N->bool).
            (t:A^N->bool) IN (f:(A^N->bool)->bool) /\
            (x:A^M) IN (s:A^M->bool) /\
            (y:A^N) IN (t:A^N->bool))) /\
  (!(f:(A^M->bool)->bool) (t:A^N->bool) (x:A^M) (y:A^N).
       ((x:A^M) IN
        (UNIONS:((A^M->bool)->bool)->A^M->bool) (f:(A^M->bool)->bool) /\
        (y:A^N) IN (t:A^N->bool)) =
       (?(s:A^M->bool).
            (s:A^M->bool) IN (f:(A^M->bool)->bool) /\
            (x:A^M) IN (s:A^M->bool) /\
            (y:A^N) IN (t:A^N->bool))) [2] by SET_TAC [];
  (!(f:(A^M->bool)->bool) (g:(A^N->bool)->bool).
       (UNIONS:((A^M->bool)->bool)->A^M->bool) (f:(A^M->bool)->bool) PCROSS
       (UNIONS:((A^N->bool)->bool)->A^N->bool) (g:(A^N->bool)->bool) =
       (UNIONS:((A^(M,N)finite_sum->bool)->bool)->A^(M,N)finite_sum->bool)
       {(s:A^M->bool) PCROSS (t:A^N->bool) | (s:A^M->bool) IN
                                             (f:(A^M->bool)->bool) /\
                                             (t:A^N->bool) IN
                                             (g:(A^N->bool)->bool)}) /\
  (!(s:A^M->bool) (f:(A^N->bool)->bool).
       (s:A^M->bool) PCROSS
       (UNIONS:((A^N->bool)->bool)->A^N->bool) (f:(A^N->bool)->bool) =
       (UNIONS:((A^(M,N)finite_sum->bool)->bool)->A^(M,N)finite_sum->bool)
       {(s:A^M->bool) PCROSS (t:A^N->bool) | (t:A^N->bool) IN
                                             (f:(A^N->bool)->bool)}) /\
  (!(f:(A^M->bool)->bool) (t:A^N->bool).
       (UNIONS:((A^M->bool)->bool)->A^M->bool) (f:(A^M->bool)->bool) PCROSS
       (t:A^N->bool) =
       (UNIONS:((A^(M,N)finite_sum->bool)->bool)->A^(M,N)finite_sum->bool)
       {(s:A^M->bool) PCROSS (t:A^N->bool) | (s:A^M->bool) IN
                                             (f:(A^M->bool)->bool)}) [3] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [UNIONS_GSPEC;
  EXTENSION;
  FORALL_PASTECART;
  IN_ELIM_THM;
  PASTECART_IN_PCROSS]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!f g. ((UNIONS f) PCROSS (UNIONS g)) :A^(M,N)finite_sum->bool =\n          UNIONS {s PCROSS t | s IN f /\\ t IN g}) /\\\n   (!s f. (s PCROSS (UNIONS f)) :A^(M,N)finite_sum->bool =\n          UNIONS {s PCROSS t | t IN f}) /\\\n   (!f t. ((UNIONS f) PCROSS t) :A^(M,N)finite_sum->bool =\n          UNIONS {s PCROSS t | s IN f})") (ACCEPT_TAC o CONJUNCT2)),3;
|miz}));;

let PCROSS_INTERS_INTERS,PCROSS_INTERS = ((Miz3_inline.theorem "@binding:cart.ml:715:4:PCROSS_INTERS_INTERS:0" {miz|!(f:(A^M->bool)->bool) (g:(A^N->bool)->bool).
    (INTERS:((A^M->bool)->bool)->A^M->bool) (f:(A^M->bool)->bool) PCROSS
    (INTERS:((A^N->bool)->bool)->A^N->bool) (g:(A^N->bool)->bool) =
    (if (f:(A^M->bool)->bool) = {}
     then (INTERS:((A^(M,N)finite_sum->bool)->bool)->A^(M,N)finite_sum->bool)
          {(:A^M) PCROSS (t:A^N->bool) | (t:A^N->bool) IN
                                         (g:(A^N->bool)->bool)}
     else if (g:(A^N->bool)->bool) = {}
          then (INTERS:((A^(M,N)finite_sum->bool)->bool)->A^(M,N)finite_sum->bool)
               {(s:A^M->bool) PCROSS (:A^N) | (s:A^M->bool) IN
                                              (f:(A^M->bool)->bool)}
          else (INTERS:((A^(M,N)finite_sum->bool)->bool)->A^(M,N)finite_sum->bool)
               {(s:A^M->bool) PCROSS (t:A^N->bool) | 
               (s:A^M->bool) IN (f:(A^M->bool)->bool) /\
               (t:A^N->bool) IN (g:(A^N->bool)->bool)}) [1]
proof
  !(f:(A^M->bool)->bool) (g:(A^N->bool)->bool).
      (INTERS:((A^M->bool)->bool)->A^M->bool) (f:(A^M->bool)->bool) PCROSS
      (INTERS:((A^N->bool)->bool)->A^N->bool) (g:(A^N->bool)->bool) =
      (if (f:(A^M->bool)->bool) = {}
       then (INTERS:((A^(M,N)finite_sum->bool)->bool)->A^(M,N)finite_sum->bool)
            {(:A^M) PCROSS (t:A^N->bool) | (t:A^N->bool) IN
                                           (g:(A^N->bool)->bool)}
       else if (g:(A^N->bool)->bool) = {}
            then (INTERS:((A^(M,N)finite_sum->bool)->bool)->A^(M,N)finite_sum->bool)
                 {(s:A^M->bool) PCROSS (:A^N) | (s:A^M->bool) IN
                                                (f:(A^M->bool)->bool)}
            else (INTERS:((A^(M,N)finite_sum->bool)->bool)->A^(M,N)finite_sum->bool)
                 {(s:A^M->bool) PCROSS (t:A^N->bool) | 
                 (s:A^M->bool) IN (f:(A^M->bool)->bool) /\
                 (t:A^N->bool) IN (g:(A^N->bool)->bool)}) [2]
  proof
    let f be (A^M->bool)->bool;
    let g be (A^N->bool)->bool;
    (f:(A^M->bool)->bool) = {}
    ==> (INTERS:((A^M->bool)->bool)->A^M->bool) (f:(A^M->bool)->bool) PCROSS
        (INTERS:((A^N->bool)->bool)->A^N->bool) (g:(A^N->bool)->bool) =
        (INTERS:((A^(M,N)finite_sum->bool)->bool)->A^(M,N)finite_sum->bool)
        {(:A^M) PCROSS (t:A^N->bool) | (t:A^N->bool) IN
                                       (g:(A^N->bool)->bool)} [3]
    proof
      assume (f:(A^M->bool)->bool) = {} [4];
      !(x:A^M) (y:A^N).
          ((x:A^M) IN (INTERS:((A^M->bool)->bool)->A^M->bool) {} /\
           (y:A^N) IN
           (INTERS:((A^N->bool)->bool)->A^N->bool)
           (g:(A^N->bool)->bool)) =
          (!(t:A^N->bool).
               (t:A^N->bool) IN (g:(A^N->bool)->bool)
               ==> (x:A^M) IN (:A^M) /\ (y:A^N) IN (t:A^N->bool)) [5]
        by MIZ3_HOL_CONTEXT [""] (ASM SET_TAC []),4;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC
  [INTERS_GSPEC;
  EXTENSION;
  FORALL_PASTECART;
  IN_ELIM_THM;
  PASTECART_IN_PCROSS;
  NOT_IN_EMPTY]),4,5;
    (g:(A^N->bool)->bool) = {}
    ==> ~((f:(A^M->bool)->bool) = {})
    ==> (INTERS:((A^M->bool)->bool)->A^M->bool) (f:(A^M->bool)->bool) PCROSS
        (INTERS:((A^N->bool)->bool)->A^N->bool) (g:(A^N->bool)->bool) =
        (INTERS:((A^(M,N)finite_sum->bool)->bool)->A^(M,N)finite_sum->bool)
        {(s:A^M->bool) PCROSS (:A^N) | (s:A^M->bool) IN
                                       (f:(A^M->bool)->bool)} [6]
    proof
      assume (g:(A^N->bool)->bool) = {} [7];
      assume ~((f:(A^M->bool)->bool) = {}) [8];
      !(x:A^M) (y:A^N).
          ((x:A^M) IN
           (INTERS:((A^M->bool)->bool)->A^M->bool)
           (f:(A^M->bool)->bool) /\
           (y:A^N) IN (INTERS:((A^N->bool)->bool)->A^N->bool) {}) =
          (!(s:A^M->bool).
               (s:A^M->bool) IN (f:(A^M->bool)->bool)
               ==> (x:A^M) IN (s:A^M->bool) /\ (y:A^N) IN (:A^N)) [9]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM SET_TAC []),8,7;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC
  [INTERS_GSPEC;
  EXTENSION;
  FORALL_PASTECART;
  IN_ELIM_THM;
  PASTECART_IN_PCROSS;
  NOT_IN_EMPTY]),8,7,9;
    ~((g:(A^N->bool)->bool) = {})
    ==> ~((f:(A^M->bool)->bool) = {})
    ==> (INTERS:((A^M->bool)->bool)->A^M->bool) (f:(A^M->bool)->bool) PCROSS
        (INTERS:((A^N->bool)->bool)->A^N->bool) (g:(A^N->bool)->bool) =
        (INTERS:((A^(M,N)finite_sum->bool)->bool)->A^(M,N)finite_sum->bool)
        {(s:A^M->bool) PCROSS (t:A^N->bool) | (s:A^M->bool) IN
                                              (f:(A^M->bool)->bool) /\
                                              (t:A^N->bool) IN
                                              (g:(A^N->bool)->bool)} [10]
    proof
      assume ~((g:(A^N->bool)->bool) = {}) [11];
      assume ~((f:(A^M->bool)->bool) = {}) [12];
      !(x:A^M) (y:A^N).
          ((x:A^M) IN
           (INTERS:((A^M->bool)->bool)->A^M->bool)
           (f:(A^M->bool)->bool) /\
           (y:A^N) IN
           (INTERS:((A^N->bool)->bool)->A^N->bool)
           (g:(A^N->bool)->bool)) =
          (!(s:A^M->bool) (t:A^N->bool).
               (s:A^M->bool) IN (f:(A^M->bool)->bool) /\
               (t:A^N->bool) IN (g:(A^N->bool)->bool)
               ==> (x:A^M) IN (s:A^M->bool) /\ (y:A^N) IN (t:A^N->bool)) [13]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM SET_TAC []),12,11;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC
  [INTERS_GSPEC;
  EXTENSION;
  FORALL_PASTECART;
  IN_ELIM_THM;
  PASTECART_IN_PCROSS;
  NOT_IN_EMPTY]),12,11,13;
  qed
    by MIZ3_HOL_BRANCHES [] 3 (REPEAT (then_ COND_CASES_TAC (REWRITE_TAC []))),3,6,10;
  !(f:(A^N->bool)->bool) (s:A^M->bool).
      (s:A^M->bool) PCROSS
      (INTERS:((A^N->bool)->bool)->A^N->bool) (f:(A^N->bool)->bool) =
      (if (f:(A^N->bool)->bool) = {}
       then (s:A^M->bool) PCROSS (:A^N)
       else (INTERS:((A^(M,N)finite_sum->bool)->bool)->A^(M,N)finite_sum->bool)
            {(s:A^M->bool) PCROSS (t:A^N->bool) | (t:A^N->bool) IN
                                                  (f:(A^N->bool)->bool)}) [14]
  proof
    let f be (A^N->bool)->bool;
    let s be A^M->bool;
    (f:(A^N->bool)->bool) = {}
    ==> (s:A^M->bool) PCROSS
        (INTERS:((A^N->bool)->bool)->A^N->bool) (f:(A^N->bool)->bool) =
        (s:A^M->bool) PCROSS (:A^N) [15]
    proof
      assume (f:(A^N->bool)->bool) = {} [16];
      !(x:A^M) (y:A^N).
          ((x:A^M) IN (s:A^M->bool) /\
           (y:A^N) IN (INTERS:((A^N->bool)->bool)->A^N->bool) {}) =
          ((x:A^M) IN (s:A^M->bool) /\ (y:A^N) IN (:A^N)) [17]
        by MIZ3_HOL_CONTEXT [""] (ASM SET_TAC []),16;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC
  [INTERS_GSPEC;
  EXTENSION;
  FORALL_PASTECART;
  IN_ELIM_THM;
  PASTECART_IN_PCROSS;
  NOT_IN_EMPTY]),16,17;
    ~((f:(A^N->bool)->bool) = {})
    ==> (s:A^M->bool) PCROSS
        (INTERS:((A^N->bool)->bool)->A^N->bool) (f:(A^N->bool)->bool) =
        (INTERS:((A^(M,N)finite_sum->bool)->bool)->A^(M,N)finite_sum->bool)
        {(s:A^M->bool) PCROSS (t:A^N->bool) | (t:A^N->bool) IN
                                              (f:(A^N->bool)->bool)} [18]
    proof
      assume ~((f:(A^N->bool)->bool) = {}) [19];
      !(x:A^M) (y:A^N).
          ((x:A^M) IN (s:A^M->bool) /\
           (y:A^N) IN
           (INTERS:((A^N->bool)->bool)->A^N->bool)
           (f:(A^N->bool)->bool)) =
          (!(t:A^N->bool).
               (t:A^N->bool) IN (f:(A^N->bool)->bool)
               ==> (x:A^M) IN (s:A^M->bool) /\ (y:A^N) IN (t:A^N->bool)) [20]
        by MIZ3_HOL_CONTEXT [""] (ASM SET_TAC []),19;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC
  [INTERS_GSPEC;
  EXTENSION;
  FORALL_PASTECART;
  IN_ELIM_THM;
  PASTECART_IN_PCROSS;
  NOT_IN_EMPTY]),19,20;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT (then_ COND_CASES_TAC (REWRITE_TAC []))),15,18;
  !(f:(A^M->bool)->bool) (t:A^N->bool).
      (INTERS:((A^M->bool)->bool)->A^M->bool) (f:(A^M->bool)->bool) PCROSS
      (t:A^N->bool) =
      (if (f:(A^M->bool)->bool) = {}
       then (:A^M) PCROSS (t:A^N->bool)
       else (INTERS:((A^(M,N)finite_sum->bool)->bool)->A^(M,N)finite_sum->bool)
            {(s:A^M->bool) PCROSS (t:A^N->bool) | (s:A^M->bool) IN
                                                  (f:(A^M->bool)->bool)}) [21]
  proof
    let f be (A^M->bool)->bool;
    let t be A^N->bool;
    (f:(A^M->bool)->bool) = {}
    ==> (INTERS:((A^M->bool)->bool)->A^M->bool) (f:(A^M->bool)->bool) PCROSS
        (t:A^N->bool) =
        (:A^M) PCROSS (t:A^N->bool) [22]
    proof
      assume (f:(A^M->bool)->bool) = {} [23];
      !(x:A^M) (y:A^N).
          ((x:A^M) IN (INTERS:((A^M->bool)->bool)->A^M->bool) {} /\
           (y:A^N) IN (t:A^N->bool)) =
          ((x:A^M) IN (:A^M) /\ (y:A^N) IN (t:A^N->bool)) [24]
        by MIZ3_HOL_CONTEXT [""] (ASM SET_TAC []),23;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC
  [INTERS_GSPEC;
  EXTENSION;
  FORALL_PASTECART;
  IN_ELIM_THM;
  PASTECART_IN_PCROSS;
  NOT_IN_EMPTY]),23,24;
    ~((f:(A^M->bool)->bool) = {})
    ==> (INTERS:((A^M->bool)->bool)->A^M->bool) (f:(A^M->bool)->bool) PCROSS
        (t:A^N->bool) =
        (INTERS:((A^(M,N)finite_sum->bool)->bool)->A^(M,N)finite_sum->bool)
        {(s:A^M->bool) PCROSS (t:A^N->bool) | (s:A^M->bool) IN
                                              (f:(A^M->bool)->bool)} [25]
    proof
      assume ~((f:(A^M->bool)->bool) = {}) [26];
      !(x:A^M) (y:A^N).
          ((x:A^M) IN
           (INTERS:((A^M->bool)->bool)->A^M->bool)
           (f:(A^M->bool)->bool) /\
           (y:A^N) IN (t:A^N->bool)) =
          (!(s:A^M->bool).
               (s:A^M->bool) IN (f:(A^M->bool)->bool)
               ==> (x:A^M) IN (s:A^M->bool) /\ (y:A^N) IN (t:A^N->bool)) [27]
        by MIZ3_HOL_CONTEXT [""] (ASM SET_TAC []),26;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC
  [INTERS_GSPEC;
  EXTENSION;
  FORALL_PASTECART;
  IN_ELIM_THM;
  PASTECART_IN_PCROSS;
  NOT_IN_EMPTY]),26,27;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT (then_ COND_CASES_TAC (REWRITE_TAC []))),22,25;
  (!(f:(A^M->bool)->bool) (g:(A^N->bool)->bool).
       (INTERS:((A^M->bool)->bool)->A^M->bool) (f:(A^M->bool)->bool) PCROSS
       (INTERS:((A^N->bool)->bool)->A^N->bool) (g:(A^N->bool)->bool) =
       (if (f:(A^M->bool)->bool) = {}
        then (INTERS:((A^(M,N)finite_sum->bool)->bool)->A^(M,N)finite_sum->bool)
             {(:A^M) PCROSS (t:A^N->bool) | (t:A^N->bool) IN
                                            (g:(A^N->bool)->bool)}
        else if (g:(A^N->bool)->bool) = {}
             then (INTERS:((A^(M,N)finite_sum->bool)->bool)->A^(M,N)finite_sum->bool)
                  {(s:A^M->bool) PCROSS (:A^N) | (s:A^M->bool) IN
                                                 (f:(A^M->bool)->bool)}
             else (INTERS:((A^(M,N)finite_sum->bool)->bool)->A^(M,N)finite_sum->bool)
                  {(s:A^M->bool) PCROSS (t:A^N->bool) | 
                  (s:A^M->bool) IN (f:(A^M->bool)->bool) /\
                  (t:A^N->bool) IN (g:(A^N->bool)->bool)})) /\
  (!(s:A^M->bool) (f:(A^N->bool)->bool).
       (s:A^M->bool) PCROSS
       (INTERS:((A^N->bool)->bool)->A^N->bool) (f:(A^N->bool)->bool) =
       (if (f:(A^N->bool)->bool) = {}
        then (s:A^M->bool) PCROSS (:A^N)
        else (INTERS:((A^(M,N)finite_sum->bool)->bool)->A^(M,N)finite_sum->bool)
             {(s:A^M->bool) PCROSS (t:A^N->bool) | (t:A^N->bool) IN
                                                   (f:(A^N->bool)->bool)})) /\
  (!(f:(A^M->bool)->bool) (t:A^N->bool).
       (INTERS:((A^M->bool)->bool)->A^M->bool) (f:(A^M->bool)->bool) PCROSS
       (t:A^N->bool) =
       (if (f:(A^M->bool)->bool) = {}
        then (:A^M) PCROSS (t:A^N->bool)
        else (INTERS:((A^(M,N)finite_sum->bool)->bool)->A^(M,N)finite_sum->bool)
             {(s:A^M->bool) PCROSS (t:A^N->bool) | (s:A^M->bool) IN
                                                   (f:(A^M->bool)->bool)})) [28]
    by MIZ3_HOL_BRANCHES [] 3 (REPEAT STRIP_TAC),2,14,21;
qed by ACCEPT_TAC,2;
|miz}),(Miz3_inline.theorem "@binding:cart.ml:715:25:PCROSS_INTERS:0" {miz|(!(s:A^M->bool) (f:(A^N->bool)->bool).
     (s:A^M->bool) PCROSS
     (INTERS:((A^N->bool)->bool)->A^N->bool) (f:(A^N->bool)->bool) =
     (if (f:(A^N->bool)->bool) = {}
      then (s:A^M->bool) PCROSS (:A^N)
      else (INTERS:((A^(M,N)finite_sum->bool)->bool)->A^(M,N)finite_sum->bool)
           {(s:A^M->bool) PCROSS (t:A^N->bool) | (t:A^N->bool) IN
                                                 (f:(A^N->bool)->bool)})) /\
(!(f:(A^M->bool)->bool) (t:A^N->bool).
     (INTERS:((A^M->bool)->bool)->A^M->bool) (f:(A^M->bool)->bool) PCROSS
     (t:A^N->bool) =
     (if (f:(A^M->bool)->bool) = {}
      then (:A^M) PCROSS (t:A^N->bool)
      else (INTERS:((A^(M,N)finite_sum->bool)->bool)->A^(M,N)finite_sum->bool)
           {(s:A^M->bool) PCROSS (t:A^N->bool) | (s:A^M->bool) IN
                                                 (f:(A^M->bool)->bool)})) [1]
proof
  !(f:(A^M->bool)->bool) (g:(A^N->bool)->bool).
      (INTERS:((A^M->bool)->bool)->A^M->bool) (f:(A^M->bool)->bool) PCROSS
      (INTERS:((A^N->bool)->bool)->A^N->bool) (g:(A^N->bool)->bool) =
      (if (f:(A^M->bool)->bool) = {}
       then (INTERS:((A^(M,N)finite_sum->bool)->bool)->A^(M,N)finite_sum->bool)
            {(:A^M) PCROSS (t:A^N->bool) | (t:A^N->bool) IN
                                           (g:(A^N->bool)->bool)}
       else if (g:(A^N->bool)->bool) = {}
            then (INTERS:((A^(M,N)finite_sum->bool)->bool)->A^(M,N)finite_sum->bool)
                 {(s:A^M->bool) PCROSS (:A^N) | (s:A^M->bool) IN
                                                (f:(A^M->bool)->bool)}
            else (INTERS:((A^(M,N)finite_sum->bool)->bool)->A^(M,N)finite_sum->bool)
                 {(s:A^M->bool) PCROSS (t:A^N->bool) | 
                 (s:A^M->bool) IN (f:(A^M->bool)->bool) /\
                 (t:A^N->bool) IN (g:(A^N->bool)->bool)}) [2]
  proof
    let f be (A^M->bool)->bool;
    let g be (A^N->bool)->bool;
    (f:(A^M->bool)->bool) = {}
    ==> (INTERS:((A^M->bool)->bool)->A^M->bool) (f:(A^M->bool)->bool) PCROSS
        (INTERS:((A^N->bool)->bool)->A^N->bool) (g:(A^N->bool)->bool) =
        (INTERS:((A^(M,N)finite_sum->bool)->bool)->A^(M,N)finite_sum->bool)
        {(:A^M) PCROSS (t:A^N->bool) | (t:A^N->bool) IN
                                       (g:(A^N->bool)->bool)} [3]
    proof
      assume (f:(A^M->bool)->bool) = {} [4];
      !(x:A^M) (y:A^N).
          ((x:A^M) IN (INTERS:((A^M->bool)->bool)->A^M->bool) {} /\
           (y:A^N) IN
           (INTERS:((A^N->bool)->bool)->A^N->bool)
           (g:(A^N->bool)->bool)) =
          (!(t:A^N->bool).
               (t:A^N->bool) IN (g:(A^N->bool)->bool)
               ==> (x:A^M) IN (:A^M) /\ (y:A^N) IN (t:A^N->bool)) [5]
        by MIZ3_HOL_CONTEXT [""] (ASM SET_TAC []),4;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC
  [INTERS_GSPEC;
  EXTENSION;
  FORALL_PASTECART;
  IN_ELIM_THM;
  PASTECART_IN_PCROSS;
  NOT_IN_EMPTY]),4,5;
    (g:(A^N->bool)->bool) = {}
    ==> ~((f:(A^M->bool)->bool) = {})
    ==> (INTERS:((A^M->bool)->bool)->A^M->bool) (f:(A^M->bool)->bool) PCROSS
        (INTERS:((A^N->bool)->bool)->A^N->bool) (g:(A^N->bool)->bool) =
        (INTERS:((A^(M,N)finite_sum->bool)->bool)->A^(M,N)finite_sum->bool)
        {(s:A^M->bool) PCROSS (:A^N) | (s:A^M->bool) IN
                                       (f:(A^M->bool)->bool)} [6]
    proof
      assume (g:(A^N->bool)->bool) = {} [7];
      assume ~((f:(A^M->bool)->bool) = {}) [8];
      !(x:A^M) (y:A^N).
          ((x:A^M) IN
           (INTERS:((A^M->bool)->bool)->A^M->bool)
           (f:(A^M->bool)->bool) /\
           (y:A^N) IN (INTERS:((A^N->bool)->bool)->A^N->bool) {}) =
          (!(s:A^M->bool).
               (s:A^M->bool) IN (f:(A^M->bool)->bool)
               ==> (x:A^M) IN (s:A^M->bool) /\ (y:A^N) IN (:A^N)) [9]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM SET_TAC []),8,7;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC
  [INTERS_GSPEC;
  EXTENSION;
  FORALL_PASTECART;
  IN_ELIM_THM;
  PASTECART_IN_PCROSS;
  NOT_IN_EMPTY]),8,7,9;
    ~((g:(A^N->bool)->bool) = {})
    ==> ~((f:(A^M->bool)->bool) = {})
    ==> (INTERS:((A^M->bool)->bool)->A^M->bool) (f:(A^M->bool)->bool) PCROSS
        (INTERS:((A^N->bool)->bool)->A^N->bool) (g:(A^N->bool)->bool) =
        (INTERS:((A^(M,N)finite_sum->bool)->bool)->A^(M,N)finite_sum->bool)
        {(s:A^M->bool) PCROSS (t:A^N->bool) | (s:A^M->bool) IN
                                              (f:(A^M->bool)->bool) /\
                                              (t:A^N->bool) IN
                                              (g:(A^N->bool)->bool)} [10]
    proof
      assume ~((g:(A^N->bool)->bool) = {}) [11];
      assume ~((f:(A^M->bool)->bool) = {}) [12];
      !(x:A^M) (y:A^N).
          ((x:A^M) IN
           (INTERS:((A^M->bool)->bool)->A^M->bool)
           (f:(A^M->bool)->bool) /\
           (y:A^N) IN
           (INTERS:((A^N->bool)->bool)->A^N->bool)
           (g:(A^N->bool)->bool)) =
          (!(s:A^M->bool) (t:A^N->bool).
               (s:A^M->bool) IN (f:(A^M->bool)->bool) /\
               (t:A^N->bool) IN (g:(A^N->bool)->bool)
               ==> (x:A^M) IN (s:A^M->bool) /\ (y:A^N) IN (t:A^N->bool)) [13]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM SET_TAC []),12,11;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC
  [INTERS_GSPEC;
  EXTENSION;
  FORALL_PASTECART;
  IN_ELIM_THM;
  PASTECART_IN_PCROSS;
  NOT_IN_EMPTY]),12,11,13;
  qed
    by MIZ3_HOL_BRANCHES [] 3 (REPEAT (then_ COND_CASES_TAC (REWRITE_TAC []))),3,6,10;
  !(f:(A^N->bool)->bool) (s:A^M->bool).
      (s:A^M->bool) PCROSS
      (INTERS:((A^N->bool)->bool)->A^N->bool) (f:(A^N->bool)->bool) =
      (if (f:(A^N->bool)->bool) = {}
       then (s:A^M->bool) PCROSS (:A^N)
       else (INTERS:((A^(M,N)finite_sum->bool)->bool)->A^(M,N)finite_sum->bool)
            {(s:A^M->bool) PCROSS (t:A^N->bool) | (t:A^N->bool) IN
                                                  (f:(A^N->bool)->bool)}) [14]
  proof
    let f be (A^N->bool)->bool;
    let s be A^M->bool;
    (f:(A^N->bool)->bool) = {}
    ==> (s:A^M->bool) PCROSS
        (INTERS:((A^N->bool)->bool)->A^N->bool) (f:(A^N->bool)->bool) =
        (s:A^M->bool) PCROSS (:A^N) [15]
    proof
      assume (f:(A^N->bool)->bool) = {} [16];
      !(x:A^M) (y:A^N).
          ((x:A^M) IN (s:A^M->bool) /\
           (y:A^N) IN (INTERS:((A^N->bool)->bool)->A^N->bool) {}) =
          ((x:A^M) IN (s:A^M->bool) /\ (y:A^N) IN (:A^N)) [17]
        by MIZ3_HOL_CONTEXT [""] (ASM SET_TAC []),16;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC
  [INTERS_GSPEC;
  EXTENSION;
  FORALL_PASTECART;
  IN_ELIM_THM;
  PASTECART_IN_PCROSS;
  NOT_IN_EMPTY]),16,17;
    ~((f:(A^N->bool)->bool) = {})
    ==> (s:A^M->bool) PCROSS
        (INTERS:((A^N->bool)->bool)->A^N->bool) (f:(A^N->bool)->bool) =
        (INTERS:((A^(M,N)finite_sum->bool)->bool)->A^(M,N)finite_sum->bool)
        {(s:A^M->bool) PCROSS (t:A^N->bool) | (t:A^N->bool) IN
                                              (f:(A^N->bool)->bool)} [18]
    proof
      assume ~((f:(A^N->bool)->bool) = {}) [19];
      !(x:A^M) (y:A^N).
          ((x:A^M) IN (s:A^M->bool) /\
           (y:A^N) IN
           (INTERS:((A^N->bool)->bool)->A^N->bool)
           (f:(A^N->bool)->bool)) =
          (!(t:A^N->bool).
               (t:A^N->bool) IN (f:(A^N->bool)->bool)
               ==> (x:A^M) IN (s:A^M->bool) /\ (y:A^N) IN (t:A^N->bool)) [20]
        by MIZ3_HOL_CONTEXT [""] (ASM SET_TAC []),19;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC
  [INTERS_GSPEC;
  EXTENSION;
  FORALL_PASTECART;
  IN_ELIM_THM;
  PASTECART_IN_PCROSS;
  NOT_IN_EMPTY]),19,20;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT (then_ COND_CASES_TAC (REWRITE_TAC []))),15,18;
  !(f:(A^M->bool)->bool) (t:A^N->bool).
      (INTERS:((A^M->bool)->bool)->A^M->bool) (f:(A^M->bool)->bool) PCROSS
      (t:A^N->bool) =
      (if (f:(A^M->bool)->bool) = {}
       then (:A^M) PCROSS (t:A^N->bool)
       else (INTERS:((A^(M,N)finite_sum->bool)->bool)->A^(M,N)finite_sum->bool)
            {(s:A^M->bool) PCROSS (t:A^N->bool) | (s:A^M->bool) IN
                                                  (f:(A^M->bool)->bool)}) [21]
  proof
    let f be (A^M->bool)->bool;
    let t be A^N->bool;
    (f:(A^M->bool)->bool) = {}
    ==> (INTERS:((A^M->bool)->bool)->A^M->bool) (f:(A^M->bool)->bool) PCROSS
        (t:A^N->bool) =
        (:A^M) PCROSS (t:A^N->bool) [22]
    proof
      assume (f:(A^M->bool)->bool) = {} [23];
      !(x:A^M) (y:A^N).
          ((x:A^M) IN (INTERS:((A^M->bool)->bool)->A^M->bool) {} /\
           (y:A^N) IN (t:A^N->bool)) =
          ((x:A^M) IN (:A^M) /\ (y:A^N) IN (t:A^N->bool)) [24]
        by MIZ3_HOL_CONTEXT [""] (ASM SET_TAC []),23;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC
  [INTERS_GSPEC;
  EXTENSION;
  FORALL_PASTECART;
  IN_ELIM_THM;
  PASTECART_IN_PCROSS;
  NOT_IN_EMPTY]),23,24;
    ~((f:(A^M->bool)->bool) = {})
    ==> (INTERS:((A^M->bool)->bool)->A^M->bool) (f:(A^M->bool)->bool) PCROSS
        (t:A^N->bool) =
        (INTERS:((A^(M,N)finite_sum->bool)->bool)->A^(M,N)finite_sum->bool)
        {(s:A^M->bool) PCROSS (t:A^N->bool) | (s:A^M->bool) IN
                                              (f:(A^M->bool)->bool)} [25]
    proof
      assume ~((f:(A^M->bool)->bool) = {}) [26];
      !(x:A^M) (y:A^N).
          ((x:A^M) IN
           (INTERS:((A^M->bool)->bool)->A^M->bool)
           (f:(A^M->bool)->bool) /\
           (y:A^N) IN (t:A^N->bool)) =
          (!(s:A^M->bool).
               (s:A^M->bool) IN (f:(A^M->bool)->bool)
               ==> (x:A^M) IN (s:A^M->bool) /\ (y:A^N) IN (t:A^N->bool)) [27]
        by MIZ3_HOL_CONTEXT [""] (ASM SET_TAC []),26;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC
  [INTERS_GSPEC;
  EXTENSION;
  FORALL_PASTECART;
  IN_ELIM_THM;
  PASTECART_IN_PCROSS;
  NOT_IN_EMPTY]),26,27;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT (then_ COND_CASES_TAC (REWRITE_TAC []))),22,25;
  (!(f:(A^M->bool)->bool) (g:(A^N->bool)->bool).
       (INTERS:((A^M->bool)->bool)->A^M->bool) (f:(A^M->bool)->bool) PCROSS
       (INTERS:((A^N->bool)->bool)->A^N->bool) (g:(A^N->bool)->bool) =
       (if (f:(A^M->bool)->bool) = {}
        then (INTERS:((A^(M,N)finite_sum->bool)->bool)->A^(M,N)finite_sum->bool)
             {(:A^M) PCROSS (t:A^N->bool) | (t:A^N->bool) IN
                                            (g:(A^N->bool)->bool)}
        else if (g:(A^N->bool)->bool) = {}
             then (INTERS:((A^(M,N)finite_sum->bool)->bool)->A^(M,N)finite_sum->bool)
                  {(s:A^M->bool) PCROSS (:A^N) | (s:A^M->bool) IN
                                                 (f:(A^M->bool)->bool)}
             else (INTERS:((A^(M,N)finite_sum->bool)->bool)->A^(M,N)finite_sum->bool)
                  {(s:A^M->bool) PCROSS (t:A^N->bool) | 
                  (s:A^M->bool) IN (f:(A^M->bool)->bool) /\
                  (t:A^N->bool) IN (g:(A^N->bool)->bool)})) /\
  (!(s:A^M->bool) (f:(A^N->bool)->bool).
       (s:A^M->bool) PCROSS
       (INTERS:((A^N->bool)->bool)->A^N->bool) (f:(A^N->bool)->bool) =
       (if (f:(A^N->bool)->bool) = {}
        then (s:A^M->bool) PCROSS (:A^N)
        else (INTERS:((A^(M,N)finite_sum->bool)->bool)->A^(M,N)finite_sum->bool)
             {(s:A^M->bool) PCROSS (t:A^N->bool) | (t:A^N->bool) IN
                                                   (f:(A^N->bool)->bool)})) /\
  (!(f:(A^M->bool)->bool) (t:A^N->bool).
       (INTERS:((A^M->bool)->bool)->A^M->bool) (f:(A^M->bool)->bool) PCROSS
       (t:A^N->bool) =
       (if (f:(A^M->bool)->bool) = {}
        then (:A^M) PCROSS (t:A^N->bool)
        else (INTERS:((A^(M,N)finite_sum->bool)->bool)->A^(M,N)finite_sum->bool)
             {(s:A^M->bool) PCROSS (t:A^N->bool) | (s:A^M->bool) IN
                                                   (f:(A^M->bool)->bool)})) [28]
    by MIZ3_HOL_BRANCHES [] 3 (REPEAT STRIP_TAC),2,14,21;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!f g. ((INTERS f) PCROSS (INTERS g)) :A^(M,N)finite_sum->bool =\n          if f = {} then INTERS {UNIV PCROSS t | t IN g}\n          else if g = {} then INTERS {s PCROSS UNIV | s IN f}\n          else INTERS {s PCROSS t | s IN f /\\ t IN g}) /\\\n   (!s f. (s PCROSS (INTERS f)) :A^(M,N)finite_sum->bool =\n          if f = {} then s PCROSS UNIV else INTERS {s PCROSS t | t IN f}) /\\\n   (!f t. ((INTERS f) PCROSS t) :A^(M,N)finite_sum->bool =\n          if f = {} then UNIV PCROSS t else INTERS {s PCROSS t | s IN f})") (ACCEPT_TAC o CONJUNCT2)),28;
|miz}));;

let DISJOINT_PCROSS = Miz3_inline.prove
 (`!s:A^M->bool t:A^N->bool s' t'.
        DISJOINT (s PCROSS t) (s' PCROSS t') <=>
        DISJOINT s s' \/ DISJOINT t t'`,
  ("@binding:cart.ml:729:4:DISJOINT_PCROSS:0", {miz|!(s:A^M->bool) (t:A^N->bool) s' t'. (DISJOINT (s PCROSS t) (s' PCROSS t') <=> DISJOINT s s' \/ DISJOINT t t') by REWRITE_TAC [DISJOINT; INTER_PCROSS; PCROSS_EQ_EMPTY];
|miz}));;

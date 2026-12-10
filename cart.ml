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
    now [first]
      assume FINITE (:A) [hyp];
      thus ~(CARD (:A) = 0) by (ASM_SIMP_TAC [CARD_EQ_0; ARITH] THEN SET_TAC []), hyp;
    end;
    now [second]
      assume ~FINITE (:A) [hyp2];
      thus ~(1 = 0) by ASM_SIMP_TAC [CARD_EQ_0; ARITH], hyp2;
    end;
  qed by COND_CASES_TAC, first, second;
qed by REWRITE_TAC [dimindex], sufficient;
|miz}));;

let DIMINDEX_GE_1 = Miz3_inline.prove
 (`!s:A->bool. 1 <= dimindex(s)`,
  ("@binding:cart.ml:22:4:DIMINDEX_GE_1:0", {miz|!(s:A->bool). 1 <= (dimindex:(A->bool)->num) (s:A->bool) [1] by REWRITE_TAC [ARITH_RULE (parse_term "1 <= x <=> ~(x = 0)"); DIMINDEX_NONZERO];
|miz}));;

let DIMINDEX_UNIV = Miz3_inline.prove
 (`!s. dimindex(s:A->bool) = dimindex(:A)`,
  ("@binding:cart.ml:26:4:DIMINDEX_UNIV:0", {miz|!(s:A->bool).
    (dimindex:(A->bool)->num) (s:A->bool) =
    (dimindex:(A->bool)->num) (:A) [1] by REWRITE_TAC [dimindex];
|miz}));;

let DIMINDEX_UNIQUE = Miz3_inline.prove
 (`(:A) HAS_SIZE n ==> dimindex(:A) = n`,
  ("@binding:cart.ml:30:4:DIMINDEX_UNIQUE:0", {miz|parameter n be num;
(:A) HAS_SIZE (n:num) ==> (dimindex:(A->bool)->num) (:A) = (n:num) [1] by MESON_TAC [dimindex; HAS_SIZE];
|miz}));;

let UNIV_HAS_SIZE_DIMINDEX = Miz3_inline.prove
 (`(:N) HAS_SIZE dimindex (:N) <=> FINITE(:N)`,
  ("@binding:cart.ml:34:4:UNIV_HAS_SIZE_DIMINDEX:0", {miz|((:N) HAS_SIZE (dimindex:(N->bool)->num) (:N)) =
(FINITE:(N->bool)->bool) (:N) [1] by MESON_TAC [HAS_SIZE; dimindex];
|miz}));;

let HAS_SIZE_1 = Miz3_inline.prove
 (`(:1) HAS_SIZE 1`,
  ("@binding:cart.ml:38:4:HAS_SIZE_1:0", {miz|(:1) HAS_SIZE 1 [1]
proof
  !(x:1). (x:1) = (one:1) [2] by MESON_TAC [one];
  (:1) = {(one:1)} [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXTENSION; IN_UNIV; IN_SING]),2;
  {(one:1)} HAS_SIZE 1 [4]
    by SIMP_TAC [NOT_IN_EMPTY; HAS_SIZE; FINITE_RULES; CARD_CLAUSES; ARITH];
qed
  by MIZ3_HOL_BRANCHES [] 2 (SUBGOAL_THEN (parse_term "(:1) = {one}") SUBST1_TAC),3,4;
|miz}));;

let NUMSEG_LT_DIMINDEX = Miz3_inline.prove
 (`{i | i < dimindex(:N)} = 0..dimindex(:N)-1`,
  ("@binding:cart.ml:44:4:NUMSEG_LT_DIMINDEX:0", {miz|{(i:num) | (i:num) < (dimindex:(N->bool)->num) (:N)} =
0..(dimindex:(N->bool)->num) (:N) - 1 [1] by REWRITE_TAC [NUMSEG_LT; DIMINDEX_NONZERO];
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
  ("@binding:cart.ml:60:4:FINITE_IMAGE_IMAGE:0", {miz|(:(A)finite_image) =
(IMAGE:(num->(A)finite_image)->(num->bool)->(A)finite_image->bool)
(finite_index:num->(A)finite_image)
(1..(dimindex:(A->bool)->num) (:A)) [1]
proof
  !(x:(A)finite_image).
      ?(x':num).
          (x:(A)finite_image) =
          (finite_index:num->(A)finite_image) (x':num) /\
          (x':num) IN 1..(dimindex:(A->bool)->num) (:A) [2]
    by MESON_TAC [finite_image_tybij];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXTENSION; IN_UNIV; IN_IMAGE]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Dimension of such a type, and indexing over it.                           *)
(* ------------------------------------------------------------------------- *)

let HAS_SIZE_FINITE_IMAGE = Miz3_inline.prove
 (`!s. (UNIV:(A)finite_image->bool) HAS_SIZE dimindex(s:A->bool)`,
  ("@binding:cart.ml:69:4:HAS_SIZE_FINITE_IMAGE:0", {miz|!(s:A->bool).
    (:(A)finite_image) HAS_SIZE (dimindex:(A->bool)->num) (s:A->bool) [1]
proof
  let s be A->bool;
  !(x:num) (y:num).
      (x:num) IN 1..(dimindex:(A->bool)->num) (:A) /\
      (y:num) IN 1..(dimindex:(A->bool)->num) (:A) /\
      (finite_index:num->(A)finite_image) (x:num) =
      (finite_index:num->(A)finite_image) (y:num)
      ==> (x:num) = (y:num) [2] by MESON_TAC [finite_image_tybij];
  (!(x:num) (y:num).
       (x:num) IN 1..(dimindex:(A->bool)->num) (:A) /\
       (y:num) IN 1..(dimindex:(A->bool)->num) (:A) /\
       (finite_index:num->(A)finite_image) (x:num) =
       (finite_index:num->(A)finite_image) (y:num)
       ==> (x:num) = (y:num)) /\
  1..(dimindex:(A->bool)->num) (:A) HAS_SIZE
  (dimindex:(A->bool)->num) (:A) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [HAS_SIZE_NUMSEG_1]),2;
  (!(x:num) (y:num).
       (x:num) IN 1..(dimindex:(A->bool)->num) (:A) /\
       (y:num) IN 1..(dimindex:(A->bool)->num) (:A) /\
       (finite_index:num->(A)finite_image) (x:num) =
       (finite_index:num->(A)finite_image) (y:num)
       ==> (x:num) = (y:num)) /\
  1..(dimindex:(A->bool)->num) (:A) HAS_SIZE
  (dimindex:(A->bool)->num) (s:A->bool) [4]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [DIMINDEX_UNIV]),3;
  (IMAGE:(num->(A)finite_image)->(num->bool)->(A)finite_image->bool)
  (finite_index:num->(A)finite_image)
  (1..(dimindex:(A->bool)->num) (:A)) HAS_SIZE
  (dimindex:(A->bool)->num) (s:A->bool) [5]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC HAS_SIZE_IMAGE_INJ),4;
qed by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [FINITE_IMAGE_IMAGE]),5;
|miz}));;

let CARD_FINITE_IMAGE = Miz3_inline.prove
 (`!s. CARD(UNIV:(A)finite_image->bool) = dimindex(s:A->bool)`,
  ("@binding:cart.ml:76:4:CARD_FINITE_IMAGE:0", {miz|!(s:A->bool).
    (CARD:((A)finite_image->bool)->num) (:(A)finite_image) =
    (dimindex:(A->bool)->num) (s:A->bool) [1] by MESON_TAC [HAS_SIZE_FINITE_IMAGE; HAS_SIZE];
|miz}));;

let FINITE_FINITE_IMAGE = Miz3_inline.prove
 (`FINITE(UNIV:(A)finite_image->bool)`,
  ("@binding:cart.ml:80:4:FINITE_FINITE_IMAGE:0", {miz|(FINITE:((A)finite_image->bool)->bool) (:(A)finite_image) [1] by MESON_TAC [HAS_SIZE_FINITE_IMAGE; HAS_SIZE];
|miz}));;

let DIMINDEX_FINITE_IMAGE = Miz3_inline.prove
 (`!s t. dimindex(s:(A)finite_image->bool) = dimindex(t:A->bool)`,
  ("@binding:cart.ml:84:4:DIMINDEX_FINITE_IMAGE:0", {miz|!(s:(A)finite_image->bool) (t:A->bool).
    (dimindex:((A)finite_image->bool)->num) (s:(A)finite_image->bool) =
    (dimindex:(A->bool)->num) (t:A->bool) [1]
proof
  let s be (A)finite_image->bool;
  let t be A->bool;
  (:(A)finite_image) HAS_SIZE (dimindex:(A->bool)->num) (t:A->bool)
  ==> (if (FINITE:((A)finite_image->bool)->bool) (:(A)finite_image)
       then (CARD:((A)finite_image->bool)->num) (:(A)finite_image)
       else 1) =
      (dimindex:(A->bool)->num) (t:A->bool) [2]
    by SIMP_TAC [FINITE_FINITE_IMAGE; HAS_SIZE];
  (if (FINITE:((A)finite_image->bool)->bool) (:(A)finite_image)
   then (CARD:((A)finite_image->bool)->num) (:(A)finite_image)
   else 1) =
  (dimindex:(A->bool)->num) (t:A->bool) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (ISPEC (parse_term "t:A->bool") HAS_SIZE_FINITE_IMAGE)),2;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [dimindex]),3;
|miz}));;

let FINITE_INDEX_WORKS = Miz3_inline.prove
 (`!i:(A)finite_image.
        ?!n. 1 <= n /\ n <= dimindex(:A) /\ (finite_index n = i)`,
  ("@binding:cart.ml:90:4:FINITE_INDEX_WORKS:0", {miz|!(i:(A)finite_image).
    ?!(n:num).
        1 <= (n:num) /\
        (n:num) <= (dimindex:(A->bool)->num) (:A) /\
        (finite_index:num->(A)finite_image) (n:num) =
        (i:(A)finite_image) [1]
proof
  !(i:(A)finite_image).
      ?!(n:num).
          (n:num) IN 1..(dimindex:(A->bool)->num) (:A) /\
          (finite_index:num->(A)finite_image) (n:num) =
          (i:(A)finite_image) [2] by MESON_TAC [finite_image_tybij];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [CONJ_ASSOC; GSYM IN_NUMSEG]),2;
|miz}));;

let FINITE_INDEX_INJ = Miz3_inline.prove
 (`!i j. 1 <= i /\ i <= dimindex(:A) /\
         1 <= j /\ j <= dimindex(:A)
         ==> ((finite_index i :A finite_image = finite_index j) <=>
              (i = j))`,
  ("@binding:cart.ml:95:4:FINITE_INDEX_INJ:0", {miz|!(i:num) (j:num).
    1 <= (i:num) /\
    (i:num) <= (dimindex:(A->bool)->num) (:A) /\
    1 <= (j:num) /\
    (j:num) <= (dimindex:(A->bool)->num) (:A)
    ==> ((finite_index:num->(A)finite_image) (i:num) =
         (finite_index:num->(A)finite_image) (j:num)) =
        (i:num) =
        (j:num) [1] by MESON_TAC [FINITE_INDEX_WORKS];
|miz}));;

let FORALL_FINITE_INDEX = Miz3_inline.prove
 (`(!k:(N)finite_image. P k) =
   (!i. 1 <= i /\ i <= dimindex(:N) ==> P(finite_index i))`,
  ("@binding:cart.ml:102:4:FORALL_FINITE_INDEX:0", {miz|parameter P be (N)finite_image->bool;
(!(k:(N)finite_image). (P:(N)finite_image->bool) (k:(N)finite_image)) =
(!(i:num).
     1 <= (i:num) /\ (i:num) <= (dimindex:(N->bool)->num) (:N)
     ==> (P:(N)finite_image->bool)
         ((finite_index:num->(N)finite_image) (i:num))) [1] by MESON_TAC [FINITE_INDEX_WORKS];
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
  ("@binding:cart.ml:120:4:CART_EQ:0", {miz|!(x:A^B) (y:A^B). (x = y <=> (forall i. 1 <= i /\ i <= dimindex (:B) ==> x$i = y$i))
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
!(i:num).
    1 <= (i:num) /\ (i:num) <= (dimindex:(B->bool)->num) (:B)
    ==> ((lambda):(num->A)->A^B) (g:num->A)$(i:num) =
        (g:num->A) (i:num) [1]
proof
  !(i:num).
      (i:num) <= (dimindex:(B->bool)->num) (:B)
      ==> 1 <= (i:num)
      ==> (g:num->A)
          (@(i':num).
               1 <= (i':num) /\
               (i':num) <= (dimindex:(B->bool)->num) (:B) /\
               (finite_index:num->(B)finite_image) (i':num) =
               (finite_index:num->(B)finite_image) (i:num)) =
          (g:num->A) (i:num) [2]
  proof
    let i be num;
    assume (i:num) <= (dimindex:(B->bool)->num) (:B) [3];
    assume 1 <= (i:num) [4];
    !(y:num).
        (\(i':num).
             1 <= (i':num) /\
             (i':num) <= (dimindex:(B->bool)->num) (:B) /\
             (finite_index:num->(B)finite_image) (i':num) =
             (finite_index:num->(B)finite_image) (i:num))
        (y:num) =
        (y:num) =
        (i:num) [5]
    proof
      let y be num;
      (1 <= (y:num) /\
       (y:num) <= (dimindex:(B->bool)->num) (:B) /\
       (finite_index:num->(B)finite_image) (y:num) =
       (finite_index:num->(B)finite_image) (i:num)) =
      (y:num) =
      (i:num) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [FINITE_INDEX_INJ; DIMINDEX_FINITE_IMAGE]),4,3;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC []),4,3,6;
    (@(i':num).
         1 <= (i':num) /\
         (i':num) <= (dimindex:(B->bool)->num) (:B) /\
         (finite_index:num->(B)finite_image) (i':num) =
         (finite_index:num->(B)finite_image) (i:num)) =
    (i:num) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC SELECT_UNIQUE),4,3,5;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (AP_TERM_TAC),4,3,7;
  !(i:num).
      1 <= (i:num) /\ (i:num) <= (dimindex:(B->bool)->num) (:B)
      ==> (g:num->A)
          (@(i':num).
               1 <= (i':num) /\
               (i':num) <= (dimindex:(B->bool)->num) (:B) /\
               (finite_index:num->(B)finite_image) (i':num) =
               (finite_index:num->(B)finite_image) (i:num)) =
          (g:num->A) (i:num) [8]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
  !(i:num).
      1 <= (i:num) /\ (i:num) <= (dimindex:(B->bool)->num) (:B)
      ==> (mk_cart:((B)finite_image->A)->A^B)
          (\(k:(B)finite_image).
               (g:num->A)
               (@(i':num).
                    1 <= (i':num) /\
                    (i':num) <= (dimindex:(B->bool)->num) (:B) /\
                    (finite_index:num->(B)finite_image) (i':num) =
                    (k:(B)finite_image)))$
          (i:num) =
          (g:num->A) (i:num) [9]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [finite_index; REWRITE_RULE [] cart_tybij]),8;
  ?(f:A^B).
      !(i:num).
          1 <= (i:num) /\ (i:num) <= (dimindex:(B->bool)->num) (:B)
          ==> (f:A^B)$(i:num) = (g:num->A) (i:num) [10]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC
  (parse_term
     "mk_cart(\\k. g(@i. 1 <= i /\\  i <= dimindex(:B) /\\\n                                (finite_index i = k))):A^B")),9;
  !(i:num).
      1 <= (i:num) /\ (i:num) <= (dimindex:(B->bool)->num) (:B)
      ==> (@(f:A^B).
               !(i':num).
                   1 <= (i':num) /\
                   (i':num) <= (dimindex:(B->bool)->num) (:B)
                   ==> (f:A^B)$(i':num) = (g:num->A) (i':num))$
          (i:num) =
          (g:num->A) (i:num) [11]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC SELECT_CONV),10;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [lambda]),11;
|miz}));;

let LAMBDA_UNIQUE = Miz3_inline.prove
 (`!f:A^B g.
        (!i. 1 <= i /\ i <= dimindex(:B) ==> (f$i = g i)) <=>
        ((lambda) g = f)`,
  ("@binding:cart.ml:143:4:LAMBDA_UNIQUE:0", {miz|!(f:A^B) (g:num->A).
    (!(i:num).
         1 <= (i:num) /\ (i:num) <= (dimindex:(B->bool)->num) (:B)
         ==> (f:A^B)$(i:num) = (g:num->A) (i:num)) =
    ((lambda):(num->A)->A^B) (g:num->A) =
    (f:A^B) [1]
proof
  !(f:A^B) (g:num->A).
      (!(i:num).
           1 <= (i:num) /\ (i:num) <= (dimindex:(B->bool)->num) (:B)
           ==> (f:A^B)$(i:num) = (g:num->A) (i:num)) =
      (!(i:num).
           1 <= (i:num) /\ (i:num) <= (dimindex:(B->bool)->num) (:B)
           ==> (g:num->A) (i:num) = (f:A^B)$(i:num)) [2] by MESON_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [CART_EQ; LAMBDA_BETA]),2;
|miz}));;

let LAMBDA_ETA = Miz3_inline.prove
 (`!g. (lambda i. g$i):A^B = g`,
  ("@binding:cart.ml:149:4:LAMBDA_ETA:0", {miz|!(g:A^B). (lambda (i:num). (g:A^B)$(i:num)) = (g:A^B) [1] by REWRITE_TAC [CART_EQ; LAMBDA_BETA];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* For some purposes we can avoid side-conditions on the index.              *)
(* ------------------------------------------------------------------------- *)

let FINITE_INDEX_INRANGE = Miz3_inline.prove
 (`!i. ?k. 1 <= k /\ k <= dimindex(:N) /\ !x:A^N. x$i = x$k`,
  ("@binding:cart.ml:157:4:FINITE_INDEX_INRANGE:0", {miz|!(i:num).
    ?(k:num).
        1 <= (k:num) /\
        (k:num) <= (dimindex:(N->bool)->num) (:N) /\
        (!(x:A^N). (x:A^N)$(i:num) = (x:A^N)$(k:num)) [1]
proof
  !(i:num).
      ?(k:num).
          1 <= (k:num) /\
          (k:num) <= (dimindex:(N->bool)->num) (:N) /\
          (!(x:A^N).
               (dest_cart:A^N->(N)finite_image->A) (x:A^N)
               ((finite_index:num->(N)finite_image) (i:num)) =
               (dest_cart:A^N->(N)finite_image->A) (x:A^N)
               ((finite_index:num->(N)finite_image) (k:num))) [2]
    by MESON_TAC [FINITE_INDEX_WORKS];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [finite_index]),2;
|miz}));;

let FINITE_INDEX_INRANGE_2 = Miz3_inline.prove
 (`!i. ?k. 1 <= k /\ k <= dimindex(:N) /\
           (!x:A^N. x$i = x$k) /\ (!y:B^N. y$i = y$k)`,
  ("@binding:cart.ml:161:4:FINITE_INDEX_INRANGE_2:0", {miz|!(i:num).
    ?(k:num).
        1 <= (k:num) /\
        (k:num) <= (dimindex:(N->bool)->num) (:N) /\
        (!(x:A^N). (x:A^N)$(i:num) = (x:A^N)$(k:num)) /\
        (!(y:B^N). (y:B^N)$(i:num) = (y:B^N)$(k:num)) [1]
proof
  !(i:num).
      ?(k:num).
          1 <= (k:num) /\
          (k:num) <= (dimindex:(N->bool)->num) (:N) /\
          (!(x:A^N).
               (dest_cart:A^N->(N)finite_image->A) (x:A^N)
               ((finite_index:num->(N)finite_image) (i:num)) =
               (dest_cart:A^N->(N)finite_image->A) (x:A^N)
               ((finite_index:num->(N)finite_image) (k:num))) /\
          (!(y:B^N).
               (dest_cart:B^N->(N)finite_image->B) (y:B^N)
               ((finite_index:num->(N)finite_image) (i:num)) =
               (dest_cart:B^N->(N)finite_image->B) (y:B^N)
               ((finite_index:num->(N)finite_image) (k:num))) [2]
    by MESON_TAC [FINITE_INDEX_WORKS];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [finite_index]),2;
|miz}));;

let CART_EQ_FULL = Miz3_inline.prove
 (`!x y:A^N. x = y <=> !i. x$i = y$i`,
  ("@binding:cart.ml:166:4:CART_EQ_FULL:0", {miz|!(x:A^N) (y:A^N).
    ((x:A^N) = (y:A^N)) = (!(i:num). (x:A^N)$(i:num) = (y:A^N)$(i:num)) [1]
proof
  let x y be A^N;
  (x:A^N) = (y:A^N) ==> (!(i:num). (x:A^N)$(i:num) = (y:A^N)$(i:num)) [2]
    by SIMP_TAC [];
  (!(i:num). (x:A^N)$(i:num) = (y:A^N)$(i:num)) ==> (x:A^N) = (y:A^N) [3]
    by SIMP_TAC [CART_EQ];
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,3;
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
(IMAGE:(num->(A,B)finite_sum)->(num->bool)->(A,B)finite_sum->bool)
(mk_finite_sum:num->(A,B)finite_sum)
(1..(dimindex:(A->bool)->num) (:A) + (dimindex:(B->bool)->num) (:B)) [1]
proof
  !(x:(A,B)finite_sum).
      ?(x':num).
          (x:(A,B)finite_sum) =
          (mk_finite_sum:num->(A,B)finite_sum) (x':num) /\
          (x':num) IN
          1..
          (dimindex:(A->bool)->num) (:A) +
          (dimindex:(B->bool)->num) (:B) [2]
    by MESON_TAC [finite_sum_tybij];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXTENSION; IN_UNIV; IN_IMAGE]),2;
|miz}));;

let DIMINDEX_HAS_SIZE_FINITE_SUM = Miz3_inline.prove
 (`(UNIV:(M,N)finite_sum->bool) HAS_SIZE (dimindex(:M) + dimindex(:N))`,
  ("@binding:cart.ml:199:4:DIMINDEX_HAS_SIZE_FINITE_SUM:0", {miz|(:(M,N)finite_sum) HAS_SIZE
(dimindex:(M->bool)->num) (:M) + (dimindex:(N->bool)->num) (:N) [1]
proof
  !(x:num) (y:num).
      (x:num) IN
      1..
      (dimindex:(M->bool)->num) (:M) + (dimindex:(N->bool)->num) (:N) /\
      (y:num) IN
      1..
      (dimindex:(M->bool)->num) (:M) + (dimindex:(N->bool)->num) (:N) /\
      (mk_finite_sum:num->(M,N)finite_sum) (x:num) =
      (mk_finite_sum:num->(M,N)finite_sum) (y:num)
      ==> (x:num) = (y:num) [2] by MESON_TAC [finite_sum_tybij];
  (!(x:num) (y:num).
       (x:num) IN
       1..
       (dimindex:(M->bool)->num) (:M) + (dimindex:(N->bool)->num) (:N) /\
       (y:num) IN
       1..
       (dimindex:(M->bool)->num) (:M) + (dimindex:(N->bool)->num) (:N) /\
       (mk_finite_sum:num->(M,N)finite_sum) (x:num) =
       (mk_finite_sum:num->(M,N)finite_sum) (y:num)
       ==> (x:num) = (y:num)) /\
  1..(dimindex:(M->bool)->num) (:M) + (dimindex:(N->bool)->num) (:N) HAS_SIZE
  (dimindex:(M->bool)->num) (:M) + (dimindex:(N->bool)->num) (:N) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [HAS_SIZE_NUMSEG_1]),2;
  (IMAGE:(num->(M,N)finite_sum)->(num->bool)->(M,N)finite_sum->bool)
  (mk_finite_sum:num->(M,N)finite_sum)
  (1..(dimindex:(M->bool)->num) (:M) + (dimindex:(N->bool)->num) (:N)) HAS_SIZE
  (dimindex:(M->bool)->num) (:M) + (dimindex:(N->bool)->num) (:N) [4]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC HAS_SIZE_IMAGE_INJ),3;
qed by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [FINITE_SUM_IMAGE]),4;
|miz}));;

let DIMINDEX_FINITE_SUM = Miz3_inline.prove
 (`dimindex(:(M,N)finite_sum) = dimindex(:M) + dimindex(:N)`,
  ("@binding:cart.ml:206:4:DIMINDEX_FINITE_SUM:0", {miz|(dimindex:((M,N)finite_sum->bool)->num) (:(M,N)finite_sum) =
(dimindex:(M->bool)->num) (:M) + (dimindex:(N->bool)->num) (:N) [1]
proof
  (if (FINITE:((M,N)finite_sum->bool)->bool) (:(M,N)finite_sum)
   then (CARD:((M,N)finite_sum->bool)->num) (:(M,N)finite_sum)
   else 1) =
  (dimindex:(M->bool)->num) (:M) + (dimindex:(N->bool)->num) (:N) [2]
    by REWRITE_TAC [REWRITE_RULE [HAS_SIZE] DIMINDEX_HAS_SIZE_FINITE_SUM];
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [dimindex]),2;
|miz}));;

let FSTCART_PASTECART = Miz3_inline.prove
 (`!x y. fstcart(pastecart (x:A^M) (y:A^N)) = x`,
  ("@binding:cart.ml:211:4:FSTCART_PASTECART:0", {miz|!(x:A^M) (y:A^N).
    (fstcart:A^(M,N)finite_sum->A^M)
    ((pastecart:A^M->A^N->A^(M,N)finite_sum) (x:A^M) (y:A^N)) =
    (x:A^M) [1] by SIMP_TAC
  [pastecart;
  fstcart;
  CART_EQ;
  LAMBDA_BETA;
  DIMINDEX_FINITE_SUM;
  ARITH_RULE (parse_term "a <= b ==> a <= b + c")];
|miz}));;

let SNDCART_PASTECART = Miz3_inline.prove
 (`!x y. sndcart(pastecart (x:A^M) (y:A^N)) = y`,
  ("@binding:cart.ml:216:4:SNDCART_PASTECART:0", {miz|!(x:A^M) (y:A^N).
    (sndcart:A^(M,N)finite_sum->A^N)
    ((pastecart:A^M->A^N->A^(M,N)finite_sum) (x:A^M) (y:A^N)) =
    (y:A^N) [1]
proof
  (((!) :(A^M->bool)->bool)
   (\(x :A^M).
    (((!) :(A^N->bool)->bool)
     (\(y :A^N).
      (((!) :(num->bool)->bool)
       (\(i :num).
        ((((==>) :bool->bool->bool)
          ((((<=) :num->num->bool) (i :num))
           ((dimindex :(N->bool)->num) (UNIV :N->bool))))
         ((((==>) :bool->bool->bool)
           ((((<=) :num->num->bool)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
            (i :num)))
          ((((=) :A->A->bool)
            (((($) :A^(M,N)finite_sum->num->A)
              (((lambda) :(num->A)->A^(M,N)finite_sum)
               (\(i' :num).
                ((((COND :bool->A->A->A)
                   ((((<=) :num->num->bool) (i' :num))
                    ((dimindex :(M->bool)->num) (UNIV :M->bool))))
                  (((($) :A^M->num->A) (x :A^M)) (i' :num)))
                 (((($) :A^N->num->A) (y :A^N))
                  ((((-) :num->num->num) (i' :num))
                   ((dimindex :(M->bool)->num) (UNIV :M->bool))))))))
             ((((+) :num->num->num) (i :num))
              ((dimindex :(M->bool)->num) (UNIV :M->bool)))))
           (((($) :A^N->num->A) (y :A^N)) (i :num))))))))))) [2]
  proof
    let x be A^M;
    let y be A^N;
    let i be num;
    assume (i:num) <= (dimindex:(N->bool)->num) (:N) [3];
    assume 1 <= (i:num) [4];
    1 <= (i:num) /\ (i:num) <= (dimindex:(N->bool)->num) (:N) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),4,3;
    1 <= (i:num) + (dimindex:(M->bool)->num) (:M) /\
    (i:num) + (dimindex:(M->bool)->num) (:M) <=
    (dimindex:(M->bool)->num) (:M) + (dimindex:(N->bool)->num) (:N) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC
  (ARITH_RULE
     (parse_term "1 <= i /\\ i <= b ==> 1 <= i + a /\\ i + a <= a + b"))),4,3,5;
    1 <= (i:num) + (dimindex:(M->bool)->num) (:M) /\
    (i:num) + (dimindex:(M->bool)->num) (:M) <=
    (dimindex:((M,N)finite_sum->bool)->num) (:(M,N)finite_sum) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [DIMINDEX_FINITE_SUM]),4,3,6;
    (if (i:num) + (dimindex:(M->bool)->num) (:M) <=
        (dimindex:(M->bool)->num) (:M)
     then (x:A^M)$((i:num) + (dimindex:(M->bool)->num) (:M))
     else (y:A^N)$
          (((i:num) + (dimindex:(M->bool)->num) (:M)) -
           (dimindex:(M->bool)->num) (:M))) =
    (y:A^N)$(i:num) [8]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [ADD_SUB; ARITH_RULE (parse_term "1 <= i ==> ~(i + a <= a)")]),4,3;
    (\(i':num).
         if (i':num) <= (dimindex:(M->bool)->num) (:M)
         then (x:A^M)$(i':num)
         else (y:A^N)$((i':num) - (dimindex:(M->bool)->num) (:M)))
    ((i:num) + (dimindex:(M->bool)->num) (:M)) =
    (y:A^N)$(i:num) [9]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC []),4,3,8;
    ((((==>) :bool->bool->bool)
    ((((=) :A->A->bool)
    (((($) :A^(M,N)finite_sum->num->A)
      (((lambda) :(num->A)->A^(M,N)finite_sum)
       (\(i' :num).
        ((((COND :bool->A->A->A)
           ((((<=) :num->num->bool) (i' :num))
            ((dimindex :(M->bool)->num) (UNIV :M->bool))))
          (((($) :A^M->num->A) (x :A^M)) (i' :num)))
         (((($) :A^N->num->A) (y :A^N))
          ((((-) :num->num->num) (i' :num))
           ((dimindex :(M->bool)->num) (UNIV :M->bool))))))))
     ((((+) :num->num->num) (i :num))
      ((dimindex :(M->bool)->num) (UNIV :M->bool)))))
    ((\(i' :num).
     ((((COND :bool->A->A->A)
        ((((<=) :num->num->bool) (i' :num))
         ((dimindex :(M->bool)->num) (UNIV :M->bool))))
       (((($) :A^M->num->A) (x :A^M)) (i' :num)))
      (((($) :A^N->num->A) (y :A^N))
       ((((-) :num->num->num) (i' :num))
        ((dimindex :(M->bool)->num) (UNIV :M->bool))))))
    ((((+) :num->num->num) (i :num))
     ((dimindex :(M->bool)->num) (UNIV :M->bool))))))
    ((((=) :A->A->bool)
    (((($) :A^(M,N)finite_sum->num->A)
     (((lambda) :(num->A)->A^(M,N)finite_sum)
      (\(i' :num).
       ((((COND :bool->A->A->A)
          ((((<=) :num->num->bool) (i' :num))
           ((dimindex :(M->bool)->num) (UNIV :M->bool))))
         (((($) :A^M->num->A) (x :A^M)) (i' :num)))
        (((($) :A^N->num->A) (y :A^N))
         ((((-) :num->num->num) (i' :num))
          ((dimindex :(M->bool)->num) (UNIV :M->bool))))))))
    ((((+) :num->num->num) (i :num))
     ((dimindex :(M->bool)->num) (UNIV :M->bool)))))
    (((($) :A^N->num->A) (y :A^N)) (i :num)))) [10]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN SUBST1_TAC),4,3,9;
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
            (\(i' :num).
             ((((COND :bool->A->A->A)
                ((((<=) :num->num->bool) (i' :num))
                 ((dimindex :(M->bool)->num) (UNIV :M->bool))))
               (((($) :A^M->num->A) (x :A^M)) (i' :num)))
              (((($) :A^N->num->A) (y :A^N))
               ((((-) :num->num->num) (i' :num))
                ((dimindex :(M->bool)->num) (UNIV :M->bool))))))))
          ((((+) :num->num->num) (i :num))
           ((dimindex :(M->bool)->num) (UNIV :M->bool)))))
        ((\(i' :num).
          ((((COND :bool->A->A->A)
             ((((<=) :num->num->bool) (i' :num))
              ((dimindex :(M->bool)->num) (UNIV :M->bool))))
            (((($) :A^M->num->A) (x :A^M)) (i' :num)))
           (((($) :A^N->num->A) (y :A^N))
            ((((-) :num->num->num) (i' :num))
             ((dimindex :(M->bool)->num) (UNIV :M->bool))))))
         ((((+) :num->num->num) (i :num))
          ((dimindex :(M->bool)->num) (UNIV :M->bool)))))))
     ((((=) :A->A->bool)
       (((($) :A^(M,N)finite_sum->num->A)
         (((lambda) :(num->A)->A^(M,N)finite_sum)
          (\(i' :num).
           ((((COND :bool->A->A->A)
              ((((<=) :num->num->bool) (i' :num))
               ((dimindex :(M->bool)->num) (UNIV :M->bool))))
             (((($) :A^M->num->A) (x :A^M)) (i' :num)))
            (((($) :A^N->num->A) (y :A^N))
             ((((-) :num->num->num) (i' :num))
              ((dimindex :(M->bool)->num) (UNIV :M->bool))))))))
        ((((+) :num->num->num) (i :num))
         ((dimindex :(M->bool)->num) (UNIV :M->bool)))))
      (((($) :A^N->num->A) (y :A^N)) (i :num)))) [11]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (ANTS_TAC),4,3,7,10;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (W (fun (_, w) -> MP_TAC (PART_MATCH ((o) lhs rand) LAMBDA_BETA (lhand w)))),4,3,11;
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
              (\(i' :num).
               ((((COND :bool->A->A->A)
                  ((((<=) :num->num->bool) (i' :num))
                   ((dimindex :(M->bool)->num) (UNIV :M->bool))))
                 (((($) :A^M->num->A) (x :A^M)) (i' :num)))
                (((($) :A^N->num->A) (y :A^N))
                 ((((-) :num->num->num) (i' :num))
                  ((dimindex :(M->bool)->num) (UNIV :M->bool))))))))
            ((((+) :num->num->num) (i :num))
             ((dimindex :(M->bool)->num) (UNIV :M->bool)))))
          (((($) :A^N->num->A) (y :A^N)) (i :num)))))))))) [12]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [pastecart; sndcart; CART_EQ; LAMBDA_BETA]),12;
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
    now [first]
      assume i <= dimindex (:M) [hyp];
      thus 1 <= i /\ i <= dimindex (:(M,N)finite_sum) ==> z$i = z$i by ASM_REWRITE_TAC [], hyp;
    end;
    now [second]
      assume ~(i <= dimindex (:M)) [hyp2];
      thus ((((==>) :bool->bool->bool)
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
        (((($) :A^(M,N)finite_sum->num->A) (z :A^(M,N)finite_sum)) (i :num)))) by ASM_SIMP_TAC
        [DIMINDEX_FINITE_SUM;
        LAMBDA_BETA;
        ARITH_RULE (parse_term "i <= a + b ==> i - a <= b");
        ARITH_RULE (parse_term "~(i <= a) ==> 1 <= i - a");
        ARITH_RULE (parse_term "~(i <= a) ==> ((i - a) + a = i)")], hyp2;
    end;
  qed by COND_CASES_TAC, first, second;
qed by SIMP_TAC [pastecart; fstcart; sndcart; CART_EQ; LAMBDA_BETA], sufficient;
|miz}));;

let PASTECART_EQ = Miz3_inline.prove
 (`!x y:A^(M,N)finite_sum.
        x = y <=> fstcart x = fstcart y /\ sndcart x = sndcart y`,
  ("@binding:cart.ml:236:4:PASTECART_EQ:0", {miz|!(x:A^(M,N)finite_sum) (y:A^(M,N)finite_sum).
    ((x:A^(M,N)finite_sum) = (y:A^(M,N)finite_sum)) =
    ((fstcart:A^(M,N)finite_sum->A^M) (x:A^(M,N)finite_sum) =
     (fstcart:A^(M,N)finite_sum->A^M) (y:A^(M,N)finite_sum) /\
     (sndcart:A^(M,N)finite_sum->A^N) (x:A^(M,N)finite_sum) =
     (sndcart:A^(M,N)finite_sum->A^N) (y:A^(M,N)finite_sum)) [1] by MESON_TAC [PASTECART_FST_SND];
|miz}));;

let FORALL_PASTECART = Miz3_inline.prove
 (`(!p:A^(M,N)finite_sum. P p) <=> !x y. P (pastecart x y)`,
  ("@binding:cart.ml:241:4:FORALL_PASTECART:0", {miz|parameter P be A^(M,N)finite_sum->bool;
(!(p:A^(M,N)finite_sum).
     (P:A^(M,N)finite_sum->bool) (p:A^(M,N)finite_sum)) =
(!(x:A^M) (y:A^N).
     (P:A^(M,N)finite_sum->bool)
     ((pastecart:A^M->A^N->A^(M,N)finite_sum) (x:A^M) (y:A^N))) [1] by MESON_TAC [PASTECART_FST_SND; FSTCART_PASTECART; SNDCART_PASTECART];
|miz}));;

let EXISTS_PASTECART = Miz3_inline.prove
 (`(?p:A^(M,N)finite_sum. P p) <=> ?x y. P (pastecart x y)`,
  ("@binding:cart.ml:245:4:EXISTS_PASTECART:0", {miz|parameter P be A^(M,N)finite_sum->bool;
(?(p:A^(M,N)finite_sum).
     (P:A^(M,N)finite_sum->bool) (p:A^(M,N)finite_sum)) =
(?(x:A^M) (y:A^N).
     (P:A^(M,N)finite_sum->bool)
     ((pastecart:A^M->A^N->A^(M,N)finite_sum) (x:A^M) (y:A^N))) [1] by MESON_TAC [PASTECART_FST_SND; FSTCART_PASTECART; SNDCART_PASTECART];
|miz}));;

let PASTECART_INJ = Miz3_inline.prove
 (`!x:A^M y:A^N w z. pastecart x y = pastecart w z <=> x = w /\ y = z`,
  ("@binding:cart.ml:249:4:PASTECART_INJ:0", {miz|!(x:A^M) (y:A^N) (w:A^M) (z:A^N).
    ((pastecart:A^M->A^N->A^(M,N)finite_sum) (x:A^M) (y:A^N) =
     (pastecart:A^M->A^N->A^(M,N)finite_sum) (w:A^M) (z:A^N)) =
    ((x:A^M) = (w:A^M) /\ (y:A^N) = (z:A^N)) [1] by REWRITE_TAC [PASTECART_EQ; FSTCART_PASTECART; SNDCART_PASTECART];
|miz}));;

let FSTCART_COMPONENT = Miz3_inline.prove
 (`!x:A^(M,N)finite_sum i. 1 <= i /\ i <= dimindex(:M)
                           ==> fstcart x$i = x$i`,
  ("@binding:cart.ml:253:4:FSTCART_COMPONENT:0", {miz|!(x:A^(M,N)finite_sum) (i:num).
    1 <= (i:num) /\ (i:num) <= (dimindex:(M->bool)->num) (:M)
    ==> (fstcart:A^(M,N)finite_sum->A^M) (x:A^(M,N)finite_sum)$(i:num) =
        (x:A^(M,N)finite_sum)$(i:num) [1] by SIMP_TAC [fstcart; LAMBDA_BETA];
|miz}));;

let SNDCART_COMPONENT = Miz3_inline.prove
 (`!x:A^(M,N)finite_sum i. 1 <= i /\ i <= dimindex(:N)
                           ==> sndcart x$i = x$(i + dimindex(:M))`,
  ("@binding:cart.ml:258:4:SNDCART_COMPONENT:0", {miz|!(x:A^(M,N)finite_sum) (i:num).
    1 <= (i:num) /\ (i:num) <= (dimindex:(N->bool)->num) (:N)
    ==> (sndcart:A^(M,N)finite_sum->A^N) (x:A^(M,N)finite_sum)$(i:num) =
        (x:A^(M,N)finite_sum)$
        ((i:num) + (dimindex:(M->bool)->num) (:M)) [1] by SIMP_TAC [sndcart; LAMBDA_BETA];
|miz}));;

let PASTECART_COMPONENT = Miz3_inline.prove
 (`(!u:A^M v:A^N i. 1 <= i /\ i <= dimindex(:M) ==> pastecart u v$i = u$i) /\
   (!u:A^M v:A^N i. dimindex(:M) + 1 <= i /\ i <= dimindex(:M) + dimindex(:N)
                    ==> pastecart u v$i = v$(i - dimindex(:M)))`,
  ("@binding:cart.ml:263:4:PASTECART_COMPONENT:0", {miz|(!(u:A^M) (v:A^N) (i:num).
     1 <= (i:num) /\ (i:num) <= (dimindex:(M->bool)->num) (:M)
     ==> (pastecart:A^M->A^N->A^(M,N)finite_sum) (u:A^M) (v:A^N)$
         (i:num) =
         (u:A^M)$(i:num)) /\
(!(u:A^M) (v:A^N) (i:num).
     (dimindex:(M->bool)->num) (:M) + 1 <= (i:num) /\
     (i:num) <=
     (dimindex:(M->bool)->num) (:M) + (dimindex:(N->bool)->num) (:N)
     ==> (pastecart:A^M->A^N->A^(M,N)finite_sum) (u:A^M) (v:A^N)$
         (i:num) =
         (v:A^N)$((i:num) - (dimindex:(M->bool)->num) (:M))) [1]
proof
  (((!) :(A^N->bool)->bool)
   (\(v :A^N).
    (((!) :(A^M->bool)->bool)
     (\(u :A^M).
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
              (\(i' :num).
               ((((COND :bool->A->A->A)
                  ((((<=) :num->num->bool) (i' :num))
                   ((dimindex :(M->bool)->num) (UNIV :M->bool))))
                 (((($) :A^M->num->A) (u :A^M)) (i' :num)))
                (((($) :A^N->num->A) (v :A^N))
                 ((((-) :num->num->num) (i' :num))
                  ((dimindex :(M->bool)->num) (UNIV :M->bool))))))))
            (i :num))) (((($) :A^M->num->A) (u :A^M)) (i :num)))))))))) [2]
  proof
    let v be A^N;
    let u be A^M;
    let i be num;
    ((((==>) :bool->bool->bool)
    ((((<=) :num->num->bool) (i :num))
    ((dimindex :(M->bool)->num) (UNIV :M->bool))))
    ((((==>) :bool->bool->bool)
    ((((<=) :num->num->bool)
     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))) (i :num)))
    ((((=) :A->A->bool)
    (((($) :A^(M,N)finite_sum->num->A)
      (((lambda) :(num->A)->A^(M,N)finite_sum)
       (\(i' :num).
        ((((COND :bool->A->A->A)
           ((((<=) :num->num->bool) (i' :num))
            ((dimindex :(M->bool)->num) (UNIV :M->bool))))
          (((($) :A^M->num->A) (u :A^M)) (i' :num)))
         (((($) :A^N->num->A) (v :A^N))
          ((((-) :num->num->num) (i' :num))
           ((dimindex :(M->bool)->num) (UNIV :M->bool)))))))) (i :num)))
    (((($) :A^M->num->A) (u :A^M)) (i :num))))) [3]
    proof
      assume (i:num) <= (dimindex:(M->bool)->num) (:M) [4];
      assume 1 <= (i:num) [5];
      (i:num) <=
      (dimindex:(M->bool)->num) (:M) + (dimindex:(N->bool)->num) (:N) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_ARITH_TAC),5,4;
      (i:num) <=
      (dimindex:((M,N)finite_sum->bool)->num) (:(M,N)finite_sum) [7]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [DIMINDEX_FINITE_SUM]),5,4,6;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (SUBGOAL_THEN (parse_term "i <= dimindex(:(M,N)finite_sum)")
  (fun th -> ASM_SIMP_TAC [LAMBDA_BETA; th])),5,4,7;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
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
              (\(i' :num).
               ((((COND :bool->A->A->A)
                  ((((<=) :num->num->bool) (i' :num))
                   ((dimindex :(M->bool)->num) (UNIV :M->bool))))
                 (((($) :A^M->num->A) (u :A^M)) (i' :num)))
                (((($) :A^N->num->A) (v :A^N))
                 ((((-) :num->num->num) (i' :num))
                  ((dimindex :(M->bool)->num) (UNIV :M->bool))))))))
            (i :num))) (((($) :A^M->num->A) (u :A^M)) (i :num)))))))))) [8]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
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
              (\(i' :num).
               ((((COND :bool->A->A->A)
                  ((((<=) :num->num->bool) (i' :num))
                   ((dimindex :(M->bool)->num) (UNIV :M->bool))))
                 (((($) :A^M->num->A) (u :A^M)) (i' :num)))
                (((($) :A^N->num->A) (v :A^N))
                 ((((-) :num->num->num) (i' :num))
                  ((dimindex :(M->bool)->num) (UNIV :M->bool))))))))
            (i :num)))
          (((($) :A^N->num->A) (v :A^N))
           ((((-) :num->num->num) (i :num))
            ((dimindex :(M->bool)->num) (UNIV :M->bool)))))))))))) [9]
  proof
    let u be A^M;
    let v be A^N;
    let i be num;
    ((((==>) :bool->bool->bool)
    ((((<=) :num->num->bool) (i :num))
     ((((+) :num->num->num)
       ((dimindex :(M->bool)->num) (UNIV :M->bool)))
      ((dimindex :(N->bool)->num) (UNIV :N->bool)))))
    ((((==>) :bool->bool->bool)
     ((((<=) :num->num->bool)
       ((((+) :num->num->num)
         ((dimindex :(M->bool)->num) (UNIV :M->bool)))
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))) (i :num)))
    ((((=) :A->A->bool)
      (((($) :A^(M,N)finite_sum->num->A)
        (((lambda) :(num->A)->A^(M,N)finite_sum)
         (\(i' :num).
          ((((COND :bool->A->A->A)
             ((((<=) :num->num->bool) (i' :num))
              ((dimindex :(M->bool)->num) (UNIV :M->bool))))
            (((($) :A^M->num->A) (u :A^M)) (i' :num)))
           (((($) :A^N->num->A) (v :A^N))
            ((((-) :num->num->num) (i' :num))
             ((dimindex :(M->bool)->num) (UNIV :M->bool))))))))
       (i :num)))
     (((($) :A^N->num->A) (v :A^N))
      ((((-) :num->num->num) (i :num))
       ((dimindex :(M->bool)->num) (UNIV :M->bool))))))) [10]
    proof
      assume (i:num) <=
             (dimindex:(M->bool)->num) (:M) +
             (dimindex:(N->bool)->num) (:N) [11];
      assume (dimindex:(M->bool)->num) (:M) + 1 <= (i:num) [12];
      (i:num) <= (dimindex:(M->bool)->num) (:M)
      ==> (u:A^M)$(i:num) =
          (v:A^N)$((i:num) - (dimindex:(M->bool)->num) (:M)) [13]
      proof
        assume (i:num) <= (dimindex:(M->bool)->num) (:M) [14];
        (u:A^M)$(i:num) =
        (v:A^N)$((i:num) - (dimindex:(M->bool)->num) (:M)) [15]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_ARITH_TAC),12,11,14;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC []),12,11,14,15;
      ~((i:num) <= (dimindex:(M->bool)->num) (:M))
      ==> (v:A^N)$((i:num) - (dimindex:(M->bool)->num) (:M)) =
          (v:A^N)$((i:num) - (dimindex:(M->bool)->num) (:M)) [16]
      proof
        assume ~((i:num) <= (dimindex:(M->bool)->num) (:M)) [17];
      qed by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC []),12,11,17;
      (if (i:num) <= (dimindex:(M->bool)->num) (:M)
       then (u:A^M)$(i:num)
       else (v:A^N)$((i:num) - (dimindex:(M->bool)->num) (:M))) =
      (v:A^N)$((i:num) - (dimindex:(M->bool)->num) (:M)) [18]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),12,11,13,16;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC
  [LAMBDA_BETA;
  DIMINDEX_FINITE_SUM;
  ARITH_RULE (parse_term "dimindex(:M) + 1 <= i ==> 1 <= i")]),12,11,18;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),10;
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
                (\(i' :num).
                 ((((COND :bool->A->A->A)
                    ((((<=) :num->num->bool) (i' :num))
                     ((dimindex :(M->bool)->num) (UNIV :M->bool))))
                   (((($) :A^M->num->A) (u :A^M)) (i' :num)))
                  (((($) :A^N->num->A) (v :A^N))
                   ((((-) :num->num->num) (i' :num))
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
               (\(i' :num).
                ((((COND :bool->A->A->A)
                   ((((<=) :num->num->bool) (i' :num))
                    ((dimindex :(M->bool)->num) (UNIV :M->bool))))
                  (((($) :A^M->num->A) (u :A^M)) (i' :num)))
                 (((($) :A^N->num->A) (v :A^N))
                  ((((-) :num->num->num) (i' :num))
                   ((dimindex :(M->bool)->num) (UNIV :M->bool))))))))
             (i :num)))
           (((($) :A^N->num->A) (v :A^N))
            ((((-) :num->num->num) (i :num))
             ((dimindex :(M->bool)->num) (UNIV :M->bool))))))))))))) [19]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),8,9;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [pastecart]),19;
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
(IMAGE:(num->(A,B)finite_diff)->(num->bool)->(A,B)finite_diff->bool)
(mk_finite_diff:num->(A,B)finite_diff)
(1..
 (if (dimindex:(B->bool)->num) (:B) < (dimindex:(A->bool)->num) (:A)
  then (dimindex:(A->bool)->num) (:A) - (dimindex:(B->bool)->num) (:B)
  else 1)) [1]
proof
  !(x:(A,B)finite_diff).
      ?(x':num).
          (x:(A,B)finite_diff) =
          (mk_finite_diff:num->(A,B)finite_diff) (x':num) /\
          (x':num) IN
          1..
          (if (dimindex:(B->bool)->num) (:B) <
              (dimindex:(A->bool)->num) (:A)
           then (dimindex:(A->bool)->num) (:A) -
                (dimindex:(B->bool)->num) (:B)
           else 1) [2] by MESON_TAC [finite_diff_tybij];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXTENSION; IN_UNIV; IN_IMAGE]),2;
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
  ("@binding:cart.ml:302:4:DIMINDEX_FINITE_DIFF:0", {miz|(dimindex:((M,N)finite_diff->bool)->num) (:(M,N)finite_diff) =
(if (dimindex:(N->bool)->num) (:N) < (dimindex:(M->bool)->num) (:M)
 then (dimindex:(M->bool)->num) (:M) - (dimindex:(N->bool)->num) (:N)
 else 1) [1]
proof
  (if (FINITE:((M,N)finite_diff->bool)->bool) (:(M,N)finite_diff)
   then (CARD:((M,N)finite_diff->bool)->num) (:(M,N)finite_diff)
   else 1) =
  (if (dimindex:(N->bool)->num) (:N) < (dimindex:(M->bool)->num) (:M)
   then (dimindex:(M->bool)->num) (:M) - (dimindex:(N->bool)->num) (:N)
   else 1) [2]
    by REWRITE_TAC [REWRITE_RULE [HAS_SIZE] DIMINDEX_HAS_SIZE_FINITE_DIFF];
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [dimindex]),2;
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
(IMAGE:(num->(A,B)finite_prod)->(num->bool)->(A,B)finite_prod->bool)
(mk_finite_prod:num->(A,B)finite_prod)
(1..(dimindex:(A->bool)->num) (:A) * (dimindex:(B->bool)->num) (:B)) [1]
proof
  !(x:(A,B)finite_prod).
      ?(x':num).
          (x:(A,B)finite_prod) =
          (mk_finite_prod:num->(A,B)finite_prod) (x':num) /\
          (x':num) IN
          1..
          (dimindex:(A->bool)->num) (:A) *
          (dimindex:(B->bool)->num) (:B) [2]
    by MESON_TAC [finite_prod_tybij];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXTENSION; IN_UNIV; IN_IMAGE]),2;
|miz}));;

let DIMINDEX_HAS_SIZE_FINITE_PROD = Miz3_inline.prove
 (`(UNIV:(M,N)finite_prod->bool) HAS_SIZE (dimindex(:M) * dimindex(:N))`,
  ("@binding:cart.ml:325:4:DIMINDEX_HAS_SIZE_FINITE_PROD:0", {miz|(:(M,N)finite_prod) HAS_SIZE
(dimindex:(M->bool)->num) (:M) * (dimindex:(N->bool)->num) (:N) [1]
proof
  !(x:num) (y:num).
      (x:num) IN
      1..
      (dimindex:(M->bool)->num) (:M) * (dimindex:(N->bool)->num) (:N) /\
      (y:num) IN
      1..
      (dimindex:(M->bool)->num) (:M) * (dimindex:(N->bool)->num) (:N) /\
      (mk_finite_prod:num->(M,N)finite_prod) (x:num) =
      (mk_finite_prod:num->(M,N)finite_prod) (y:num)
      ==> (x:num) = (y:num) [2] by MESON_TAC [finite_prod_tybij];
  (!(x:num) (y:num).
       (x:num) IN
       1..
       (dimindex:(M->bool)->num) (:M) * (dimindex:(N->bool)->num) (:N) /\
       (y:num) IN
       1..
       (dimindex:(M->bool)->num) (:M) * (dimindex:(N->bool)->num) (:N) /\
       (mk_finite_prod:num->(M,N)finite_prod) (x:num) =
       (mk_finite_prod:num->(M,N)finite_prod) (y:num)
       ==> (x:num) = (y:num)) /\
  1..(dimindex:(M->bool)->num) (:M) * (dimindex:(N->bool)->num) (:N) HAS_SIZE
  (dimindex:(M->bool)->num) (:M) * (dimindex:(N->bool)->num) (:N) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [HAS_SIZE_NUMSEG_1]),2;
  (IMAGE:(num->(M,N)finite_prod)->(num->bool)->(M,N)finite_prod->bool)
  (mk_finite_prod:num->(M,N)finite_prod)
  (1..(dimindex:(M->bool)->num) (:M) * (dimindex:(N->bool)->num) (:N)) HAS_SIZE
  (dimindex:(M->bool)->num) (:M) * (dimindex:(N->bool)->num) (:N) [4]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC HAS_SIZE_IMAGE_INJ),3;
qed by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [FINITE_PROD_IMAGE]),4;
|miz}));;

let DIMINDEX_FINITE_PROD = Miz3_inline.prove
 (`dimindex(:(M,N)finite_prod) = dimindex(:M) * dimindex(:N)`,
  ("@binding:cart.ml:332:4:DIMINDEX_FINITE_PROD:0", {miz|(dimindex:((M,N)finite_prod->bool)->num) (:(M,N)finite_prod) =
(dimindex:(M->bool)->num) (:M) * (dimindex:(N->bool)->num) (:N) [1]
proof
  (if (FINITE:((M,N)finite_prod->bool)->bool) (:(M,N)finite_prod)
   then (CARD:((M,N)finite_prod->bool)->num) (:(M,N)finite_prod)
   else 1) =
  (dimindex:(M->bool)->num) (:M) * (dimindex:(N->bool)->num) (:N) [2]
    by REWRITE_TAC [REWRITE_RULE [HAS_SIZE] DIMINDEX_HAS_SIZE_FINITE_PROD];
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [dimindex]),2;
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
    by REWRITE_TAC [DIMINDEX_FINITE_SUM; GSYM MULT_2];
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
    by REWRITE_TAC [DIMINDEX_FINITE_SUM; DIMINDEX_1; GSYM MULT_2];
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
  ("@binding:cart.ml:373:4:DIMINDEX_TYBIT0:0", {miz|(dimindex:((A)tybit0->bool)->num) (:(A)tybit0) =
2 * (dimindex:(A->bool)->num) (:A) [1]
proof
  (:(A)tybit0) HAS_SIZE 2 * (dimindex:(A->bool)->num) (:A) [2]
    by MATCH_ACCEPT_TAC HAS_SIZE_TYBIT0;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC DIMINDEX_UNIQUE),2;
|miz}));;

let DIMINDEX_TYBIT1 = Miz3_inline.prove
 (`dimindex(:(A)tybit1) = 2 * dimindex(:A) + 1`,
  ("@binding:cart.ml:377:4:DIMINDEX_TYBIT1:0", {miz|(dimindex:((A)tybit1->bool)->num) (:(A)tybit1) =
2 * (dimindex:(A->bool)->num) (:A) + 1 [1]
proof
  (:(A)tybit1) HAS_SIZE 2 * (dimindex:(A->bool)->num) (:A) + 1 [2]
    by MATCH_ACCEPT_TAC HAS_SIZE_TYBIT1;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC DIMINDEX_UNIQUE),2;
|miz}));;

let DIMINDEX_CLAUSES = Miz3_inline.prove
 (`dimindex(:1) = 1 /\
   dimindex(:(A)tybit0) = 2 * dimindex(:A) /\
   dimindex(:(A)tybit1) = 2 * dimindex(:A) + 1`,
 ("@binding:cart.ml:381:4:DIMINDEX_CLAUSES:0", {miz|(dimindex:(1->bool)->num) (:1) = 1 /\
(dimindex:((A)tybit0->bool)->num) (:(A)tybit0) =
2 * (dimindex:(A->bool)->num) (:A) /\
(dimindex:((A)tybit1->bool)->num) (:(A)tybit1) =
2 * (dimindex:(A->bool)->num) (:A) + 1 [1]
proof
  (:(A)tybit0) HAS_SIZE 2 * (dimindex:(A->bool)->num) (:A) [2]
    by REWRITE_TAC [HAS_SIZE_TYBIT0; HAS_SIZE_TYBIT1];
  (dimindex:((A)tybit0->bool)->num) (:(A)tybit0) =
  2 * (dimindex:(A->bool)->num) (:A) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC DIMINDEX_UNIQUE),2;
  (:(A)tybit1) HAS_SIZE 2 * (dimindex:(A->bool)->num) (:A) + 1 [4]
    by REWRITE_TAC [HAS_SIZE_TYBIT0; HAS_SIZE_TYBIT1];
  (dimindex:((A)tybit1->bool)->num) (:(A)tybit1) =
  2 * (dimindex:(A->bool)->num) (:A) + 1 [5]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC DIMINDEX_UNIQUE),4;
  (dimindex:((A)tybit0->bool)->num) (:(A)tybit0) =
  2 * (dimindex:(A->bool)->num) (:A) /\
  (dimindex:((A)tybit1->bool)->num) (:(A)tybit1) =
  2 * (dimindex:(A->bool)->num) (:A) + 1 [6]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [DIMINDEX_1]),6;
|miz}));;

let FINITE_1 = Miz3_inline.prove
 (`FINITE (:1)`,
  ("@binding:cart.ml:389:4:FINITE_1:0", {miz|(FINITE:(1->bool)->bool) (:1) [1] by MESON_TAC [HAS_SIZE_1; HAS_SIZE];
|miz}));;

let FINITE_TYBIT0 = Miz3_inline.prove
 (`FINITE (:A tybit0)`,
  ("@binding:cart.ml:393:4:FINITE_TYBIT0:0", {miz|(FINITE:((A)tybit0->bool)->bool) (:(A)tybit0) [1] by MESON_TAC [HAS_SIZE_TYBIT0; HAS_SIZE];
|miz}));;

let FINITE_TYBIT1 = Miz3_inline.prove
 (`FINITE (:A tybit1)`,
  ("@binding:cart.ml:397:4:FINITE_TYBIT1:0", {miz|(FINITE:((A)tybit1->bool)->bool) (:(A)tybit1) [1] by MESON_TAC [HAS_SIZE_TYBIT1; HAS_SIZE];
|miz}));;

let FINITE_CLAUSES = Miz3_inline.prove
 (`FINITE(:1) /\ FINITE(:A tybit0) /\ FINITE(:A tybit1)`,
  ("@binding:cart.ml:401:4:FINITE_CLAUSES:0", {miz|(FINITE:(1->bool)->bool) (:1) /\
(FINITE:((A)tybit0->bool)->bool) (:(A)tybit0) /\
(FINITE:((A)tybit1->bool)->bool) (:(A)tybit1) [1] by REWRITE_TAC [FINITE_1; FINITE_TYBIT0; FINITE_TYBIT1];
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
((:A) HAS_SIZE (n:num)) =
((FINITE:(A->bool)->bool) (:A) /\
 (dimindex:(A->bool)->num) (:A) = (n:num)) [1] by MESON_TAC [UNIV_HAS_SIZE_DIMINDEX; HAS_SIZE];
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
  ("@binding:cart.ml:463:4:DIMINDEX_2:0", {miz|(dimindex:(2->bool)->num) (:2) = 2 [1]
proof
  2 = 2 [2] by REFL_TAC;
qed by MIZ3_HOL_BRANCHES [] 1 (DIMINDEX_TAC),2;
|miz}));;

let DIMINDEX_3 = Miz3_inline.prove
 (`dimindex (:3) = 3`,
  ("@binding:cart.ml:467:4:DIMINDEX_3:0", {miz|(dimindex:(3->bool)->num) (:3) = 3 [1]
proof
  3 = 3 [2] by REFL_TAC;
qed by MIZ3_HOL_BRANCHES [] 1 (DIMINDEX_TAC),2;
|miz}));;

let DIMINDEX_4 = Miz3_inline.prove
 (`dimindex (:4) = 4`,
  ("@binding:cart.ml:471:4:DIMINDEX_4:0", {miz|(dimindex:(4->bool)->num) (:4) = 4 [1]
proof
  4 = 4 [2] by REFL_TAC;
qed by MIZ3_HOL_BRANCHES [] 1 (DIMINDEX_TAC),2;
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
  ("@binding:cart.ml:483:4:FINITE_CART:0", {miz|!(P:num->A->bool).
    (!(i:num).
         1 <= (i:num) /\ (i:num) <= (dimindex:(N->bool)->num) (:N)
         ==> (FINITE:(A->bool)->bool)
             {(x:A) | (P:num->A->bool) (i:num) (x:A)})
    ==> (FINITE:(A^N->bool)->bool)
        {(v:A^N) | !(i:num).
                       1 <= (i:num) /\
                       (i:num) <= (dimindex:(N->bool)->num) (:N)
                       ==> (P:num->A->bool) (i:num) ((v:A^N)$(i:num))} [1]
proof
  let P be num->A->bool;
  assume !(i:num).
             1 <= (i:num) /\ (i:num) <= (dimindex:(N->bool)->num) (:N)
             ==> (FINITE:(A->bool)->bool)
                 {(x:A) | (P:num->A->bool) (i:num) (x:A)} [2];
  {(v:A^N) | !(i:num).
                 1 <= (i:num) /\
                 (i:num) <= (dimindex:(N->bool)->num) (:N)
                 ==> (v:A^N)$(i:num) = (@(x:A). (F:bool))} =
  {(lambda (i:num). @(x:A). (F:bool))} [3]
    by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [EXTENSION; IN_SING; IN_ELIM_THM; CART_EQ; LAMBDA_BETA]),2;
  0 <= (dimindex:(N->bool)->num) (:N)
  ==> (FINITE:(A^N->bool)->bool)
      {(v:A^N) | !(i:num).
                     1 <= (i:num) /\
                     (i:num) <= (dimindex:(N->bool)->num) (:N)
                     ==> (v:A^N)$(i:num) = (@(x:A). (F:bool))} [4] by MIZ3_HOL_BRANCHES [""] 1 (SUBGOAL_THEN
  (parse_term
     "{v | !i. 1 <= i /\\ i <= dimindex (:N) ==> v$i = (@x. F)} =\n      {(lambda i. @x. F):A^N}")
  (fun th -> SIMP_TAC [FINITE_RULES; th])),2,3;
  0 <= (dimindex:(N->bool)->num) (:N)
  ==> (FINITE:(A^N->bool)->bool)
      {(v:A^N) | !(i:num).
                     1 <= (i:num) /\
                     (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                     0 < (i:num)
                     ==> (v:A^N)$(i:num) = (@(x:A). (F:bool))} [5]
    by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC
  [ARITH_RULE
     (parse_term "1 <= i /\\ i <= n /\\ 0 < i <=> 1 <= i /\\ i <= n")]),2,4;
  0 <= (dimindex:(N->bool)->num) (:N)
  ==> (FINITE:(A^N->bool)->bool)
      {(v:A^N) | (!(i:num).
                      1 <= (i:num) /\
                      (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                      (i:num) <= 0
                      ==> (P:num->A->bool) (i:num) ((v:A^N)$(i:num))) /\
                 (!(i:num).
                      1 <= (i:num) /\
                      (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                      0 < (i:num)
                      ==> (v:A^N)$(i:num) = (@(x:A). (F:bool)))} [6]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "1 <= i /\\ i <= n /\\ i <= 0 <=> F")]),2,5;
  !(n:num).
      ((n:num) <= (dimindex:(N->bool)->num) (:N)
       ==> (FINITE:(A^N->bool)->bool)
           {(v:A^N) | (!(i:num).
                           1 <= (i:num) /\
                           (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                           (i:num) <= (n:num)
                           ==> (P:num->A->bool) (i:num)
                               ((v:A^N)$(i:num))) /\
                      (!(i:num).
                           1 <= (i:num) /\
                           (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                           (n:num) < (i:num)
                           ==> (v:A^N)$(i:num) = (@(x:A). (F:bool)))})
      ==> (SUC:num->num) (n:num) <= (dimindex:(N->bool)->num) (:N)
      ==> (FINITE:(A^N->bool)->bool)
          {(v:A^N) | (!(i:num).
                          1 <= (i:num) /\
                          (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                          (i:num) <= (SUC:num->num) (n:num)
                          ==> (P:num->A->bool) (i:num)
                              ((v:A^N)$(i:num))) /\
                     (!(i:num).
                          1 <= (i:num) /\
                          (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                          (SUC:num->num) (n:num) < (i:num)
                          ==> (v:A^N)$(i:num) = (@(x:A). (F:bool)))} [7]
  proof
    let n be num;
    assume (n:num) <= (dimindex:(N->bool)->num) (:N)
           ==> (FINITE:(A^N->bool)->bool)
               {(v:A^N) | (!(i:num).
                               1 <= (i:num) /\
                               (i:num) <=
                               (dimindex:(N->bool)->num) (:N) /\
                               (i:num) <= (n:num)
                               ==> (P:num->A->bool) (i:num)
                                   ((v:A^N)$(i:num))) /\
                          (!(i:num).
                               1 <= (i:num) /\
                               (i:num) <=
                               (dimindex:(N->bool)->num) (:N) /\
                               (n:num) < (i:num)
                               ==> (v:A^N)$(i:num) = (@(x:A). (F:bool)))} [8];
    assume (SUC:num->num) (n:num) <= (dimindex:(N->bool)->num) (:N) [9];
    (FINITE:(A#A^N->bool)->bool)
    {(x:A),(v:A^N) | (x:A) IN
                     {(x':A) | (P:num->A->bool)
                               ((SUC:num->num) (n:num))
                               (x':A)} /\
                     (v:A^N) IN
                     {(v':A^N) | (!(i:num).
                                      1 <= (i:num) /\
                                      (i:num) <=
                                      (dimindex:(N->bool)->num) (:N) /\
                                      (i:num) <= (n:num)
                                      ==> (P:num->A->bool) (i:num)
                                          ((v':A^N)$(i:num))) /\
                                 (!(i:num).
                                      1 <= (i:num) /\
                                      (i:num) <=
                                      (dimindex:(N->bool)->num) (:N) /\
                                      (n:num) < (i:num)
                                      ==> (v':A^N)$(i:num) =
                                          (@(x':A). (F:bool)))}} [10] by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC
  [FINITE_PRODUCT;
  ARITH_RULE (parse_term "1 <= SUC n");
  ARITH_RULE (parse_term "SUC n <= m ==> n <= m")]),2,8,9;
    (FINITE:(A^N->bool)->bool)
    ((IMAGE:(A#A^N->A^N)->(A#A^N->bool)->A^N->bool)
     (\((x:A),(v:A^N)).
          lambda (i:num).
              if (i:num) = (SUC:num->num) (n:num)
              then (x:A)
              else (v:A^N)$(i:num))
    {(x:A),(v:A^N) | (x:A) IN
                     {(x':A) | (P:num->A->bool)
                               ((SUC:num->num) (n:num))
                               (x':A)} /\
                     (v:A^N) IN
                     {(v':A^N) | (!(i:num).
                                      1 <= (i:num) /\
                                      (i:num) <=
                                      (dimindex:(N->bool)->num) (:N) /\
                                      (i:num) <= (n:num)
                                      ==> (P:num->A->bool) (i:num)
                                          ((v':A^N)$(i:num))) /\
                                 (!(i:num).
                                      1 <= (i:num) /\
                                      (i:num) <=
                                      (dimindex:(N->bool)->num) (:N) /\
                                      (n:num) < (i:num)
                                      ==> (v':A^N)$(i:num) =
                                          (@(x':A). (F:bool)))}}) [11]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC FINITE_IMAGE),2,8,9,10;
    !(v:A^N).
        (v:A^N) IN
        {(v':A^N) | (!(i:num).
                         1 <= (i:num) /\
                         (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                         (i:num) <= (SUC:num->num) (n:num)
                         ==> (P:num->A->bool) (i:num)
                             ((v':A^N)$(i:num))) /\
                    (!(i:num).
                         1 <= (i:num) /\
                         (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                         (SUC:num->num) (n:num) < (i:num)
                         ==> (v':A^N)$(i:num) = (@(x:A). (F:bool)))}
        ==> (?(p1:A) (p2:A^N).
                 (v:A^N) =
                 (lambda (i:num).
                      if (i:num) = (SUC:num->num) (n:num)
                      then (p1:A)
                      else (p2:A^N)$(i:num)) /\
                 (p1:A) IN
                 {(x:A) | (P:num->A->bool) ((SUC:num->num) (n:num))
                          (x:A)} /\
                 (p2:A^N) IN
                 {(v':A^N) | (!(i:num).
                                  1 <= (i:num) /\
                                  (i:num) <=
                                  (dimindex:(N->bool)->num) (:N) /\
                                  (i:num) <= (n:num)
                                  ==> (P:num->A->bool) (i:num)
                                      ((v':A^N)$(i:num))) /\
                             (!(i:num).
                                  1 <= (i:num) /\
                                  (i:num) <=
                                  (dimindex:(N->bool)->num) (:N) /\
                                  (n:num) < (i:num)
                                  ==> (v':A^N)$(i:num) =
                                      (@(x:A). (F:bool)))}) [12]
    proof
      let v be A^N;
      (!(i:num).
           1 <= (i:num) /\
           (i:num) <= (dimindex:(N->bool)->num) (:N) /\
           (SUC:num->num) (n:num) < (i:num)
           ==> (v:A^N)$(i:num) = (@(x:A). (F:bool)))
      ==> (!(i:num).
               1 <= (i:num) /\
               (i:num) <= (dimindex:(N->bool)->num) (:N) /\
               (i:num) <= (SUC:num->num) (n:num)
               ==> (P:num->A->bool) (i:num) ((v:A^N)$(i:num)))
      ==> (?(p1:A) (p2:A^N).
               (v:A^N) =
               (lambda (i:num).
                    if (i:num) = (SUC:num->num) (n:num)
                    then (p1:A)
                    else (p2:A^N)$(i:num)) /\
               (P:num->A->bool) ((SUC:num->num) (n:num)) (p1:A) /\
               (!(i:num).
                    1 <= (i:num) /\
                    (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                    (i:num) <= (n:num)
                    ==> (P:num->A->bool) (i:num) ((p2:A^N)$(i:num))) /\
               (!(i:num).
                    1 <= (i:num) /\
                    (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                    (n:num) < (i:num)
                    ==> (p2:A^N)$(i:num) = (@(x:A). (F:bool)))) [13]
      proof
        assume !(i:num).
                   1 <= (i:num) /\
                   (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                   (SUC:num->num) (n:num) < (i:num)
                   ==> (v:A^N)$(i:num) = (@(x:A). (F:bool)) [14];
        assume !(i:num).
                   1 <= (i:num) /\
                   (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                   (i:num) <= (SUC:num->num) (n:num)
                   ==> (P:num->A->bool) (i:num) ((v:A^N)$(i:num)) [15];
        (!(i:num).
             1 <= (i:num) /\ (i:num) <= (dimindex:(N->bool)->num) (:N)
             ==> (v:A^N)$(i:num) =
                 (if (i:num) = (SUC:num->num) (n:num)
                  then (v:A^N)$(SUC:num->num) (n:num)
                  else (v:A^N)$(i:num))) /\
        (P:num->A->bool) ((SUC:num->num) (n:num))
        ((v:A^N)$(SUC:num->num) (n:num)) /\
        (!(i:num).
             1 <= (i:num) /\
             (i:num) <= (dimindex:(N->bool)->num) (:N) /\
             (i:num) <= (n:num)
             ==> (P:num->A->bool) (i:num) ((v:A^N)$(i:num))) /\
        (!(i:num).
             1 <= (i:num) /\
             (i:num) <= (dimindex:(N->bool)->num) (:N) /\
             (n:num) < (i:num)
             ==> (if (i:num) = (SUC:num->num) (n:num)
                  then @(x:A). (F:bool)
                  else (v:A^N)$(i:num)) =
                 (@(x:A). (F:bool))) [16]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC
  [LE;
  ARITH_RULE (parse_term "1 <= SUC n");
  ARITH_RULE (parse_term "n < i /\\ ~(i = SUC n) ==> SUC n < i")]),2,8,9,15,14;
        ((((/\) :bool->bool->bool)
          ((((=) :A^N->A^N->bool) (v :A^N))
           (((lambda) :(num->A)->A^N)
            (\(i :num).
             ((((COND :bool->A->A->A)
                ((((=) :num->num->bool) (i :num))
                 ((SUC :num->num) (n :num))))
               (((($) :A^N->num->A) (v :A^N))
                ((SUC :num->num) (n :num))))
              (((($) :A^N->num->A)
                (((lambda) :(num->A)->A^N)
                 (\(i' :num).
                  ((((COND :bool->A->A->A)
                     ((((=) :num->num->bool) (i' :num))
                      ((SUC :num->num) (n :num))))
                    (((@) :(A->bool)->A) (\(x :A). (F :bool))))
                   (((($) :A^N->num->A) (v :A^N)) (i' :num))))))
               (i :num)))))))
         ((((/\) :bool->bool->bool)
           (((P :num->A->bool) ((SUC :num->num) (n :num)))
            (((($) :A^N->num->A) (v :A^N)) ((SUC :num->num) (n :num)))))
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
                (((($) :A^N->num->A)
                  (((lambda) :(num->A)->A^N)
                   (\(i' :num).
                    ((((COND :bool->A->A->A)
                       ((((=) :num->num->bool) (i' :num))
                        ((SUC :num->num) (n :num))))
                      (((@) :(A->bool)->A) (\(x :A). (F :bool))))
                     (((($) :A^N->num->A) (v :A^N)) (i' :num))))))
                 (i :num)))))))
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
                (((($) :A^N->num->A)
                  (((lambda) :(num->A)->A^N)
                   (\(i' :num).
                    ((((COND :bool->A->A->A)
                       ((((=) :num->num->bool) (i' :num))
                        ((SUC :num->num) (n :num))))
                      (((@) :(A->bool)->A) (\(x :A). (F :bool))))
                     (((($) :A^N->num->A) (v :A^N)) (i' :num))))))
                 (i :num))) (((@) :(A->bool)->A) (\(x :A). (F :bool)))))))))) [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SIMP_TAC
  [CART_EQ; LAMBDA_BETA; ARITH_RULE (parse_term "i <= n ==> ~(i = SUC n)")]),2,8,9,15,14,16;
        ?(p2:A^N).
            (v:A^N) =
            (lambda (i:num).
                 if (i:num) = (SUC:num->num) (n:num)
                 then (v:A^N)$(SUC:num->num) (n:num)
                 else (p2:A^N)$(i:num)) /\
            (P:num->A->bool) ((SUC:num->num) (n:num))
            ((v:A^N)$(SUC:num->num) (n:num)) /\
            (!(i:num).
                 1 <= (i:num) /\
                 (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                 (i:num) <= (n:num)
                 ==> (P:num->A->bool) (i:num) ((p2:A^N)$(i:num))) /\
            (!(i:num).
                 1 <= (i:num) /\
                 (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                 (n:num) < (i:num)
                 ==> (p2:A^N)$(i:num) = (@(x:A). (F:bool))) [18]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term "(lambda i. if i = SUC n then @x. F else (v:A^N)$i):A^N")),2,8,9,15,14,17;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(v:A^N)$(SUC n)")),2,8,9,15,14,18;
      (!(i:num).
           1 <= (i:num) /\
           (i:num) <= (dimindex:(N->bool)->num) (:N) /\
           (i:num) <= (SUC:num->num) (n:num)
           ==> (P:num->A->bool) (i:num) ((v:A^N)$(i:num))) /\
      (!(i:num).
           1 <= (i:num) /\
           (i:num) <= (dimindex:(N->bool)->num) (:N) /\
           (SUC:num->num) (n:num) < (i:num)
           ==> (v:A^N)$(i:num) = (@(x:A). (F:bool)))
      ==> (?(p1:A) (p2:A^N).
               (v:A^N) =
               (lambda (i:num).
                    if (i:num) = (SUC:num->num) (n:num)
                    then (p1:A)
                    else (p2:A^N)$(i:num)) /\
               (P:num->A->bool) ((SUC:num->num) (n:num)) (p1:A) /\
               (!(i:num).
                    1 <= (i:num) /\
                    (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                    (i:num) <= (n:num)
                    ==> (P:num->A->bool) (i:num) ((p2:A^N)$(i:num))) /\
               (!(i:num).
                    1 <= (i:num) /\
                    (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                    (n:num) < (i:num)
                    ==> (p2:A^N)$(i:num) = (@(x:A). (F:bool)))) [19]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),2,8,9,13;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),2,8,9,19;
    !(x:A^N).
        (x:A^N) IN
        {(v:A^N) | (!(i:num).
                        1 <= (i:num) /\
                        (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                        (i:num) <= (SUC:num->num) (n:num)
                        ==> (P:num->A->bool) (i:num) ((v:A^N)$(i:num))) /\
                   (!(i:num).
                        1 <= (i:num) /\
                        (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                        (SUC:num->num) (n:num) < (i:num)
                        ==> (v:A^N)$(i:num) = (@(x':A). (F:bool)))}
        ==> (?(p1:A) (p2:A^N).
                 (x:A^N) =
                 (lambda (i:num).
                      if (i:num) = (SUC:num->num) (n:num)
                      then (p1:A)
                      else (p2:A^N)$(i:num)) /\
                 (p1:A) IN
                 {(x':A) | (P:num->A->bool) ((SUC:num->num) (n:num))
                           (x':A)} /\
                 (p2:A^N) IN
                 {(v:A^N) | (!(i:num).
                                 1 <= (i:num) /\
                                 (i:num) <=
                                 (dimindex:(N->bool)->num) (:N) /\
                                 (i:num) <= (n:num)
                                 ==> (P:num->A->bool) (i:num)
                                     ((v:A^N)$(i:num))) /\
                            (!(i:num).
                                 1 <= (i:num) /\
                                 (i:num) <=
                                 (dimindex:(N->bool)->num) (:N) /\
                                 (n:num) < (i:num)
                                 ==> (v:A^N)$(i:num) =
                                     (@(x':A). (F:bool)))}) [20]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "v:A^N")),2,8,9,12;
    {(v:A^N) | (!(i:num).
                    1 <= (i:num) /\
                    (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                    (i:num) <= (SUC:num->num) (n:num)
                    ==> (P:num->A->bool) (i:num) ((v:A^N)$(i:num))) /\
               (!(i:num).
                    1 <= (i:num) /\
                    (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                    (SUC:num->num) (n:num) < (i:num)
                    ==> (v:A^N)$(i:num) = (@(x:A). (F:bool)))} SUBSET
    (IMAGE:(A#A^N->A^N)->(A#A^N->bool)->A^N->bool)
    (\((x:A),(v:A^N)).
         lambda (i:num).
             if (i:num) = (SUC:num->num) (n:num)
             then (x:A)
             else (v:A^N)$(i:num))
    {(x:A),(v:A^N) | (x:A) IN
                     {(x':A) | (P:num->A->bool)
                               ((SUC:num->num) (n:num))
                               (x':A)} /\
                     (v:A^N) IN
                     {(v':A^N) | (!(i:num).
                                      1 <= (i:num) /\
                                      (i:num) <=
                                      (dimindex:(N->bool)->num) (:N) /\
                                      (i:num) <= (n:num)
                                      ==> (P:num->A->bool) (i:num)
                                          ((v':A^N)$(i:num))) /\
                                 (!(i:num).
                                      1 <= (i:num) /\
                                      (i:num) <=
                                      (dimindex:(N->bool)->num) (:N) /\
                                      (n:num) < (i:num)
                                      ==> (v':A^N)$(i:num) =
                                          (@(x':A). (F:bool)))}} [21]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_IMAGE; IN_ELIM_PAIR_THM; EXISTS_PAIR_THM]),2,8,9,20;
    (FINITE:(A^N->bool)->bool)
    ((IMAGE:(A#A^N->A^N)->(A#A^N->bool)->A^N->bool)
     (\((x:A),(v:A^N)).
          lambda (i:num).
              if (i:num) = (SUC:num->num) (n:num)
              then (x:A)
              else (v:A^N)$(i:num))
    {(x:A),(v:A^N) | (x:A) IN
                     {(x':A) | (P:num->A->bool)
                               ((SUC:num->num) (n:num))
                               (x':A)} /\
                     (v:A^N) IN
                     {(v':A^N) | (!(i:num).
                                      1 <= (i:num) /\
                                      (i:num) <=
                                      (dimindex:(N->bool)->num) (:N) /\
                                      (i:num) <= (n:num)
                                      ==> (P:num->A->bool) (i:num)
                                          ((v':A^N)$(i:num))) /\
                                 (!(i:num).
                                      1 <= (i:num) /\
                                      (i:num) <=
                                      (dimindex:(N->bool)->num) (:N) /\
                                      (n:num) < (i:num)
                                      ==> (v':A^N)$(i:num) =
                                          (@(x':A). (F:bool)))}}) /\
    {(v:A^N) | (!(i:num).
                    1 <= (i:num) /\
                    (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                    (i:num) <= (SUC:num->num) (n:num)
                    ==> (P:num->A->bool) (i:num) ((v:A^N)$(i:num))) /\
               (!(i:num).
                    1 <= (i:num) /\
                    (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                    (SUC:num->num) (n:num) < (i:num)
                    ==> (v:A^N)$(i:num) = (@(x:A). (F:bool)))} SUBSET
    (IMAGE:(A#A^N->A^N)->(A#A^N->bool)->A^N->bool)
    (\((x:A),(v:A^N)).
         lambda (i:num).
             if (i:num) = (SUC:num->num) (n:num)
             then (x:A)
             else (v:A^N)$(i:num))
    {(x:A),(v:A^N) | (x:A) IN
                     {(x':A) | (P:num->A->bool)
                               ((SUC:num->num) (n:num))
                               (x':A)} /\
                     (v:A^N) IN
                     {(v':A^N) | (!(i:num).
                                      1 <= (i:num) /\
                                      (i:num) <=
                                      (dimindex:(N->bool)->num) (:N) /\
                                      (i:num) <= (n:num)
                                      ==> (P:num->A->bool) (i:num)
                                          ((v':A^N)$(i:num))) /\
                                 (!(i:num).
                                      1 <= (i:num) /\
                                      (i:num) <=
                                      (dimindex:(N->bool)->num) (:N) /\
                                      (n:num) < (i:num)
                                      ==> (v':A^N)$(i:num) =
                                          (@(x':A). (F:bool)))}} [22]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),2,8,9,11,21;
    ?(t:A^N->bool).
        (FINITE:(A^N->bool)->bool) (t:A^N->bool) /\
        {(v:A^N) | (!(i:num).
                        1 <= (i:num) /\
                        (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                        (i:num) <= (SUC:num->num) (n:num)
                        ==> (P:num->A->bool) (i:num) ((v:A^N)$(i:num))) /\
                   (!(i:num).
                        1 <= (i:num) /\
                        (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                        (SUC:num->num) (n:num) < (i:num)
                        ==> (v:A^N)$(i:num) = (@(x:A). (F:bool)))} SUBSET
        (t:A^N->bool) [23]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "IMAGE (\\(x:A,v:A^N). (lambda i. if i = SUC n then x else v$i):A^N)\n          {x,v | x IN {x:A | P (SUC n) x} /\\\n                 v IN {v:A^N | (!i. 1 <= i /\\ i <= dimindex(:N) /\\ i <= n\n                                ==> P i (v$i)) /\\\n                           (!i. 1 <= i /\\ i <= dimindex (:N) /\\ n < i\n                                ==> v$i = (@x. F))}}")),2,8,9,22;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),2,8,9,23;
  !(n:num).
      (n:num) <= (dimindex:(N->bool)->num) (:N)
      ==> (FINITE:(A^N->bool)->bool)
          {(v:A^N) | (!(i:num).
                          1 <= (i:num) /\
                          (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                          (i:num) <= (n:num)
                          ==> (P:num->A->bool) (i:num)
                              ((v:A^N)$(i:num))) /\
                     (!(i:num).
                          1 <= (i:num) /\
                          (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                          (n:num) < (i:num)
                          ==> (v:A^N)$(i:num) = (@(x:A). (F:bool)))} [25]
    by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),2,6,7;
  ((dimindex:(N->bool)->num) (:N) <= (dimindex:(N->bool)->num) (:N)
   ==> (FINITE:(A^N->bool)->bool)
       {(v:A^N) | (!(i:num).
                       1 <= (i:num) /\
                       (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                       (i:num) <= (dimindex:(N->bool)->num) (:N)
                       ==> (P:num->A->bool) (i:num) ((v:A^N)$(i:num))) /\
                  (!(i:num).
                       1 <= (i:num) /\
                       (i:num) <= (dimindex:(N->bool)->num) (:N) /\
                       (dimindex:(N->bool)->num) (:N) < (i:num)
                       ==> (v:A^N)$(i:num) = (@(x:A). (F:bool)))})
  ==> (FINITE:(A^N->bool)->bool)
      {(v:A^N) | !(i:num).
                     1 <= (i:num) /\
                     (i:num) <= (dimindex:(N->bool)->num) (:N)
                     ==> (P:num->A->bool) (i:num) ((v:A^N)$(i:num))} [26]
    by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LE_REFL; LET_ANTISYM]),2;
qed by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN
  (parse_term
     "!n. n <= dimindex(:N)\n        ==> FINITE {v:A^N | (!i. 1 <= i /\\ i <= dimindex(:N) /\\ i <= n\n                                 ==> P i (v$i)) /\\\n                            (!i. 1 <= i /\\ i <= dimindex(:N) /\\ n < i\n                                 ==> v$i = @x. F)}")
  ((o) MP_TAC (SPEC (parse_term "dimindex(:N)")))),2,25,26;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* More cardinality results for whole universe.                              *)
(* ------------------------------------------------------------------------- *)

let HAS_SIZE_CART_UNIV = Miz3_inline.prove
 (`!m. (:A) HAS_SIZE m ==> (:A^N) HAS_SIZE m EXP (dimindex(:N))`,
  ("@binding:cart.ml:528:4:HAS_SIZE_CART_UNIV:0", {miz|!(m:num).
    (:A) HAS_SIZE (m:num)
    ==> (:A^N) HAS_SIZE (m:num) EXP (dimindex:(N->bool)->num) (:N) [1]
proof
  let m be num;
  assume (:A) HAS_SIZE (m:num) [2];
  (:(N)finite_image->A) HAS_SIZE
  (m:num) EXP (dimindex:(N->bool)->num) (:N) [3]
    by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [HAS_SIZE_FUNSPACE_UNIV; HAS_SIZE_FINITE_IMAGE]),2;
  !(x:(N)finite_image->A) (y:(N)finite_image->A).
      (mk_cart:((N)finite_image->A)->A^N) (x:(N)finite_image->A) =
      (mk_cart:((N)finite_image->A)->A^N) (y:(N)finite_image->A)
      ==> (x:(N)finite_image->A) = (y:(N)finite_image->A) [4]
    by MIZ3_HOL_CONTEXT [""] (MESON_TAC [cart_tybij]),2;
  !(y:A^N).
      ?(x:(N)finite_image->A).
          (mk_cart:((N)finite_image->A)->A^N) (x:(N)finite_image->A) =
          (y:A^N) [5]
    by MIZ3_HOL_CONTEXT [""] (MESON_TAC [cart_tybij]),2;
  (!(y:A^N).
       (y:A^N) IN (:A^N)
       ==> (?(x:(N)finite_image->A).
                (mk_cart:((N)finite_image->A)->A^N)
                (x:(N)finite_image->A) =
                (y:A^N))) /\
  (!(x:(N)finite_image->A).
       ((mk_cart:((N)finite_image->A)->A^N) (x:(N)finite_image->A) IN
        (:A^N)) =
       ((x:(N)finite_image->A) IN (:(N)finite_image->A))) [6]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IN_UNIV]),2,5;
  (IMAGE:(((N)finite_image->A)->A^N)->(((N)finite_image->A)->bool)->A^N->bool)
  (mk_cart:((N)finite_image->A)->A^N)
  (:(N)finite_image->A) =
  (:A^N) [7]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC SURJECTIVE_IMAGE_EQ),2,6;
  ((HAS_SIZE):(A^N->bool)->num->bool)
  ((IMAGE:(((N)finite_image->A)->A^N)->(((N)finite_image->A)->bool)->A^N->bool)
   (mk_cart:((N)finite_image->A)->A^N)
  (:(N)finite_image->A)) =
  ((HAS_SIZE):(A^N->bool)->num->bool) (:A^N) [8]
    by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),2,7;
  ((IMAGE:(((N)finite_image->A)->A^N)->(((N)finite_image->A)->bool)->A^N->bool)
   (mk_cart:((N)finite_image->A)->A^N)
   (:(N)finite_image->A) HAS_SIZE
   (m:num) EXP (dimindex:(N->bool)->num) (:N)) =
  ((:A^N) HAS_SIZE (m:num) EXP (dimindex:(N->bool)->num) (:N)) [9]
    by MIZ3_HOL_BRANCHES [""] 1 (AP_THM_TAC),2,8;
  (IMAGE:(((N)finite_image->A)->A^N)->(((N)finite_image->A)->bool)->A^N->bool)
  (mk_cart:((N)finite_image->A)->A^N)
  (:(N)finite_image->A) HAS_SIZE
  (m:num) EXP (dimindex:(N->bool)->num) (:N)
  ==> (:A^N) HAS_SIZE (m:num) EXP (dimindex:(N->bool)->num) (:N) [10]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC EQ_IMP),2,9;
  ((!(x:(N)finite_image->A) (y:(N)finite_image->A).
        (mk_cart:((N)finite_image->A)->A^N) (x:(N)finite_image->A) =
        (mk_cart:((N)finite_image->A)->A^N) (y:(N)finite_image->A)
        ==> (x:(N)finite_image->A) = (y:(N)finite_image->A))
   ==> (IMAGE:(((N)finite_image->A)->A^N)->(((N)finite_image->A)->bool)->A^N->bool)
       (mk_cart:((N)finite_image->A)->A^N)
       (:(N)finite_image->A) HAS_SIZE
       (m:num) EXP (dimindex:(N->bool)->num) (:N))
  ==> (:A^N) HAS_SIZE (m:num) EXP (dimindex:(N->bool)->num) (:N) [11]
    by MIZ3_HOL_BRANCHES [""] 2 (ANTS_TAC),2,4,10;
  ((!(x:(N)finite_image->A) (y:(N)finite_image->A).
        (mk_cart:((N)finite_image->A)->A^N) (x:(N)finite_image->A) =
        (mk_cart:((N)finite_image->A)->A^N) (y:(N)finite_image->A)
        ==> (y:(N)finite_image->A) IN (:(N)finite_image->A)
        ==> (x:(N)finite_image->A) IN (:(N)finite_image->A)
        ==> (x:(N)finite_image->A) = (y:(N)finite_image->A))
   ==> (IMAGE:(((N)finite_image->A)->A^N)->(((N)finite_image->A)->bool)->A^N->bool)
       (mk_cart:((N)finite_image->A)->A^N)
       (:(N)finite_image->A) HAS_SIZE
       (m:num) EXP (dimindex:(N->bool)->num) (:N))
  ==> (:A^N) HAS_SIZE (m:num) EXP (dimindex:(N->bool)->num) (:N) [12]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IN_UNIV]),2,11;
  (:(N)finite_image->A) HAS_SIZE
  (m:num) EXP (dimindex:(N->bool)->num) (:N)
  ==> (:A^N) HAS_SIZE (m:num) EXP (dimindex:(N->bool)->num) (:N) [13] by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  ((o) ((o) MP_TAC (ISPEC (parse_term "mk_cart:((N)finite_image->A)->A^N")))
     (MATCH_MP (REWRITE_RULE [IMP_CONJ_ALT] HAS_SIZE_IMAGE_INJ)))),2,12;
qed
  by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN
  (parse_term "(:(N)finite_image->A) HAS_SIZE m EXP (dimindex(:N))") MP_TAC),2,3,13;
|miz}));;

let CARD_CART_UNIV = Miz3_inline.prove
 (`FINITE(:A) ==> CARD(:A^N) = CARD(:A) EXP dimindex(:N)`,
  ("@binding:cart.ml:542:4:CARD_CART_UNIV:0", {miz|(FINITE:(A->bool)->bool) (:A)
==> (CARD:(A^N->bool)->num) (:A^N) =
    (CARD:(A->bool)->num) (:A) EXP (dimindex:(N->bool)->num) (:N) [1] by MESON_TAC [HAS_SIZE_CART_UNIV; HAS_SIZE];
|miz}));;

let FINITE_CART_UNIV = Miz3_inline.prove
 (`FINITE(:A) ==> FINITE(:A^N)`,
  ("@binding:cart.ml:546:4:FINITE_CART_UNIV:0", {miz|(FINITE:(A->bool)->bool) (:A) ==> (FINITE:(A^N->bool)->bool) (:A^N) [1] by MESON_TAC [HAS_SIZE_CART_UNIV; HAS_SIZE];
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
  ("@binding:cart.ml:561:4:IN_ELIM_PASTECART_THM:0", {miz|!(P:A^M->A^N->bool) (a:A^M) (b:A^N).
    ((pastecart:A^M->A^N->A^(M,N)finite_sum) (a:A^M) (b:A^N) IN
     {(pastecart:A^M->A^N->A^(M,N)finite_sum) (x:A^M) (y:A^N) | (P:A^M->A^N->bool)
                                                                (x:A^M)
                                                                (y:A^N)}) =
    (P:A^M->A^N->bool) (a:A^M) (b:A^N) [1]
proof
  !(P:A^M->A^N->bool) (a:A^M) (b:A^N).
      (?(x:A^M) (y:A^N).
           (P:A^M->A^N->bool) (x:A^M) (y:A^N) /\
           (a:A^M) = (x:A^M) /\
           (b:A^N) = (y:A^N)) =
      (P:A^M->A^N->bool) (a:A^M) (b:A^N) [2] by MESON_TAC [];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_ELIM_THM; PASTECART_EQ; FSTCART_PASTECART; SNDCART_PASTECART]),2;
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
(!(z:A^(M,N)finite_sum).
     (z:A^(M,N)finite_sum) IN (s:A^M->bool) PCROSS (t:A^N->bool)
     ==> (P:A^(M,N)finite_sum->bool) (z:A^(M,N)finite_sum)) =
(!(x:A^M) (y:A^N).
     (x:A^M) IN (s:A^M->bool) /\ (y:A^N) IN (t:A^N->bool)
     ==> (P:A^(M,N)finite_sum->bool)
         ((pastecart:A^M->A^N->A^(M,N)finite_sum) (x:A^M) (y:A^N))) [1] by REWRITE_TAC [PCROSS; FORALL_IN_GSPEC];
|miz}));;

let EXISTS_IN_PCROSS = Miz3_inline.prove
 (`(?z:A^(M,N)finite_sum. z IN s PCROSS t /\ P z) <=>
   (?x y. x IN s /\ y IN t /\ P(pastecart x y))`,
  ("@binding:cart.ml:581:4:EXISTS_IN_PCROSS:0", {miz|parameter s be A^M->bool;
parameter t be A^N->bool;
parameter P be A^(M,N)finite_sum->bool;
(?(z:A^(M,N)finite_sum).
     (z:A^(M,N)finite_sum) IN (s:A^M->bool) PCROSS (t:A^N->bool) /\
     (P:A^(M,N)finite_sum->bool) (z:A^(M,N)finite_sum)) =
(?(x:A^M) (y:A^N).
     (x:A^M) IN (s:A^M->bool) /\
     (y:A^N) IN (t:A^N->bool) /\
     (P:A^(M,N)finite_sum->bool)
     ((pastecart:A^M->A^N->A^(M,N)finite_sum) (x:A^M) (y:A^N))) [1] by REWRITE_TAC [PCROSS; EXISTS_IN_GSPEC; CONJ_ASSOC];
|miz}));;

let PASTECART_IN_PCROSS = Miz3_inline.prove
 (`!s t (x:A^M) (y:A^N). (pastecart x y) IN (s PCROSS t) <=> x IN s /\ y IN t`,
  ("@binding:cart.ml:586:4:PASTECART_IN_PCROSS:0", {miz|!(s:A^M->bool) (t:A^N->bool) (x:A^M) (y:A^N).
    ((pastecart:A^M->A^N->A^(M,N)finite_sum) (x:A^M) (y:A^N) IN
     (s:A^M->bool) PCROSS (t:A^N->bool)) =
    ((x:A^M) IN (s:A^M->bool) /\ (y:A^N) IN (t:A^N->bool)) [1] by REWRITE_TAC [PCROSS; IN_ELIM_PASTECART_THM];
|miz}));;

let PCROSS_EQ_EMPTY = Miz3_inline.prove
 (`!(s:A^M->bool) (t:A^N->bool). s PCROSS t = {} <=> s = {} \/ t = {}`,
  ("@binding:cart.ml:590:4:PCROSS_EQ_EMPTY:0", {miz|!(s:A^M->bool) (t:A^N->bool).
    ((s:A^M->bool) PCROSS (t:A^N->bool) = {}) =
    ((s:A^M->bool) = {} \/ (t:A^N->bool) = {}) [1]
proof
  !(s:A^M->bool) (t:A^N->bool).
      ({(pastecart:A^M->A^N->A^(M,N)finite_sum) (x:A^M) (y:A^N) | (x:A^M) IN
                                                                  (s:A^M->bool) /\
                                                                  (y:A^N) IN
                                                                  (t:A^N->bool)} =
       {}) =
      ((s:A^M->bool) = {} \/ (t:A^N->bool) = {}) [2] by SET_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [PCROSS]),2;
|miz}));;

let PCROSS_EMPTY = Miz3_inline.prove
 (`(!s. (s PCROSS {}) :A^(M,N)finite_sum->bool = {}) /\
   (!t. ({} PCROSS t) :A^(M,N)finite_sum->bool = {})`,
  ("@binding:cart.ml:594:4:PCROSS_EMPTY:0", {miz|((((/\) :bool->bool->bool)
  (((!) :((A^M->bool)->bool)->bool)
   (\(s :A^M->bool).
    ((((=) :(A^(M,N)finite_sum->bool)->(A^(M,N)finite_sum->bool)->bool)
      ((((PCROSS) :(A^M->bool)->(A^N->bool)->A^(M,N)finite_sum->bool)
        (s :A^M->bool)) (EMPTY :A^N->bool)))
     (EMPTY :A^(M,N)finite_sum->bool)))))
 (((!) :((A^N->bool)->bool)->bool)
  (\(t :A^N->bool).
   ((((=) :(A^(M,N)finite_sum->bool)->(A^(M,N)finite_sum->bool)->bool)
     ((((PCROSS) :(A^M->bool)->(A^N->bool)->A^(M,N)finite_sum->bool)
       (EMPTY :A^M->bool)) (t :A^N->bool)))
    (EMPTY :A^(M,N)finite_sum->bool))))) [1] by REWRITE_TAC [PCROSS_EQ_EMPTY];
|miz}));;

let PCROSS_SING = Miz3_inline.prove
 (`!(x:A^M) (y:A^N). {x} PCROSS {y} = {pastecart x y}`,
  ("@binding:cart.ml:599:4:PCROSS_SING:0", {miz|!(x:A^M) (y:A^N).
    {(x:A^M)} PCROSS {(y:A^N)} =
    {(pastecart:A^M->A^N->A^(M,N)finite_sum) (x:A^M) (y:A^N)} [1] by REWRITE_TAC
  [EXTENSION; FORALL_PASTECART; IN_SING; PASTECART_IN_PCROSS; PASTECART_INJ];
|miz}));;

let SUBSET_PCROSS = Miz3_inline.prove
 (`!(s:A^M->bool) (t:A^N->bool) s' t'.
        s PCROSS t SUBSET s' PCROSS t' <=>
        s = {} \/ t = {} \/ s SUBSET s' /\ t SUBSET t'`,
  ("@binding:cart.ml:604:4:SUBSET_PCROSS:0", {miz|!(s:A^M->bool) (t:A^N->bool) (s':A^M->bool) (t':A^N->bool).
    ((s:A^M->bool) PCROSS (t:A^N->bool) SUBSET
     (s':A^M->bool) PCROSS (t':A^N->bool)) =
    ((s:A^M->bool) = {} \/
     (t:A^N->bool) = {} \/
     (s:A^M->bool) SUBSET (s':A^M->bool) /\
     (t:A^N->bool) SUBSET (t':A^N->bool)) [1]
proof
  !(s:A^M->bool) (t:A^N->bool) (s':A^M->bool) (t':A^N->bool).
      (!(x:A^M) (y:A^N).
           (x:A^M) IN (s:A^M->bool) /\ (y:A^N) IN (t:A^N->bool)
           ==> (x:A^M) IN (s':A^M->bool) /\ (y:A^N) IN (t':A^N->bool)) =
      ((!(x:A^M). ~((x:A^M) IN (s:A^M->bool))) \/
       (!(x:A^N). ~((x:A^N) IN (t:A^N->bool))) \/
       (!(x:A^M).
            (x:A^M) IN (s:A^M->bool) ==> (x:A^M) IN (s':A^M->bool)) /\
       (!(x:A^N).
            (x:A^N) IN (t:A^N->bool) ==> (x:A^N) IN (t':A^N->bool))) [2]
    by MESON_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [PCROSS;
  EXTENSION;
  IN_ELIM_PASTECART_THM;
  SUBSET;
  FORALL_PASTECART;
  PASTECART_IN_PCROSS;
  NOT_IN_EMPTY]),2;
|miz}));;

let PCROSS_MONO = Miz3_inline.prove
 (`!(s:A^M->bool) (t:A^N->bool) s' t'.
        s SUBSET s' /\ t SUBSET t' ==> s PCROSS t SUBSET s' PCROSS t'`,
  ("@binding:cart.ml:611:4:PCROSS_MONO:0", {miz|!(s:A^M->bool) (t:A^N->bool) (s':A^M->bool) (t':A^N->bool).
    (s:A^M->bool) SUBSET (s':A^M->bool) /\
    (t:A^N->bool) SUBSET (t':A^N->bool)
    ==> (s:A^M->bool) PCROSS (t:A^N->bool) SUBSET
        (s':A^M->bool) PCROSS (t':A^N->bool) [1] by SIMP_TAC [SUBSET_PCROSS];
|miz}));;

let PCROSS_EQ = Miz3_inline.prove
 (`!s s':real^M->bool t t':real^N->bool.
        s PCROSS t = s' PCROSS t' <=>
        (s = {} \/ t = {}) /\ (s' = {} \/ t' = {}) \/ s = s' /\ t = t'`,
  ("@binding:cart.ml:616:4:PCROSS_EQ:0", {miz|!(s:real^M->bool) (s':real^M->bool) (t:real^N->bool) (t':real^N->bool).
    ((s:real^M->bool) PCROSS (t:real^N->bool) =
     (s':real^M->bool) PCROSS (t':real^N->bool)) =
    (((s:real^M->bool) = {} \/ (t:real^N->bool) = {}) /\
     ((s':real^M->bool) = {} \/ (t':real^N->bool) = {}) \/
     (s:real^M->bool) = (s':real^M->bool) /\
     (t:real^N->bool) = (t':real^N->bool)) [1]
proof
  !(s:real^M->bool) (s':real^M->bool) (t:real^N->bool) (t':real^N->bool).
      (((s:real^M->bool) SUBSET {} /\ {} SUBSET (s:real^M->bool) \/
        (t:real^N->bool) SUBSET {} /\ {} SUBSET (t:real^N->bool) \/
        (s:real^M->bool) SUBSET (s':real^M->bool) /\
        (t:real^N->bool) SUBSET (t':real^N->bool)) /\
       ((s':real^M->bool) SUBSET {} /\ {} SUBSET (s':real^M->bool) \/
        (t':real^N->bool) SUBSET {} /\ {} SUBSET (t':real^N->bool) \/
        (s':real^M->bool) SUBSET (s:real^M->bool) /\
        (t':real^N->bool) SUBSET (t:real^N->bool))) =
      (((s:real^M->bool) SUBSET {} /\ {} SUBSET (s:real^M->bool) \/
        (t:real^N->bool) SUBSET {} /\ {} SUBSET (t:real^N->bool)) /\
       ((s':real^M->bool) SUBSET {} /\ {} SUBSET (s':real^M->bool) \/
        (t':real^N->bool) SUBSET {} /\ {} SUBSET (t':real^N->bool)) \/
       ((s:real^M->bool) SUBSET (s':real^M->bool) /\
        (s':real^M->bool) SUBSET (s:real^M->bool)) /\
       (t:real^N->bool) SUBSET (t':real^N->bool) /\
       (t':real^N->bool) SUBSET (t:real^N->bool)) [2] by SET_TAC [];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM SUBSET_ANTISYM_EQ; SUBSET_PCROSS]),2;
|miz}));;

let UNIV_PCROSS_UNIV = Miz3_inline.prove
 (`(:A^M) PCROSS (:A^N) = (:A^(M,N)finite_sum)`,
  ("@binding:cart.ml:622:4:UNIV_PCROSS_UNIV:0", {miz|(:A^M) PCROSS (:A^N) = (:A^(M,N)finite_sum) [1] by REWRITE_TAC [EXTENSION; FORALL_PASTECART; PASTECART_IN_PCROSS; IN_UNIV];
|miz}));;

let HAS_SIZE_PCROSS = Miz3_inline.prove
 (`!(s:A^M->bool) (t:A^N->bool) m n.
        s HAS_SIZE m /\ t HAS_SIZE n ==> (s PCROSS t) HAS_SIZE (m * n)`,
  ("@binding:cart.ml:626:4:HAS_SIZE_PCROSS:0", {miz|!(s:A^M->bool) (t:A^N->bool) (m:num) (n:num).
    (s:A^M->bool) HAS_SIZE (m:num) /\ (t:A^N->bool) HAS_SIZE (n:num)
    ==> (s:A^M->bool) PCROSS (t:A^N->bool) HAS_SIZE (m:num) * (n:num) [1]
proof
  let s be A^M->bool;
  let t be A^N->bool;
  let m n be num;
  assume (s:A^M->bool) HAS_SIZE (m:num) /\
         (t:A^N->bool) HAS_SIZE (n:num) [2];
  (!(x:A^M) (y:A^N).
       (x:A^M) IN (s:A^M->bool) /\ (y:A^N) IN (t:A^N->bool)
       ==> ((x:A^M) IN (s:A^M->bool) /\ (y:A^N) IN (t:A^N->bool)) /\
           (fstcart:A^(M,N)finite_sum->A^M)
           ((pastecart:A^M->A^N->A^(M,N)finite_sum) (x:A^M) (y:A^N)),
           (sndcart:A^(M,N)finite_sum->A^N)
           ((pastecart:A^M->A^N->A^(M,N)finite_sum) (x:A^M) (y:A^N)) =
           (x:A^M),(y:A^N)) /\
  (!(y:A^(M,N)finite_sum).
       (y:A^(M,N)finite_sum) IN (s:A^M->bool) PCROSS (t:A^N->bool)
       ==> (fstcart:A^(M,N)finite_sum->A^M) (y:A^(M,N)finite_sum) IN
           (s:A^M->bool) /\
           (sndcart:A^(M,N)finite_sum->A^N) (y:A^(M,N)finite_sum) IN
           (t:A^N->bool)) [3]
    by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [FORALL_IN_PCROSS; FSTCART_PASTECART; SNDCART_PASTECART]),2;
  (!(x:A^M) (y:A^N).
       (x:A^M) IN (s:A^M->bool) /\ (y:A^N) IN (t:A^N->bool)
       ==> ((x:A^M) IN (s:A^M->bool) /\ (y:A^N) IN (t:A^N->bool)) /\
           (fstcart:A^(M,N)finite_sum->A^M)
           ((pastecart:A^M->A^N->A^(M,N)finite_sum) (x:A^M) (y:A^N)),
           (sndcart:A^(M,N)finite_sum->A^N)
           ((pastecart:A^M->A^N->A^(M,N)finite_sum) (x:A^M) (y:A^N)) =
           (x:A^M),(y:A^N)) /\
  (!(y:A^(M,N)finite_sum).
       (y:A^(M,N)finite_sum) IN (s:A^M->bool) PCROSS (t:A^N->bool)
       ==> (fstcart:A^(M,N)finite_sum->A^M) (y:A^(M,N)finite_sum),
           (sndcart:A^(M,N)finite_sum->A^N) (y:A^(M,N)finite_sum) IN
           {(x:A^M),(y':A^N) | (x:A^M) IN (s:A^M->bool) /\
                               (y':A^N) IN (t:A^N->bool)} /\
           (pastecart:A^M->A^N->A^(M,N)finite_sum)
           ((fstcart:A^(M,N)finite_sum->A^M) (y:A^(M,N)finite_sum))
           ((sndcart:A^(M,N)finite_sum->A^N) (y:A^(M,N)finite_sum)) =
           (y:A^(M,N)finite_sum)) [4]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IN_ELIM_PAIR_THM; PASTECART_FST_SND]),2,3;
  (!(x:A^M#A^N).
       (x:A^M#A^N) IN
       {(x':A^M),(y:A^N) | (x':A^M) IN (s:A^M->bool) /\
                           (y:A^N) IN (t:A^N->bool)}
       ==> (\((x':A^M),(y:A^N)).
                (pastecart:A^M->A^N->A^(M,N)finite_sum) (x':A^M)
                (y:A^N))
           (x:A^M#A^N) IN
           (s:A^M->bool) PCROSS (t:A^N->bool) /\
           (\(z:A^(M,N)finite_sum).
                (fstcart:A^(M,N)finite_sum->A^M) (z:A^(M,N)finite_sum),
                (sndcart:A^(M,N)finite_sum->A^N) (z:A^(M,N)finite_sum))
           ((\((x':A^M),(y:A^N)).
                 (pastecart:A^M->A^N->A^(M,N)finite_sum) (x':A^M)
                 (y:A^N))
           (x:A^M#A^N)) =
           (x:A^M#A^N)) /\
  (!(y:A^(M,N)finite_sum).
       (y:A^(M,N)finite_sum) IN (s:A^M->bool) PCROSS (t:A^N->bool)
       ==> (\(z:A^(M,N)finite_sum).
                (fstcart:A^(M,N)finite_sum->A^M) (z:A^(M,N)finite_sum),
                (sndcart:A^(M,N)finite_sum->A^N) (z:A^(M,N)finite_sum))
           (y:A^(M,N)finite_sum) IN
           {(x:A^M),(y':A^N) | (x:A^M) IN (s:A^M->bool) /\
                               (y':A^N) IN (t:A^N->bool)} /\
           (\((x:A^M),(y':A^N)).
                (pastecart:A^M->A^N->A^(M,N)finite_sum) (x:A^M)
                (y':A^N))
           ((\(z:A^(M,N)finite_sum).
                 (fstcart:A^(M,N)finite_sum->A^M) (z:A^(M,N)finite_sum),
                 (sndcart:A^(M,N)finite_sum->A^N) (z:A^(M,N)finite_sum))
           (y:A^(M,N)finite_sum)) =
           (y:A^(M,N)finite_sum)) [5]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FORALL_IN_GSPEC; PASTECART_IN_PCROSS]),2,4;
  ?(g:A^(M,N)finite_sum->A^M#A^N).
      (!(x:A^M#A^N).
           (x:A^M#A^N) IN
           {(x':A^M),(y:A^N) | (x':A^M) IN (s:A^M->bool) /\
                               (y:A^N) IN (t:A^N->bool)}
           ==> (\((x':A^M),(y:A^N)).
                    (pastecart:A^M->A^N->A^(M,N)finite_sum) (x':A^M)
                    (y:A^N))
               (x:A^M#A^N) IN
               (s:A^M->bool) PCROSS (t:A^N->bool) /\
               (g:A^(M,N)finite_sum->A^M#A^N)
               ((\((x':A^M),(y:A^N)).
                     (pastecart:A^M->A^N->A^(M,N)finite_sum) (x':A^M)
                     (y:A^N))
               (x:A^M#A^N)) =
               (x:A^M#A^N)) /\
      (!(y:A^(M,N)finite_sum).
           (y:A^(M,N)finite_sum) IN (s:A^M->bool) PCROSS (t:A^N->bool)
           ==> (g:A^(M,N)finite_sum->A^M#A^N) (y:A^(M,N)finite_sum) IN
               {(x:A^M),(y':A^N) | (x:A^M) IN (s:A^M->bool) /\
                                   (y':A^N) IN (t:A^N->bool)} /\
               (\((x:A^M),(y':A^N)).
                    (pastecart:A^M->A^N->A^(M,N)finite_sum) (x:A^M)
                    (y':A^N))
               ((g:A^(M,N)finite_sum->A^M#A^N) (y:A^(M,N)finite_sum)) =
               (y:A^(M,N)finite_sum)) [6]
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "\\z:A^(M,N)finite_sum. fstcart z,sndcart z")),2,5;
  ?(f:A^M#A^N->A^(M,N)finite_sum) (g:A^(M,N)finite_sum->A^M#A^N).
      (!(x:A^M#A^N).
           (x:A^M#A^N) IN
           {(x':A^M),(y:A^N) | (x':A^M) IN (s:A^M->bool) /\
                               (y:A^N) IN (t:A^N->bool)}
           ==> (f:A^M#A^N->A^(M,N)finite_sum) (x:A^M#A^N) IN
               (s:A^M->bool) PCROSS (t:A^N->bool) /\
               (g:A^(M,N)finite_sum->A^M#A^N)
               ((f:A^M#A^N->A^(M,N)finite_sum) (x:A^M#A^N)) =
               (x:A^M#A^N)) /\
      (!(y:A^(M,N)finite_sum).
           (y:A^(M,N)finite_sum) IN (s:A^M->bool) PCROSS (t:A^N->bool)
           ==> (g:A^(M,N)finite_sum->A^M#A^N) (y:A^(M,N)finite_sum) IN
               {(x:A^M),(y':A^N) | (x:A^M) IN (s:A^M->bool) /\
                                   (y':A^N) IN (t:A^N->bool)} /\
               (f:A^M#A^N->A^(M,N)finite_sum)
               ((g:A^(M,N)finite_sum->A^M#A^N) (y:A^(M,N)finite_sum)) =
               (y:A^(M,N)finite_sum)) [7]
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "\\(x:A^M,y:A^N). pastecart x y")),2,6;
  !(k:num).
      ({(x:A^M),(y:A^N) | (x:A^M) IN (s:A^M->bool) /\
                          (y:A^N) IN (t:A^N->bool)} HAS_SIZE
       (k:num)) =
      ((s:A^M->bool) PCROSS (t:A^N->bool) HAS_SIZE (k:num)) [8]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC BIJECTIONS_HAS_SIZE_EQ),2,7;
  ({(x:A^M),(y:A^N) | (x:A^M) IN (s:A^M->bool) /\
                      (y:A^N) IN (t:A^N->bool)} HAS_SIZE
   (m:num) * (n:num)) =
  ((s:A^M->bool) PCROSS (t:A^N->bool) HAS_SIZE (m:num) * (n:num)) [9]
    by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "m * n:num"), (parse_term "k:num"))),2,8;
  {(x:A^M),(y:A^N) | (x:A^M) IN (s:A^M->bool) /\
                     (y:A^N) IN (t:A^N->bool)} HAS_SIZE
  (m:num) * (n:num)
  ==> (s:A^M->bool) PCROSS (t:A^N->bool) HAS_SIZE (m:num) * (n:num) [10]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC EQ_IMP),2,9;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP HAS_SIZE_PRODUCT))),2,10;
|miz}));;

let FINITE_PCROSS = Miz3_inline.prove
 (`!(s:A^M->bool) (t:A^N->bool).
        FINITE s /\ FINITE t ==> FINITE(s PCROSS t)`,
  ("@binding:cart.ml:639:4:FINITE_PCROSS:0", {miz|!(s:A^M->bool) (t:A^N->bool).
    (FINITE:(A^M->bool)->bool) (s:A^M->bool) /\
    (FINITE:(A^N->bool)->bool) (t:A^N->bool)
    ==> (FINITE:(A^(M,N)finite_sum->bool)->bool)
        ((s:A^M->bool) PCROSS (t:A^N->bool)) [1] by MESON_TAC [REWRITE_RULE [HAS_SIZE] HAS_SIZE_PCROSS];
|miz}));;

let FINITE_PCROSS_EQ = Miz3_inline.prove
 (`!(s:A^M->bool) (t:A^N->bool).
        FINITE(s PCROSS t) <=> s = {} \/ t = {} \/ FINITE s /\ FINITE t`,
  ("@binding:cart.ml:644:4:FINITE_PCROSS_EQ:0", {miz|!(s:A^M->bool) (t:A^N->bool).
    (FINITE:(A^(M,N)finite_sum->bool)->bool)
    ((s:A^M->bool) PCROSS (t:A^N->bool)) =
    ((s:A^M->bool) = {} \/
     (t:A^N->bool) = {} \/
     (FINITE:(A^M->bool)->bool) (s:A^M->bool) /\
     (FINITE:(A^N->bool)->bool) (t:A^N->bool)) [1]
proof
  let s be A^M->bool;
  let t be A^N->bool;
  (t:A^N->bool) = {}
  ==> (s:A^M->bool) = {}
  ==> (FINITE:(A^(M,N)finite_sum->bool)->bool)
      ((s:A^M->bool) PCROSS (t:A^N->bool)) =
      ((s:A^M->bool) = {} \/
       (t:A^N->bool) = {} \/
       (FINITE:(A^M->bool)->bool) (s:A^M->bool) /\
       (FINITE:(A^N->bool)->bool) (t:A^N->bool)) [2]
  proof
    assume (t:A^N->bool) = {} [3];
    assume (s:A^M->bool) = {} [4];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [PCROSS_EMPTY; FINITE_EMPTY]),4,3;
  ~((t:A^N->bool) = {})
  ==> (s:A^M->bool) = {}
  ==> (FINITE:(A^(M,N)finite_sum->bool)->bool)
      ((s:A^M->bool) PCROSS (t:A^N->bool)) =
      ((s:A^M->bool) = {} \/
       (t:A^N->bool) = {} \/
       (FINITE:(A^M->bool)->bool) (s:A^M->bool) /\
       (FINITE:(A^N->bool)->bool) (t:A^N->bool)) [5]
  proof
    assume ~((t:A^N->bool) = {}) [6];
    assume (s:A^M->bool) = {} [7];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [PCROSS_EMPTY; FINITE_EMPTY]),7,6;
  (t:A^N->bool) = {}
  ==> ~((s:A^M->bool) = {})
  ==> (FINITE:(A^(M,N)finite_sum->bool)->bool)
      ((s:A^M->bool) PCROSS (t:A^N->bool)) =
      ((s:A^M->bool) = {} \/
       (t:A^N->bool) = {} \/
       (FINITE:(A^M->bool)->bool) (s:A^M->bool) /\
       (FINITE:(A^N->bool)->bool) (t:A^N->bool)) [8]
  proof
    assume (t:A^N->bool) = {} [9];
    assume ~((s:A^M->bool) = {}) [10];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [PCROSS_EMPTY; FINITE_EMPTY]),10,9;
  ~((t:A^N->bool) = {})
  ==> ~((s:A^M->bool) = {})
  ==> (FINITE:(A^(M,N)finite_sum->bool)->bool)
      ((s:A^M->bool) PCROSS (t:A^N->bool)) =
      ((s:A^M->bool) = {} \/
       (t:A^N->bool) = {} \/
       (FINITE:(A^M->bool)->bool) (s:A^M->bool) /\
       (FINITE:(A^N->bool)->bool) (t:A^N->bool)) [11]
  proof
    assume ~((t:A^N->bool) = {}) [12];
    assume ~((s:A^M->bool) = {}) [13];
    (FINITE:(A^(M,N)finite_sum->bool)->bool)
    ((s:A^M->bool) PCROSS (t:A^N->bool))
    ==> (FINITE:(A^M->bool)->bool) (s:A^M->bool) [14]
    proof
      assume (FINITE:(A^(M,N)finite_sum->bool)->bool)
             ((s:A^M->bool) PCROSS (t:A^N->bool)) [15];
      !(x:A^M).
          (x:A^M) IN (s:A^M->bool)
          ==> (?(x':A^M) (y:A^N).
                   (x:A^M) = (x':A^M) /\
                   (x':A^M) IN (s:A^M->bool) /\
                   (y:A^N) IN (t:A^N->bool)) [16]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM SET_TAC []),13,12,15;
      !(x:A^M).
          (x:A^M) IN (s:A^M->bool)
          ==> (?(x':A^M) (y:A^N).
                   (x:A^M) =
                   (fstcart:A^(M,N)finite_sum->A^M)
                   ((pastecart:A^M->A^N->A^(M,N)finite_sum) (x':A^M)
                   (y:A^N)) /\
                   (pastecart:A^M->A^N->A^(M,N)finite_sum) (x':A^M)
                   (y:A^N) IN
                   (s:A^M->bool) PCROSS (t:A^N->bool)) [17]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [PASTECART_IN_PCROSS; FSTCART_PASTECART; SNDCART_PASTECART]),13,12,15,16;
      (FINITE:(A^M->bool)->bool)
      ((IMAGE:(A^(M,N)finite_sum->A^M)->(A^(M,N)finite_sum->bool)->A^M->bool)
       (fstcart:A^(M,N)finite_sum->A^M)
      ((s:A^M->bool) PCROSS (t:A^N->bool))) /\
      (s:A^M->bool) SUBSET
      (IMAGE:(A^(M,N)finite_sum->A^M)->(A^(M,N)finite_sum->bool)->A^M->bool)
      (fstcart:A^(M,N)finite_sum->A^M)
      ((s:A^M->bool) PCROSS (t:A^N->bool)) [18]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [FINITE_IMAGE; SUBSET; IN_IMAGE; EXISTS_PASTECART]),13,12,15,17;
      ?(t:A^M->bool).
          (FINITE:(A^M->bool)->bool) (t:A^M->bool) /\
          (s:A^M->bool) SUBSET (t:A^M->bool) [19]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC
  (parse_term "IMAGE fstcart ((s PCROSS t):A^(M,N)finite_sum->bool)")),13,12,15,18;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),13,12,15,19;
    (FINITE:(A^(M,N)finite_sum->bool)->bool)
    ((s:A^M->bool) PCROSS (t:A^N->bool))
    ==> (FINITE:(A^N->bool)->bool) (t:A^N->bool) [20]
    proof
      assume (FINITE:(A^(M,N)finite_sum->bool)->bool)
             ((s:A^M->bool) PCROSS (t:A^N->bool)) [21];
      !(x:A^N).
          (x:A^N) IN (t:A^N->bool)
          ==> (?(x':A^M) (y:A^N).
                   (x:A^N) = (y:A^N) /\
                   (x':A^M) IN (s:A^M->bool) /\
                   (y:A^N) IN (t:A^N->bool)) [22]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM SET_TAC []),13,12,21;
      !(x:A^N).
          (x:A^N) IN (t:A^N->bool)
          ==> (?(x':A^M) (y:A^N).
                   (x:A^N) =
                   (sndcart:A^(M,N)finite_sum->A^N)
                   ((pastecart:A^M->A^N->A^(M,N)finite_sum) (x':A^M)
                   (y:A^N)) /\
                   (pastecart:A^M->A^N->A^(M,N)finite_sum) (x':A^M)
                   (y:A^N) IN
                   (s:A^M->bool) PCROSS (t:A^N->bool)) [23]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [PASTECART_IN_PCROSS; FSTCART_PASTECART; SNDCART_PASTECART]),13,12,21,22;
      (FINITE:(A^N->bool)->bool)
      ((IMAGE:(A^(M,N)finite_sum->A^N)->(A^(M,N)finite_sum->bool)->A^N->bool)
       (sndcart:A^(M,N)finite_sum->A^N)
      ((s:A^M->bool) PCROSS (t:A^N->bool))) /\
      (t:A^N->bool) SUBSET
      (IMAGE:(A^(M,N)finite_sum->A^N)->(A^(M,N)finite_sum->bool)->A^N->bool)
      (sndcart:A^(M,N)finite_sum->A^N)
      ((s:A^M->bool) PCROSS (t:A^N->bool)) [24]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [FINITE_IMAGE; SUBSET; IN_IMAGE; EXISTS_PASTECART]),13,12,21,23;
      ?(t':A^N->bool).
          (FINITE:(A^N->bool)->bool) (t':A^N->bool) /\
          (t:A^N->bool) SUBSET (t':A^N->bool) [25]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC
  (parse_term "IMAGE sndcart ((s PCROSS t):A^(M,N)finite_sum->bool)")),13,12,21,24;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),13,12,21,25;
    (FINITE:(A^(M,N)finite_sum->bool)->bool)
    ((s:A^M->bool) PCROSS (t:A^N->bool))
    ==> (FINITE:(A^M->bool)->bool) (s:A^M->bool) /\
        (FINITE:(A^N->bool)->bool) (t:A^N->bool) [26]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (REPEAT STRIP_TAC),13,12,14,20;
    (FINITE:(A^M->bool)->bool) (s:A^M->bool) /\
    (FINITE:(A^N->bool)->bool) (t:A^N->bool)
    ==> (FINITE:(A^(M,N)finite_sum->bool)->bool)
        ((s:A^M->bool) PCROSS (t:A^N->bool)) [27]
      by MIZ3_HOL_CONTEXT [""; ""] (SIMP_TAC [FINITE_PCROSS]),13,12;
    (FINITE:(A^(M,N)finite_sum->bool)->bool)
    ((s:A^M->bool) PCROSS (t:A^N->bool)) =
    ((FINITE:(A^M->bool)->bool) (s:A^M->bool) /\
     (FINITE:(A^N->bool)->bool) (t:A^N->bool)) [28]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (EQ_TAC),13,12,26,27;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [PCROSS_EMPTY; FINITE_EMPTY]),13,12,28;
qed
  by MIZ3_HOL_BRANCHES [] 4 (MAP_EVERY ASM_CASES_TAC
  [parse_term "s:A^M->bool = {}"; parse_term "t:A^N->bool = {}"]),2,5,8,11;
|miz}));;

let IMAGE_FSTCART_PCROSS = Miz3_inline.prove
 (`!s:real^M->bool t:real^N->bool.
        IMAGE fstcart (s PCROSS t) = if t = {} then {} else s`,
  ("@binding:cart.ml:658:4:IMAGE_FSTCART_PCROSS:0", {miz|!(s:real^M->bool) (t:real^N->bool).
    (IMAGE:(real^(M,N)finite_sum->real^M)->(real^(M,N)finite_sum->bool)->real^M->bool)
    (fstcart:real^(M,N)finite_sum->real^M)
    ((s:real^M->bool) PCROSS (t:real^N->bool)) =
    (if (t:real^N->bool) = {} then {} else (s:real^M->bool)) [1]
proof
  !(t:real^N->bool) (s:real^M->bool).
      (IMAGE:(real^(M,N)finite_sum->real^M)->(real^(M,N)finite_sum->bool)->real^M->bool)
      (fstcart:real^(M,N)finite_sum->real^M)
      ((s:real^M->bool) PCROSS (t:real^N->bool)) =
      (if (t:real^N->bool) = {} then {} else (s:real^M->bool)) [2]
  proof
    let t be real^N->bool;
    let s be real^M->bool;
    (t:real^N->bool) = {}
    ==> (IMAGE:(real^(M,N)finite_sum->real^M)->(real^(M,N)finite_sum->bool)->real^M->bool)
        (fstcart:real^(M,N)finite_sum->real^M)
        ((s:real^M->bool) PCROSS (t:real^N->bool)) =
        {} [3]
    proof
      assume (t:real^N->bool) = {} [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [PCROSS_EMPTY; IMAGE_CLAUSES]),4;
    ~((t:real^N->bool) = {})
    ==> (IMAGE:(real^(M,N)finite_sum->real^M)->(real^(M,N)finite_sum->bool)->real^M->bool)
        (fstcart:real^(M,N)finite_sum->real^M)
        ((s:real^M->bool) PCROSS (t:real^N->bool)) =
        (s:real^M->bool) [5]
    proof
      assume ~((t:real^N->bool) = {}) [6];
      !(x:real^M).
          (?(x':real^M) (y:real^N).
               (x':real^M) IN (s:real^M->bool) /\
               (y:real^N) IN (t:real^N->bool) /\
               (x:real^M) = (x':real^M)) =
          ((x:real^M) IN (s:real^M->bool)) [7]
        by MIZ3_HOL_CONTEXT [""] (ASM SET_TAC []),6;
      !(x:real^M).
          (?(x':real^(M,N)finite_sum).
               (x':real^(M,N)finite_sum) IN
               (s:real^M->bool) PCROSS (t:real^N->bool) /\
               (x:real^M) =
               (fstcart:real^(M,N)finite_sum->real^M)
               (x':real^(M,N)finite_sum)) =
          ((x:real^M) IN (s:real^M->bool)) [8]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXISTS_IN_PCROSS; FSTCART_PASTECART]),6,7;
      !(x:real^M).
          (?(x':real^(M,N)finite_sum).
               (x:real^M) =
               (fstcart:real^(M,N)finite_sum->real^M)
               (x':real^(M,N)finite_sum) /\
               (x':real^(M,N)finite_sum) IN
               (s:real^M->bool) PCROSS (t:real^N->bool)) =
          ((x:real^M) IN (s:real^M->bool)) [9]
        by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [CONJ_SYM]),6,8;
      (IMAGE:(real^(M,N)finite_sum->real^M)->(real^(M,N)finite_sum->bool)->real^M->bool)
      (fstcart:real^(M,N)finite_sum->real^M)
      ((s:real^M->bool) PCROSS (t:real^N->bool)) =
      (s:real^M->bool) [10]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXTENSION; IN_IMAGE]),6,9;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [PCROSS_EMPTY; IMAGE_CLAUSES]),6,10;
  qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let IMAGE_SNDCART_PCROSS = Miz3_inline.prove
 (`!s:real^M->bool t:real^N->bool.
        IMAGE sndcart (s PCROSS t) = if s = {} then {} else t`,
  ("@binding:cart.ml:666:4:IMAGE_SNDCART_PCROSS:0", {miz|!(s:real^M->bool) (t:real^N->bool).
    (IMAGE:(real^(M,N)finite_sum->real^N)->(real^(M,N)finite_sum->bool)->real^N->bool)
    (sndcart:real^(M,N)finite_sum->real^N)
    ((s:real^M->bool) PCROSS (t:real^N->bool)) =
    (if (s:real^M->bool) = {} then {} else (t:real^N->bool)) [1]
proof
  let s be real^M->bool;
  let t be real^N->bool;
  (s:real^M->bool) = {}
  ==> (IMAGE:(real^(M,N)finite_sum->real^N)->(real^(M,N)finite_sum->bool)->real^N->bool)
      (sndcart:real^(M,N)finite_sum->real^N)
      ((s:real^M->bool) PCROSS (t:real^N->bool)) =
      {} [2]
  proof
    assume (s:real^M->bool) = {} [3];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [PCROSS_EMPTY; IMAGE_CLAUSES]),3;
  ~((s:real^M->bool) = {})
  ==> (IMAGE:(real^(M,N)finite_sum->real^N)->(real^(M,N)finite_sum->bool)->real^N->bool)
      (sndcart:real^(M,N)finite_sum->real^N)
      ((s:real^M->bool) PCROSS (t:real^N->bool)) =
      (t:real^N->bool) [4]
  proof
    assume ~((s:real^M->bool) = {}) [5];
    !(x:real^N).
        (?(x':real^M) (y:real^N).
             (x':real^M) IN (s:real^M->bool) /\
             (y:real^N) IN (t:real^N->bool) /\
             (x:real^N) = (y:real^N)) =
        ((x:real^N) IN (t:real^N->bool)) [6]
      by MIZ3_HOL_CONTEXT [""] (ASM SET_TAC []),5;
    !(x:real^N).
        (?(x':real^(M,N)finite_sum).
             (x':real^(M,N)finite_sum) IN
             (s:real^M->bool) PCROSS (t:real^N->bool) /\
             (x:real^N) =
             (sndcart:real^(M,N)finite_sum->real^N)
             (x':real^(M,N)finite_sum)) =
        ((x:real^N) IN (t:real^N->bool)) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXISTS_IN_PCROSS; SNDCART_PASTECART]),5,6;
    !(x:real^N).
        (?(x':real^(M,N)finite_sum).
             (x:real^N) =
             (sndcart:real^(M,N)finite_sum->real^N)
             (x':real^(M,N)finite_sum) /\
             (x':real^(M,N)finite_sum) IN
             (s:real^M->bool) PCROSS (t:real^N->bool)) =
        ((x:real^N) IN (t:real^N->bool)) [8]
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [CONJ_SYM]),5,7;
    (IMAGE:(real^(M,N)finite_sum->real^N)->(real^(M,N)finite_sum->bool)->real^N->bool)
    (sndcart:real^(M,N)finite_sum->real^N)
    ((s:real^M->bool) PCROSS (t:real^N->bool)) =
    (t:real^N->bool) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXTENSION; IN_IMAGE]),5,8;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [PCROSS_EMPTY; IMAGE_CLAUSES]),5,9;
qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,4;
|miz}));;

let PCROSS_INTER = Miz3_inline.prove
 (`(!(s:A^M->bool) (t:A^N->bool) u.
        s PCROSS (t INTER u) = (s PCROSS t) INTER (s PCROSS u)) /\
   (!(s:A^M->bool) t (u:A^N->bool).
        (s INTER t) PCROSS u = (s PCROSS u) INTER (t PCROSS u))`,
  ("@binding:cart.ml:674:4:PCROSS_INTER:0", {miz|(!(s:A^M->bool) (t:A^N->bool) (u:A^N->bool).
     (s:A^M->bool) PCROSS ((t:A^N->bool) INTER (u:A^N->bool)) =
     (s:A^M->bool) PCROSS (t:A^N->bool) INTER
     (s:A^M->bool) PCROSS (u:A^N->bool)) /\
(!(s:A^M->bool) (t:A^M->bool) (u:A^N->bool).
     ((s:A^M->bool) INTER (t:A^M->bool)) PCROSS (u:A^N->bool) =
     (s:A^M->bool) PCROSS (u:A^N->bool) INTER
     (t:A^M->bool) PCROSS (u:A^N->bool)) [1]
proof
  !(t:A^N->bool) (u:A^N->bool) (x:A^M) (s:A^M->bool) (y:A^N).
      ((x:A^M) IN (s:A^M->bool) /\
       (y:A^N) IN (t:A^N->bool) /\
       (y:A^N) IN (u:A^N->bool)) =
      (((x:A^M) IN (s:A^M->bool) /\ (y:A^N) IN (t:A^N->bool)) /\
       (x:A^M) IN (s:A^M->bool) /\
       (y:A^N) IN (u:A^N->bool)) [2]
  proof
    let t u be A^N->bool;
    let x be A^M;
    let s be A^M->bool;
    let y be A^N;
  qed by CONV_TAC TAUT;
  !(s:A^M->bool) (t:A^M->bool) (x:A^M) (y:A^N) (u:A^N->bool).
      (((x:A^M) IN (s:A^M->bool) /\ (x:A^M) IN (t:A^M->bool)) /\
       (y:A^N) IN (u:A^N->bool)) =
      (((x:A^M) IN (s:A^M->bool) /\ (y:A^N) IN (u:A^N->bool)) /\
       (x:A^M) IN (t:A^M->bool) /\
       (y:A^N) IN (u:A^N->bool)) [3]
  proof
    let s t be A^M->bool;
    let x be A^M;
    let y be A^N;
    let u be A^N->bool;
  qed by CONV_TAC TAUT;
  (!(s:A^M->bool) (t:A^N->bool) (u:A^N->bool) (x:A^M) (y:A^N).
       ((x:A^M) IN (s:A^M->bool) /\
        (y:A^N) IN (t:A^N->bool) /\
        (y:A^N) IN (u:A^N->bool)) =
       (((x:A^M) IN (s:A^M->bool) /\ (y:A^N) IN (t:A^N->bool)) /\
        (x:A^M) IN (s:A^M->bool) /\
        (y:A^N) IN (u:A^N->bool))) /\
  (!(s:A^M->bool) (t:A^M->bool) (u:A^N->bool) (x:A^M) (y:A^N).
       (((x:A^M) IN (s:A^M->bool) /\ (x:A^M) IN (t:A^M->bool)) /\
        (y:A^N) IN (u:A^N->bool)) =
       (((x:A^M) IN (s:A^M->bool) /\ (y:A^N) IN (u:A^N->bool)) /\
        (x:A^M) IN (t:A^M->bool) /\
        (y:A^N) IN (u:A^N->bool))) [4]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXTENSION; FORALL_PASTECART; IN_INTER; PASTECART_IN_PCROSS]),4;
|miz}));;

let PCROSS_UNION = Miz3_inline.prove
 (`(!(s:A^M->bool) (t:A^N->bool) u.
        s PCROSS (t UNION u) = (s PCROSS t) UNION (s PCROSS u)) /\
   (!(s:A^M->bool) t (u:A^N->bool).
        (s UNION t) PCROSS u = (s PCROSS u) UNION (t PCROSS u))`,
  ("@binding:cart.ml:682:4:PCROSS_UNION:0", {miz|(!(s:A^M->bool) (t:A^N->bool) (u:A^N->bool).
     (s:A^M->bool) PCROSS ((t:A^N->bool) UNION (u:A^N->bool)) =
     (s:A^M->bool) PCROSS (t:A^N->bool) UNION
     (s:A^M->bool) PCROSS (u:A^N->bool)) /\
(!(s:A^M->bool) (t:A^M->bool) (u:A^N->bool).
     ((s:A^M->bool) UNION (t:A^M->bool)) PCROSS (u:A^N->bool) =
     (s:A^M->bool) PCROSS (u:A^N->bool) UNION
     (t:A^M->bool) PCROSS (u:A^N->bool)) [1]
proof
  !(t:A^N->bool) (u:A^N->bool) (x:A^M) (s:A^M->bool) (y:A^N).
      ((x:A^M) IN (s:A^M->bool) /\
       ((y:A^N) IN (t:A^N->bool) \/ (y:A^N) IN (u:A^N->bool))) =
      ((x:A^M) IN (s:A^M->bool) /\ (y:A^N) IN (t:A^N->bool) \/
       (x:A^M) IN (s:A^M->bool) /\ (y:A^N) IN (u:A^N->bool)) [2]
  proof
    let t u be A^N->bool;
    let x be A^M;
    let s be A^M->bool;
    let y be A^N;
  qed by CONV_TAC TAUT;
  !(s:A^M->bool) (t:A^M->bool) (x:A^M) (y:A^N) (u:A^N->bool).
      (((x:A^M) IN (s:A^M->bool) \/ (x:A^M) IN (t:A^M->bool)) /\
       (y:A^N) IN (u:A^N->bool)) =
      ((x:A^M) IN (s:A^M->bool) /\ (y:A^N) IN (u:A^N->bool) \/
       (x:A^M) IN (t:A^M->bool) /\ (y:A^N) IN (u:A^N->bool)) [3]
  proof
    let s t be A^M->bool;
    let x be A^M;
    let y be A^N;
    let u be A^N->bool;
  qed by CONV_TAC TAUT;
  (!(s:A^M->bool) (t:A^N->bool) (u:A^N->bool) (x:A^M) (y:A^N).
       ((x:A^M) IN (s:A^M->bool) /\
        ((y:A^N) IN (t:A^N->bool) \/ (y:A^N) IN (u:A^N->bool))) =
       ((x:A^M) IN (s:A^M->bool) /\ (y:A^N) IN (t:A^N->bool) \/
        (x:A^M) IN (s:A^M->bool) /\ (y:A^N) IN (u:A^N->bool))) /\
  (!(s:A^M->bool) (t:A^M->bool) (u:A^N->bool) (x:A^M) (y:A^N).
       (((x:A^M) IN (s:A^M->bool) \/ (x:A^M) IN (t:A^M->bool)) /\
        (y:A^N) IN (u:A^N->bool)) =
       ((x:A^M) IN (s:A^M->bool) /\ (y:A^N) IN (u:A^N->bool) \/
        (x:A^M) IN (t:A^M->bool) /\ (y:A^N) IN (u:A^N->bool))) [4]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXTENSION; FORALL_PASTECART; IN_UNION; PASTECART_IN_PCROSS]),4;
|miz}));;

let PCROSS_DIFF = Miz3_inline.prove
 (`(!(s:A^M->bool) (t:A^N->bool) u.
        s PCROSS (t DIFF u) = (s PCROSS t) DIFF (s PCROSS u)) /\
   (!(s:A^M->bool) t (u:A^N->bool).
        (s DIFF t) PCROSS u = (s PCROSS u) DIFF (t PCROSS u))`,
  ("@binding:cart.ml:690:4:PCROSS_DIFF:0", {miz|((((/\) :bool->bool->bool)
  (((!) :((A^M->bool)->bool)->bool)
   (\(s :A^M->bool).
    (((!) :((A^N->bool)->bool)->bool)
     (\(t :A^N->bool).
      (((!) :((A^N->bool)->bool)->bool)
       (\(u :A^N->bool).
        ((((=) :(A^(M,N)finite_sum->bool)->(A^(M,N)finite_sum->bool)->bool)
          ((((PCROSS) :(A^M->bool)->(A^N->bool)->A^(M,N)finite_sum->bool)
            (s :A^M->bool))
           ((((DIFF) :(A^N->bool)->(A^N->bool)->A^N->bool)
             (t :A^N->bool)) (u :A^N->bool))))
         ((((DIFF) :(A^(M,N)finite_sum->bool)->(A^(M,N)finite_sum->bool)->A^(M,N)finite_sum->bool)
           ((((PCROSS) :(A^M->bool)->(A^N->bool)->A^(M,N)finite_sum->bool)
             (s :A^M->bool)) (t :A^N->bool)))
          ((((PCROSS) :(A^M->bool)->(A^N->bool)->A^(M,N)finite_sum->bool)
            (s :A^M->bool)) (u :A^N->bool)))))))))))
 (((!) :((A^M->bool)->bool)->bool)
  (\(s :A^M->bool).
   (((!) :((A^M->bool)->bool)->bool)
    (\(t :A^M->bool).
     (((!) :((A^N->bool)->bool)->bool)
      (\(u :A^N->bool).
       ((((=) :(A^(M,N)finite_sum->bool)->(A^(M,N)finite_sum->bool)->bool)
         ((((PCROSS) :(A^M->bool)->(A^N->bool)->A^(M,N)finite_sum->bool)
           ((((DIFF) :(A^M->bool)->(A^M->bool)->A^M->bool)
             (s :A^M->bool)) (t :A^M->bool))) (u :A^N->bool)))
        ((((DIFF) :(A^(M,N)finite_sum->bool)->(A^(M,N)finite_sum->bool)->A^(M,N)finite_sum->bool)
          ((((PCROSS) :(A^M->bool)->(A^N->bool)->A^(M,N)finite_sum->bool)
            (s :A^M->bool)) (u :A^N->bool)))
         ((((PCROSS) :(A^M->bool)->(A^N->bool)->A^(M,N)finite_sum->bool)
           (t :A^M->bool)) (u :A^N->bool)))))))))))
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
  ("@binding:cart.ml:698:4:INTER_PCROSS:0", {miz|!(s:A^M->bool) (s':A^M->bool) (t:A^N->bool) (t':A^N->bool).
    (s:A^M->bool) PCROSS (t:A^N->bool) INTER
    (s':A^M->bool) PCROSS (t':A^N->bool) =
    ((s:A^M->bool) INTER (s':A^M->bool)) PCROSS
    ((t:A^N->bool) INTER (t':A^N->bool)) [1]
proof
  !(s:A^M->bool) (s':A^M->bool) (t:A^N->bool) (t':A^N->bool) (x:A^M) (y:A^N).
      (((x:A^M) IN (s:A^M->bool) /\ (y:A^N) IN (t:A^N->bool)) /\
       (x:A^M) IN (s':A^M->bool) /\
       (y:A^N) IN (t':A^N->bool)) =
      (((x:A^M) IN (s:A^M->bool) /\ (x:A^M) IN (s':A^M->bool)) /\
       (y:A^N) IN (t:A^N->bool) /\
       (y:A^N) IN (t':A^N->bool)) [2] by CONV_TAC TAUT;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXTENSION; IN_INTER; FORALL_PASTECART; PASTECART_IN_PCROSS]),2;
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
  ("@binding:cart.ml:729:4:DISJOINT_PCROSS:0", {miz|!(s:A^M->bool) (t:A^N->bool) (s':A^M->bool) (t':A^N->bool).
    (DISJOINT:(A^(M,N)finite_sum->bool)->(A^(M,N)finite_sum->bool)->bool)
    ((s:A^M->bool) PCROSS (t:A^N->bool))
    ((s':A^M->bool) PCROSS (t':A^N->bool)) =
    ((DISJOINT:(A^M->bool)->(A^M->bool)->bool) (s:A^M->bool)
     (s':A^M->bool) \/
     (DISJOINT:(A^N->bool)->(A^N->bool)->bool) (t:A^N->bool)
     (t':A^N->bool)) [1] by REWRITE_TAC [DISJOINT; INTER_PCROSS; PCROSS_EQ_EMPTY];
|miz}));;

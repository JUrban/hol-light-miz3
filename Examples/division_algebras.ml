(* ========================================================================= *)
(* Some nonexistence proofs for division algebras in higher dimensions.      *)
(* This does not (yet...) include the much more difficult restriction from   *)
(* Bott-Milnor-Kervaire to 1, 2, 4 or 8 dimensions, but does have these:     *)
(*                                                                           *)
(*  - Any division algebra must have even (or 1) dimension. This is simple   *)
(*    linear algebra, but given that Hamilton tried hard to find an example  *)
(*    in 3 dimensions, it's perhaps not completely trivial.                  *)
(*                                                                           *)
(*  - Any commutative division algebra must have dimension 1 or 2. This is   *)
(*    originally due to Hopf.                                                *)
(*                                                                           *)
(*  - Any associative division algebra must have dimension 1, 2 or 4. This   *)
(*    goes back to Frobenius.                                                *)
(*                                                                           *)
(* It would need only a little more work to show that the 2-dim and 4-dim    *)
(* examples in the latter must be isomorphic to complexes or quaternions.    *)
(* Most of the required reasoning is already buried inside the proofs, and   *)
(* the structures themselves are both available in the libraries:            *)
(*                                                                           *)
(*      Multivariate/make_complex.ml --- the complex numbers                 *)
(*      Quaternions/make.ml          --- the quaternions                     *)
(* ------------------------------------------------------------------------- *)

needs "Multivariate/moretop.ml";;

(* ------------------------------------------------------------------------- *)
(* First the easy fact that any division algebra must have even dimension    *)
(* (or trivially 1). This essentially follows from the fact that every       *)
(* linear operator has an eigenvector when the dimension is odd. One proof   *)
(* would be that the characteristic polynomial has odd degree and hence has  *)
(* a root, but we get it from a convenient topological generalization.       *)
(* ------------------------------------------------------------------------- *)

let DIVISION_ALGEBRA = Miz3_inline.prove
 (`!m:real^N->real^N->real^N.
        bilinear m /\ (!x y. m x y = vec 0 ==> x = vec 0 \/ y = vec 0)
        ==> dimindex(:N) = 1 \/ EVEN(dimindex(:N))`,
  ("@binding:Examples/division_algebras.ml:35:4:DIVISION_ALGEBRA:0", {miz|!(m:real^N->real^N->real^N).
    (bilinear:(real^N->real^N->real^N)->bool)
    (m:real^N->real^N->real^N) /\
    (!(x:real^N) (y:real^N).
         (m:real^N->real^N->real^N) (x:real^N) (y:real^N) =
         (vec:num->real^N) 0
         ==> (x:real^N) = (vec:num->real^N) 0 \/
             (y:real^N) = (vec:num->real^N) 0)
    ==> (dimindex:(N->bool)->num) (:N) = 1 \/
        (EVEN:num->bool) ((dimindex:(N->bool)->num) (:N)) [1]
proof
  !(m:real^N->real^N->real^N).
      (!(x:real^N) (y:real^N).
           (m:real^N->real^N->real^N) (x:real^N) (y:real^N) =
           (vec:num->real^N) 0
           ==> (x:real^N) = (vec:num->real^N) 0 \/
               (y:real^N) = (vec:num->real^N) 0)
      ==> (!(y:real^N) (c:real) (x:real^N).
               (m:real^N->real^N->real^N) ((c:real) % (x:real^N))
               (y:real^N) =
               (c:real) %
               (m:real^N->real^N->real^N) (x:real^N) (y:real^N))
      ==> (!(y:real^N) (x:real^N) (y':real^N).
               (m:real^N->real^N->real^N)
               ((vector_add:real^N->real^N->real^N) (x:real^N)
               (y':real^N))
               (y:real^N) =
               (vector_add:real^N->real^N->real^N)
               ((m:real^N->real^N->real^N) (x:real^N) (y:real^N))
               ((m:real^N->real^N->real^N) (y':real^N) (y:real^N)))
      ==> (!(x:real^N) (c:real) (x':real^N).
               (m:real^N->real^N->real^N) (x:real^N)
               ((c:real) % (x':real^N)) =
               (c:real) %
               (m:real^N->real^N->real^N) (x:real^N) (x':real^N))
      ==> (!(x:real^N) (x':real^N) (y:real^N).
               (m:real^N->real^N->real^N) (x:real^N)
               ((vector_add:real^N->real^N->real^N) (x':real^N)
               (y:real^N)) =
               (vector_add:real^N->real^N->real^N)
               ((m:real^N->real^N->real^N) (x:real^N) (x':real^N))
               ((m:real^N->real^N->real^N) (x:real^N) (y:real^N)))
      ==> (dimindex:(N->bool)->num) (:N) = 1 \/
          (EVEN:num->bool) ((dimindex:(N->bool)->num) (:N)) [2]
  proof
    let m be real^N->real^N->real^N;
    assume !(x:real^N) (y:real^N).
               (m:real^N->real^N->real^N) (x:real^N) (y:real^N) =
               (vec:num->real^N) 0
               ==> (x:real^N) = (vec:num->real^N) 0 \/
                   (y:real^N) = (vec:num->real^N) 0 [3];
    assume !(y:real^N) (c:real) (x:real^N).
               (m:real^N->real^N->real^N) ((c:real) % (x:real^N))
               (y:real^N) =
               (c:real) %
               (m:real^N->real^N->real^N) (x:real^N) (y:real^N) [4];
    assume !(y:real^N) (x:real^N) (y':real^N).
               (m:real^N->real^N->real^N)
               ((vector_add:real^N->real^N->real^N) (x:real^N)
               (y':real^N))
               (y:real^N) =
               (vector_add:real^N->real^N->real^N)
               ((m:real^N->real^N->real^N) (x:real^N) (y:real^N))
               ((m:real^N->real^N->real^N) (y':real^N) (y:real^N)) [5];
    assume !(x:real^N) (c:real) (x':real^N).
               (m:real^N->real^N->real^N) (x:real^N)
               ((c:real) % (x':real^N)) =
               (c:real) %
               (m:real^N->real^N->real^N) (x:real^N) (x':real^N) [6];
    assume !(x:real^N) (x':real^N) (y:real^N).
               (m:real^N->real^N->real^N) (x:real^N)
               ((vector_add:real^N->real^N->real^N) (x':real^N)
               (y:real^N)) =
               (vector_add:real^N->real^N->real^N)
               ((m:real^N->real^N->real^N) (x:real^N) (x':real^N))
               ((m:real^N->real^N->real^N) (x:real^N) (y:real^N)) [7];
    (dimindex:(N->bool)->num) (:N) = 1
    ==> (dimindex:(N->bool)->num) (:N) = 1 \/
    (EVEN:num->bool) ((dimindex:(N->bool)->num) (:N)) [8]
    proof
      assume (dimindex:(N->bool)->num) (:N) = 1 [9];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),7,6,5,4,3,9;
    ~((dimindex:(N->bool)->num) (:N) = 1)
    ==> (dimindex:(N->bool)->num) (:N) = 1 \/
    (EVEN:num->bool) ((dimindex:(N->bool)->num) (:N)) [10]
    proof
      assume ~((dimindex:(N->bool)->num) (:N) = 1) [11];
      2 <= (dimindex:(N->bool)->num) (:N)
      ==> (EVEN:num->bool) ((dimindex:(N->bool)->num) (:N)) [12]
      proof
        assume 2 <= (dimindex:(N->bool)->num) (:N) [13];
        !(x:real^N) (y:real^N).
            (m:real^N->real^N->real^N) ((basis:num->real^N) 1)
            (x:real^N) =
            (m:real^N->real^N->real^N) ((basis:num->real^N) 1)
            (y:real^N)
            ==> (x:real^N) = (y:real^N) [14]
        proof
          let x y be real^N;
          (m:real^N->real^N->real^N) ((basis:num->real^N) 1) (x:real^N) =
          (m:real^N->real^N->real^N) ((basis:num->real^N) 1) (y:real^N)
          ==> (x:real^N) = (y:real^N) [15]
          proof
            assume (m:real^N->real^N->real^N) ((basis:num->real^N) 1)
                   (x:real^N) =
                   (m:real^N->real^N->real^N) ((basis:num->real^N) 1)
                   (y:real^N) [16];
            (m:real^N->real^N->real^N) ((basis:num->real^N) 1)
            ((vector_add:real^N->real^N->real^N) (x:real^N)
            ((real_neg:real->real) ((real_of_num:num->real)1) %
             (y:real^N))) =
            (vec:num->real^N) 0 [17]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC
  [VECTOR_ARITH (parse_term "x + --(&1) % y:real^N = vec 0 <=> x = y")]),7,6,5,4,11,13,16;
            (basis:num->real^N) 1 = (vec:num->real^N) 0 \/
            (vector_add:real^N->real^N->real^N) (x:real^N)
            ((real_neg:real->real) ((real_of_num:num->real)1) %
             (y:real^N)) =
            (vec:num->real^N) 0 [18]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),7,6,5,4,3,11,13,16,17;
            (vector_add:real^N->real^N->real^N) (x:real^N)
            ((real_neg:real->real) ((real_of_num:num->real)1) %
             (y:real^N)) =
            (vec:num->real^N) 0
            ==> (x:real^N) = (y:real^N) [19]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC
  [VECTOR_ARITH (parse_term "x + --(&1) % y:real^N = vec 0 <=> x = y")]),7,6,5,4,3,11,13,16;
            (basis:num->real^N) 1 = (vec:num->real^N) 0 \/
            (vector_add:real^N->real^N->real^N) (x:real^N)
            ((real_neg:real->real) ((real_of_num:num->real)1) %
             (y:real^N)) =
            (vec:num->real^N) 0
            ==> (x:real^N) = (y:real^N) [20]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [BASIS_NONZERO; LE_REFL; DIMINDEX_GE_1]),7,6,5,4,3,11,13,16,19;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "basis 1:real^N = vec 0 \\/ x + --(&1) % y:real^N = vec 0")
  MP_TAC),7,6,5,4,3,11,13,16,18,20;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),7,6,5,4,3,11,13,15;
        (linear:(real^N->real^N)->bool)
        (\(_3949729:real^N).
             (m:real^N->real^N->real^N) ((basis:num->real^N) 1)
             (_3949729:real^N)) /\
        (!(x:real^N) (y:real^N).
             (m:real^N->real^N->real^N) ((basis:num->real^N) 1)
             (x:real^N) =
             (m:real^N->real^N->real^N) ((basis:num->real^N) 1)
             (y:real^N)
             ==> (x:real^N) = (y:real^N)) [21]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [linear]),7,6,5,4,3,11,13,14;
        ?(g:real^N->real^N).
            (linear:(real^N->real^N)->bool) (g:real^N->real^N) /\
            (!(x:real^N).
                 (g:real^N->real^N)
                 ((m:real^N->real^N->real^N) ((basis:num->real^N) 1)
                 (x:real^N)) =
                 (x:real^N)) /\
            (!(x:real^N).
                 (m:real^N->real^N->real^N) ((basis:num->real^N) 1)
                 ((g:real^N->real^N) (x:real^N)) =
                 (x:real^N)) [22]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LINEAR_INJECTIVE_ISOMORPHISM),7,6,5,4,3,11,13,21;
        !(g:real^N->real^N).
            (!(x:real^N).
                 (m:real^N->real^N->real^N) ((basis:num->real^N) 1)
                 ((g:real^N->real^N) (x:real^N)) =
                 (x:real^N))
            ==> (!(x:real^N).
                     (g:real^N->real^N)
                     ((m:real^N->real^N->real^N)
                      ((basis:num->real^N) 1)
                     (x:real^N)) =
                     (x:real^N))
            ==> (linear:(real^N->real^N)->bool) (g:real^N->real^N)
            ==> ~(ODD:num->bool) ((dimindex:(N->bool)->num) (:N)) [23]
        proof
          let g be real^N->real^N;
          assume !(x:real^N).
                     (m:real^N->real^N->real^N) ((basis:num->real^N) 1)
                     ((g:real^N->real^N) (x:real^N)) =
                     (x:real^N) [24];
          assume !(x:real^N).
                     (g:real^N->real^N)
                     ((m:real^N->real^N->real^N)
                      ((basis:num->real^N) 1)
                     (x:real^N)) =
                     (x:real^N) [25];
          assume (linear:(real^N->real^N)->bool) (g:real^N->real^N) [26];
          (g:real^N->real^N) continuous_on
          (sphere:real^N#real->real^N->bool)
          ((vec:num->real^N) 0,(real_of_num:num->real)1) [27]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LINEAR_CONTINUOUS_ON),7,6,5,4,3,11,13,26,25,24,26;
          (linear:(real^N->real^N)->bool)
          ((m:real^N->real^N->real^N) ((basis:num->real^N) 2)) [28]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [linear]),7,6,5,4,3,11,13,26,25,24;
          (m:real^N->real^N->real^N) ((basis:num->real^N) 2) continuous_on
          (IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
          (g:real^N->real^N)
          ((sphere:real^N#real->real^N->bool)
          ((vec:num->real^N) 0,(real_of_num:num->real)1)) [29]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LINEAR_CONTINUOUS_ON),7,6,5,4,3,11,13,26,25,24,28;
          (g:real^N->real^N) continuous_on
          (sphere:real^N#real->real^N->bool)
          ((vec:num->real^N) 0,(real_of_num:num->real)1) /\
          (m:real^N->real^N->real^N) ((basis:num->real^N) 2) continuous_on
          (IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
          (g:real^N->real^N)
          ((sphere:real^N#real->real^N->bool)
          ((vec:num->real^N) 0,(real_of_num:num->real)1)) [30]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),7,6,5,4,3,11,13,26,25,24,27,29;
          (m:real^N->real^N->real^N) ((basis:num->real^N) 2) o
          (g:real^N->real^N) continuous_on
          (sphere:real^N#real->real^N->bool)
          ((vec:num->real^N) 0,(real_of_num:num->real)1) [31]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CONTINUOUS_ON_COMPOSE),7,6,5,4,3,11,13,26,25,24,30;
          !(c:real) (v:real^N).
              ~((v:real^N) IN
                (sphere:real^N#real->real^N->bool)
                ((vec:num->real^N) 0,(real_of_num:num->real)1) /\
                ((m:real^N->real^N->real^N) ((basis:num->real^N) 2) o
                 (g:real^N->real^N))
                (v:real^N) =
                (c:real) % (v:real^N)) [32]
          proof
            let c be real;
            let v be real^N;
            (v:real^N) = (vec:num->real^N) 0
            ==> ~((v:real^N) IN
                  (sphere:real^N#real->real^N->bool)
                  ((vec:num->real^N) 0,(real_of_num:num->real)1) /\
                  ((m:real^N->real^N->real^N) ((basis:num->real^N) 2) o
                   (g:real^N->real^N))
                  (v:real^N) =
                  (c:real) % (v:real^N)) [33]
            proof
              assume (v:real^N) = (vec:num->real^N) 0 [34];
              ~((real_of_num:num->real)0 = (real_of_num:num->real)1 /\
                (m:real^N->real^N->real^N) ((basis:num->real^N) 2)
                ((g:real^N->real^N) ((vec:num->real^N) 0)) =
                (c:real) % (vec:num->real^N) 0) [35]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (CONV_TAC REAL_RAT_REDUCE_CONV),7,6,5,4,3,11,13,26,25,24,34;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_SPHERE_0; NORM_0; o_THM]),7,6,5,4,3,11,13,26,25,24,34,35;
            ~((v:real^N) = (vec:num->real^N) 0)
            ==> ~((v:real^N) IN
                  (sphere:real^N#real->real^N->bool)
                  ((vec:num->real^N) 0,(real_of_num:num->real)1) /\
                  ((m:real^N->real^N->real^N) ((basis:num->real^N) 2) o
                   (g:real^N->real^N))
                  (v:real^N) =
                  (c:real) % (v:real^N)) [36]
            proof
              assume ~((v:real^N) = (vec:num->real^N) 0) [37];
              ?(w:real^N).
                  (v:real^N) =
                  (m:real^N->real^N->real^N) ((basis:num->real^N) 1)
                  (w:real^N) [38]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),7,6,5,4,3,11,13,26,25,24,37;
              !(w:real^N).
                  ~((m:real^N->real^N->real^N) ((basis:num->real^N) 1)
                    (w:real^N) =
                    (vec:num->real^N) 0)
                  ==> (m:real^N->real^N->real^N)
                      ((basis:num->real^N) 2)
                      ((g:real^N->real^N)
                      ((m:real^N->real^N->real^N)
                       ((basis:num->real^N) 1)
                      (w:real^N))) =
                      (c:real) %
                      (m:real^N->real^N->real^N)
                      ((basis:num->real^N) 1)
                      (w:real^N)
                  ==> (F:bool) [39]
              proof
                let w be real^N;
                assume ~((m:real^N->real^N->real^N)
                         ((basis:num->real^N) 1)
                         (w:real^N) =
                         (vec:num->real^N) 0) [40];
                ~((w:real^N) = (vec:num->real^N) 0) [41]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [VECTOR_MUL_LZERO]),7,6,5,4,3,11,13,26,25,24,40;
                ~((w:real^N) = (vec:num->real^N) 0)
                ==> (m:real^N->real^N->real^N) ((basis:num->real^N) 2)
                    ((g:real^N->real^N)
                    ((m:real^N->real^N->real^N) ((basis:num->real^N) 1)
                    (w:real^N))) =
                    (c:real) %
                    (m:real^N->real^N->real^N) ((basis:num->real^N) 1)
                    (w:real^N)
                ==> (F:bool) [42]
                proof
                  assume ~((w:real^N) = (vec:num->real^N) 0) [43];
                  (m:real^N->real^N->real^N) ((basis:num->real^N) 2)
                  (w:real^N) =
                  (c:real) %
                  (m:real^N->real^N->real^N) ((basis:num->real^N) 1)
                  (w:real^N)
                  ==> (F:bool) [44]
                  proof
                    assume (m:real^N->real^N->real^N)
                           ((basis:num->real^N) 2)
                           (w:real^N) =
                           (c:real) %
                           (m:real^N->real^N->real^N)
                           ((basis:num->real^N) 1)
                           (w:real^N) [45];
                    (m:real^N->real^N->real^N)
                    ((vector_add:real^N->real^N->real^N)
                     ((basis:num->real^N) 2)
                    ((real_neg:real->real) (c:real) %
                     (basis:num->real^N) 1))
                    (w:real^N) =
                    (vec:num->real^N) 0 [46]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC
  [VECTOR_ARITH (parse_term "x + --c % y:real^N = vec 0 <=> x = c % y")]),7,6,5,4,11,13,26,25,24,40,43,45;
                    (vector_add:real^N->real^N->real^N)
                    ((basis:num->real^N) 2)
                    ((real_neg:real->real) (c:real) %
                     (basis:num->real^N) 1) =
                    (vec:num->real^N) 0 \/
                    (w:real^N) = (vec:num->real^N) 0 [47]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),7,6,5,4,3,11,13,26,25,24,40,43,45,46;
                    ~((real_add:real->real->real)
                      ((real_of_num:num->real)1)
                      ((real_mul:real->real->real)
                       ((real_neg:real->real) (c:real))
                      ((real_of_num:num->real)0)) =
                      (real_of_num:num->real)0) [48]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),7,6,5,4,3,11,13,26,25,24,40,43,45;
                    ~((real_add:real->real->real)
                      ((basis:num->real^N) 2$2)
                      ((real_mul:real->real->real)
                       ((real_neg:real->real) (c:real))
                      ((basis:num->real^N) 1$2)) =
                      (vec:num->real^N) 0$2) [49]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [BASIS_COMPONENT; ARITH; VEC_COMPONENT]),7,6,5,4,3,11,13,26,25,24,40,43,45,48;
                    (\(x:real^N). (x:real^N)$2)
                    ((vector_add:real^N->real^N->real^N)
                     ((basis:num->real^N) 2)
                    ((real_neg:real->real) (c:real) %
                     (basis:num->real^N) 1)) =
                    (\(x:real^N). (x:real^N)$2) ((vec:num->real^N) 0)
                    ==> (F:bool) [50]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [VECTOR_MUL_COMPONENT; VECTOR_ADD_COMPONENT])),7,6,5,4,3,11,13,26,25,24,40,43,45,49;
                    ~((vector_add:real^N->real^N->real^N)
                      ((basis:num->real^N) 2)
                      ((real_neg:real->real) (c:real) %
                       (basis:num->real^N) 1) =
                      (vec:num->real^N) 0) [51]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (AP_TERM (parse_term "\\x:real^N. x$2")))),7,6,5,4,3,11,13,26,25,24,40,43,45,50;
                    (vector_add:real^N->real^N->real^N)
                    ((basis:num->real^N) 2)
                    ((real_neg:real->real) (c:real) %
                     (basis:num->real^N) 1) =
                    (vec:num->real^N) 0 \/
                    (w:real^N) = (vec:num->real^N) 0
                    ==> (F:bool) [52]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,5,4,3,11,13,26,25,24,40,43,45,51;
                  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "basis 2 + --c % basis 1:real^N = vec 0 \\/ w:real^N = vec 0")
  MP_TAC),7,6,5,4,3,11,13,26,25,24,40,43,45,47,52;
                  ~((m:real^N->real^N->real^N) ((basis:num->real^N) 2)
                    (w:real^N) =
                    (c:real) %
                    (m:real^N->real^N->real^N) ((basis:num->real^N) 1)
                    (w:real^N)) [53]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),7,6,5,4,3,11,13,26,25,24,40,43,44;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,5,4,3,11,13,26,25,24,40,43,53;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(w:real^N = vec 0)") ASSUME_TAC),7,6,5,4,3,11,13,26,25,24,40,41,42;
              (m:real^N->real^N->real^N) ((basis:num->real^N) 2)
              ((g:real^N->real^N) (v:real^N)) =
              (c:real) % (v:real^N)
              ==> (F:bool) [54] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?w. v = (m:real^N->real^N->real^N) (basis 1) w")
  (CHOOSE_THEN SUBST_ALL_TAC)),7,6,5,4,3,11,13,26,25,24,37,38,39;
              ~((vector_norm:real^N->real) (v:real^N) =
                (real_of_num:num->real)1 /\
                (m:real^N->real^N->real^N) ((basis:num->real^N) 2)
                ((g:real^N->real^N) (v:real^N)) =
                (c:real) % (v:real^N)) [55]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC CONJUNCT2)),7,6,5,4,3,11,13,26,25,24,37,54;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_SPHERE_0; NORM_0; o_THM]),7,6,5,4,3,11,13,26,25,24,37,55;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "v:real^N = vec 0")),7,6,5,4,3,11,13,26,25,24,33,36;
          !(v:real^N) (c:real).
              ~((v:real^N) IN
                (sphere:real^N#real->real^N->bool)
                ((vec:num->real^N) 0,(real_of_num:num->real)1) /\
                ((m:real^N->real^N->real^N) ((basis:num->real^N) 2) o
                 (g:real^N->real^N))
                (v:real^N) =
                (c:real) % (v:real^N)) [56]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "v:real^N"; parse_term "c:real"]),7,6,5,4,3,11,13,26,25,24,32;
          (m:real^N->real^N->real^N) ((basis:num->real^N) 2) o
          (g:real^N->real^N) continuous_on
          (sphere:real^N#real->real^N->bool)
          ((vec:num->real^N) 0,(real_of_num:num->real)1) /\
          (!(v:real^N) (c:real).
               ~((v:real^N) IN
                 (sphere:real^N#real->real^N->bool)
                 ((vec:num->real^N) 0,(real_of_num:num->real)1) /\
                 ((m:real^N->real^N->real^N) ((basis:num->real^N) 2) o
                  (g:real^N->real^N))
                 (v:real^N) =
                 (c:real) % (v:real^N))) [57]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),7,6,5,4,3,11,13,26,25,24,31,56;
          ((m:real^N->real^N->real^N) ((basis:num->real^N) 2) o
           (g:real^N->real^N) continuous_on
           (sphere:real^N#real->real^N->bool)
           ((vec:num->real^N) 0,(real_of_num:num->real)1)
           ==> (?(v:real^N) (c:real).
                    (v:real^N) IN
                    (sphere:real^N#real->real^N->bool)
                    ((vec:num->real^N) 0,(real_of_num:num->real)1) /\
                    ((m:real^N->real^N->real^N) ((basis:num->real^N) 2) o
                     (g:real^N->real^N))
                    (v:real^N) =
                    (c:real) % (v:real^N)))
          ==> (F:bool) [58]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_IMP; NOT_EXISTS_THM]),7,6,5,4,3,11,13,26,25,24,57;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o)
     ((o) MP_TAC
        (SPEC
           (parse_term
              "(m:real^N->real^N->real^N) (basis 2) o (g:real^N->real^N)")))
     (MATCH_MP
        (REWRITE_RULE [IMP_CONJ] CONTINUOUS_FUNCTION_HAS_EIGENVALUES_ODD_DIM)))),7,6,5,4,3,11,13,26,25,24,58;
        ~(ODD:num->bool) ((dimindex:(N->bool)->num) (:N)) [59] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "?g. linear g /\\\n        (!x. g (m (basis 1) x) = x) /\\\n        (!x. (m:real^N->real^N->real^N) (basis 1) (g x) = x)")
  STRIP_ASSUME_TAC),7,6,5,4,3,11,13,22,23;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM NOT_ODD]),7,6,5,4,3,11,13,59;
      (1 <= (dimindex:(N->bool)->num) (:N)
       ==> 2 <= (dimindex:(N->bool)->num) (:N))
      ==> (EVEN:num->bool) ((dimindex:(N->bool)->num) (:N)) [60]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [DIMINDEX_GE_1]),7,6,5,4,3,11,12;
      (EVEN:num->bool) ((dimindex:(N->bool)->num) (:N)) [61]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) MP_TAC
     (MATCH_MP (ARITH_RULE (parse_term "~(n = 1) ==> 1 <= n ==> 2 <= n"))))),7,6,5,4,3,11,60;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,5,4,3,11,61;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "dimindex(:N) = 1")),7,6,5,4,3,8,10;
  !(m:real^N->real^N->real^N).
      (((!(x:real^N) (x':real^N) (y:real^N).
             (m:real^N->real^N->real^N) (x:real^N)
             ((vector_add:real^N->real^N->real^N) (x':real^N)
             (y:real^N)) =
             (vector_add:real^N->real^N->real^N)
             ((m:real^N->real^N->real^N) (x:real^N) (x':real^N))
             ((m:real^N->real^N->real^N) (x:real^N) (y:real^N))) /\
        (!(x:real^N) (c:real) (x':real^N).
             (m:real^N->real^N->real^N) (x:real^N)
             ((c:real) % (x':real^N)) =
             (c:real) %
             (m:real^N->real^N->real^N) (x:real^N) (x':real^N))) /\
       (!(y:real^N) (x:real^N) (y':real^N).
            (m:real^N->real^N->real^N)
            ((vector_add:real^N->real^N->real^N) (x:real^N)
            (y':real^N))
            (y:real^N) =
            (vector_add:real^N->real^N->real^N)
            ((m:real^N->real^N->real^N) (x:real^N) (y:real^N))
            ((m:real^N->real^N->real^N) (y':real^N) (y:real^N))) /\
       (!(y:real^N) (c:real) (x:real^N).
            (m:real^N->real^N->real^N) ((c:real) % (x:real^N))
            (y:real^N) =
            (c:real) % (m:real^N->real^N->real^N) (x:real^N) (y:real^N))) /\
      (!(x:real^N) (y:real^N).
           (m:real^N->real^N->real^N) (x:real^N) (y:real^N) =
           (vec:num->real^N) 0
           ==> (x:real^N) = (vec:num->real^N) 0 \/
               (y:real^N) = (vec:num->real^N) 0)
      ==> (dimindex:(N->bool)->num) (:N) = 1 \/
          (EVEN:num->bool) ((dimindex:(N->bool)->num) (:N)) [62]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ETA_AX; bilinear; linear; FORALL_AND_THM]),62;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The fact that there is no *commutative* division algebra for dim > 2,     *)
(* even without assuming associativity. This is based on the paper by        *)
(* W. B. Gordon, "An Application of Hadamard's Inverse Function Theorem      *)
(* to Algebra", American Mathematical Monthly vol. 84 (1977), pp. 28-29.     *)
(* The original proof of this result is due to Hopf.                         *)
(* ------------------------------------------------------------------------- *)

let COMMUTATIVE_DIVISION_ALGEBRA_GEN = Miz3_inline.prove
 (`!m:real^N->real^N->real^N s.
        bilinear m /\
        subspace s /\
        (!x y. m x y = vec 0 ==> x = vec 0 \/ y = vec 0) /\
        (!x y. x IN s /\ y IN s ==> m x y IN s /\ m x y = m y x)
        ==> dim s <= 2`,
  ("@binding:Examples/division_algebras.ml:96:4:COMMUTATIVE_DIVISION_ALGEBRA_GEN:0", {miz|!(m:real^N->real^N->real^N) (s:real^N->bool).
    (bilinear:(real^N->real^N->real^N)->bool)
    (m:real^N->real^N->real^N) /\
    (subspace:(real^N->bool)->bool) (s:real^N->bool) /\
    (!(x:real^N) (y:real^N).
         (m:real^N->real^N->real^N) (x:real^N) (y:real^N) =
         (vec:num->real^N) 0
         ==> (x:real^N) = (vec:num->real^N) 0 \/
             (y:real^N) = (vec:num->real^N) 0) /\
    (!(x:real^N) (y:real^N).
         (x:real^N) IN (s:real^N->bool) /\
         (y:real^N) IN (s:real^N->bool)
         ==> (m:real^N->real^N->real^N) (x:real^N) (y:real^N) IN
             (s:real^N->bool) /\
             (m:real^N->real^N->real^N) (x:real^N) (y:real^N) =
             (m:real^N->real^N->real^N) (y:real^N) (x:real^N))
    ==> (dim:(real^N->bool)->num) (s:real^N->bool) <= 2 [1]
proof
  !(s:real^N->bool) (m:real^N->real^N->real^N).
      3 <= (dim:(real^N->bool)->num) (s:real^N->bool)
      ==> (!(x:real^N) (y:real^N).
               (x:real^N) IN (s:real^N->bool) /\
               (y:real^N) IN (s:real^N->bool)
               ==> (m:real^N->real^N->real^N) (x:real^N) (y:real^N) IN
                   (s:real^N->bool) /\
                   (m:real^N->real^N->real^N) (x:real^N) (y:real^N) =
                   (m:real^N->real^N->real^N) (y:real^N) (x:real^N))
      ==> (!(x:real^N) (y:real^N).
               (m:real^N->real^N->real^N) (x:real^N) (y:real^N) =
               (vec:num->real^N) 0
               ==> (x:real^N) = (vec:num->real^N) 0 \/
                   (y:real^N) = (vec:num->real^N) 0)
      ==> (subspace:(real^N->bool)->bool) (s:real^N->bool)
      ==> (bilinear:(real^N->real^N->real^N)->bool)
          (m:real^N->real^N->real^N)
      ==> (F:bool) [2]
  proof
    let s be real^N->bool;
    let m be real^N->real^N->real^N;
    assume 3 <= (dim:(real^N->bool)->num) (s:real^N->bool) [3];
    assume !(x:real^N) (y:real^N).
               (x:real^N) IN (s:real^N->bool) /\
               (y:real^N) IN (s:real^N->bool)
               ==> (m:real^N->real^N->real^N) (x:real^N) (y:real^N) IN
                   (s:real^N->bool) /\
                   (m:real^N->real^N->real^N) (x:real^N) (y:real^N) =
                   (m:real^N->real^N->real^N) (y:real^N) (x:real^N) [4];
    assume !(x:real^N) (y:real^N).
               (m:real^N->real^N->real^N) (x:real^N) (y:real^N) =
               (vec:num->real^N) 0
               ==> (x:real^N) = (vec:num->real^N) 0 \/
                   (y:real^N) = (vec:num->real^N) 0 [5];
    assume (subspace:(real^N->bool)->bool) (s:real^N->bool) [6];
    assume (bilinear:(real^N->real^N->real^N)->bool)
           (m:real^N->real^N->real^N) [7];
    3 <= (dim:(real^N->bool)->num) (s:real^N->bool)
    ==> (!(x:real^N) (y:real^N).
    (x:real^N) IN (s:real^N->bool) /\ (y:real^N) IN (s:real^N->bool)
    ==> (m:real^N->real^N->real^N) (x:real^N) (y:real^N) IN
       (s:real^N->bool) /\
       (m:real^N->real^N->real^N) (x:real^N) (y:real^N) =
       (m:real^N->real^N->real^N) (y:real^N) (x:real^N))
    ==> (!(x:real^N) (y:real^N).
    (m:real^N->real^N->real^N) (x:real^N) (y:real^N) =
    (vec:num->real^N) 0
    ==> (x:real^N) = (vec:num->real^N) 0 \/
       (y:real^N) = (vec:num->real^N) 0)
    ==> (subspace:(real^N->bool)->bool) (s:real^N->bool)
    ==> (!(x:real^N).
    (!(x':real^N) (y:real^N).
        (m:real^N->real^N->real^N) (x:real^N)
        ((vector_add:real^N->real^N->real^N) (x':real^N) (y:real^N)) =
        (vector_add:real^N->real^N->real^N)
        ((m:real^N->real^N->real^N) (x:real^N) (x':real^N))
        ((m:real^N->real^N->real^N) (x:real^N) (y:real^N))) /\
    (!(c:real) (x':real^N).
        (m:real^N->real^N->real^N) (x:real^N) ((c:real) % (x':real^N)) =
        (c:real) % (m:real^N->real^N->real^N) (x:real^N) (x':real^N))) /\
    (!(y:real^N).
    (!(x:real^N) (y':real^N).
        (m:real^N->real^N->real^N)
        ((vector_add:real^N->real^N->real^N) (x:real^N) (y':real^N))
        (y:real^N) =
        (vector_add:real^N->real^N->real^N)
        ((m:real^N->real^N->real^N) (x:real^N) (y:real^N))
        ((m:real^N->real^N->real^N) (y':real^N) (y:real^N))) /\
    (!(c:real) (x:real^N).
        (m:real^N->real^N->real^N) ((c:real) % (x:real^N)) (y:real^N) =
        (c:real) % (m:real^N->real^N->real^N) (x:real^N) (y:real^N)))
    ==> (!(x:real^N) (y:real^N) (c:real).
    (m:real^N->real^N->real^N) (x:real^N) ((c:real) % (y:real^N)) =
    (c:real) % (m:real^N->real^N->real^N) (x:real^N) (y:real^N)) /\
    (!(x:real^N) (y:real^N) (z:real^N).
    (m:real^N->real^N->real^N) (x:real^N)
    ((vector_add:real^N->real^N->real^N) (y:real^N) (z:real^N)) =
    (vector_add:real^N->real^N->real^N)
    ((m:real^N->real^N->real^N) (x:real^N) (y:real^N))
    ((m:real^N->real^N->real^N) (x:real^N) (z:real^N))) [8]
    proof
      assume 3 <= (dim:(real^N->bool)->num) (s:real^N->bool) [9];
      assume !(x:real^N) (y:real^N).
                 (x:real^N) IN (s:real^N->bool) /\
                 (y:real^N) IN (s:real^N->bool)
                 ==> (m:real^N->real^N->real^N) (x:real^N) (y:real^N) IN
                     (s:real^N->bool) /\
                     (m:real^N->real^N->real^N) (x:real^N) (y:real^N) =
                     (m:real^N->real^N->real^N) (y:real^N) (x:real^N) [10];
      assume !(x:real^N) (y:real^N).
                 (m:real^N->real^N->real^N) (x:real^N) (y:real^N) =
                 (vec:num->real^N) 0
                 ==> (x:real^N) = (vec:num->real^N) 0 \/
                     (y:real^N) = (vec:num->real^N) 0 [11];
      assume (subspace:(real^N->bool)->bool) (s:real^N->bool) [12];
      assume (!(x:real^N).
                  (!(x':real^N) (y:real^N).
                       (m:real^N->real^N->real^N) (x:real^N)
                       ((vector_add:real^N->real^N->real^N) (x':real^N)
                       (y:real^N)) =
                       (vector_add:real^N->real^N->real^N)
                       ((m:real^N->real^N->real^N) (x:real^N)
                       (x':real^N))
                       ((m:real^N->real^N->real^N) (x:real^N)
                       (y:real^N))) /\
                  (!(c:real) (x':real^N).
                       (m:real^N->real^N->real^N) (x:real^N)
                       ((c:real) % (x':real^N)) =
                       (c:real) %
                       (m:real^N->real^N->real^N) (x:real^N)
                       (x':real^N))) /\
             (!(y:real^N).
                  (!(x:real^N) (y':real^N).
                       (m:real^N->real^N->real^N)
                       ((vector_add:real^N->real^N->real^N) (x:real^N)
                       (y':real^N))
                       (y:real^N) =
                       (vector_add:real^N->real^N->real^N)
                       ((m:real^N->real^N->real^N) (x:real^N)
                       (y:real^N))
                       ((m:real^N->real^N->real^N) (y':real^N)
                       (y:real^N))) /\
                  (!(c:real) (x:real^N).
                       (m:real^N->real^N->real^N)
                       ((c:real) % (x:real^N))
                       (y:real^N) =
                       (c:real) %
                       (m:real^N->real^N->real^N) (x:real^N) (y:real^N))) [13];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),13,12,11,10,9;
    (!(x:real^N) (y:real^N) (c:real).
    (m:real^N->real^N->real^N) (x:real^N) ((c:real) % (y:real^N)) =
    (c:real) % (m:real^N->real^N->real^N) (x:real^N) (y:real^N)) /\
    (!(x:real^N) (y:real^N) (z:real^N).
    (m:real^N->real^N->real^N) (x:real^N)
    ((vector_add:real^N->real^N->real^N) (y:real^N) (z:real^N)) =
    (vector_add:real^N->real^N->real^N)
    ((m:real^N->real^N->real^N) (x:real^N) (y:real^N))
    ((m:real^N->real^N->real^N) (x:real^N) (z:real^N))) [14]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [bilinear; linear])),7,6,5,4,3,8;
    (!(x:real^N) (y:real^N) (z:real^N).
    (m:real^N->real^N->real^N) (x:real^N)
    ((vector_add:real^N->real^N->real^N) (y:real^N) (z:real^N)) =
    (vector_add:real^N->real^N->real^N)
    ((m:real^N->real^N->real^N) (x:real^N) (y:real^N))
    ((m:real^N->real^N->real^N) (x:real^N) (z:real^N)))
    ==> (!(x:real^N) (y:real^N) (c:real).
    (m:real^N->real^N->real^N) (x:real^N) ((c:real) % (y:real^N)) =
    (c:real) % (m:real^N->real^N->real^N) (x:real^N) (y:real^N))
    ==> (F:bool) [15]
    proof
      assume !(x:real^N) (y:real^N) (z:real^N).
                 (m:real^N->real^N->real^N) (x:real^N)
                 ((vector_add:real^N->real^N->real^N) (y:real^N)
                 (z:real^N)) =
                 (vector_add:real^N->real^N->real^N)
                 ((m:real^N->real^N->real^N) (x:real^N) (y:real^N))
                 ((m:real^N->real^N->real^N) (x:real^N) (z:real^N)) [16];
      assume !(x:real^N) (y:real^N) (c:real).
                 (m:real^N->real^N->real^N) (x:real^N)
                 ((c:real) % (y:real^N)) =
                 (c:real) %
                 (m:real^N->real^N->real^N) (x:real^N) (y:real^N) [17];
      !(f:real^N->real^N).
          (\(x:real^N).
               (m:real^N->real^N->real^N) (x:real^N) (x:real^N)) =
          (f:real^N->real^N)
          ==> (F:bool) [18]
      proof
        let f be real^N->real^N;
        assume (\(x:real^N).
                    (m:real^N->real^N->real^N) (x:real^N) (x:real^N)) =
               (f:real^N->real^N) [19];
        !(x:real^N).
            ((f:real^N->real^N) (x:real^N) = (vec:num->real^N) 0) =
            (x:real^N) =
            (vec:num->real^N) 0 [20]
        proof
          let x be real^N;
          ((m:real^N->real^N->real^N) (x:real^N) (x:real^N) =
           (vec:num->real^N) 0) =
          (x:real^N) =
          (vec:num->real^N) 0 [21]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [VECTOR_ARITH (parse_term "x + y:real^N = x <=> y = vec 0")]),7,6,5,4,3,17,16,19;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "f"),7,6,5,4,3,17,16,19,21;
        (!(x:real^N).
             ((f:real^N->real^N) (x:real^N) = (vec:num->real^N) 0) =
             (x:real^N) =
             (vec:num->real^N) 0)
        ==> ((!(k:real^N->bool).
                  (k:real^N->bool) SUBSET
                  (s:real^N->bool) DELETE (vec:num->real^N) 0 /\
                  (compact:(real^N->bool)->bool) (k:real^N->bool)
                  ==> (compact:(real^N->bool)->bool)
                      {(x:real^N) | (x:real^N) IN
                                    (s:real^N->bool) DELETE
                                    (vec:num->real^N) 0 /\
                                    (f:real^N->real^N) (x:real^N) IN
                                    (k:real^N->bool)}) /\
             (!(x:real^N).
                  (x:real^N) IN
                  (s:real^N->bool) DELETE (vec:num->real^N) 0
                  ==> (?(u:real^N->bool) (v:real^N->bool) (q:real^N->real^N).
                           (x:real^N) IN (u:real^N->bool) /\
                           (open_in:(real^N)topology->(real^N->bool)->bool)
                           ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                            (euclidean:(real^N)topology)
                           ((s:real^N->bool) DELETE
                            (vec:num->real^N) 0))
                           (u:real^N->bool) /\
                           (open_in:(real^N)topology->(real^N->bool)->bool)
                           ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                            (euclidean:(real^N)topology)
                           ((s:real^N->bool) DELETE
                            (vec:num->real^N) 0))
                           (v:real^N->bool) /\
                           (homeomorphism:(real^N->bool)#(real^N->bool)->(real^N->real^N)#(real^N->real^N)->bool)
                           ((u:real^N->bool),(v:real^N->bool))
                           ((f:real^N->real^N),(q:real^N->real^N))))) /\
            ~(?(g:real^N->real^N).
                  (homeomorphism:(real^N->bool)#(real^N->bool)->(real^N->real^N)#(real^N->real^N)->bool)
                  ((s:real^N->bool) DELETE (vec:num->real^N) 0,
                   (s:real^N->bool) DELETE (vec:num->real^N) 0)
                  ((f:real^N->real^N),(g:real^N->real^N))) [22]
        proof
          assume !(x:real^N).
                     ((f:real^N->real^N) (x:real^N) =
                      (vec:num->real^N) 0) =
                     (x:real^N) =
                     (vec:num->real^N) 0 [23];
          !(k:real^N->bool).
              (k:real^N->bool) SUBSET
              (s:real^N->bool) DELETE (vec:num->real^N) 0 /\
              (compact:(real^N->bool)->bool) (k:real^N->bool)
              ==> (compact:(real^N->bool)->bool)
                  {(x:real^N) | (x:real^N) IN
                                (s:real^N->bool) DELETE
                                (vec:num->real^N) 0 /\
                                (f:real^N->real^N) (x:real^N) IN
                                (k:real^N->bool)} [24]
          proof
            let k be real^N->bool;
            (compact:(real^N->bool)->bool) (k:real^N->bool)
            ==> (k:real^N->bool) SUBSET
                (s:real^N->bool) DELETE (vec:num->real^N) 0
            ==> (compact:(real^N->bool)->bool)
                {(x:real^N) | (x:real^N) IN
                              (s:real^N->bool) DELETE
                              (vec:num->real^N) 0 /\
                              (f:real^N->real^N) (x:real^N) IN
                              (k:real^N->bool)} [25]
            proof
              assume (compact:(real^N->bool)->bool) (k:real^N->bool) [26];
              assume (k:real^N->bool) SUBSET
                     (s:real^N->bool) DELETE (vec:num->real^N) 0 [27];
              {(x:real^N) | (x:real^N) IN
                            (s:real^N->bool) DELETE (vec:num->real^N) 0 /\
                            (f:real^N->real^N) (x:real^N) IN
                            (k:real^N->bool)} =
              (s:real^N->bool) INTER
              {(x:real^N) | (x:real^N) IN (:real^N) /\
                            (f:real^N->real^N) (x:real^N) IN
                            (k:real^N->bool)} [28]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),7,6,5,4,3,17,16,19,23,27,26;
              (\(x:real^N). (x:real^N)) continuous_on (:real^N) /\
              (\(x:real^N). (x:real^N)) continuous_on (:real^N) [29]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [CONTINUOUS_ON_ID]),7,6,5,4,3,17,16,19,23,27,26;
              (\(x:real^N).
                   (m:real^N->real^N->real^N) (x:real^N) (x:real^N)) continuous_on
              (:real^N) [30]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) MATCH_MP_TAC
     (MATCH_MP
        (ONCE_REWRITE_RULE [IMP_CONJ_ALT]
           (REWRITE_RULE [CONJ_ASSOC] BILINEAR_CONTINUOUS_ON_COMPOSE))))),7,6,5,4,3,17,16,19,23,27,26,29;
              (f:real^N->real^N) continuous_on (:real^N) [31]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "f"),7,6,5,4,3,17,16,19,23,27,26,30;
              (f:real^N->real^N) continuous_on (:real^N)
              ==> (bounded:(real^N->bool)->bool)
                  {(x:real^N) | (x:real^N) IN (:real^N) /\
                                (f:real^N->real^N) (x:real^N) IN
                                (k:real^N->bool)} /\
                  (closed:(real^N->bool)->bool)
                  {(x:real^N) | (x:real^N) IN (:real^N) /\
                                (f:real^N->real^N) (x:real^N) IN
                                (k:real^N->bool)} [32]
              proof
                assume (f:real^N->real^N) continuous_on (:real^N) [33];
                (closed:(real^N->bool)->bool) (k:real^N->bool)
                ==> (bounded:(real^N->bool)->bool) (k:real^N->bool)
                ==> (bounded:(real^N->bool)->bool)
                    {(x:real^N) | (x:real^N) IN (:real^N) /\
                                  (f:real^N->real^N) (x:real^N) IN
                                  (k:real^N->bool)} /\
                    (closed:(real^N->bool)->bool)
                    {(x:real^N) | (x:real^N) IN (:real^N) /\
                                  (f:real^N->real^N) (x:real^N) IN
                                  (k:real^N->bool)} [34]
                proof
                  assume (closed:(real^N->bool)->bool) (k:real^N->bool) [35];
                  assume (bounded:(real^N->bool)->bool)
                         (k:real^N->bool) [36];
                  (closed:(real^N->bool)->bool)
                  ((IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
                   (f:real^N->real^N)
                  ((sphere:real^N#real->real^N->bool)
                  ((vec:num->real^N) 0,(real_of_num:num->real)1))) [37] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [CONTINUOUS_ON_SUBSET;
  SUBSET_UNIV;
  COMPACT_IMP_CLOSED;
  COMPACT_CONTINUOUS_IMAGE;
  COMPACT_SPHERE]),7,6,5,4,3,17,16,19,23,27,33,36,35;
                  !(a:real^N).
                      (vector_norm:real^N->real) (a:real^N) =
                      (real_of_num:num->real)1 /\
                      (!(x':real^N).
                           (vector_norm:real^N->real) (x':real^N) =
                           (real_of_num:num->real)1
                           ==> (real_le:real->real->bool)
                               ((vector_norm:real^N->real)
                               ((f:real^N->real^N) (a:real^N)))
                               ((vector_norm:real^N->real)
                               ((f:real^N->real^N) (x':real^N))))
                      ==> (bounded:(real^N->bool)->bool)
                          {(x:real^N) | (x:real^N) IN (:real^N) /\
                                        (f:real^N->real^N) (x:real^N) IN
                                        (k:real^N->bool)} [38]
                  proof
                    let a be real^N;
                    (a:real^N) = (vec:num->real^N) 0
                    ==> (vector_norm:real^N->real) (a:real^N) =
                        (real_of_num:num->real)1 /\
                        (!(x':real^N).
                             (vector_norm:real^N->real) (x':real^N) =
                             (real_of_num:num->real)1
                             ==> (real_le:real->real->bool)
                                 ((vector_norm:real^N->real)
                                 ((f:real^N->real^N) (a:real^N)))
                                 ((vector_norm:real^N->real)
                                 ((f:real^N->real^N) (x':real^N))))
                    ==> (bounded:(real^N->bool)->bool)
                        {(x:real^N) | (x:real^N) IN (:real^N) /\
                                      (f:real^N->real^N) (x:real^N) IN
                                      (k:real^N->bool)} [39]
                    proof
                      assume (a:real^N) = (vec:num->real^N) 0 [40];
                      (real_of_num:num->real)0 =
                      (real_of_num:num->real)1 /\
                      (!(x':real^N).
                           (vector_norm:real^N->real) (x':real^N) =
                           (real_of_num:num->real)1
                           ==> (real_le:real->real->bool)
                               ((vector_norm:real^N->real)
                               ((f:real^N->real^N)
                               ((vec:num->real^N) 0)))
                               ((vector_norm:real^N->real)
                               ((f:real^N->real^N) (x':real^N))))
                      ==> (bounded:(real^N->bool)->bool)
                          {(x:real^N) | (x:real^N) IN (:real^N) /\
                                        (f:real^N->real^N) (x:real^N) IN
                                        (k:real^N->bool)} [41]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (CONV_TAC REAL_RAT_REDUCE_CONV),7,6,5,4,3,17,16,19,23,27,33,36,35,40;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [NORM_0]),7,6,5,4,3,17,16,19,23,27,33,36,35,40,41;
                    ~((a:real^N) = (vec:num->real^N) 0)
                    ==> (vector_norm:real^N->real) (a:real^N) =
                        (real_of_num:num->real)1 /\
                        (!(x':real^N).
                             (vector_norm:real^N->real) (x':real^N) =
                             (real_of_num:num->real)1
                             ==> (real_le:real->real->bool)
                                 ((vector_norm:real^N->real)
                                 ((f:real^N->real^N) (a:real^N)))
                                 ((vector_norm:real^N->real)
                                 ((f:real^N->real^N) (x':real^N))))
                    ==> (bounded:(real^N->bool)->bool)
                        {(x:real^N) | (x:real^N) IN (:real^N) /\
                                      (f:real^N->real^N) (x:real^N) IN
                                      (k:real^N->bool)} [42]
                    proof
                      assume ~((a:real^N) = (vec:num->real^N) 0) [43];
                      (!(x':real^N).
                           (vector_norm:real^N->real) (x':real^N) =
                           (real_of_num:num->real)1
                           ==> (real_le:real->real->bool)
                               ((vector_norm:real^N->real)
                               ((f:real^N->real^N) (a:real^N)))
                               ((vector_norm:real^N->real)
                               ((f:real^N->real^N) (x':real^N))))
                      ==> (vector_norm:real^N->real) (a:real^N) =
                          (real_of_num:num->real)1
                      ==> (bounded:(real^N->bool)->bool)
                          {(x:real^N) | (x:real^N) IN (:real^N) /\
                                        (f:real^N->real^N) (x:real^N) IN
                                        (k:real^N->bool)} [44]
                      proof
                        assume !(x':real^N).
                                   (vector_norm:real^N->real)
                                   (x':real^N) =
                                   (real_of_num:num->real)1
                                   ==> (real_le:real->real->bool)
                                       ((vector_norm:real^N->real)
                                       ((f:real^N->real^N) (a:real^N)))
                                       ((vector_norm:real^N->real)
                                       ((f:real^N->real^N) (x':real^N))) [45];
                        assume (vector_norm:real^N->real) (a:real^N) =
                               (real_of_num:num->real)1 [46];
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((vector_norm:real^N->real)
                        ((f:real^N->real^N) (a:real^N))) [47]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [NORM_POS_LT; NORM_EQ_0]),7,6,5,4,3,17,16,19,23,27,33,36,35,43,46,45;
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((vector_norm:real^N->real)
                        ((f:real^N->real^N) (a:real^N)))
                        ==> (bounded:(real^N->bool)->bool)
                            {(x:real^N) | (x:real^N) IN (:real^N) /\
                                          (f:real^N->real^N) (x:real^N) IN
                                          (k:real^N->bool)} [48]
                        proof
                          assume (real_lt:real->real->bool)
                                 ((real_of_num:num->real)0)
                                 ((vector_norm:real^N->real)
                                 ((f:real^N->real^N) (a:real^N))) [49];
                          !(B:real).
                              (!(x:real^N).
                                   (x:real^N) IN (k:real^N->bool)
                                   ==> (real_le:real->real->bool)
                                       ((vector_norm:real^N->real)
                                       (x:real^N))
                                       (B:real))
                              ==> (real_lt:real->real->bool)
                                  ((real_of_num:num->real)0)
                                  (B:real)
                              ==> (bounded:(real^N->bool)->bool)
                                  {(x:real^N) | (x:real^N) IN (:real^N) /\
                                                (f:real^N->real^N)
                                                (x:real^N) IN
                                                (k:real^N->bool)} [50]
                          proof
                            let B be real;
                            assume !(x:real^N).
                                       (x:real^N) IN (k:real^N->bool)
                                       ==> (real_le:real->real->bool)
                                           ((vector_norm:real^N->real)
                                           (x:real^N))
                                           (B:real) [51];
                            assume (real_lt:real->real->bool)
                                   ((real_of_num:num->real)0)
                                   (B:real) [52];
                            !(x:real^N).
                                (f:real^N->real^N) (x:real^N) IN
                                (k:real^N->bool)
                                ==> (real_le:real->real->bool)
                                    ((vector_norm:real^N->real)
                                    (x:real^N))
                                    ((sqrt:real->real)
                                    ((real_div:real->real->real)
                                     (B:real)
                                    ((vector_norm:real^N->real)
                                    ((f:real^N->real^N) (a:real^N))))) [53]
                            proof
                              let x be real^N;
                              (f:real^N->real^N) (x:real^N) IN
                              (k:real^N->bool)
                              ==> (real_le:real->real->bool)
                                  ((vector_norm:real^N->real)
                                  (x:real^N))
                                  ((sqrt:real->real)
                                  ((real_div:real->real->real) (B:real)
                                  ((vector_norm:real^N->real)
                                  ((f:real^N->real^N) (a:real^N))))) [54]
                              proof
                                assume (f:real^N->real^N) (x:real^N) IN
                                       (k:real^N->bool) [55];
                                ~((f:real^N->real^N) (x:real^N) =
                                  (vec:num->real^N) 0) /\
                                ~((x:real^N) = (vec:num->real^N) 0) [56]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),7,6,5,4,3,17,16,19,23,27,33,35,43,46,45,49,52,51,55;
                                ~((x:real^N) = (vec:num->real^N) 0)
                                ==> ~((f:real^N->real^N) (x:real^N) =
                                      (vec:num->real^N) 0)
                                ==> (real_le:real->real->bool)
                                    ((vector_norm:real^N->real)
                                    (x:real^N))
                                    ((sqrt:real->real)
                                    ((real_div:real->real->real)
                                     (B:real)
                                    ((vector_norm:real^N->real)
                                    ((f:real^N->real^N) (a:real^N))))) [57]
                                proof
                                  assume ~((x:real^N) =
                                           (vec:num->real^N) 0) [58];
                                  assume ~((f:real^N->real^N)
                                           (x:real^N) =
                                           (vec:num->real^N) 0) [59];
                                  (real_mul:real->real->real)
                                  ((real_inv:real->real)
                                  ((vector_norm:real^N->real)
                                  (x:real^N)))
                                  ((vector_norm:real^N->real)
                                  (x:real^N)) =
                                  (real_of_num:num->real)1 [60]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [REAL_MUL_LINV; NORM_EQ_0]),7,6,5,4,3,17,16,19,23,27,33,35,43,46,49,52,51,55,59,58;
                                  (vector_norm:real^N->real)
                                  ((real_inv:real->real)
                                   ((vector_norm:real^N->real)
                                   (x:real^N)) %
                                   (x:real^N)) =
                                  (real_of_num:num->real)1 [61]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NORM_MUL; REAL_ABS_INV; REAL_ABS_NORM]),7,6,5,4,3,17,16,19,23,27,33,35,43,46,49,52,51,55,59,58,60;
                                  (real_le:real->real->bool)
                                  ((vector_norm:real^N->real)
                                  ((f:real^N->real^N) (a:real^N)))
                                  ((vector_norm:real^N->real)
                                  ((f:real^N->real^N)
                                  ((real_inv:real->real)
                                   ((vector_norm:real^N->real)
                                   (x:real^N)) %
                                   (x:real^N)))) [62]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),7,6,5,4,3,17,16,19,23,27,33,35,43,46,45,49,52,51,55,59,58,61;
                                  ~((x:real^N) = (vec:num->real^N) 0)
                                  ==> ~((f:real^N->real^N) (x:real^N) =
                                        (vec:num->real^N) 0)
                                  ==> (real_lt:real->real->bool)
                                      ((real_of_num:num->real)0)
                                      (B:real)
                                  ==> (real_lt:real->real->bool)
                                      ((real_of_num:num->real)0)
                                      ((vector_norm:real^N->real)
                                      ((f:real^N->real^N) (a:real^N)))
                                  ==> (!(x':real^N).
                                           (vector_norm:real^N->real)
                                           (x':real^N) =
                                           (real_of_num:num->real)1
                                           ==> (real_le:real->real->bool)
                                               ((vector_norm:real^N->real)
                                               ((f:real^N->real^N)
                                               (a:real^N)))
                                               ((vector_norm:real^N->real)
                                               ((f:real^N->real^N)
                                               (x':real^N))))
                                  ==> (vector_norm:real^N->real)
                                      (a:real^N) =
                                      (real_of_num:num->real)1
                                  ==> ~((a:real^N) =
                                        (vec:num->real^N) 0)
                                  ==> (closed:(real^N->bool)->bool)
                                      (k:real^N->bool)
                                  ==> (f:real^N->real^N) continuous_on
                                      (:real^N)
                                  ==> (k:real^N->bool) SUBSET
                                      (s:real^N->bool) DELETE
                                      (vec:num->real^N) 0
                                  ==> (!(x:real^N).
                                           ((f:real^N->real^N)
                                            (x:real^N) =
                                            (vec:num->real^N) 0) =
                                           (x:real^N) =
                                           (vec:num->real^N) 0)
                                  ==> (\(x:real^N).
                                           (m:real^N->real^N->real^N)
                                           (x:real^N)
                                           (x:real^N)) =
                                      (f:real^N->real^N)
                                  ==> (!(x:real^N) (y:real^N) (z:real^N).
                                           (m:real^N->real^N->real^N)
                                           (x:real^N)
                                           ((vector_add:real^N->real^N->real^N)
                                            (y:real^N)
                                           (z:real^N)) =
                                           (vector_add:real^N->real^N->real^N)
                                           ((m:real^N->real^N->real^N)
                                            (x:real^N)
                                           (y:real^N))
                                           ((m:real^N->real^N->real^N)
                                            (x:real^N)
                                           (z:real^N)))
                                  ==> (!(x:real^N) (y:real^N) (c:real).
                                           (m:real^N->real^N->real^N)
                                           (x:real^N)
                                           ((c:real) % (y:real^N)) =
                                           (c:real) %
                                           (m:real^N->real^N->real^N)
                                           (x:real^N)
                                           (y:real^N))
                                  ==> 3 <=
                                      (dim:(real^N->bool)->num)
                                      (s:real^N->bool)
                                  ==> (!(x:real^N) (y:real^N).
                                           (x:real^N) IN
                                           (s:real^N->bool) /\
                                           (y:real^N) IN
                                           (s:real^N->bool)
                                           ==> (m:real^N->real^N->real^N)
                                               (x:real^N)
                                               (y:real^N) IN
                                               (s:real^N->bool) /\
                                               (m:real^N->real^N->real^N)
                                               (x:real^N)
                                               (y:real^N) =
                                               (m:real^N->real^N->real^N)
                                               (y:real^N)
                                               (x:real^N))
                                  ==> (!(x:real^N) (y:real^N).
                                           (m:real^N->real^N->real^N)
                                           (x:real^N)
                                           (y:real^N) =
                                           (vec:num->real^N) 0
                                           ==> (x:real^N) =
                                               (vec:num->real^N) 0 \/
                                               (y:real^N) =
                                               (vec:num->real^N) 0)
                                  ==> (subspace:(real^N->bool)->bool)
                                      (s:real^N->bool)
                                  ==> (!(x:real^N).
                                           (!(x':real^N) (y:real^N).
                                                (m:real^N->real^N->real^N)
                                                (x:real^N)
                                                ((vector_add:real^N->real^N->real^N)
                                                 (x':real^N)
                                                (y:real^N)) =
                                                (vector_add:real^N->real^N->real^N)
                                                ((m:real^N->real^N->real^N)
                                                 (x:real^N)
                                                (x':real^N))
                                                ((m:real^N->real^N->real^N)
                                                 (x:real^N)
                                                (y:real^N))) /\
                                           (!(c:real) (x':real^N).
                                                (m:real^N->real^N->real^N)
                                                (x:real^N)
                                                ((c:real) %
                                                 (x':real^N)) =
                                                (c:real) %
                                                (m:real^N->real^N->real^N)
                                                (x:real^N)
                                                (x':real^N))) /\
                                      (!(y:real^N).
                                           (!(x:real^N) (y':real^N).
                                                (m:real^N->real^N->real^N)
                                                ((vector_add:real^N->real^N->real^N)
                                                 (x:real^N)
                                                (y':real^N))
                                                (y:real^N) =
                                                (vector_add:real^N->real^N->real^N)
                                                ((m:real^N->real^N->real^N)
                                                 (x:real^N)
                                                (y:real^N))
                                                ((m:real^N->real^N->real^N)
                                                 (y':real^N)
                                                (y:real^N))) /\
                                           (!(c:real) (x:real^N).
                                                (m:real^N->real^N->real^N)
                                                ((c:real) % (x:real^N))
                                                (y:real^N) =
                                                (c:real) %
                                                (m:real^N->real^N->real^N)
                                                (x:real^N)
                                                (y:real^N)))
                                  ==> (real_pow:real->num->real)
                                      ((vector_norm:real^N->real)
                                      (x:real^N))
                                      2 %
                                      (m:real^N->real^N->real^N)
                                      ((real_inv:real->real)
                                       ((vector_norm:real^N->real)
                                       (x:real^N)) %
                                       (x:real^N))
                                      ((real_inv:real->real)
                                       ((vector_norm:real^N->real)
                                       (x:real^N)) %
                                       (x:real^N)) =
                                      (m:real^N->real^N->real^N)
                                      (x:real^N)
                                      (x:real^N) [63]
                                  proof
                                    assume ~((x:real^N) =
                                             (vec:num->real^N) 0) [64];
                                    assume ~((f:real^N->real^N)
                                             (x:real^N) =
                                             (vec:num->real^N) 0) [65];
                                    assume (real_lt:real->real->bool)
                                           ((real_of_num:num->real)0)
                                           (B:real) [66];
                                    assume (real_lt:real->real->bool)
                                           ((real_of_num:num->real)0)
                                           ((vector_norm:real^N->real)
                                           ((f:real^N->real^N)
                                           (a:real^N))) [67];
                                    assume !(x':real^N).
                                               (vector_norm:real^N->real)
                                               (x':real^N) =
                                               (real_of_num:num->real)1
                                               ==> (real_le:real->real->bool)
                                                   ((vector_norm:real^N->real)
                                                   ((f:real^N->real^N)
                                                   (a:real^N)))
                                                   ((vector_norm:real^N->real)
                                                   ((f:real^N->real^N)
                                                   (x':real^N))) [68];
                                    assume (vector_norm:real^N->real)
                                           (a:real^N) =
                                           (real_of_num:num->real)1 [69];
                                    assume ~((a:real^N) =
                                             (vec:num->real^N) 0) [70];
                                    assume (closed:(real^N->bool)->bool)
                                           (k:real^N->bool) [71];
                                    assume (f:real^N->real^N) continuous_on
                                           (:real^N) [72];
                                    assume (k:real^N->bool) SUBSET
                                           (s:real^N->bool) DELETE
                                           (vec:num->real^N) 0 [73];
                                    assume !(x:real^N).
                                               ((f:real^N->real^N)
                                                (x:real^N) =
                                                (vec:num->real^N) 0) =
                                               (x:real^N) =
                                               (vec:num->real^N) 0 [74];
                                    assume (\(x:real^N).
                                                (m:real^N->real^N->real^N)
                                                (x:real^N)
                                                (x:real^N)) =
                                           (f:real^N->real^N) [75];
                                    assume !(x:real^N) (y:real^N) 
                                               (z:real^N).
                                               (m:real^N->real^N->real^N)
                                               (x:real^N)
                                               ((vector_add:real^N->real^N->real^N)
                                                (y:real^N)
                                               (z:real^N)) =
                                               (vector_add:real^N->real^N->real^N)
                                               ((m:real^N->real^N->real^N)
                                                (x:real^N)
                                               (y:real^N))
                                               ((m:real^N->real^N->real^N)
                                                (x:real^N)
                                               (z:real^N)) [76];
                                    assume !(x:real^N) (y:real^N) 
                                               (c:real).
                                               (m:real^N->real^N->real^N)
                                               (x:real^N)
                                               ((c:real) % (y:real^N)) =
                                               (c:real) %
                                               (m:real^N->real^N->real^N)
                                               (x:real^N)
                                               (y:real^N) [77];
                                    assume 3 <=
                                           (dim:(real^N->bool)->num)
                                           (s:real^N->bool) [78];
                                    assume !(x:real^N) (y:real^N).
                                               (x:real^N) IN
                                               (s:real^N->bool) /\
                                               (y:real^N) IN
                                               (s:real^N->bool)
                                               ==> (m:real^N->real^N->real^N)
                                                   (x:real^N)
                                                   (y:real^N) IN
                                                   (s:real^N->bool) /\
                                                   (m:real^N->real^N->real^N)
                                                   (x:real^N)
                                                   (y:real^N) =
                                                   (m:real^N->real^N->real^N)
                                                   (y:real^N)
                                                   (x:real^N) [79];
                                    assume !(x:real^N) (y:real^N).
                                               (m:real^N->real^N->real^N)
                                               (x:real^N)
                                               (y:real^N) =
                                               (vec:num->real^N) 0
                                               ==> (x:real^N) =
                                                   (vec:num->real^N) 0 \/
                                                   (y:real^N) =
                                                   (vec:num->real^N) 0 [80];
                                    assume (subspace:(real^N->bool)->bool)
                                           (s:real^N->bool) [81];
                                    assume (!(x:real^N).
                                                (!(x':real^N) (y:real^N).
                                                     (m:real^N->real^N->real^N)
                                                     (x:real^N)
                                                     ((vector_add:real^N->real^N->real^N)
                                                      (x':real^N)
                                                     (y:real^N)) =
                                                     (vector_add:real^N->real^N->real^N)
                                                     ((m:real^N->real^N->real^N)
                                                      (x:real^N)
                                                     (x':real^N))
                                                     ((m:real^N->real^N->real^N)
                                                      (x:real^N)
                                                     (y:real^N))) /\
                                                (!(c:real) (x':real^N).
                                                     (m:real^N->real^N->real^N)
                                                     (x:real^N)
                                                     ((c:real) %
                                                      (x':real^N)) =
                                                     (c:real) %
                                                     (m:real^N->real^N->real^N)
                                                     (x:real^N)
                                                     (x':real^N))) /\
                                           (!(y:real^N).
                                                (!(x:real^N) (y':real^N).
                                                     (m:real^N->real^N->real^N)
                                                     ((vector_add:real^N->real^N->real^N)
                                                      (x:real^N)
                                                     (y':real^N))
                                                     (y:real^N) =
                                                     (vector_add:real^N->real^N->real^N)
                                                     ((m:real^N->real^N->real^N)
                                                      (x:real^N)
                                                     (y:real^N))
                                                     ((m:real^N->real^N->real^N)
                                                      (y':real^N)
                                                     (y:real^N))) /\
                                                (!(c:real) (x:real^N).
                                                     (m:real^N->real^N->real^N)
                                                     ((c:real) %
                                                      (x:real^N))
                                                     (y:real^N) =
                                                     (c:real) %
                                                     (m:real^N->real^N->real^N)
                                                     (x:real^N)
                                                     (y:real^N))) [82];
                                  qed
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC
  [VECTOR_MUL_ASSOC;
  NORM_EQ_0;
  VECTOR_MUL_LID;
  REAL_FIELD (parse_term "~(x = &0) ==> x pow 2 * inv x * inv x = &1")]),82,81,80,79,78,77,76,75,74,73,72,71,70,69,68,67,66,65,64;
                                  (real_pow:real->num->real)
                                  ((vector_norm:real^N->real)
                                  (x:real^N))
                                  2 %
                                  (m:real^N->real^N->real^N)
                                  ((real_inv:real->real)
                                   ((vector_norm:real^N->real)
                                   (x:real^N)) %
                                   (x:real^N))
                                  ((real_inv:real->real)
                                   ((vector_norm:real^N->real)
                                   (x:real^N)) %
                                   (x:real^N)) =
                                  (m:real^N->real^N->real^N) (x:real^N)
                                  (x:real^N) [83]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [bilinear; linear])),7,6,5,4,3,17,16,19,23,27,33,35,43,46,45,49,52,59,58,63;
                                  (real_pow:real->num->real)
                                  ((vector_norm:real^N->real)
                                  (x:real^N))
                                  2 %
                                  (f:real^N->real^N)
                                  ((real_inv:real->real)
                                   ((vector_norm:real^N->real)
                                   (x:real^N)) %
                                   (x:real^N)) =
                                  (f:real^N->real^N) (x:real^N) [84]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "f"),7,6,5,4,3,17,16,19,23,27,33,35,43,46,45,49,52,59,58,83;
                                  (real_pow:real->num->real)
                                  ((vector_norm:real^N->real)
                                  (x:real^N))
                                  2 %
                                  (f:real^N->real^N)
                                  ((real_inv:real->real)
                                   ((vector_norm:real^N->real)
                                   (x:real^N)) %
                                   (x:real^N)) IN
                                  (k:real^N->bool) [85]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MATCH_MP_TAC
     (MATCH_MP (SET_RULE (parse_term "x IN k ==> y = x ==> y IN k"))))),7,6,5,4,3,17,16,19,23,27,33,35,43,46,45,49,52,55,59,58,84;
                                  (real_le:real->real->bool)
                                  ((vector_norm:real^N->real)
                                  ((real_pow:real->num->real)
                                   ((vector_norm:real^N->real)
                                   (x:real^N))
                                   2 %
                                   (f:real^N->real^N)
                                   ((real_inv:real->real)
                                    ((vector_norm:real^N->real)
                                    (x:real^N)) %
                                    (x:real^N))))
                                  (B:real) [86]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),7,6,5,4,3,17,16,19,23,27,33,35,43,46,45,49,52,51,55,59,58,85;
                                  (real_le:real->real->bool)
                                  ((real_mul:real->real->real)
                                   ((real_pow:real->num->real)
                                    ((real_abs:real->real)
                                    ((vector_norm:real^N->real)
                                    (x:real^N)))
                                   2)
                                  ((vector_norm:real^N->real)
                                  ((f:real^N->real^N)
                                  ((real_inv:real->real)
                                   ((vector_norm:real^N->real)
                                   (x:real^N)) %
                                   (x:real^N)))))
                                  (B:real) [87]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_ABS_POW; GSYM NORM_MUL]),7,6,5,4,3,17,16,19,23,27,33,35,43,46,45,49,52,51,55,59,58,86;
                                  (real_le:real->real->bool)
                                  ((real_mul:real->real->real)
                                   ((vector_norm:real^N->real)
                                   ((f:real^N->real^N)
                                   ((real_inv:real->real)
                                    ((vector_norm:real^N->real)
                                    (x:real^N)) %
                                    (x:real^N))))
                                  ((real_pow:real->num->real)
                                   ((real_abs:real->real)
                                   ((vector_norm:real^N->real)
                                   (x:real^N)))
                                  2))
                                  (B:real) [88]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_MUL_SYM]),7,6,5,4,3,17,16,19,23,27,33,35,43,46,45,49,52,51,55,59,58,87;
                                  (real_le:real->real->bool)
                                  ((real_mul:real->real->real)
                                   ((vector_norm:real^N->real)
                                   ((f:real^N->real^N)
                                   ((real_inv:real->real)
                                    ((vector_norm:real^N->real)
                                    (x:real^N)) %
                                    (x:real^N))))
                                  ((real_pow:real->num->real)
                                   ((vector_norm:real^N->real)
                                   (x:real^N))
                                  2))
                                  (B:real) [89]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) ((o) LAND_CONV RAND_CONV) LAND_CONV)
  [GSYM REAL_ABS_NORM]),7,6,5,4,3,17,16,19,23,27,33,35,43,46,45,49,52,51,55,59,58,88;
                                  (real_le:real->real->bool)
                                  ((vector_norm:real^N->real)
                                  ((f:real^N->real^N)
                                  ((real_inv:real->real)
                                   ((vector_norm:real^N->real)
                                   (x:real^N)) %
                                   (x:real^N))))
                                  ((real_div:real->real->real) (B:real)
                                  ((real_pow:real->num->real)
                                   ((vector_norm:real^N->real)
                                   (x:real^N))
                                  2)) [90]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LE_RDIV_EQ; NORM_POS_LT; REAL_POW_LT]),7,6,5,4,3,17,16,19,23,27,33,35,43,46,45,49,52,51,55,59,58,89;
                                  (real_le:real->real->bool)
                                  ((vector_norm:real^N->real)
                                  ((f:real^N->real^N) (a:real^N)))
                                  ((vector_norm:real^N->real)
                                  ((f:real^N->real^N)
                                  ((real_inv:real->real)
                                   ((vector_norm:real^N->real)
                                   (x:real^N)) %
                                   (x:real^N)))) /\
                                  (real_le:real->real->bool)
                                  ((vector_norm:real^N->real)
                                  ((f:real^N->real^N)
                                  ((real_inv:real->real)
                                   ((vector_norm:real^N->real)
                                   (x:real^N)) %
                                   (x:real^N))))
                                  ((real_div:real->real->real) (B:real)
                                  ((real_pow:real->num->real)
                                   ((vector_norm:real^N->real)
                                   (x:real^N))
                                  2)) [91]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),7,6,5,4,3,17,16,19,23,27,33,35,43,46,45,49,52,51,55,59,58,62,90;
                                  (real_le:real->real->bool)
                                  ((vector_norm:real^N->real)
                                  ((f:real^N->real^N) (a:real^N)))
                                  ((real_div:real->real->real) (B:real)
                                  ((real_pow:real->num->real)
                                   ((vector_norm:real^N->real)
                                   (x:real^N))
                                  2)) [92]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC REAL_LE_TRANS
  (parse_term "norm((f:real^N->real^N) (inv(norm x) % x))")),7,6,5,4,3,17,16,19,23,27,33,35,43,46,45,49,52,51,55,59,58,91;
                                  (real_le:real->real->bool)
                                  ((real_mul:real->real->real)
                                   ((vector_norm:real^N->real)
                                   ((f:real^N->real^N) (a:real^N)))
                                  ((real_pow:real->num->real)
                                   ((vector_norm:real^N->real)
                                   (x:real^N))
                                  2))
                                  (B:real) [93]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [GSYM REAL_LE_RDIV_EQ; NORM_POS_LT; REAL_POW_LT]),7,6,5,4,3,17,16,19,23,27,33,35,43,46,45,49,52,51,55,59,58,92;
                                  (real_le:real->real->bool)
                                  ((real_mul:real->real->real)
                                   ((real_pow:real->num->real)
                                    ((vector_norm:real^N->real)
                                    (x:real^N))
                                   2)
                                  ((vector_norm:real^N->real)
                                  ((f:real^N->real^N) (a:real^N))))
                                  (B:real) [94]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_MUL_SYM]),7,6,5,4,3,17,16,19,23,27,33,35,43,46,45,49,52,51,55,59,58,93;
                                  (real_le:real->real->bool)
                                  ((real_pow:real->num->real)
                                   ((vector_norm:real^N->real)
                                   (x:real^N))
                                  2)
                                  ((real_div:real->real->real) (B:real)
                                  ((vector_norm:real^N->real)
                                  ((f:real^N->real^N) (a:real^N)))) [95]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LE_RDIV_EQ]),7,6,5,4,3,17,16,19,23,27,33,35,43,46,45,49,52,51,55,59,58,94;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_RSQRT),7,6,5,4,3,17,16,19,23,27,33,35,43,46,45,49,52,51,55,59,58,95;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~((f:real^N->real^N) x = vec 0) /\\ ~(x = vec 0)")
  STRIP_ASSUME_TAC),7,6,5,4,3,17,16,19,23,27,33,35,43,46,45,49,52,51,55,56,57;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),7,6,5,4,3,17,16,19,23,27,33,35,43,46,45,49,52,51,54;
                            !(x:real^N).
                                (x:real^N) IN
                                {(x:real^N) | (x:real^N) IN (:real^N) /\
                                              (f:real^N->real^N)
                                              (x:real^N) IN
                                              (k:real^N->bool)}
                                ==> (real_le:real->real->bool)
                                    ((vector_norm:real^N->real)
                                    (x:real^N))
                                    ((sqrt:real->real)
                                    ((real_div:real->real->real)
                                     (B:real)
                                    ((vector_norm:real^N->real)
                                    ((f:real^N->real^N) (a:real^N))))) [96]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM; IN_UNIV]),7,6,5,4,3,17,16,19,23,27,33,35,43,46,45,49,52,51,53;
                            ?(a:real).
                                !(x:real^N).
                                    (x:real^N) IN
                                    {(x:real^N) | (x:real^N) IN
                                                  (:real^N) /\
                                                  (f:real^N->real^N)
                                                  (x:real^N) IN
                                                  (k:real^N->bool)}
                                    ==> (real_le:real->real->bool)
                                        ((vector_norm:real^N->real)
                                        (x:real^N))
                                        (a:real) [97]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "sqrt(B / norm((f:real^N->real^N) a))")),7,6,5,4,3,17,16,19,23,27,33,35,43,46,45,49,52,51,96;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [bounded]),7,6,5,4,3,17,16,19,23,27,33,35,43,46,45,49,52,51,97;
                          (?(b:real).
                               (real_lt:real->real->bool)
                               ((real_of_num:num->real)0)
                               (b:real) /\
                               (!(x:real^N).
                                    (x:real^N) IN (k:real^N->bool)
                                    ==> (real_le:real->real->bool)
                                        ((vector_norm:real^N->real)
                                        (x:real^N))
                                        (b:real)))
                          ==> (bounded:(real^N->bool)->bool)
                              {(x:real^N) | (x:real^N) IN (:real^N) /\
                                            (f:real^N->real^N)
                                            (x:real^N) IN
                                            (k:real^N->bool)} [98]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "B:real") STRIP_ASSUME_TAC)),7,6,5,4,3,17,16,19,23,27,33,35,43,46,45,49,50;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [BOUNDED_POS]))),7,6,5,4,3,17,16,19,23,27,33,36,35,43,46,45,49,98;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "&0 < norm((f:real^N->real^N) a)") ASSUME_TAC),7,6,5,4,3,17,16,19,23,27,33,36,35,43,46,45,47,48;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),7,6,5,4,3,17,16,19,23,27,33,36,35,43,44;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "a:real^N = vec 0")),7,6,5,4,3,17,16,19,23,27,33,36,35,39,42;
                  (?(x:real^N).
                       (vector_norm:real^N->real) (x:real^N) =
                       (real_of_num:num->real)1 /\
                       (!(x':real^N).
                            (vector_norm:real^N->real) (x':real^N) =
                            (real_of_num:num->real)1
                            ==> (real_le:real->real->bool)
                                ((vector_norm:real^N->real)
                                ((f:real^N->real^N) (x:real^N)))
                                ((vector_norm:real^N->real)
                                ((f:real^N->real^N) (x':real^N)))))
                  ==> (bounded:(real^N->bool)->bool)
                      {(x:real^N) | (x:real^N) IN (:real^N) /\
                                    (f:real^N->real^N) (x:real^N) IN
                                    (k:real^N->bool)} [99]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "a:real^N") MP_TAC)),7,6,5,4,3,17,16,19,23,27,33,36,35,38;
                  ((closed:(real^N->bool)->bool)
                   ((IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
                    (f:real^N->real^N)
                   ((sphere:real^N#real->real^N->bool)
                   ((vec:num->real^N) 0,(real_of_num:num->real)1)))
                   ==> (?(x:real^N).
                            (vector_norm:real^N->real) (x:real^N) =
                            (real_of_num:num->real)1 /\
                            (!(x':real^N).
                                 (vector_norm:real^N->real) (x':real^N) =
                                 (real_of_num:num->real)1
                                 ==> (real_le:real->real->bool)
                                     ((vector_norm:real^N->real)
                                     ((f:real^N->real^N) (x:real^N)))
                                     ((vector_norm:real^N->real)
                                     ((f:real^N->real^N) (x':real^N))))))
                  ==> (bounded:(real^N->bool)->bool)
                      {(x:real^N) | (x:real^N) IN (:real^N) /\
                                    (f:real^N->real^N) (x:real^N) IN
                                    (k:real^N->bool)} [100]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),7,6,5,4,3,17,16,19,23,27,33,36,35,37,99;
                  ((closed:(real^N->bool)->bool)
                   ((IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
                    (f:real^N->real^N)
                   ((sphere:real^N#real->real^N->bool)
                   ((vec:num->real^N) 0,(real_of_num:num->real)1))) /\
                   ~(real_lt:real->real->bool)
                    ((real_of_num:num->real)1)
                    ((real_of_num:num->real)0)
                   ==> (?(x:real^N).
                            (vector_norm:real^N->real) (x:real^N) =
                            (real_of_num:num->real)1 /\
                            (!(x':real^N).
                                 (vector_norm:real^N->real) (x':real^N) =
                                 (real_of_num:num->real)1
                                 ==> (real_le:real->real->bool)
                                     ((vector_norm:real^N->real)
                                     ((f:real^N->real^N) (x:real^N)))
                                     ((vector_norm:real^N->real)
                                     ((f:real^N->real^N) (x':real^N))))))
                  ==> (bounded:(real^N->bool)->bool)
                      {(x:real^N) | (x:real^N) IN (:real^N) /\
                                    (f:real^N->real^N) (x:real^N) IN
                                    (k:real^N->bool)} [101]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),7,6,5,4,3,17,16,19,23,27,33,36,35,100;
                  ((closed:(real^N->bool)->bool)
                   ((IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
                    (f:real^N->real^N)
                   ((sphere:real^N#real->real^N->bool)
                   ((vec:num->real^N) 0,(real_of_num:num->real)1))) /\
                   ~((sphere:real^N#real->real^N->bool)
                     ((vec:num->real^N) 0,(real_of_num:num->real)1) =
                     {})
                   ==> (?(x:real^N).
                            (x:real^N) IN
                            (sphere:real^N#real->real^N->bool)
                            ((vec:num->real^N) 0,
                             (real_of_num:num->real)1) /\
                            (!(x':real^N).
                                 (x':real^N) IN
                                 (sphere:real^N#real->real^N->bool)
                                 ((vec:num->real^N) 0,
                                  (real_of_num:num->real)1)
                                 ==> (real_le:real->real->bool)
                                     ((distance:real^N#real^N->real)
                                     ((vec:num->real^N) 0,
                                      (f:real^N->real^N) (x:real^N)))
                                     ((distance:real^N#real^N->real)
                                     ((vec:num->real^N) 0,
                                      (f:real^N->real^N) (x':real^N))))))
                  ==> (bounded:(real^N->bool)->bool)
                      {(x:real^N) | (x:real^N) IN (:real^N) /\
                                    (f:real^N->real^N) (x:real^N) IN
                                    (k:real^N->bool)} [102]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_SPHERE_0; SPHERE_EQ_EMPTY; DIST_0]),7,6,5,4,3,17,16,19,23,27,33,36,35,101;
                  ((closed:(real^N->bool)->bool)
                   ((IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
                    (f:real^N->real^N)
                   ((sphere:real^N#real->real^N->bool)
                   ((vec:num->real^N) 0,(real_of_num:num->real)1))) /\
                   ~((IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
                     (f:real^N->real^N)
                     ((sphere:real^N#real->real^N->bool)
                     ((vec:num->real^N) 0,(real_of_num:num->real)1)) =
                     {})
                   ==> (?(x:real^N).
                            (x:real^N) IN
                            (IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
                            (f:real^N->real^N)
                            ((sphere:real^N#real->real^N->bool)
                            ((vec:num->real^N) 0,
                             (real_of_num:num->real)1)) /\
                            (!(y:real^N).
                                 (y:real^N) IN
                                 (IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
                                 (f:real^N->real^N)
                                 ((sphere:real^N#real->real^N->bool)
                                 ((vec:num->real^N) 0,
                                  (real_of_num:num->real)1))
                                 ==> (real_le:real->real->bool)
                                     ((distance:real^N#real^N->real)
                                     ((vec:num->real^N) 0,(x:real^N)))
                                     ((distance:real^N#real^N->real)
                                     ((vec:num->real^N) 0,(y:real^N))))))
                  ==> (bounded:(real^N->bool)->bool)
                      {(x:real^N) | (x:real^N) IN (:real^N) /\
                                    (f:real^N->real^N) (x:real^N) IN
                                    (k:real^N->bool)} [103]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXISTS_IN_IMAGE; FORALL_IN_IMAGE; IMAGE_EQ_EMPTY]),7,6,5,4,3,17,16,19,23,27,33,36,35,102;
                  (bounded:(real^N->bool)->bool)
                  {(x:real^N) | (x:real^N) IN (:real^N) /\
                                (f:real^N->real^N) (x:real^N) IN
                                (k:real^N->bool)} [104]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "IMAGE (f:real^N->real^N) (sphere(vec 0,&1))";
     parse_term "vec 0:real^N"] DISTANCE_ATTAINS_INF)),7,6,5,4,3,17,16,19,23,27,33,36,35,103;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [CONTINUOUS_CLOSED_PREIMAGE; CLOSED_UNIV]),7,6,5,4,3,17,16,19,23,27,33,36,35,104;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) STRIP_ASSUME_TAC (GEN_REWRITE_RULE I [COMPACT_EQ_BOUNDED_CLOSED]))),7,6,5,4,3,17,16,19,23,27,26,33,34;
              (bounded:(real^N->bool)->bool)
              {(x:real^N) | (x:real^N) IN (:real^N) /\
                            (f:real^N->real^N) (x:real^N) IN
                            (k:real^N->bool)} /\
              (closed:(real^N->bool)->bool)
              {(x:real^N) | (x:real^N) IN (:real^N) /\
                            (f:real^N->real^N) (x:real^N) IN
                            (k:real^N->bool)} [105]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(f:real^N->real^N) continuous_on UNIV") ASSUME_TAC),7,6,5,4,3,17,16,19,23,27,26,31,32;
              (closed:(real^N->bool)->bool) (s:real^N->bool) /\
              (compact:(real^N->bool)->bool)
              {(x:real^N) | (x:real^N) IN (:real^N) /\
                            (f:real^N->real^N) (x:real^N) IN
                            (k:real^N->bool)} [106]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [CLOSED_SUBSPACE; COMPACT_EQ_BOUNDED_CLOSED]),7,6,5,4,3,17,16,19,23,27,26,105;
              (compact:(real^N->bool)->bool)
              ((s:real^N->bool) INTER
               {(x:real^N) | (x:real^N) IN (:real^N) /\
                             (f:real^N->real^N) (x:real^N) IN
                             (k:real^N->bool)}) [107]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CLOSED_INTER_COMPACT),7,6,5,4,3,17,16,19,23,27,26,106;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "{x | x IN s DELETE vec 0 /\\ (f:real^N->real^N) x IN k} =\n      s INTER {x | x IN UNIV /\\ (f:real^N->real^N) x IN k}")
  SUBST1_TAC),7,6,5,4,3,17,16,19,23,27,26,28,107;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),7,6,5,4,3,17,16,19,23,25;
          !(a:real^N).
              (a:real^N) IN (s:real^N->bool) DELETE (vec:num->real^N) 0
              ==> (?(u:real^N->bool) (v:real^N->bool) (q:real^N->real^N).
                       (a:real^N) IN (u:real^N->bool) /\
                       (open_in:(real^N)topology->(real^N->bool)->bool)
                       ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                        (euclidean:(real^N)topology)
                       ((s:real^N->bool) DELETE (vec:num->real^N) 0))
                       (u:real^N->bool) /\
                       (open_in:(real^N)topology->(real^N->bool)->bool)
                       ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                        (euclidean:(real^N)topology)
                       ((s:real^N->bool) DELETE (vec:num->real^N) 0))
                       (v:real^N->bool) /\
                       (homeomorphism:(real^N->bool)#(real^N->bool)->(real^N->real^N)#(real^N->real^N)->bool)
                       ((u:real^N->bool),(v:real^N->bool))
                       ((f:real^N->real^N),(q:real^N->real^N))) [108]
          proof
            let a be real^N;
            ~((a:real^N) = (vec:num->real^N) 0)
            ==> (a:real^N) IN (s:real^N->bool)
            ==> (?(u:real^N->bool) (v:real^N->bool) (q:real^N->real^N).
                     (a:real^N) IN (u:real^N->bool) /\
                     (open_in:(real^N)topology->(real^N->bool)->bool)
                     ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                      (euclidean:(real^N)topology)
                     ((s:real^N->bool) DELETE (vec:num->real^N) 0))
                     (u:real^N->bool) /\
                     (open_in:(real^N)topology->(real^N->bool)->bool)
                     ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                      (euclidean:(real^N)topology)
                     ((s:real^N->bool) DELETE (vec:num->real^N) 0))
                     (v:real^N->bool) /\
                     (homeomorphism:(real^N->bool)#(real^N->bool)->(real^N->real^N)#(real^N->real^N)->bool)
                     ((u:real^N->bool),(v:real^N->bool))
                     ((f:real^N->real^N),(q:real^N->real^N))) [109]
            proof
              assume ~((a:real^N) = (vec:num->real^N) 0) [110];
              assume (a:real^N) IN (s:real^N->bool) [111];
              !(x:real^N).
                  (x:real^N) IN
                  (s:real^N->bool) DELETE (vec:num->real^N) 0
                  ==> (m:real^N->real^N->real^N) (x:real^N) (x:real^N) IN
                      (s:real^N->bool) [112]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),7,6,5,4,3,17,16,19,23,111,110;
              !(x:real^N).
                  (x:real^N) IN (s:real^N->bool) /\
                  ~((x:real^N) = (vec:num->real^N) 0)
                  ==> ((\(x:real^N).
                            (m:real^N->real^N->real^N) (x:real^N)
                            (x:real^N)) has_derivative
                       (\(h:real^N).
                            (real_of_num:num->real)2 %
                            (m:real^N->real^N->real^N) (h:real^N)
                            (x:real^N)))
                      ((at:real^N->(real^N)net) (x:real^N) within
                       (s:real^N->bool)) /\
                      (IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
                      (\(h:real^N).
                           (real_of_num:num->real)2 %
                           (m:real^N->real^N->real^N) (h:real^N)
                           (x:real^N))
                      (s:real^N->bool) =
                      (s:real^N->bool) [113]
              proof
                let x be real^N;
                ~((x:real^N) = (vec:num->real^N) 0)
                ==> (x:real^N) IN (s:real^N->bool)
                ==> ((\(x:real^N).
                          (m:real^N->real^N->real^N) (x:real^N)
                          (x:real^N)) has_derivative
                     (\(h:real^N).
                          (real_of_num:num->real)2 %
                          (m:real^N->real^N->real^N) (h:real^N)
                          (x:real^N)))
                    ((at:real^N->(real^N)net) (x:real^N) within
                     (s:real^N->bool)) /\
                    (IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
                    (\(h:real^N).
                         (real_of_num:num->real)2 %
                         (m:real^N->real^N->real^N) (h:real^N)
                         (x:real^N))
                    (s:real^N->bool) =
                    (s:real^N->bool) [114]
                proof
                  assume ~((x:real^N) = (vec:num->real^N) 0) [115];
                  assume (x:real^N) IN (s:real^N->bool) [116];
                  (linear:(real^N->real^N)->bool)
                  (\(d:real^N).
                       (vector_add:real^N->real^N->real^N)
                       ((m:real^N->real^N->real^N) (x:real^N)
                       (d:real^N))
                       ((m:real^N->real^N->real^N) (d:real^N)
                       (x:real^N)))
                  ==> (linear:(real^N->real^N)->bool)
                      (\(h:real^N).
                           (real_of_num:num->real)2 %
                           (m:real^N->real^N->real^N) (h:real^N)
                           (x:real^N)) [117]
                  proof
                    assume (linear:(real^N->real^N)->bool)
                           (\(d:real^N).
                                (vector_add:real^N->real^N->real^N)
                                ((m:real^N->real^N->real^N) (x:real^N)
                                (d:real^N))
                                ((m:real^N->real^N->real^N) (d:real^N)
                                (x:real^N))) [118];
                    (linear:(real^N->real^N)->bool)
                    (\(d:real^N).
                         (vector_add:real^N->real^N->real^N)
                         ((m:real^N->real^N->real^N) (x:real^N)
                         (d:real^N))
                         ((m:real^N->real^N->real^N) (d:real^N)
                         (x:real^N)))
                    ==> ~((x:real^N) = (vec:num->real^N) 0)
                    ==> (x:real^N) IN (s:real^N->bool)
                    ==> ~((a:real^N) = (vec:num->real^N) 0)
                    ==> (a:real^N) IN (s:real^N->bool)
                    ==> (!(x:real^N).
                             ((f:real^N->real^N) (x:real^N) =
                              (vec:num->real^N) 0) =
                             (x:real^N) =
                             (vec:num->real^N) 0)
                    ==> (\(x:real^N).
                             (m:real^N->real^N->real^N) (x:real^N)
                             (x:real^N)) =
                        (f:real^N->real^N)
                    ==> (!(x:real^N) (y:real^N) (z:real^N).
                             (m:real^N->real^N->real^N) (x:real^N)
                             ((vector_add:real^N->real^N->real^N)
                              (y:real^N)
                             (z:real^N)) =
                             (vector_add:real^N->real^N->real^N)
                             ((m:real^N->real^N->real^N) (x:real^N)
                             (y:real^N))
                             ((m:real^N->real^N->real^N) (x:real^N)
                             (z:real^N)))
                    ==> (!(x:real^N) (y:real^N) (c:real).
                             (m:real^N->real^N->real^N) (x:real^N)
                             ((c:real) % (y:real^N)) =
                             (c:real) %
                             (m:real^N->real^N->real^N) (x:real^N)
                             (y:real^N))
                    ==> 3 <= (dim:(real^N->bool)->num) (s:real^N->bool)
                    ==> (!(x:real^N) (y:real^N).
                             (x:real^N) IN (s:real^N->bool) /\
                             (y:real^N) IN (s:real^N->bool)
                             ==> (m:real^N->real^N->real^N) (x:real^N)
                                 (y:real^N) IN
                                 (s:real^N->bool) /\
                                 (m:real^N->real^N->real^N) (x:real^N)
                                 (y:real^N) =
                                 (m:real^N->real^N->real^N) (y:real^N)
                                 (x:real^N))
                    ==> (!(x:real^N) (y:real^N).
                             (m:real^N->real^N->real^N) (x:real^N)
                             (y:real^N) =
                             (vec:num->real^N) 0
                             ==> (x:real^N) = (vec:num->real^N) 0 \/
                                 (y:real^N) = (vec:num->real^N) 0)
                    ==> (subspace:(real^N->bool)->bool)
                        (s:real^N->bool)
                    ==> (!(x:real^N).
                             (linear:(real^N->real^N)->bool)
                             (\(y:real^N).
                                  (m:real^N->real^N->real^N) (x:real^N)
                                  (y:real^N))) /\
                        (!(y:real^N).
                             (linear:(real^N->real^N)->bool)
                             (\(x:real^N).
                                  (m:real^N->real^N->real^N) (x:real^N)
                                  (y:real^N)))
                    ==> (linear:(real^N->real^N)->bool)
                        (\(h:real^N).
                             (m:real^N->real^N->real^N) (h:real^N)
                             (x:real^N)) [119]
                    proof
                      assume (linear:(real^N->real^N)->bool)
                             (\(d:real^N).
                                  (vector_add:real^N->real^N->real^N)
                                  ((m:real^N->real^N->real^N)
                                   (x:real^N)
                                  (d:real^N))
                                  ((m:real^N->real^N->real^N)
                                   (d:real^N)
                                  (x:real^N))) [120];
                      assume ~((x:real^N) = (vec:num->real^N) 0) [121];
                      assume (x:real^N) IN (s:real^N->bool) [122];
                      assume ~((a:real^N) = (vec:num->real^N) 0) [123];
                      assume (a:real^N) IN (s:real^N->bool) [124];
                      assume !(x:real^N).
                                 ((f:real^N->real^N) (x:real^N) =
                                  (vec:num->real^N) 0) =
                                 (x:real^N) =
                                 (vec:num->real^N) 0 [125];
                      assume (\(x:real^N).
                                  (m:real^N->real^N->real^N) (x:real^N)
                                  (x:real^N)) =
                             (f:real^N->real^N) [126];
                      assume !(x:real^N) (y:real^N) (z:real^N).
                                 (m:real^N->real^N->real^N) (x:real^N)
                                 ((vector_add:real^N->real^N->real^N)
                                  (y:real^N)
                                 (z:real^N)) =
                                 (vector_add:real^N->real^N->real^N)
                                 ((m:real^N->real^N->real^N) (x:real^N)
                                 (y:real^N))
                                 ((m:real^N->real^N->real^N) (x:real^N)
                                 (z:real^N)) [127];
                      assume !(x:real^N) (y:real^N) (c:real).
                                 (m:real^N->real^N->real^N) (x:real^N)
                                 ((c:real) % (y:real^N)) =
                                 (c:real) %
                                 (m:real^N->real^N->real^N) (x:real^N)
                                 (y:real^N) [128];
                      assume 3 <=
                             (dim:(real^N->bool)->num) (s:real^N->bool) [129];
                      assume !(x:real^N) (y:real^N).
                                 (x:real^N) IN (s:real^N->bool) /\
                                 (y:real^N) IN (s:real^N->bool)
                                 ==> (m:real^N->real^N->real^N)
                                     (x:real^N)
                                     (y:real^N) IN
                                     (s:real^N->bool) /\
                                     (m:real^N->real^N->real^N)
                                     (x:real^N)
                                     (y:real^N) =
                                     (m:real^N->real^N->real^N)
                                     (y:real^N)
                                     (x:real^N) [130];
                      assume !(x:real^N) (y:real^N).
                                 (m:real^N->real^N->real^N) (x:real^N)
                                 (y:real^N) =
                                 (vec:num->real^N) 0
                                 ==> (x:real^N) = (vec:num->real^N) 0 \/
                                     (y:real^N) = (vec:num->real^N) 0 [131];
                      assume (subspace:(real^N->bool)->bool)
                             (s:real^N->bool) [132];
                      assume (!(x:real^N).
                                  (linear:(real^N->real^N)->bool)
                                  (\(y:real^N).
                                       (m:real^N->real^N->real^N)
                                       (x:real^N)
                                       (y:real^N))) /\
                             (!(y:real^N).
                                  (linear:(real^N->real^N)->bool)
                                  (\(x:real^N).
                                       (m:real^N->real^N->real^N)
                                       (x:real^N)
                                       (y:real^N))) [133];
                    qed
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),133,132,131,130,129,128,127,126,125,124,123,122,121,120;
                    (linear:(real^N->real^N)->bool)
                    (\(h:real^N).
                         (m:real^N->real^N->real^N) (h:real^N)
                         (x:real^N)) [134]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [bilinear])),7,6,5,4,3,17,16,19,23,111,110,116,115,118,119;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LINEAR_COMPOSE_CMUL),7,6,5,4,3,17,16,19,23,111,110,116,115,118,134;
                  !(z:real^N).
                      (z:real^N) IN (s:real^N->bool) /\
                      (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((distance:real^N#real^N->real)
                      ((z:real^N),(x:real^N))) /\
                      (real_lt:real->real->bool)
                      ((distance:real^N#real^N->real)
                      ((z:real^N),(x:real^N)))
                      ((real_of_num:num->real)1)
                      ==> (real_inv:real->real)
                          ((vector_norm:real^N->real)
                          ((vector_sub:real^N->real^N->real^N)
                           (z:real^N)
                          (x:real^N))) %
                          (vector_sub:real^N->real^N->real^N)
                          ((f:real^N->real^N) (z:real^N))
                          ((vector_add:real^N->real^N->real^N)
                           ((f:real^N->real^N) (x:real^N))
                          ((vector_add:real^N->real^N->real^N)
                           ((m:real^N->real^N->real^N) (x:real^N)
                           ((vector_sub:real^N->real^N->real^N)
                            (z:real^N)
                           (x:real^N)))
                          ((m:real^N->real^N->real^N)
                           ((vector_sub:real^N->real^N->real^N)
                            (z:real^N)
                           (x:real^N))
                          (x:real^N)))) =
                          (real_inv:real->real)
                          ((vector_norm:real^N->real)
                          ((vector_sub:real^N->real^N->real^N)
                           (z:real^N)
                          (x:real^N))) %
                          (vector_sub:real^N->real^N->real^N)
                          ((f:real^N->real^N) (z:real^N))
                          ((vector_add:real^N->real^N->real^N)
                           ((f:real^N->real^N) (x:real^N))
                          ((real_of_num:num->real)2 %
                           (m:real^N->real^N->real^N)
                           ((vector_sub:real^N->real^N->real^N)
                            (z:real^N)
                           (x:real^N))
                           (x:real^N))) [135]
                  proof
                    let z be real^N;
                    (real_lt:real->real->bool)
                    ((distance:real^N#real^N->real)
                    ((z:real^N),(x:real^N)))
                    ((real_of_num:num->real)1)
                    ==> (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((distance:real^N#real^N->real)
                        ((z:real^N),(x:real^N)))
                    ==> (z:real^N) IN (s:real^N->bool)
                    ==> (real_inv:real->real)
                        ((vector_norm:real^N->real)
                        ((vector_sub:real^N->real^N->real^N) (z:real^N)
                        (x:real^N))) %
                        (vector_sub:real^N->real^N->real^N)
                        ((f:real^N->real^N) (z:real^N))
                        ((vector_add:real^N->real^N->real^N)
                         ((f:real^N->real^N) (x:real^N))
                        ((vector_add:real^N->real^N->real^N)
                         ((m:real^N->real^N->real^N) (x:real^N)
                         ((vector_sub:real^N->real^N->real^N)
                          (z:real^N)
                         (x:real^N)))
                        ((m:real^N->real^N->real^N)
                         ((vector_sub:real^N->real^N->real^N)
                          (z:real^N)
                         (x:real^N))
                        (x:real^N)))) =
                        (real_inv:real->real)
                        ((vector_norm:real^N->real)
                        ((vector_sub:real^N->real^N->real^N) (z:real^N)
                        (x:real^N))) %
                        (vector_sub:real^N->real^N->real^N)
                        ((f:real^N->real^N) (z:real^N))
                        ((vector_add:real^N->real^N->real^N)
                         ((f:real^N->real^N) (x:real^N))
                        ((real_of_num:num->real)2 %
                         (m:real^N->real^N->real^N)
                         ((vector_sub:real^N->real^N->real^N)
                          (z:real^N)
                         (x:real^N))
                         (x:real^N))) [136]
                    proof
                      assume (real_lt:real->real->bool)
                             ((distance:real^N#real^N->real)
                             ((z:real^N),(x:real^N)))
                             ((real_of_num:num->real)1) [137];
                      assume (real_lt:real->real->bool)
                             ((real_of_num:num->real)0)
                             ((distance:real^N#real^N->real)
                             ((z:real^N),(x:real^N))) [138];
                      assume (z:real^N) IN (s:real^N->bool) [139];
                      (m:real^N->real^N->real^N) (x:real^N)
                      ((vector_sub:real^N->real^N->real^N) (z:real^N)
                      (x:real^N)) =
                      (m:real^N->real^N->real^N)
                      ((vector_sub:real^N->real^N->real^N) (z:real^N)
                      (x:real^N))
                      (x:real^N) [140]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SUBSPACE_SUB]),7,6,5,4,3,17,16,19,23,111,110,116,115,139,138,137;
                      (vector_add:real^N->real^N->real^N)
                      ((m:real^N->real^N->real^N) (x:real^N)
                      ((vector_sub:real^N->real^N->real^N) (z:real^N)
                      (x:real^N)))
                      ((m:real^N->real^N->real^N)
                       ((vector_sub:real^N->real^N->real^N) (z:real^N)
                       (x:real^N))
                      (x:real^N)) =
                      (real_of_num:num->real)2 %
                      (m:real^N->real^N->real^N)
                      ((vector_sub:real^N->real^N->real^N) (z:real^N)
                      (x:real^N))
                      (x:real^N) [141]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (VECTOR_ARITH (parse_term "x:real^N = y ==> x + y = &2 % y"))),7,6,5,4,3,17,16,19,23,111,110,116,115,139,138,137,140;
                      (vector_add:real^N->real^N->real^N)
                      ((f:real^N->real^N) (x:real^N))
                      ((vector_add:real^N->real^N->real^N)
                       ((m:real^N->real^N->real^N) (x:real^N)
                       ((vector_sub:real^N->real^N->real^N) (z:real^N)
                       (x:real^N)))
                      ((m:real^N->real^N->real^N)
                       ((vector_sub:real^N->real^N->real^N) (z:real^N)
                       (x:real^N))
                      (x:real^N))) =
                      (vector_add:real^N->real^N->real^N)
                      ((f:real^N->real^N) (x:real^N))
                      ((real_of_num:num->real)2 %
                       (m:real^N->real^N->real^N)
                       ((vector_sub:real^N->real^N->real^N) (z:real^N)
                       (x:real^N))
                       (x:real^N)) [142]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),7,6,5,4,3,17,16,19,23,111,110,116,115,139,138,137,141;
                      (vector_sub:real^N->real^N->real^N)
                      ((f:real^N->real^N) (z:real^N))
                      ((vector_add:real^N->real^N->real^N)
                       ((f:real^N->real^N) (x:real^N))
                      ((vector_add:real^N->real^N->real^N)
                       ((m:real^N->real^N->real^N) (x:real^N)
                       ((vector_sub:real^N->real^N->real^N) (z:real^N)
                       (x:real^N)))
                      ((m:real^N->real^N->real^N)
                       ((vector_sub:real^N->real^N->real^N) (z:real^N)
                       (x:real^N))
                      (x:real^N)))) =
                      (vector_sub:real^N->real^N->real^N)
                      ((f:real^N->real^N) (z:real^N))
                      ((vector_add:real^N->real^N->real^N)
                       ((f:real^N->real^N) (x:real^N))
                      ((real_of_num:num->real)2 %
                       (m:real^N->real^N->real^N)
                       ((vector_sub:real^N->real^N->real^N) (z:real^N)
                       (x:real^N))
                       (x:real^N))) [143]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),7,6,5,4,3,17,16,19,23,111,110,116,115,139,138,137,142;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),7,6,5,4,3,17,16,19,23,111,110,116,115,139,138,137,143;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),7,6,5,4,3,17,16,19,23,111,110,116,115,136;
                  !(x':real^N).
                      (x':real^N) IN (s:real^N->bool) /\
                      (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((distance:real^N#real^N->real)
                      ((x':real^N),(x:real^N))) /\
                      (real_lt:real->real->bool)
                      ((distance:real^N#real^N->real)
                      ((x':real^N),(x:real^N)))
                      ((real_of_num:num->real)1)
                      ==> (real_inv:real->real)
                          ((vector_norm:real^N->real)
                          ((vector_sub:real^N->real^N->real^N)
                           (x':real^N)
                          (x:real^N))) %
                          (vector_sub:real^N->real^N->real^N)
                          ((f:real^N->real^N) (x':real^N))
                          ((vector_add:real^N->real^N->real^N)
                           ((f:real^N->real^N) (x:real^N))
                          ((vector_add:real^N->real^N->real^N)
                           ((m:real^N->real^N->real^N) (x:real^N)
                           ((vector_sub:real^N->real^N->real^N)
                            (x':real^N)
                           (x:real^N)))
                          ((m:real^N->real^N->real^N)
                           ((vector_sub:real^N->real^N->real^N)
                            (x':real^N)
                           (x:real^N))
                          (x:real^N)))) =
                          (real_inv:real->real)
                          ((vector_norm:real^N->real)
                          ((vector_sub:real^N->real^N->real^N)
                           (x':real^N)
                          (x:real^N))) %
                          (vector_sub:real^N->real^N->real^N)
                          ((f:real^N->real^N) (x':real^N))
                          ((vector_add:real^N->real^N->real^N)
                           ((f:real^N->real^N) (x:real^N))
                          ((real_of_num:num->real)2 %
                           (m:real^N->real^N->real^N)
                           ((vector_sub:real^N->real^N->real^N)
                            (x':real^N)
                           (x:real^N))
                           (x:real^N))) [144]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "z:real^N")),7,6,5,4,3,17,16,19,23,111,110,116,115,135;
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((real_of_num:num->real)1) /\
                  (!(x':real^N).
                       (x':real^N) IN (s:real^N->bool) /\
                       (real_lt:real->real->bool)
                       ((real_of_num:num->real)0)
                       ((distance:real^N#real^N->real)
                       ((x':real^N),(x:real^N))) /\
                       (real_lt:real->real->bool)
                       ((distance:real^N#real^N->real)
                       ((x':real^N),(x:real^N)))
                       ((real_of_num:num->real)1)
                       ==> (real_inv:real->real)
                           ((vector_norm:real^N->real)
                           ((vector_sub:real^N->real^N->real^N)
                            (x':real^N)
                           (x:real^N))) %
                           (vector_sub:real^N->real^N->real^N)
                           ((f:real^N->real^N) (x':real^N))
                           ((vector_add:real^N->real^N->real^N)
                            ((f:real^N->real^N) (x:real^N))
                           ((vector_add:real^N->real^N->real^N)
                            ((m:real^N->real^N->real^N) (x:real^N)
                            ((vector_sub:real^N->real^N->real^N)
                             (x':real^N)
                            (x:real^N)))
                           ((m:real^N->real^N->real^N)
                            ((vector_sub:real^N->real^N->real^N)
                             (x':real^N)
                            (x:real^N))
                           (x:real^N)))) =
                           (real_inv:real->real)
                           ((vector_norm:real^N->real)
                           ((vector_sub:real^N->real^N->real^N)
                            (x':real^N)
                           (x:real^N))) %
                           (vector_sub:real^N->real^N->real^N)
                           ((f:real^N->real^N) (x':real^N))
                           ((vector_add:real^N->real^N->real^N)
                            ((f:real^N->real^N) (x:real^N))
                           ((real_of_num:num->real)2 %
                            (m:real^N->real^N->real^N)
                            ((vector_sub:real^N->real^N->real^N)
                             (x':real^N)
                            (x:real^N))
                            (x:real^N)))) [145]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_LT_01]),7,6,5,4,3,17,16,19,23,111,110,116,115,144;
                  ?(d:real).
                      (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      (d:real) /\
                      (!(x':real^N).
                           (x':real^N) IN (s:real^N->bool) /\
                           (real_lt:real->real->bool)
                           ((real_of_num:num->real)0)
                           ((distance:real^N#real^N->real)
                           ((x':real^N),(x:real^N))) /\
                           (real_lt:real->real->bool)
                           ((distance:real^N#real^N->real)
                           ((x':real^N),(x:real^N)))
                           (d:real)
                           ==> (real_inv:real->real)
                               ((vector_norm:real^N->real)
                               ((vector_sub:real^N->real^N->real^N)
                                (x':real^N)
                               (x:real^N))) %
                               (vector_sub:real^N->real^N->real^N)
                               ((f:real^N->real^N) (x':real^N))
                               ((vector_add:real^N->real^N->real^N)
                                ((f:real^N->real^N) (x:real^N))
                               ((vector_add:real^N->real^N->real^N)
                                ((m:real^N->real^N->real^N) (x:real^N)
                                ((vector_sub:real^N->real^N->real^N)
                                 (x':real^N)
                                (x:real^N)))
                               ((m:real^N->real^N->real^N)
                                ((vector_sub:real^N->real^N->real^N)
                                 (x':real^N)
                                (x:real^N))
                               (x:real^N)))) =
                               (real_inv:real->real)
                               ((vector_norm:real^N->real)
                               ((vector_sub:real^N->real^N->real^N)
                                (x':real^N)
                               (x:real^N))) %
                               (vector_sub:real^N->real^N->real^N)
                               ((f:real^N->real^N) (x':real^N))
                               ((vector_add:real^N->real^N->real^N)
                                ((f:real^N->real^N) (x:real^N))
                               ((real_of_num:num->real)2 %
                                (m:real^N->real^N->real^N)
                                ((vector_sub:real^N->real^N->real^N)
                                 (x':real^N)
                                (x:real^N))
                                (x:real^N)))) [146]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "&1")),7,6,5,4,3,17,16,19,23,111,110,116,115,145;
                  (eventually:(real^N->bool)->(real^N)net->bool)
                  (\(x':real^N).
                       (\(y:real^N).
                            (real_inv:real->real)
                            ((vector_norm:real^N->real)
                            ((vector_sub:real^N->real^N->real^N)
                             (y:real^N)
                            (x:real^N))) %
                            (vector_sub:real^N->real^N->real^N)
                            ((f:real^N->real^N) (y:real^N))
                            ((vector_add:real^N->real^N->real^N)
                             ((f:real^N->real^N) (x:real^N))
                            ((vector_add:real^N->real^N->real^N)
                             ((m:real^N->real^N->real^N) (x:real^N)
                             ((vector_sub:real^N->real^N->real^N)
                              (y:real^N)
                             (x:real^N)))
                            ((m:real^N->real^N->real^N)
                             ((vector_sub:real^N->real^N->real^N)
                              (y:real^N)
                             (x:real^N))
                            (x:real^N)))))
                       (x':real^N) =
                       (\(y:real^N).
                            (real_inv:real->real)
                            ((vector_norm:real^N->real)
                            ((vector_sub:real^N->real^N->real^N)
                             (y:real^N)
                            (x:real^N))) %
                            (vector_sub:real^N->real^N->real^N)
                            ((f:real^N->real^N) (y:real^N))
                            ((vector_add:real^N->real^N->real^N)
                             ((f:real^N->real^N) (x:real^N))
                            ((real_of_num:num->real)2 %
                             (m:real^N->real^N->real^N)
                             ((vector_sub:real^N->real^N->real^N)
                              (y:real^N)
                             (x:real^N))
                             (x:real^N))))
                       (x':real^N))
                  ((at:real^N->(real^N)net) (x:real^N) within
                   (s:real^N->bool)) [147]
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EVENTUALLY_WITHIN])),7,6,5,4,3,17,16,19,23,111,110,116,115,146;
                  ((\(y:real^N).
                        (real_inv:real->real)
                        ((vector_norm:real^N->real)
                        ((vector_sub:real^N->real^N->real^N) (y:real^N)
                        (x:real^N))) %
                        (vector_sub:real^N->real^N->real^N)
                        ((f:real^N->real^N) (y:real^N))
                        ((vector_add:real^N->real^N->real^N)
                         ((f:real^N->real^N) (x:real^N))
                        ((vector_add:real^N->real^N->real^N)
                         ((m:real^N->real^N->real^N) (x:real^N)
                         ((vector_sub:real^N->real^N->real^N)
                          (y:real^N)
                         (x:real^N)))
                        ((m:real^N->real^N->real^N)
                         ((vector_sub:real^N->real^N->real^N)
                          (y:real^N)
                         (x:real^N))
                        (x:real^N))))) -->
                   (vec:num->real^N) 0)
                  ((at:real^N->(real^N)net) (x:real^N) within
                   (s:real^N->bool))
                  ==> ((\(y:real^N).
                            (real_inv:real->real)
                            ((vector_norm:real^N->real)
                            ((vector_sub:real^N->real^N->real^N)
                             (y:real^N)
                            (x:real^N))) %
                            (vector_sub:real^N->real^N->real^N)
                            ((f:real^N->real^N) (y:real^N))
                            ((vector_add:real^N->real^N->real^N)
                             ((f:real^N->real^N) (x:real^N))
                            ((real_of_num:num->real)2 %
                             (m:real^N->real^N->real^N)
                             ((vector_sub:real^N->real^N->real^N)
                              (y:real^N)
                             (x:real^N))
                             (x:real^N)))) -->
                       (vec:num->real^N) 0)
                      ((at:real^N->(real^N)net) (x:real^N) within
                       (s:real^N->bool)) [148]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] LIM_TRANSFORM_EVENTUALLY)),7,6,5,4,3,17,16,19,23,111,110,116,115,147;
                  ((\(y:real^N).
                        (real_inv:real->real)
                        ((vector_norm:real^N->real)
                        ((vector_sub:real^N->real^N->real^N) (y:real^N)
                        ((netlimit:(real^N)net->real^N)
                        ((at:real^N->(real^N)net) (x:real^N) within
                         (s:real^N->bool))))) %
                        (vector_sub:real^N->real^N->real^N)
                        ((f:real^N->real^N) (y:real^N))
                        ((vector_add:real^N->real^N->real^N)
                         ((f:real^N->real^N)
                         ((netlimit:(real^N)net->real^N)
                         ((at:real^N->(real^N)net) (x:real^N) within
                          (s:real^N->bool))))
                        ((vector_add:real^N->real^N->real^N)
                         ((m:real^N->real^N->real^N) (x:real^N)
                         ((vector_sub:real^N->real^N->real^N)
                          (y:real^N)
                         ((netlimit:(real^N)net->real^N)
                         ((at:real^N->(real^N)net) (x:real^N) within
                          (s:real^N->bool)))))
                        ((m:real^N->real^N->real^N)
                         ((vector_sub:real^N->real^N->real^N)
                          (y:real^N)
                         ((netlimit:(real^N)net->real^N)
                         ((at:real^N->(real^N)net) (x:real^N) within
                          (s:real^N->bool))))
                        (x:real^N))))) -->
                   (vec:num->real^N) 0)
                  ((at:real^N->(real^N)net) (x:real^N) within
                   (s:real^N->bool))
                  ==> ((\(y:real^N).
                            (real_inv:real->real)
                            ((vector_norm:real^N->real)
                            ((vector_sub:real^N->real^N->real^N)
                             (y:real^N)
                            ((netlimit:(real^N)net->real^N)
                            ((at:real^N->(real^N)net) (x:real^N) within
                             (s:real^N->bool))))) %
                            (vector_sub:real^N->real^N->real^N)
                            ((f:real^N->real^N) (y:real^N))
                            ((vector_add:real^N->real^N->real^N)
                             ((f:real^N->real^N)
                             ((netlimit:(real^N)net->real^N)
                             ((at:real^N->(real^N)net) (x:real^N) within
                              (s:real^N->bool))))
                            ((real_of_num:num->real)2 %
                             (m:real^N->real^N->real^N)
                             ((vector_sub:real^N->real^N->real^N)
                              (y:real^N)
                             ((netlimit:(real^N)net->real^N)
                             ((at:real^N->(real^N)net) (x:real^N) within
                              (s:real^N->bool))))
                             (x:real^N)))) -->
                       (vec:num->real^N) 0)
                      ((at:real^N->(real^N)net) (x:real^N) within
                       (s:real^N->bool)) [149]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NETLIMIT_WITHIN]),7,6,5,4,3,17,16,19,23,111,110,116,115,148;
                  ((linear:(real^N->real^N)->bool)
                   (\(d:real^N).
                        (vector_add:real^N->real^N->real^N)
                        ((m:real^N->real^N->real^N) (x:real^N)
                        (d:real^N))
                        ((m:real^N->real^N->real^N) (d:real^N)
                        (x:real^N)))
                   ==> (linear:(real^N->real^N)->bool)
                       (\(h:real^N).
                            (real_of_num:num->real)2 %
                            (m:real^N->real^N->real^N) (h:real^N)
                            (x:real^N))) /\
                  (((\(y:real^N).
                         (real_inv:real->real)
                         ((vector_norm:real^N->real)
                         ((vector_sub:real^N->real^N->real^N)
                          (y:real^N)
                         ((netlimit:(real^N)net->real^N)
                         ((at:real^N->(real^N)net) (x:real^N) within
                          (s:real^N->bool))))) %
                         (vector_sub:real^N->real^N->real^N)
                         ((f:real^N->real^N) (y:real^N))
                         ((vector_add:real^N->real^N->real^N)
                          ((f:real^N->real^N)
                          ((netlimit:(real^N)net->real^N)
                          ((at:real^N->(real^N)net) (x:real^N) within
                           (s:real^N->bool))))
                         ((vector_add:real^N->real^N->real^N)
                          ((m:real^N->real^N->real^N) (x:real^N)
                          ((vector_sub:real^N->real^N->real^N)
                           (y:real^N)
                          ((netlimit:(real^N)net->real^N)
                          ((at:real^N->(real^N)net) (x:real^N) within
                           (s:real^N->bool)))))
                         ((m:real^N->real^N->real^N)
                          ((vector_sub:real^N->real^N->real^N)
                           (y:real^N)
                          ((netlimit:(real^N)net->real^N)
                          ((at:real^N->(real^N)net) (x:real^N) within
                           (s:real^N->bool))))
                         (x:real^N))))) -->
                    (vec:num->real^N) 0)
                   ((at:real^N->(real^N)net) (x:real^N) within
                    (s:real^N->bool))
                   ==> ((\(y:real^N).
                             (real_inv:real->real)
                             ((vector_norm:real^N->real)
                             ((vector_sub:real^N->real^N->real^N)
                              (y:real^N)
                             ((netlimit:(real^N)net->real^N)
                             ((at:real^N->(real^N)net) (x:real^N) within
                              (s:real^N->bool))))) %
                             (vector_sub:real^N->real^N->real^N)
                             ((f:real^N->real^N) (y:real^N))
                             ((vector_add:real^N->real^N->real^N)
                              ((f:real^N->real^N)
                              ((netlimit:(real^N)net->real^N)
                              ((at:real^N->(real^N)net) (x:real^N) within
                               (s:real^N->bool))))
                             ((real_of_num:num->real)2 %
                              (m:real^N->real^N->real^N)
                              ((vector_sub:real^N->real^N->real^N)
                               (y:real^N)
                              ((netlimit:(real^N)net->real^N)
                              ((at:real^N->(real^N)net) (x:real^N) within
                               (s:real^N->bool))))
                              (x:real^N)))) -->
                        (vec:num->real^N) 0)
                       ((at:real^N->(real^N)net) (x:real^N) within
                        (s:real^N->bool))) [150]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),7,6,5,4,3,17,16,19,23,111,110,116,115,117,149;
                  (linear:(real^N->real^N)->bool)
                  (\(d:real^N).
                       (vector_add:real^N->real^N->real^N)
                       ((m:real^N->real^N->real^N) (x:real^N)
                       (d:real^N))
                       ((m:real^N->real^N->real^N) (d:real^N)
                       (x:real^N))) /\
                  ((\(y:real^N).
                        (real_inv:real->real)
                        ((vector_norm:real^N->real)
                        ((vector_sub:real^N->real^N->real^N) (y:real^N)
                        ((netlimit:(real^N)net->real^N)
                        ((at:real^N->(real^N)net) (x:real^N) within
                         (s:real^N->bool))))) %
                        (vector_sub:real^N->real^N->real^N)
                        ((f:real^N->real^N) (y:real^N))
                        ((vector_add:real^N->real^N->real^N)
                         ((f:real^N->real^N)
                         ((netlimit:(real^N)net->real^N)
                         ((at:real^N->(real^N)net) (x:real^N) within
                          (s:real^N->bool))))
                        ((vector_add:real^N->real^N->real^N)
                         ((m:real^N->real^N->real^N) (x:real^N)
                         ((vector_sub:real^N->real^N->real^N)
                          (y:real^N)
                         ((netlimit:(real^N)net->real^N)
                         ((at:real^N->(real^N)net) (x:real^N) within
                          (s:real^N->bool)))))
                        ((m:real^N->real^N->real^N)
                         ((vector_sub:real^N->real^N->real^N)
                          (y:real^N)
                         ((netlimit:(real^N)net->real^N)
                         ((at:real^N->(real^N)net) (x:real^N) within
                          (s:real^N->bool))))
                        (x:real^N))))) -->
                   (vec:num->real^N) 0)
                  ((at:real^N->(real^N)net) (x:real^N) within
                   (s:real^N->bool))
                  ==> (linear:(real^N->real^N)->bool)
                      (\(h:real^N).
                           (real_of_num:num->real)2 %
                           (m:real^N->real^N->real^N) (h:real^N)
                           (x:real^N)) /\
                      ((\(y:real^N).
                            (real_inv:real->real)
                            ((vector_norm:real^N->real)
                            ((vector_sub:real^N->real^N->real^N)
                             (y:real^N)
                            ((netlimit:(real^N)net->real^N)
                            ((at:real^N->(real^N)net) (x:real^N) within
                             (s:real^N->bool))))) %
                            (vector_sub:real^N->real^N->real^N)
                            ((f:real^N->real^N) (y:real^N))
                            ((vector_add:real^N->real^N->real^N)
                             ((f:real^N->real^N)
                             ((netlimit:(real^N)net->real^N)
                             ((at:real^N->(real^N)net) (x:real^N) within
                              (s:real^N->bool))))
                            ((real_of_num:num->real)2 %
                             (m:real^N->real^N->real^N)
                             ((vector_sub:real^N->real^N->real^N)
                              (y:real^N)
                             ((netlimit:(real^N)net->real^N)
                             ((at:real^N->(real^N)net) (x:real^N) within
                              (s:real^N->bool))))
                             (x:real^N)))) -->
                       (vec:num->real^N) 0)
                      ((at:real^N->(real^N)net) (x:real^N) within
                       (s:real^N->bool)) [151]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_AND),7,6,5,4,3,17,16,19,23,111,110,116,115,150;
                  ((f:real^N->real^N) has_derivative
                   (\(d:real^N).
                        (vector_add:real^N->real^N->real^N)
                        ((m:real^N->real^N->real^N) (x:real^N)
                        (d:real^N))
                        ((m:real^N->real^N->real^N) (d:real^N)
                        (x:real^N))))
                  ((at:real^N->(real^N)net) (x:real^N) within
                   (s:real^N->bool))
                  ==> ((f:real^N->real^N) has_derivative
                       (\(h:real^N).
                            (real_of_num:num->real)2 %
                            (m:real^N->real^N->real^N) (h:real^N)
                            (x:real^N)))
                      ((at:real^N->(real^N)net) (x:real^N) within
                       (s:real^N->bool)) [152]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [has_derivative]),7,6,5,4,3,17,16,19,23,111,110,116,115,151;
                  (((\(x:real^N). (x:real^N)) has_derivative
                    (\(x:real^N). (x:real^N)))
                   ((at:real^N->(real^N)net) (x:real^N) within
                    (s:real^N->bool)) /\
                   ((\(x:real^N). (x:real^N)) has_derivative
                    (\(x:real^N). (x:real^N)))
                   ((at:real^N->(real^N)net) (x:real^N) within
                    (s:real^N->bool)) /\
                   (bilinear:(real^N->real^N->real^N)->bool)
                   (m:real^N->real^N->real^N)
                   ==> ((\(x:real^N).
                             (m:real^N->real^N->real^N)
                             ((\(x:real^N). (x:real^N)) (x:real^N))
                             ((\(x:real^N). (x:real^N)) (x:real^N))) has_derivative
                        (\(d:real^N).
                             (vector_add:real^N->real^N->real^N)
                             ((m:real^N->real^N->real^N)
                              ((\(x:real^N). (x:real^N)) (x:real^N))
                             ((\(x:real^N). (x:real^N)) (d:real^N)))
                             ((m:real^N->real^N->real^N)
                              ((\(x:real^N). (x:real^N)) (d:real^N))
                             ((\(x:real^N). (x:real^N)) (x:real^N)))))
                       ((at:real^N->(real^N)net) (x:real^N) within
                        (s:real^N->bool)))
                  ==> ((\(x:real^N).
                            (m:real^N->real^N->real^N) (x:real^N)
                            (x:real^N)) has_derivative
                       (\(h:real^N).
                            (real_of_num:num->real)2 %
                            (m:real^N->real^N->real^N) (h:real^N)
                            (x:real^N)))
                      ((at:real^N->(real^N)net) (x:real^N) within
                       (s:real^N->bool)) [153]
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [HAS_DERIVATIVE_ID])),7,6,5,4,3,17,16,19,23,111,110,116,115,152;
                  ((\(x:real^N).
                        (m:real^N->real^N->real^N) (x:real^N)
                        (x:real^N)) has_derivative
                   (\(h:real^N).
                        (real_of_num:num->real)2 %
                        (m:real^N->real^N->real^N) (h:real^N)
                        (x:real^N)))
                  ((at:real^N->(real^N)net) (x:real^N) within
                   (s:real^N->bool)) [154]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "m:real^N->real^N->real^N";
     parse_term "\\x:real^N. x";
     parse_term "\\x:real^N. x";
     parse_term "\\x:real^N. x";
     parse_term "\\x:real^N. x";
     parse_term "x:real^N";
     parse_term "s:real^N->bool"] HAS_DERIVATIVE_BILINEAR_WITHIN)),7,6,5,4,3,17,16,19,23,111,110,116,115,153;
                  ~((x:real^N) = (vec:num->real^N) 0)
                  ==> (x:real^N) IN (s:real^N->bool)
                  ==> ~((a:real^N) = (vec:num->real^N) 0)
                  ==> (a:real^N) IN (s:real^N->bool)
                  ==> (!(x:real^N).
                           ((f:real^N->real^N) (x:real^N) =
                            (vec:num->real^N) 0) =
                           (x:real^N) =
                           (vec:num->real^N) 0)
                  ==> (\(x:real^N).
                           (m:real^N->real^N->real^N) (x:real^N)
                           (x:real^N)) =
                      (f:real^N->real^N)
                  ==> (!(x:real^N) (y:real^N) (z:real^N).
                           (m:real^N->real^N->real^N) (x:real^N)
                           ((vector_add:real^N->real^N->real^N)
                            (y:real^N)
                           (z:real^N)) =
                           (vector_add:real^N->real^N->real^N)
                           ((m:real^N->real^N->real^N) (x:real^N)
                           (y:real^N))
                           ((m:real^N->real^N->real^N) (x:real^N)
                           (z:real^N)))
                  ==> (!(x:real^N) (y:real^N) (c:real).
                           (m:real^N->real^N->real^N) (x:real^N)
                           ((c:real) % (y:real^N)) =
                           (c:real) %
                           (m:real^N->real^N->real^N) (x:real^N)
                           (y:real^N))
                  ==> 3 <= (dim:(real^N->bool)->num) (s:real^N->bool)
                  ==> (!(x:real^N) (y:real^N).
                           (x:real^N) IN (s:real^N->bool) /\
                           (y:real^N) IN (s:real^N->bool)
                           ==> (m:real^N->real^N->real^N) (x:real^N)
                               (y:real^N) IN
                               (s:real^N->bool) /\
                               (m:real^N->real^N->real^N) (x:real^N)
                               (y:real^N) =
                               (m:real^N->real^N->real^N) (y:real^N)
                               (x:real^N))
                  ==> (!(x:real^N) (y:real^N).
                           (m:real^N->real^N->real^N) (x:real^N)
                           (y:real^N) =
                           (vec:num->real^N) 0
                           ==> (x:real^N) = (vec:num->real^N) 0 \/
                               (y:real^N) = (vec:num->real^N) 0)
                  ==> (subspace:(real^N->bool)->bool) (s:real^N->bool)
                  ==> (!(x:real^N).
                           (linear:(real^N->real^N)->bool)
                           (\(y:real^N).
                                (m:real^N->real^N->real^N) (x:real^N)
                                (y:real^N))) /\
                      (!(y:real^N).
                           (linear:(real^N->real^N)->bool)
                           (\(x:real^N).
                                (m:real^N->real^N->real^N) (x:real^N)
                                (y:real^N)))
                  ==> (linear:(real^N->real^N)->bool)
                      (\(h:real^N).
                           (real_of_num:num->real)2 %
                           (m:real^N->real^N->real^N) (h:real^N)
                           (x:real^N)) /\
                      (!(x':real^N) (y:real^N).
                           (x':real^N) IN (s:real^N->bool) /\
                           (y:real^N) IN (s:real^N->bool) /\
                           (real_of_num:num->real)2 %
                           (m:real^N->real^N->real^N) (x':real^N)
                           (x:real^N) =
                           (real_of_num:num->real)2 %
                           (m:real^N->real^N->real^N) (y:real^N)
                           (x:real^N)
                           ==> (x':real^N) = (y:real^N)) [155]
                  proof
                    assume ~((x:real^N) = (vec:num->real^N) 0) [156];
                    assume (x:real^N) IN (s:real^N->bool) [157];
                    assume ~((a:real^N) = (vec:num->real^N) 0) [158];
                    assume (a:real^N) IN (s:real^N->bool) [159];
                    assume !(x:real^N).
                               ((f:real^N->real^N) (x:real^N) =
                                (vec:num->real^N) 0) =
                               (x:real^N) =
                               (vec:num->real^N) 0 [160];
                    assume (\(x:real^N).
                                (m:real^N->real^N->real^N) (x:real^N)
                                (x:real^N)) =
                           (f:real^N->real^N) [161];
                    assume !(x:real^N) (y:real^N) (z:real^N).
                               (m:real^N->real^N->real^N) (x:real^N)
                               ((vector_add:real^N->real^N->real^N)
                                (y:real^N)
                               (z:real^N)) =
                               (vector_add:real^N->real^N->real^N)
                               ((m:real^N->real^N->real^N) (x:real^N)
                               (y:real^N))
                               ((m:real^N->real^N->real^N) (x:real^N)
                               (z:real^N)) [162];
                    assume !(x:real^N) (y:real^N) (c:real).
                               (m:real^N->real^N->real^N) (x:real^N)
                               ((c:real) % (y:real^N)) =
                               (c:real) %
                               (m:real^N->real^N->real^N) (x:real^N)
                               (y:real^N) [163];
                    assume 3 <=
                           (dim:(real^N->bool)->num) (s:real^N->bool) [164];
                    assume !(x:real^N) (y:real^N).
                               (x:real^N) IN (s:real^N->bool) /\
                               (y:real^N) IN (s:real^N->bool)
                               ==> (m:real^N->real^N->real^N)
                                   (x:real^N)
                                   (y:real^N) IN
                                   (s:real^N->bool) /\
                                   (m:real^N->real^N->real^N)
                                   (x:real^N)
                                   (y:real^N) =
                                   (m:real^N->real^N->real^N)
                                   (y:real^N)
                                   (x:real^N) [165];
                    assume !(x:real^N) (y:real^N).
                               (m:real^N->real^N->real^N) (x:real^N)
                               (y:real^N) =
                               (vec:num->real^N) 0
                               ==> (x:real^N) = (vec:num->real^N) 0 \/
                                   (y:real^N) = (vec:num->real^N) 0 [166];
                    assume (subspace:(real^N->bool)->bool)
                           (s:real^N->bool) [167];
                    assume (!(x:real^N).
                                (linear:(real^N->real^N)->bool)
                                (\(y:real^N).
                                     (m:real^N->real^N->real^N)
                                     (x:real^N)
                                     (y:real^N))) /\
                           (!(y:real^N).
                                (linear:(real^N->real^N)->bool)
                                (\(x:real^N).
                                     (m:real^N->real^N->real^N)
                                     (x:real^N)
                                     (y:real^N))) [168];
                    !(y:real^N) (z:real^N).
                        (y:real^N) IN (s:real^N->bool) /\
                        (z:real^N) IN (s:real^N->bool) /\
                        (real_of_num:num->real)2 %
                        (m:real^N->real^N->real^N) (y:real^N)
                        (x:real^N) =
                        (real_of_num:num->real)2 %
                        (m:real^N->real^N->real^N) (z:real^N)
                        (x:real^N)
                        ==> (y:real^N) = (z:real^N) [169]
                    proof
                      let y z be real^N;
                      (m:real^N->real^N->real^N) (y:real^N) (x:real^N) =
                      (m:real^N->real^N->real^N) (z:real^N) (x:real^N)
                      ==> (z:real^N) IN (s:real^N->bool)
                      ==> (y:real^N) IN (s:real^N->bool)
                      ==> (y:real^N) = (z:real^N) [170]
                      proof
                        assume (m:real^N->real^N->real^N) (y:real^N)
                               (x:real^N) =
                               (m:real^N->real^N->real^N) (z:real^N)
                               (x:real^N) [171];
                        assume (z:real^N) IN (s:real^N->bool) [172];
                        assume (y:real^N) IN (s:real^N->bool) [173];
                        (m:real^N->real^N->real^N) (y:real^N)
                        (x:real^N) =
                        (m:real^N->real^N->real^N) (z:real^N)
                        (x:real^N)
                        ==> (z:real^N) IN (s:real^N->bool)
                        ==> (y:real^N) IN (s:real^N->bool)
                        ==> ~((x:real^N) = (vec:num->real^N) 0)
                        ==> (x:real^N) IN (s:real^N->bool)
                        ==> ~((a:real^N) = (vec:num->real^N) 0)
                        ==> (a:real^N) IN (s:real^N->bool)
                        ==> (!(x:real^N).
                                 ((f:real^N->real^N) (x:real^N) =
                                  (vec:num->real^N) 0) =
                                 (x:real^N) =
                                 (vec:num->real^N) 0)
                        ==> (\(x:real^N).
                                 (m:real^N->real^N->real^N) (x:real^N)
                                 (x:real^N)) =
                            (f:real^N->real^N)
                        ==> (!(x:real^N) (y:real^N) (z:real^N).
                                 (m:real^N->real^N->real^N) (x:real^N)
                                 ((vector_add:real^N->real^N->real^N)
                                  (y:real^N)
                                 (z:real^N)) =
                                 (vector_add:real^N->real^N->real^N)
                                 ((m:real^N->real^N->real^N) (x:real^N)
                                 (y:real^N))
                                 ((m:real^N->real^N->real^N) (x:real^N)
                                 (z:real^N)))
                        ==> (!(x:real^N) (y:real^N) (c:real).
                                 (m:real^N->real^N->real^N) (x:real^N)
                                 ((c:real) % (y:real^N)) =
                                 (c:real) %
                                 (m:real^N->real^N->real^N) (x:real^N)
                                 (y:real^N))
                        ==> 3 <=
                            (dim:(real^N->bool)->num) (s:real^N->bool)
                        ==> (!(x:real^N) (y:real^N).
                                 (x:real^N) IN (s:real^N->bool) /\
                                 (y:real^N) IN (s:real^N->bool)
                                 ==> (m:real^N->real^N->real^N)
                                     (x:real^N)
                                     (y:real^N) IN
                                     (s:real^N->bool) /\
                                     (m:real^N->real^N->real^N)
                                     (x:real^N)
                                     (y:real^N) =
                                     (m:real^N->real^N->real^N)
                                     (y:real^N)
                                     (x:real^N))
                        ==> (subspace:(real^N->bool)->bool)
                            (s:real^N->bool)
                        ==> (!(x:real^N).
                                 (!(x':real^N) (y:real^N).
                                      (m:real^N->real^N->real^N)
                                      (x:real^N)
                                      ((vector_add:real^N->real^N->real^N)
                                       (x':real^N)
                                      (y:real^N)) =
                                      (vector_add:real^N->real^N->real^N)
                                      ((m:real^N->real^N->real^N)
                                       (x:real^N)
                                      (x':real^N))
                                      ((m:real^N->real^N->real^N)
                                       (x:real^N)
                                      (y:real^N))) /\
                                 (!(c:real) (x':real^N).
                                      (m:real^N->real^N->real^N)
                                      (x:real^N)
                                      ((c:real) % (x':real^N)) =
                                      (c:real) %
                                      (m:real^N->real^N->real^N)
                                      (x:real^N)
                                      (x':real^N))) /\
                            (!(y:real^N).
                                 (!(x:real^N) (y':real^N).
                                      (m:real^N->real^N->real^N)
                                      ((vector_add:real^N->real^N->real^N)
                                       (x:real^N)
                                      (y':real^N))
                                      (y:real^N) =
                                      (vector_add:real^N->real^N->real^N)
                                      ((m:real^N->real^N->real^N)
                                       (x:real^N)
                                      (y:real^N))
                                      ((m:real^N->real^N->real^N)
                                       (y':real^N)
                                      (y:real^N))) /\
                                 (!(c:real) (x:real^N).
                                      (m:real^N->real^N->real^N)
                                      ((c:real) % (x:real^N))
                                      (y:real^N) =
                                      (c:real) %
                                      (m:real^N->real^N->real^N)
                                      (x:real^N)
                                      (y:real^N)))
                        ==> (m:real^N->real^N->real^N) (x:real^N)
                            ((vector_add:real^N->real^N->real^N)
                             (y:real^N)
                            ((real_neg:real->real)
                             ((real_of_num:num->real)1) %
                             (z:real^N))) =
                            (vec:num->real^N) 0 [174]
                        proof
                          assume (m:real^N->real^N->real^N) (y:real^N)
                                 (x:real^N) =
                                 (m:real^N->real^N->real^N) (z:real^N)
                                 (x:real^N) [175];
                          assume (z:real^N) IN (s:real^N->bool) [176];
                          assume (y:real^N) IN (s:real^N->bool) [177];
                          assume ~((x:real^N) = (vec:num->real^N) 0) [178];
                          assume (x:real^N) IN (s:real^N->bool) [179];
                          assume ~((a:real^N) = (vec:num->real^N) 0) [180];
                          assume (a:real^N) IN (s:real^N->bool) [181];
                          assume !(x:real^N).
                                     ((f:real^N->real^N) (x:real^N) =
                                      (vec:num->real^N) 0) =
                                     (x:real^N) =
                                     (vec:num->real^N) 0 [182];
                          assume (\(x:real^N).
                                      (m:real^N->real^N->real^N)
                                      (x:real^N)
                                      (x:real^N)) =
                                 (f:real^N->real^N) [183];
                          assume !(x:real^N) (y:real^N) (z:real^N).
                                     (m:real^N->real^N->real^N)
                                     (x:real^N)
                                     ((vector_add:real^N->real^N->real^N)
                                      (y:real^N)
                                     (z:real^N)) =
                                     (vector_add:real^N->real^N->real^N)
                                     ((m:real^N->real^N->real^N)
                                      (x:real^N)
                                     (y:real^N))
                                     ((m:real^N->real^N->real^N)
                                      (x:real^N)
                                     (z:real^N)) [184];
                          assume !(x:real^N) (y:real^N) (c:real).
                                     (m:real^N->real^N->real^N)
                                     (x:real^N)
                                     ((c:real) % (y:real^N)) =
                                     (c:real) %
                                     (m:real^N->real^N->real^N)
                                     (x:real^N)
                                     (y:real^N) [185];
                          assume 3 <=
                                 (dim:(real^N->bool)->num)
                                 (s:real^N->bool) [186];
                          assume !(x:real^N) (y:real^N).
                                     (x:real^N) IN (s:real^N->bool) /\
                                     (y:real^N) IN (s:real^N->bool)
                                     ==> (m:real^N->real^N->real^N)
                                         (x:real^N)
                                         (y:real^N) IN
                                         (s:real^N->bool) /\
                                         (m:real^N->real^N->real^N)
                                         (x:real^N)
                                         (y:real^N) =
                                         (m:real^N->real^N->real^N)
                                         (y:real^N)
                                         (x:real^N) [187];
                          assume (subspace:(real^N->bool)->bool)
                                 (s:real^N->bool) [188];
                          assume (!(x:real^N).
                                      (!(x':real^N) (y:real^N).
                                           (m:real^N->real^N->real^N)
                                           (x:real^N)
                                           ((vector_add:real^N->real^N->real^N)
                                            (x':real^N)
                                           (y:real^N)) =
                                           (vector_add:real^N->real^N->real^N)
                                           ((m:real^N->real^N->real^N)
                                            (x:real^N)
                                           (x':real^N))
                                           ((m:real^N->real^N->real^N)
                                            (x:real^N)
                                           (y:real^N))) /\
                                      (!(c:real) (x':real^N).
                                           (m:real^N->real^N->real^N)
                                           (x:real^N)
                                           ((c:real) % (x':real^N)) =
                                           (c:real) %
                                           (m:real^N->real^N->real^N)
                                           (x:real^N)
                                           (x':real^N))) /\
                                 (!(y:real^N).
                                      (!(x:real^N) (y':real^N).
                                           (m:real^N->real^N->real^N)
                                           ((vector_add:real^N->real^N->real^N)
                                            (x:real^N)
                                           (y':real^N))
                                           (y:real^N) =
                                           (vector_add:real^N->real^N->real^N)
                                           ((m:real^N->real^N->real^N)
                                            (x:real^N)
                                           (y:real^N))
                                           ((m:real^N->real^N->real^N)
                                            (y':real^N)
                                           (y:real^N))) /\
                                      (!(c:real) (x:real^N).
                                           (m:real^N->real^N->real^N)
                                           ((c:real) % (x:real^N))
                                           (y:real^N) =
                                           (c:real) %
                                           (m:real^N->real^N->real^N)
                                           (x:real^N)
                                           (y:real^N))) [189];
                          (m:real^N->real^N->real^N) (x:real^N)
                          (y:real^N) =
                          (m:real^N->real^N->real^N) (x:real^N)
                          (z:real^N) [190]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),189,188,187,186,185,184,183,182,181,180,179,178,177,176,175;
                          (vector_add:real^N->real^N->real^N)
                          ((m:real^N->real^N->real^N) (x:real^N)
                          (y:real^N))
                          ((real_neg:real->real)
                           ((real_of_num:num->real)1) %
                           (m:real^N->real^N->real^N) (x:real^N)
                           (z:real^N)) =
                          (vec:num->real^N) 0 [191]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [VECTOR_ARITH (parse_term "x + --(&1) % y:real^N = vec 0 <=> x = y")]),189,188,187,186,185,184,183,182,181,180,179,178,177,176,175,190;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),189,188,187,186,185,184,183,182,181,180,179,178,177,176,175,191;
                        (m:real^N->real^N->real^N) (x:real^N)
                        ((vector_add:real^N->real^N->real^N) (y:real^N)
                        ((real_neg:real->real)
                         ((real_of_num:num->real)1) %
                         (z:real^N))) =
                        (vec:num->real^N) 0 [192]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [linear])),168,167,165,164,163,162,161,160,159,158,157,156,173,172,171,174;
                        (x:real^N) = (vec:num->real^N) 0 \/
                        (vector_add:real^N->real^N->real^N) (y:real^N)
                        ((real_neg:real->real)
                         ((real_of_num:num->real)1) %
                         (z:real^N)) =
                        (vec:num->real^N) 0 [193]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),168,167,166,165,164,163,162,161,160,159,158,157,156,173,172,171,192;
                        (vector_add:real^N->real^N->real^N) (y:real^N)
                        ((real_neg:real->real)
                         ((real_of_num:num->real)1) %
                         (z:real^N)) =
                        (vec:num->real^N) 0
                        ==> (y:real^N) = (z:real^N) [194]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (CONV_TAC VECTOR_ARITH),168,167,166,165,164,163,162,161,160,159,158,157,156,173,172,171;
                        (x:real^N) = (vec:num->real^N) 0 \/
                        (vector_add:real^N->real^N->real^N) (y:real^N)
                        ((real_neg:real->real)
                         ((real_of_num:num->real)1) %
                         (z:real^N)) =
                        (vec:num->real^N) 0
                        ==> (y:real^N) = (z:real^N) [195]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),168,167,166,165,164,163,162,161,160,159,158,157,156,173,172,171,194;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "x:real^N = vec 0 \\/ y + --(&1) % z:real^N = vec 0") MP_TAC),168,167,166,165,164,163,162,161,160,159,158,157,156,173,172,171,193,195;
                      (y:real^N) IN (s:real^N->bool) /\
                      (z:real^N) IN (s:real^N->bool) /\
                      (m:real^N->real^N->real^N) (y:real^N) (x:real^N) =
                      (m:real^N->real^N->real^N) (z:real^N) (x:real^N)
                      ==> (y:real^N) = (z:real^N) [196]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),168,167,166,165,164,163,162,161,160,159,158,157,156,170;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [VECTOR_ARITH (parse_term "&2 % x:real^N = &2 % y <=> x = y")]),168,167,166,165,164,163,162,161,160,159,158,157,156,196;
                    !(x':real^N) (y:real^N).
                        (x':real^N) IN (s:real^N->bool) /\
                        (y:real^N) IN (s:real^N->bool) /\
                        (real_of_num:num->real)2 %
                        (m:real^N->real^N->real^N) (x':real^N)
                        (x:real^N) =
                        (real_of_num:num->real)2 %
                        (m:real^N->real^N->real^N) (y:real^N)
                        (x:real^N)
                        ==> (x':real^N) = (y:real^N) [197]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "y:real^N"; parse_term "z:real^N"]),168,167,166,165,164,163,162,161,160,159,158,157,156,169;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [LINEAR_COMPOSE_CMUL]),168,167,166,165,164,163,162,161,160,159,158,157,156,197;
                  (linear:(real^N->real^N)->bool)
                  (\(h:real^N).
                       (real_of_num:num->real)2 %
                       (m:real^N->real^N->real^N) (h:real^N) (x:real^N)) /\
                  (!(x':real^N) (y:real^N).
                       (x':real^N) IN (s:real^N->bool) /\
                       (y:real^N) IN (s:real^N->bool) /\
                       (real_of_num:num->real)2 %
                       (m:real^N->real^N->real^N) (x':real^N)
                       (x:real^N) =
                       (real_of_num:num->real)2 %
                       (m:real^N->real^N->real^N) (y:real^N) (x:real^N)
                       ==> (x':real^N) = (y:real^N)) [198]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [bilinear])),7,6,5,4,3,17,16,19,23,111,110,116,115,155;
                  (linear:(real^N->real^N)->bool)
                  (\(h:real^N).
                       (real_of_num:num->real)2 %
                       (m:real^N->real^N->real^N) (h:real^N) (x:real^N)) /\
                  (!(x':real^N).
                       (x':real^N) IN (s:real^N->bool)
                       ==> (real_of_num:num->real)2 %
                           (m:real^N->real^N->real^N) (x':real^N)
                           (x:real^N) IN
                           (s:real^N->bool)) /\
                  (!(x':real^N) (y:real^N).
                       (x':real^N) IN (s:real^N->bool) /\
                       (y:real^N) IN (s:real^N->bool) /\
                       (real_of_num:num->real)2 %
                       (m:real^N->real^N->real^N) (x':real^N)
                       (x:real^N) =
                       (real_of_num:num->real)2 %
                       (m:real^N->real^N->real^N) (y:real^N) (x:real^N)
                       ==> (x':real^N) = (y:real^N)) [199]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [SUBSPACE_MUL]),7,6,5,4,3,17,16,19,23,111,110,116,115,198;
                  (linear:(real^N->real^N)->bool)
                  (\(h:real^N).
                       (real_of_num:num->real)2 %
                       (m:real^N->real^N->real^N) (h:real^N) (x:real^N)) /\
                  (subspace:(real^N->bool)->bool) (s:real^N->bool) /\
                  (subspace:(real^N->bool)->bool) (s:real^N->bool) /\
                  (IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
                  (\(h:real^N).
                       (real_of_num:num->real)2 %
                       (m:real^N->real^N->real^N) (h:real^N) (x:real^N))
                  (s:real^N->bool) SUBSET
                  (s:real^N->bool) /\
                  (dim:(real^N->bool)->num) (s:real^N->bool) <=
                  (dim:(real^N->bool)->num) (s:real^N->bool) /\
                  (!(x':real^N) (y:real^N).
                       (x':real^N) IN (s:real^N->bool) /\
                       (y:real^N) IN (s:real^N->bool) /\
                       (\(h:real^N).
                            (real_of_num:num->real)2 %
                            (m:real^N->real^N->real^N) (h:real^N)
                            (x:real^N))
                       (x':real^N) =
                       (\(h:real^N).
                            (real_of_num:num->real)2 %
                            (m:real^N->real^N->real^N) (h:real^N)
                            (x:real^N))
                       (y:real^N)
                       ==> (x':real^N) = (y:real^N)) [200]
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LE_REFL; SUBSET; FORALL_IN_IMAGE])),7,6,5,4,3,17,16,19,23,111,110,116,115,199;
                  (IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
                  (\(h:real^N).
                       (real_of_num:num->real)2 %
                       (m:real^N->real^N->real^N) (h:real^N) (x:real^N))
                  (s:real^N->bool) =
                  (s:real^N->bool) [201]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LINEAR_INJECTIVE_IMP_SURJECTIVE_ON),7,6,5,4,3,17,16,19,23,111,110,116,115,200;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),7,6,5,4,3,17,16,19,23,111,110,116,115,154,201;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),7,6,5,4,3,17,16,19,23,111,110,114;
              (!(x:real^N).
                   (x:real^N) IN
                   (s:real^N->bool) DELETE (vec:num->real^N) 0
                   ==> (m:real^N->real^N->real^N) (x:real^N) (x:real^N) IN
                       (s:real^N->bool)) /\
              (!(x:real^N).
                   (x:real^N) IN (s:real^N->bool) /\
                   ~((x:real^N) = (vec:num->real^N) 0)
                   ==> ((\(x:real^N).
                             (m:real^N->real^N->real^N) (x:real^N)
                             (x:real^N)) has_derivative
                        (\(h:real^N).
                             (real_of_num:num->real)2 %
                             (m:real^N->real^N->real^N) (h:real^N)
                             (x:real^N)))
                       ((at:real^N->(real^N)net) (x:real^N) within
                        (s:real^N->bool)) /\
                       (IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
                       (\(h:real^N).
                            (real_of_num:num->real)2 %
                            (m:real^N->real^N->real^N) (h:real^N)
                            (x:real^N))
                       (s:real^N->bool) =
                       (s:real^N->bool)) [202]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),7,6,5,4,3,17,16,19,23,111,110,112,113;
              (IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
              (\(x:real^N).
                   (m:real^N->real^N->real^N) (x:real^N) (x:real^N))
              ((s:real^N->bool) DELETE (vec:num->real^N) 0) SUBSET
              (s:real^N->bool) /\
              (!(x:real^N).
                   (x:real^N) IN (s:real^N->bool) /\
                   ~((x:real^N) = (vec:num->real^N) 0)
                   ==> ((\(x:real^N).
                             (m:real^N->real^N->real^N) (x:real^N)
                             (x:real^N)) has_derivative
                        (\(h:real^N).
                             (real_of_num:num->real)2 %
                             (m:real^N->real^N->real^N) (h:real^N)
                             (x:real^N)))
                       ((at:real^N->(real^N)net) (x:real^N) within
                        (s:real^N->bool)) /\
                       (IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
                       (\(h:real^N).
                            (real_of_num:num->real)2 %
                            (m:real^N->real^N->real^N) (h:real^N)
                            (x:real^N))
                       (s:real^N->bool) =
                       (s:real^N->bool)) [203]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; FORALL_IN_IMAGE]),7,6,5,4,3,17,16,19,23,111,110,202;
              (IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
              (f:real^N->real^N)
              ((s:real^N->bool) DELETE (vec:num->real^N) 0) SUBSET
              (s:real^N->bool) /\
              (!(x:real^N).
                   (x:real^N) IN (s:real^N->bool) /\
                   ~((x:real^N) = (vec:num->real^N) 0)
                   ==> ((f:real^N->real^N) has_derivative
                        (\(h:real^N).
                             (real_of_num:num->real)2 %
                             (m:real^N->real^N->real^N) (h:real^N)
                             (x:real^N)))
                       ((at:real^N->(real^N)net) (x:real^N) within
                        (s:real^N->bool)) /\
                       (IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
                       (\(h:real^N).
                            (real_of_num:num->real)2 %
                            (m:real^N->real^N->real^N) (h:real^N)
                            (x:real^N))
                       (s:real^N->bool) =
                       (s:real^N->bool)) [204]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "f"),7,6,5,4,3,17,16,19,23,111,110,203;
              !(u:real^N->bool).
                  (?(u':real^N->bool) (g:real^N->real^N) (g':real^N->real^N->real^N).
                       (open_in:(real^N)topology->(real^N->bool)->bool)
                       ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                        (euclidean:(real^N)topology)
                       (s:real^N->bool))
                       (u:real^N->bool) /\
                       (a:real^N) IN (u:real^N->bool) /\
                       (u:real^N->bool) SUBSET
                       (s:real^N->bool) DELETE (vec:num->real^N) 0 /\
                       (open_in:(real^N)topology->(real^N->bool)->bool)
                       ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                        (euclidean:(real^N)topology)
                       (s:real^N->bool))
                       (u':real^N->bool) /\
                       (f:real^N->real^N) (a:real^N) IN
                       (u':real^N->bool) /\
                       (homeomorphism:(real^N->bool)#(real^N->bool)->(real^N->real^N)#(real^N->real^N)->bool)
                       ((u:real^N->bool),(u':real^N->bool))
                       ((f:real^N->real^N),(g:real^N->real^N)) /\
                       (!(x:real^N).
                            (x:real^N) IN (u:real^N->bool)
                            ==> ((f:real^N->real^N) has_derivative
                                 (\(h:real^N).
                                      (real_of_num:num->real)2 %
                                      (m:real^N->real^N->real^N)
                                      (h:real^N)
                                      (x:real^N)))
                                ((at:real^N->(real^N)net) (x:real^N) within
                                 (s:real^N->bool)) /\
                                (!(h:real^N).
                                     (h:real^N) IN (s:real^N->bool)
                                     ==> (real_of_num:num->real)2 %
                                         (m:real^N->real^N->real^N)
                                         ((g':real^N->real^N->real^N)
                                          ((f:real^N->real^N)
                                          (x:real^N))
                                         (h:real^N))
                                         (x:real^N) =
                                         (h:real^N) /\
                                         (g':real^N->real^N->real^N)
                                         ((f:real^N->real^N)
                                         (x:real^N))
                                         ((real_of_num:num->real)2 %
                                          (m:real^N->real^N->real^N)
                                          (h:real^N)
                                          (x:real^N)) =
                                         (h:real^N))) /\
                       (!(y:real^N).
                            (y:real^N) IN (u':real^N->bool)
                            ==> ((g:real^N->real^N) has_derivative
                                 (g':real^N->real^N->real^N) (y:real^N))
                                ((at:real^N->(real^N)net) (y:real^N) within
                                 (s:real^N->bool)) /\
                                (!(h:real^N).
                                     (h:real^N) IN (s:real^N->bool)
                                     ==> (real_of_num:num->real)2 %
                                         (m:real^N->real^N->real^N)
                                         ((g':real^N->real^N->real^N)
                                          (y:real^N)
                                         (h:real^N))
                                         ((g:real^N->real^N)
                                         (y:real^N)) =
                                         (h:real^N) /\
                                         (g':real^N->real^N->real^N)
                                         (y:real^N)
                                         ((real_of_num:num->real)2 %
                                          (m:real^N->real^N->real^N)
                                          (h:real^N)
                                          ((g:real^N->real^N)
                                          (y:real^N))) =
                                         (h:real^N))))
                  ==> (?(v:real^N->bool) (q:real^N->real^N).
                           (a:real^N) IN (u:real^N->bool) /\
                           (open_in:(real^N)topology->(real^N->bool)->bool)
                           ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                            (euclidean:(real^N)topology)
                           ((s:real^N->bool) DELETE
                            (vec:num->real^N) 0))
                           (u:real^N->bool) /\
                           (open_in:(real^N)topology->(real^N->bool)->bool)
                           ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                            (euclidean:(real^N)topology)
                           ((s:real^N->bool) DELETE
                            (vec:num->real^N) 0))
                           (v:real^N->bool) /\
                           (homeomorphism:(real^N->bool)#(real^N->bool)->(real^N->real^N)#(real^N->real^N)->bool)
                           ((u:real^N->bool),(v:real^N->bool))
                           ((f:real^N->real^N),(q:real^N->real^N))) [205]
              proof
                let u be real^N->bool;
                !(v:real^N->bool).
                    (?(g:real^N->real^N) (g':real^N->real^N->real^N).
                         (open_in:(real^N)topology->(real^N->bool)->bool)
                         ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                          (euclidean:(real^N)topology)
                         (s:real^N->bool))
                         (u:real^N->bool) /\
                         (a:real^N) IN (u:real^N->bool) /\
                         (u:real^N->bool) SUBSET
                         (s:real^N->bool) DELETE (vec:num->real^N) 0 /\
                         (open_in:(real^N)topology->(real^N->bool)->bool)
                         ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                          (euclidean:(real^N)topology)
                         (s:real^N->bool))
                         (v:real^N->bool) /\
                         (f:real^N->real^N) (a:real^N) IN
                         (v:real^N->bool) /\
                         (homeomorphism:(real^N->bool)#(real^N->bool)->(real^N->real^N)#(real^N->real^N)->bool)
                         ((u:real^N->bool),(v:real^N->bool))
                         ((f:real^N->real^N),(g:real^N->real^N)) /\
                         (!(x:real^N).
                              (x:real^N) IN (u:real^N->bool)
                              ==> ((f:real^N->real^N) has_derivative
                                   (\(h:real^N).
                                        (real_of_num:num->real)2 %
                                        (m:real^N->real^N->real^N)
                                        (h:real^N)
                                        (x:real^N)))
                                  ((at:real^N->(real^N)net) (x:real^N) within
                                   (s:real^N->bool)) /\
                                  (!(h:real^N).
                                       (h:real^N) IN (s:real^N->bool)
                                       ==> (real_of_num:num->real)2 %
                                           (m:real^N->real^N->real^N)
                                           ((g':real^N->real^N->real^N)
                                            ((f:real^N->real^N)
                                            (x:real^N))
                                           (h:real^N))
                                           (x:real^N) =
                                           (h:real^N) /\
                                           (g':real^N->real^N->real^N)
                                           ((f:real^N->real^N)
                                           (x:real^N))
                                           ((real_of_num:num->real)2 %
                                            (m:real^N->real^N->real^N)
                                            (h:real^N)
                                            (x:real^N)) =
                                           (h:real^N))) /\
                         (!(y:real^N).
                              (y:real^N) IN (v:real^N->bool)
                              ==> ((g:real^N->real^N) has_derivative
                                   (g':real^N->real^N->real^N)
                                   (y:real^N))
                                  ((at:real^N->(real^N)net) (y:real^N) within
                                   (s:real^N->bool)) /\
                                  (!(h:real^N).
                                       (h:real^N) IN (s:real^N->bool)
                                       ==> (real_of_num:num->real)2 %
                                           (m:real^N->real^N->real^N)
                                           ((g':real^N->real^N->real^N)
                                            (y:real^N)
                                           (h:real^N))
                                           ((g:real^N->real^N)
                                           (y:real^N)) =
                                           (h:real^N) /\
                                           (g':real^N->real^N->real^N)
                                           (y:real^N)
                                           ((real_of_num:num->real)2 %
                                            (m:real^N->real^N->real^N)
                                            (h:real^N)
                                            ((g:real^N->real^N)
                                            (y:real^N))) =
                                           (h:real^N))))
                    ==> (?(q:real^N->real^N).
                             (a:real^N) IN (u:real^N->bool) /\
                             (open_in:(real^N)topology->(real^N->bool)->bool)
                             ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                              (euclidean:(real^N)topology)
                             ((s:real^N->bool) DELETE
                              (vec:num->real^N) 0))
                             (u:real^N->bool) /\
                             (open_in:(real^N)topology->(real^N->bool)->bool)
                             ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                              (euclidean:(real^N)topology)
                             ((s:real^N->bool) DELETE
                              (vec:num->real^N) 0))
                             (v:real^N->bool) /\
                             (homeomorphism:(real^N->bool)#(real^N->bool)->(real^N->real^N)#(real^N->real^N)->bool)
                             ((u:real^N->bool),(v:real^N->bool))
                             ((f:real^N->real^N),(q:real^N->real^N))) [206]
                proof
                  let v be real^N->bool;
                  !(g:real^N->real^N).
                      (?(g':real^N->real^N->real^N).
                           (open_in:(real^N)topology->(real^N->bool)->bool)
                           ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                            (euclidean:(real^N)topology)
                           (s:real^N->bool))
                           (u:real^N->bool) /\
                           (a:real^N) IN (u:real^N->bool) /\
                           (u:real^N->bool) SUBSET
                           (s:real^N->bool) DELETE (vec:num->real^N) 0 /\
                           (open_in:(real^N)topology->(real^N->bool)->bool)
                           ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                            (euclidean:(real^N)topology)
                           (s:real^N->bool))
                           (v:real^N->bool) /\
                           (f:real^N->real^N) (a:real^N) IN
                           (v:real^N->bool) /\
                           (homeomorphism:(real^N->bool)#(real^N->bool)->(real^N->real^N)#(real^N->real^N)->bool)
                           ((u:real^N->bool),(v:real^N->bool))
                           ((f:real^N->real^N),(g:real^N->real^N)) /\
                           (!(x:real^N).
                                (x:real^N) IN (u:real^N->bool)
                                ==> ((f:real^N->real^N) has_derivative
                                     (\(h:real^N).
                                          (real_of_num:num->real)2 %
                                          (m:real^N->real^N->real^N)
                                          (h:real^N)
                                          (x:real^N)))
                                    ((at:real^N->(real^N)net)
                                     (x:real^N) within
                                     (s:real^N->bool)) /\
                                    (!(h:real^N).
                                         (h:real^N) IN (s:real^N->bool)
                                         ==> (real_of_num:num->real)2 %
                                             (m:real^N->real^N->real^N)
                                             ((g':real^N->real^N->real^N)
                                              ((f:real^N->real^N)
                                              (x:real^N))
                                             (h:real^N))
                                             (x:real^N) =
                                             (h:real^N) /\
                                             (g':real^N->real^N->real^N)
                                             ((f:real^N->real^N)
                                             (x:real^N))
                                             ((real_of_num:num->real)2 %
                                              (m:real^N->real^N->real^N)
                                              (h:real^N)
                                              (x:real^N)) =
                                             (h:real^N))) /\
                           (!(y:real^N).
                                (y:real^N) IN (v:real^N->bool)
                                ==> ((g:real^N->real^N) has_derivative
                                     (g':real^N->real^N->real^N)
                                     (y:real^N))
                                    ((at:real^N->(real^N)net)
                                     (y:real^N) within
                                     (s:real^N->bool)) /\
                                    (!(h:real^N).
                                         (h:real^N) IN (s:real^N->bool)
                                         ==> (real_of_num:num->real)2 %
                                             (m:real^N->real^N->real^N)
                                             ((g':real^N->real^N->real^N)
                                              (y:real^N)
                                             (h:real^N))
                                             ((g:real^N->real^N)
                                             (y:real^N)) =
                                             (h:real^N) /\
                                             (g':real^N->real^N->real^N)
                                             (y:real^N)
                                             ((real_of_num:num->real)2 %
                                              (m:real^N->real^N->real^N)
                                              (h:real^N)
                                              ((g:real^N->real^N)
                                              (y:real^N))) =
                                             (h:real^N))))
                      ==> (a:real^N) IN (u:real^N->bool) /\
                          (open_in:(real^N)topology->(real^N->bool)->bool)
                          ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                           (euclidean:(real^N)topology)
                          ((s:real^N->bool) DELETE (vec:num->real^N) 0))
                          (u:real^N->bool) /\
                          (open_in:(real^N)topology->(real^N->bool)->bool)
                          ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                           (euclidean:(real^N)topology)
                          ((s:real^N->bool) DELETE (vec:num->real^N) 0))
                          (v:real^N->bool) /\
                          (homeomorphism:(real^N->bool)#(real^N->bool)->(real^N->real^N)#(real^N->real^N)->bool)
                          ((u:real^N->bool),(v:real^N->bool))
                          ((f:real^N->real^N),(g:real^N->real^N)) [207]
                  proof
                    let g be real^N->real^N;
                    (homeomorphism:(real^N->bool)#(real^N->bool)->(real^N->real^N)#(real^N->real^N)->bool)
                    ((u:real^N->bool),(v:real^N->bool))
                    ((f:real^N->real^N),(g:real^N->real^N))
                    ==> (f:real^N->real^N) (a:real^N) IN
                        (v:real^N->bool)
                    ==> (open_in:(real^N)topology->(real^N->bool)->bool)
                        ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                         (euclidean:(real^N)topology)
                        (s:real^N->bool))
                        (v:real^N->bool)
                    ==> (u:real^N->bool) SUBSET
                        (s:real^N->bool) DELETE (vec:num->real^N) 0
                    ==> (a:real^N) IN (u:real^N->bool)
                    ==> (open_in:(real^N)topology->(real^N->bool)->bool)
                        ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                         (euclidean:(real^N)topology)
                        (s:real^N->bool))
                        (u:real^N->bool)
                    ==> (?(g':real^N->real^N->real^N).
                             (!(x:real^N).
                                  (x:real^N) IN (u:real^N->bool)
                                  ==> ((f:real^N->real^N) has_derivative
                                       (\(h:real^N).
                                            (real_of_num:num->real)2 %
                                            (m:real^N->real^N->real^N)
                                            (h:real^N)
                                            (x:real^N)))
                                      ((at:real^N->(real^N)net)
                                       (x:real^N) within
                                       (s:real^N->bool)) /\
                                      (!(h:real^N).
                                           (h:real^N) IN
                                           (s:real^N->bool)
                                           ==> (real_of_num:num->real)2 %
                                               (m:real^N->real^N->real^N)
                                               ((g':real^N->real^N->real^N)
                                                ((f:real^N->real^N)
                                                (x:real^N))
                                               (h:real^N))
                                               (x:real^N) =
                                               (h:real^N) /\
                                               (g':real^N->real^N->real^N)
                                               ((f:real^N->real^N)
                                               (x:real^N))
                                               ((real_of_num:num->real)2 %
                                                (m:real^N->real^N->real^N)
                                                (h:real^N)
                                                (x:real^N)) =
                                               (h:real^N))) /\
                             (!(y:real^N).
                                  (y:real^N) IN (v:real^N->bool)
                                  ==> ((g:real^N->real^N) has_derivative
                                       (g':real^N->real^N->real^N)
                                       (y:real^N))
                                      ((at:real^N->(real^N)net)
                                       (y:real^N) within
                                       (s:real^N->bool)) /\
                                      (!(h:real^N).
                                           (h:real^N) IN
                                           (s:real^N->bool)
                                           ==> (real_of_num:num->real)2 %
                                               (m:real^N->real^N->real^N)
                                               ((g':real^N->real^N->real^N)
                                                (y:real^N)
                                               (h:real^N))
                                               ((g:real^N->real^N)
                                               (y:real^N)) =
                                               (h:real^N) /\
                                               (g':real^N->real^N->real^N)
                                               (y:real^N)
                                               ((real_of_num:num->real)2 %
                                                (m:real^N->real^N->real^N)
                                                (h:real^N)
                                                ((g:real^N->real^N)
                                                (y:real^N))) =
                                               (h:real^N))))
                    ==> (a:real^N) IN (u:real^N->bool) /\
                        (open_in:(real^N)topology->(real^N->bool)->bool)
                        ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                         (euclidean:(real^N)topology)
                        ((s:real^N->bool) DELETE (vec:num->real^N) 0))
                        (u:real^N->bool) /\
                        (open_in:(real^N)topology->(real^N->bool)->bool)
                        ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                         (euclidean:(real^N)topology)
                        ((s:real^N->bool) DELETE (vec:num->real^N) 0))
                        (v:real^N->bool) /\
                        (homeomorphism:(real^N->bool)#(real^N->bool)->(real^N->real^N)#(real^N->real^N)->bool)
                        ((u:real^N->bool),(v:real^N->bool))
                        ((f:real^N->real^N),(g:real^N->real^N)) [208]
                    proof
                      assume (homeomorphism:(real^N->bool)#(real^N->bool)->(real^N->real^N)#(real^N->real^N)->bool)
                             ((u:real^N->bool),(v:real^N->bool))
                             ((f:real^N->real^N),(g:real^N->real^N)) [209];
                      assume (f:real^N->real^N) (a:real^N) IN
                             (v:real^N->bool) [210];
                      assume (open_in:(real^N)topology->(real^N->bool)->bool)
                             ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                              (euclidean:(real^N)topology)
                             (s:real^N->bool))
                             (v:real^N->bool) [211];
                      assume (u:real^N->bool) SUBSET
                             (s:real^N->bool) DELETE
                             (vec:num->real^N) 0 [212];
                      assume (a:real^N) IN (u:real^N->bool) [213];
                      assume (open_in:(real^N)topology->(real^N->bool)->bool)
                             ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                              (euclidean:(real^N)topology)
                             (s:real^N->bool))
                             (u:real^N->bool) [214];
                      (v:real^N->bool) SUBSET (s:real^N->bool)
                      ==> (u:real^N->bool) SUBSET
                          (s:real^N->bool) DELETE (vec:num->real^N) 0 /\
                          (s:real^N->bool) DELETE (vec:num->real^N) 0 SUBSET
                          (s:real^N->bool) [215]
                      proof
                        assume (v:real^N->bool) SUBSET (s:real^N->bool) [216];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),7,6,5,4,3,17,16,19,23,111,110,213,212,210,209,216;
                      (u:real^N->bool) SUBSET
                      (s:real^N->bool) DELETE (vec:num->real^N) 0 /\
                      (s:real^N->bool) DELETE (vec:num->real^N) 0 SUBSET
                      (s:real^N->bool) [217]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM ((o) ASSUME_TAC (MATCH_MP OPEN_IN_IMP_SUBSET)))),7,6,5,4,3,17,16,19,23,111,110,213,212,211,210,209,215;
                      (open_in:(real^N)topology->(real^N->bool)->bool)
                      ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                       (euclidean:(real^N)topology)
                      ((s:real^N->bool) DELETE (vec:num->real^N) 0))
                      (u:real^N->bool) [218]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MATCH_MP_TAC
     (MATCH_MP (ONCE_REWRITE_RULE [IMP_CONJ] OPEN_IN_SUBSET_TRANS)))),7,6,5,4,3,17,16,19,23,111,110,214,213,212,211,210,209,217;
                      (u:real^N->bool) SUBSET (s:real^N->bool)
                      ==> (v:real^N->bool) SUBSET
                          (s:real^N->bool) DELETE (vec:num->real^N) 0 /\
                          (s:real^N->bool) DELETE (vec:num->real^N) 0 SUBSET
                          (s:real^N->bool) [219]
                      proof
                        assume (u:real^N->bool) SUBSET (s:real^N->bool) [220];
                        (v:real^N->bool) =
                        (IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
                        (f:real^N->real^N)
                        (u:real^N->bool) [221]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [homeomorphism]),7,6,5,4,3,17,16,19,23,111,110,213,212,210,209,220;
                        !(x:real^N).
                            (x:real^N) IN (u:real^N->bool)
                            ==> (f:real^N->real^N) (x:real^N) IN
                                (s:real^N->bool) DELETE
                                (vec:num->real^N) 0 [222]
                        proof
                          let x be real^N;
                          (x:real^N) IN (u:real^N->bool)
                          ==> (f:real^N->real^N) (x:real^N) IN
                              (s:real^N->bool) DELETE
                              (vec:num->real^N) 0 [223]
                          proof
                            assume (x:real^N) IN (u:real^N->bool) [224];
                            (m:real^N->real^N->real^N) (x:real^N)
                            (x:real^N) IN
                            (s:real^N->bool) [225]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SUBSET]),7,6,5,4,3,17,16,19,23,111,110,213,212,210,209,220,224;
                            (f:real^N->real^N) (x:real^N) IN
                            (s:real^N->bool) [226]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "f"),7,6,5,4,3,17,16,19,23,111,110,213,212,210,209,220,224,225;
                            ~((x:real^N) = (vec:num->real^N) 0) [227]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),7,6,5,4,3,17,16,19,23,111,110,213,212,210,209,220,224;
                            (f:real^N->real^N) (x:real^N) IN
                            (s:real^N->bool) /\
                            ~((x:real^N) = (vec:num->real^N) 0) [228]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),7,6,5,4,3,17,16,19,23,111,110,213,212,210,209,220,224,226,227;
                            (f:real^N->real^N) (x:real^N) IN
                            (s:real^N->bool) /\
                            ~((f:real^N->real^N) (x:real^N) =
                              (vec:num->real^N) 0) [229]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,5,4,3,17,16,19,23,111,110,213,212,210,209,220,224,228;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_DELETE]),7,6,5,4,3,17,16,19,23,111,110,213,212,210,209,220,224,229;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),7,6,5,4,3,17,16,19,23,111,110,213,212,210,209,220,223;
                        (IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
                        (f:real^N->real^N)
                        (u:real^N->bool) SUBSET
                        (s:real^N->bool) DELETE (vec:num->real^N) 0 [230]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [SUBSET; FORALL_IN_IMAGE]),7,6,5,4,3,17,16,19,23,111,110,213,212,210,209,220,222;
                        (v:real^N->bool) SUBSET
                        (s:real^N->bool) DELETE (vec:num->real^N) 0 [231]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "v = IMAGE (f:real^N->real^N) u") SUBST1_TAC),7,6,5,4,3,17,16,19,23,111,110,213,212,210,209,220,221,230;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [DELETE_SUBSET]),7,6,5,4,3,17,16,19,23,111,110,213,212,210,209,220,231;
                      (v:real^N->bool) SUBSET
                      (s:real^N->bool) DELETE (vec:num->real^N) 0 /\
                      (s:real^N->bool) DELETE (vec:num->real^N) 0 SUBSET
                      (s:real^N->bool) [232]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM ((o) ASSUME_TAC (MATCH_MP OPEN_IN_IMP_SUBSET)))),7,6,5,4,3,17,16,19,23,111,110,214,213,212,210,209,219;
                      (open_in:(real^N)topology->(real^N->bool)->bool)
                      ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                       (euclidean:(real^N)topology)
                      ((s:real^N->bool) DELETE (vec:num->real^N) 0))
                      (v:real^N->bool) [233]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MATCH_MP_TAC
     (MATCH_MP (ONCE_REWRITE_RULE [IMP_CONJ] OPEN_IN_SUBSET_TRANS)))),7,6,5,4,3,17,16,19,23,111,110,214,213,212,211,210,209,232;
                      (open_in:(real^N)topology->(real^N->bool)->bool)
                      ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                       (euclidean:(real^N)topology)
                      ((s:real^N->bool) DELETE (vec:num->real^N) 0))
                      (u:real^N->bool) /\
                      (open_in:(real^N)topology->(real^N->bool)->bool)
                      ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                       (euclidean:(real^N)topology)
                      ((s:real^N->bool) DELETE (vec:num->real^N) 0))
                      (v:real^N->bool) [234]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),7,6,5,4,3,17,16,19,23,111,110,214,213,212,211,210,209,218,233;
                      (a:real^N) IN (u:real^N->bool) /\
                      (open_in:(real^N)topology->(real^N->bool)->bool)
                      ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                       (euclidean:(real^N)topology)
                      ((s:real^N->bool) DELETE (vec:num->real^N) 0))
                      (u:real^N->bool) /\
                      (open_in:(real^N)topology->(real^N->bool)->bool)
                      ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                       (euclidean:(real^N)topology)
                      ((s:real^N->bool) DELETE (vec:num->real^N) 0))
                      (v:real^N->bool) /\
                      (homeomorphism:(real^N->bool)#(real^N->bool)->(real^N->real^N)#(real^N->real^N)->bool)
                      ((u:real^N->bool),(v:real^N->bool))
                      ((f:real^N->real^N),(g:real^N->real^N)) [235]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,5,4,3,17,16,19,23,111,110,214,213,212,211,210,209,234;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),7,6,5,4,3,17,16,19,23,111,110,214,213,212,211,210,209,235;
                    (open_in:(real^N)topology->(real^N->bool)->bool)
                    ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                     (euclidean:(real^N)topology)
                    (s:real^N->bool))
                    (u:real^N->bool) /\
                    (a:real^N) IN (u:real^N->bool) /\
                    (u:real^N->bool) SUBSET
                    (s:real^N->bool) DELETE (vec:num->real^N) 0 /\
                    (open_in:(real^N)topology->(real^N->bool)->bool)
                    ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                     (euclidean:(real^N)topology)
                    (s:real^N->bool))
                    (v:real^N->bool) /\
                    (f:real^N->real^N) (a:real^N) IN (v:real^N->bool) /\
                    (homeomorphism:(real^N->bool)#(real^N->bool)->(real^N->real^N)#(real^N->real^N)->bool)
                    ((u:real^N->bool),(v:real^N->bool))
                    ((f:real^N->real^N),(g:real^N->real^N)) /\
                    (?(g':real^N->real^N->real^N).
                         (!(x:real^N).
                              (x:real^N) IN (u:real^N->bool)
                              ==> ((f:real^N->real^N) has_derivative
                                   (\(h:real^N).
                                        (real_of_num:num->real)2 %
                                        (m:real^N->real^N->real^N)
                                        (h:real^N)
                                        (x:real^N)))
                                  ((at:real^N->(real^N)net) (x:real^N) within
                                   (s:real^N->bool)) /\
                                  (!(h:real^N).
                                       (h:real^N) IN (s:real^N->bool)
                                       ==> (real_of_num:num->real)2 %
                                           (m:real^N->real^N->real^N)
                                           ((g':real^N->real^N->real^N)
                                            ((f:real^N->real^N)
                                            (x:real^N))
                                           (h:real^N))
                                           (x:real^N) =
                                           (h:real^N) /\
                                           (g':real^N->real^N->real^N)
                                           ((f:real^N->real^N)
                                           (x:real^N))
                                           ((real_of_num:num->real)2 %
                                            (m:real^N->real^N->real^N)
                                            (h:real^N)
                                            (x:real^N)) =
                                           (h:real^N))) /\
                         (!(y:real^N).
                              (y:real^N) IN (v:real^N->bool)
                              ==> ((g:real^N->real^N) has_derivative
                                   (g':real^N->real^N->real^N)
                                   (y:real^N))
                                  ((at:real^N->(real^N)net) (y:real^N) within
                                   (s:real^N->bool)) /\
                                  (!(h:real^N).
                                       (h:real^N) IN (s:real^N->bool)
                                       ==> (real_of_num:num->real)2 %
                                           (m:real^N->real^N->real^N)
                                           ((g':real^N->real^N->real^N)
                                            (y:real^N)
                                           (h:real^N))
                                           ((g:real^N->real^N)
                                           (y:real^N)) =
                                           (h:real^N) /\
                                           (g':real^N->real^N->real^N)
                                           (y:real^N)
                                           ((real_of_num:num->real)2 %
                                            (m:real^N->real^N->real^N)
                                            (h:real^N)
                                            ((g:real^N->real^N)
                                            (y:real^N))) =
                                           (h:real^N))))
                    ==> (a:real^N) IN (u:real^N->bool) /\
                        (open_in:(real^N)topology->(real^N->bool)->bool)
                        ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                         (euclidean:(real^N)topology)
                        ((s:real^N->bool) DELETE (vec:num->real^N) 0))
                        (u:real^N->bool) /\
                        (open_in:(real^N)topology->(real^N->bool)->bool)
                        ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                         (euclidean:(real^N)topology)
                        ((s:real^N->bool) DELETE (vec:num->real^N) 0))
                        (v:real^N->bool) /\
                        (homeomorphism:(real^N->bool)#(real^N->bool)->(real^N->real^N)#(real^N->real^N)->bool)
                        ((u:real^N->bool),(v:real^N->bool))
                        ((f:real^N->real^N),(g:real^N->real^N)) [236]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),7,6,5,4,3,17,16,19,23,111,110,208;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [RIGHT_EXISTS_AND_THM]),7,6,5,4,3,17,16,19,23,111,110,236;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),7,6,5,4,3,17,16,19,23,111,110,207;
                !(u':real^N->bool).
                    (?(g:real^N->real^N) (g':real^N->real^N->real^N).
                         (open_in:(real^N)topology->(real^N->bool)->bool)
                         ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                          (euclidean:(real^N)topology)
                         (s:real^N->bool))
                         (u:real^N->bool) /\
                         (a:real^N) IN (u:real^N->bool) /\
                         (u:real^N->bool) SUBSET
                         (s:real^N->bool) DELETE (vec:num->real^N) 0 /\
                         (open_in:(real^N)topology->(real^N->bool)->bool)
                         ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                          (euclidean:(real^N)topology)
                         (s:real^N->bool))
                         (u':real^N->bool) /\
                         (f:real^N->real^N) (a:real^N) IN
                         (u':real^N->bool) /\
                         (homeomorphism:(real^N->bool)#(real^N->bool)->(real^N->real^N)#(real^N->real^N)->bool)
                         ((u:real^N->bool),(u':real^N->bool))
                         ((f:real^N->real^N),(g:real^N->real^N)) /\
                         (!(x:real^N).
                              (x:real^N) IN (u:real^N->bool)
                              ==> ((f:real^N->real^N) has_derivative
                                   (\(h:real^N).
                                        (real_of_num:num->real)2 %
                                        (m:real^N->real^N->real^N)
                                        (h:real^N)
                                        (x:real^N)))
                                  ((at:real^N->(real^N)net) (x:real^N) within
                                   (s:real^N->bool)) /\
                                  (!(h:real^N).
                                       (h:real^N) IN (s:real^N->bool)
                                       ==> (real_of_num:num->real)2 %
                                           (m:real^N->real^N->real^N)
                                           ((g':real^N->real^N->real^N)
                                            ((f:real^N->real^N)
                                            (x:real^N))
                                           (h:real^N))
                                           (x:real^N) =
                                           (h:real^N) /\
                                           (g':real^N->real^N->real^N)
                                           ((f:real^N->real^N)
                                           (x:real^N))
                                           ((real_of_num:num->real)2 %
                                            (m:real^N->real^N->real^N)
                                            (h:real^N)
                                            (x:real^N)) =
                                           (h:real^N))) /\
                         (!(y:real^N).
                              (y:real^N) IN (u':real^N->bool)
                              ==> ((g:real^N->real^N) has_derivative
                                   (g':real^N->real^N->real^N)
                                   (y:real^N))
                                  ((at:real^N->(real^N)net) (y:real^N) within
                                   (s:real^N->bool)) /\
                                  (!(h:real^N).
                                       (h:real^N) IN (s:real^N->bool)
                                       ==> (real_of_num:num->real)2 %
                                           (m:real^N->real^N->real^N)
                                           ((g':real^N->real^N->real^N)
                                            (y:real^N)
                                           (h:real^N))
                                           ((g:real^N->real^N)
                                           (y:real^N)) =
                                           (h:real^N) /\
                                           (g':real^N->real^N->real^N)
                                           (y:real^N)
                                           ((real_of_num:num->real)2 %
                                            (m:real^N->real^N->real^N)
                                            (h:real^N)
                                            ((g:real^N->real^N)
                                            (y:real^N))) =
                                           (h:real^N))))
                    ==> (?(q:real^N->real^N).
                             (a:real^N) IN (u:real^N->bool) /\
                             (open_in:(real^N)topology->(real^N->bool)->bool)
                             ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                              (euclidean:(real^N)topology)
                             ((s:real^N->bool) DELETE
                              (vec:num->real^N) 0))
                             (u:real^N->bool) /\
                             (open_in:(real^N)topology->(real^N->bool)->bool)
                             ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                              (euclidean:(real^N)topology)
                             ((s:real^N->bool) DELETE
                              (vec:num->real^N) 0))
                             (u':real^N->bool) /\
                             (homeomorphism:(real^N->bool)#(real^N->bool)->(real^N->real^N)#(real^N->real^N)->bool)
                             ((u:real^N->bool),(u':real^N->bool))
                             ((f:real^N->real^N),(q:real^N->real^N))) [237]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "v:real^N->bool")),7,6,5,4,3,17,16,19,23,111,110,206;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),7,6,5,4,3,17,16,19,23,111,110,237;
              !(t:real^N->bool).
                  (?(u:real^N->bool) (g:real^N->real^N) (g':real^N->real^N->real^N).
                       (open_in:(real^N)topology->(real^N->bool)->bool)
                       ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                        (euclidean:(real^N)topology)
                       (s:real^N->bool))
                       (t:real^N->bool) /\
                       (a:real^N) IN (t:real^N->bool) /\
                       (t:real^N->bool) SUBSET
                       (s:real^N->bool) DELETE (vec:num->real^N) 0 /\
                       (open_in:(real^N)topology->(real^N->bool)->bool)
                       ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                        (euclidean:(real^N)topology)
                       (s:real^N->bool))
                       (u:real^N->bool) /\
                       (f:real^N->real^N) (a:real^N) IN
                       (u:real^N->bool) /\
                       (homeomorphism:(real^N->bool)#(real^N->bool)->(real^N->real^N)#(real^N->real^N)->bool)
                       ((t:real^N->bool),(u:real^N->bool))
                       ((f:real^N->real^N),(g:real^N->real^N)) /\
                       (!(x:real^N).
                            (x:real^N) IN (t:real^N->bool)
                            ==> ((f:real^N->real^N) has_derivative
                                 (\(h:real^N).
                                      (real_of_num:num->real)2 %
                                      (m:real^N->real^N->real^N)
                                      (h:real^N)
                                      (x:real^N)))
                                ((at:real^N->(real^N)net) (x:real^N) within
                                 (s:real^N->bool)) /\
                                (!(h:real^N).
                                     (h:real^N) IN (s:real^N->bool)
                                     ==> (real_of_num:num->real)2 %
                                         (m:real^N->real^N->real^N)
                                         ((g':real^N->real^N->real^N)
                                          ((f:real^N->real^N)
                                          (x:real^N))
                                         (h:real^N))
                                         (x:real^N) =
                                         (h:real^N) /\
                                         (g':real^N->real^N->real^N)
                                         ((f:real^N->real^N)
                                         (x:real^N))
                                         ((real_of_num:num->real)2 %
                                          (m:real^N->real^N->real^N)
                                          (h:real^N)
                                          (x:real^N)) =
                                         (h:real^N))) /\
                       (!(y:real^N).
                            (y:real^N) IN (u:real^N->bool)
                            ==> ((g:real^N->real^N) has_derivative
                                 (g':real^N->real^N->real^N) (y:real^N))
                                ((at:real^N->(real^N)net) (y:real^N) within
                                 (s:real^N->bool)) /\
                                (!(h:real^N).
                                     (h:real^N) IN (s:real^N->bool)
                                     ==> (real_of_num:num->real)2 %
                                         (m:real^N->real^N->real^N)
                                         ((g':real^N->real^N->real^N)
                                          (y:real^N)
                                         (h:real^N))
                                         ((g:real^N->real^N)
                                         (y:real^N)) =
                                         (h:real^N) /\
                                         (g':real^N->real^N->real^N)
                                         (y:real^N)
                                         ((real_of_num:num->real)2 %
                                          (m:real^N->real^N->real^N)
                                          (h:real^N)
                                          ((g:real^N->real^N)
                                          (y:real^N))) =
                                         (h:real^N))))
                  ==> (?(v:real^N->bool) (q:real^N->real^N).
                           (a:real^N) IN (t:real^N->bool) /\
                           (open_in:(real^N)topology->(real^N->bool)->bool)
                           ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                            (euclidean:(real^N)topology)
                           ((s:real^N->bool) DELETE
                            (vec:num->real^N) 0))
                           (t:real^N->bool) /\
                           (open_in:(real^N)topology->(real^N->bool)->bool)
                           ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                            (euclidean:(real^N)topology)
                           ((s:real^N->bool) DELETE
                            (vec:num->real^N) 0))
                           (v:real^N->bool) /\
                           (homeomorphism:(real^N->bool)#(real^N->bool)->(real^N->real^N)#(real^N->real^N)->bool)
                           ((t:real^N->bool),(v:real^N->bool))
                           ((f:real^N->real^N),(q:real^N->real^N))) [238]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "u:real^N->bool")),7,6,5,4,3,17,16,19,23,111,110,205;
              (?(t:real^N->bool) (u:real^N->bool) (g:real^N->real^N) 
                   (g':real^N->real^N->real^N).
                   (open_in:(real^N)topology->(real^N->bool)->bool)
                   ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                    (euclidean:(real^N)topology)
                   (s:real^N->bool))
                   (t:real^N->bool) /\
                   (a:real^N) IN (t:real^N->bool) /\
                   (t:real^N->bool) SUBSET
                   (s:real^N->bool) DELETE (vec:num->real^N) 0 /\
                   (open_in:(real^N)topology->(real^N->bool)->bool)
                   ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                    (euclidean:(real^N)topology)
                   (s:real^N->bool))
                   (u:real^N->bool) /\
                   (f:real^N->real^N) (a:real^N) IN (u:real^N->bool) /\
                   (homeomorphism:(real^N->bool)#(real^N->bool)->(real^N->real^N)#(real^N->real^N)->bool)
                   ((t:real^N->bool),(u:real^N->bool))
                   ((f:real^N->real^N),(g:real^N->real^N)) /\
                   (!(x:real^N).
                        (x:real^N) IN (t:real^N->bool)
                        ==> ((f:real^N->real^N) has_derivative
                             (\(h:real^N).
                                  (real_of_num:num->real)2 %
                                  (m:real^N->real^N->real^N) (h:real^N)
                                  (x:real^N)))
                            ((at:real^N->(real^N)net) (x:real^N) within
                             (s:real^N->bool)) /\
                            (!(h:real^N).
                                 (h:real^N) IN (s:real^N->bool)
                                 ==> (real_of_num:num->real)2 %
                                     (m:real^N->real^N->real^N)
                                     ((g':real^N->real^N->real^N)
                                      ((f:real^N->real^N) (x:real^N))
                                     (h:real^N))
                                     (x:real^N) =
                                     (h:real^N) /\
                                     (g':real^N->real^N->real^N)
                                     ((f:real^N->real^N) (x:real^N))
                                     ((real_of_num:num->real)2 %
                                      (m:real^N->real^N->real^N)
                                      (h:real^N)
                                      (x:real^N)) =
                                     (h:real^N))) /\
                   (!(y:real^N).
                        (y:real^N) IN (u:real^N->bool)
                        ==> ((g:real^N->real^N) has_derivative
                             (g':real^N->real^N->real^N) (y:real^N))
                            ((at:real^N->(real^N)net) (y:real^N) within
                             (s:real^N->bool)) /\
                            (!(h:real^N).
                                 (h:real^N) IN (s:real^N->bool)
                                 ==> (real_of_num:num->real)2 %
                                     (m:real^N->real^N->real^N)
                                     ((g':real^N->real^N->real^N)
                                      (y:real^N)
                                     (h:real^N))
                                     ((g:real^N->real^N) (y:real^N)) =
                                     (h:real^N) /\
                                     (g':real^N->real^N->real^N)
                                     (y:real^N)
                                     ((real_of_num:num->real)2 %
                                      (m:real^N->real^N->real^N)
                                      (h:real^N)
                                      ((g:real^N->real^N) (y:real^N))) =
                                     (h:real^N))))
              ==> (?(u:real^N->bool) (v:real^N->bool) (q:real^N->real^N).
                       (a:real^N) IN (u:real^N->bool) /\
                       (open_in:(real^N)topology->(real^N->bool)->bool)
                       ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                        (euclidean:(real^N)topology)
                       ((s:real^N->bool) DELETE (vec:num->real^N) 0))
                       (u:real^N->bool) /\
                       (open_in:(real^N)topology->(real^N->bool)->bool)
                       ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                        (euclidean:(real^N)topology)
                       ((s:real^N->bool) DELETE (vec:num->real^N) 0))
                       (v:real^N->bool) /\
                       (homeomorphism:(real^N->bool)#(real^N->bool)->(real^N->real^N)#(real^N->real^N)->bool)
                       ((u:real^N->bool),(v:real^N->bool))
                       ((f:real^N->real^N),(q:real^N->real^N))) [239]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),7,6,5,4,3,17,16,19,23,111,110,238;
              ((IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
               (f:real^N->real^N)
               ((s:real^N->bool) DELETE (vec:num->real^N) 0) SUBSET
               (s:real^N->bool) /\
               (!(x:real^N).
                    (x:real^N) IN (s:real^N->bool) /\
                    ~((x:real^N) = (vec:num->real^N) 0)
                    ==> ((f:real^N->real^N) has_derivative
                         (\(h:real^N).
                              (real_of_num:num->real)2 %
                              (m:real^N->real^N->real^N) (h:real^N)
                              (x:real^N)))
                        ((at:real^N->(real^N)net) (x:real^N) within
                         (s:real^N->bool)) /\
                        (IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
                        (\(h:real^N).
                             (real_of_num:num->real)2 %
                             (m:real^N->real^N->real^N) (h:real^N)
                             (x:real^N))
                        (s:real^N->bool) =
                        (s:real^N->bool))
               ==> (?(t:real^N->bool) (u:real^N->bool) (g:real^N->real^N) 
                        (g':real^N->real^N->real^N).
                        (open_in:(real^N)topology->(real^N->bool)->bool)
                        ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                         (euclidean:(real^N)topology)
                        (s:real^N->bool))
                        (t:real^N->bool) /\
                        (a:real^N) IN (t:real^N->bool) /\
                        (t:real^N->bool) SUBSET
                        (s:real^N->bool) DELETE (vec:num->real^N) 0 /\
                        (open_in:(real^N)topology->(real^N->bool)->bool)
                        ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                         (euclidean:(real^N)topology)
                        (s:real^N->bool))
                        (u:real^N->bool) /\
                        (f:real^N->real^N) (a:real^N) IN
                        (u:real^N->bool) /\
                        (homeomorphism:(real^N->bool)#(real^N->bool)->(real^N->real^N)#(real^N->real^N)->bool)
                        ((t:real^N->bool),(u:real^N->bool))
                        ((f:real^N->real^N),(g:real^N->real^N)) /\
                        (!(x:real^N).
                             (x:real^N) IN (t:real^N->bool)
                             ==> ((f:real^N->real^N) has_derivative
                                  (\(h:real^N).
                                       (real_of_num:num->real)2 %
                                       (m:real^N->real^N->real^N)
                                       (h:real^N)
                                       (x:real^N)))
                                 ((at:real^N->(real^N)net) (x:real^N) within
                                  (s:real^N->bool)) /\
                                 (!(h:real^N).
                                      (h:real^N) IN (s:real^N->bool)
                                      ==> (real_of_num:num->real)2 %
                                          (m:real^N->real^N->real^N)
                                          ((g':real^N->real^N->real^N)
                                           ((f:real^N->real^N)
                                           (x:real^N))
                                          (h:real^N))
                                          (x:real^N) =
                                          (h:real^N) /\
                                          (g':real^N->real^N->real^N)
                                          ((f:real^N->real^N)
                                          (x:real^N))
                                          ((real_of_num:num->real)2 %
                                           (m:real^N->real^N->real^N)
                                           (h:real^N)
                                           (x:real^N)) =
                                          (h:real^N))) /\
                        (!(y:real^N).
                             (y:real^N) IN (u:real^N->bool)
                             ==> ((g:real^N->real^N) has_derivative
                                  (g':real^N->real^N->real^N)
                                  (y:real^N))
                                 ((at:real^N->(real^N)net) (y:real^N) within
                                  (s:real^N->bool)) /\
                                 (!(h:real^N).
                                      (h:real^N) IN (s:real^N->bool)
                                      ==> (real_of_num:num->real)2 %
                                          (m:real^N->real^N->real^N)
                                          ((g':real^N->real^N->real^N)
                                           (y:real^N)
                                          (h:real^N))
                                          ((g:real^N->real^N)
                                          (y:real^N)) =
                                          (h:real^N) /\
                                          (g':real^N->real^N->real^N)
                                          (y:real^N)
                                          ((real_of_num:num->real)2 %
                                           (m:real^N->real^N->real^N)
                                           (h:real^N)
                                           ((g:real^N->real^N)
                                           (y:real^N))) =
                                          (h:real^N)))))
              ==> (?(u:real^N->bool) (v:real^N->bool) (q:real^N->real^N).
                       (a:real^N) IN (u:real^N->bool) /\
                       (open_in:(real^N)topology->(real^N->bool)->bool)
                       ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                        (euclidean:(real^N)topology)
                       ((s:real^N->bool) DELETE (vec:num->real^N) 0))
                       (u:real^N->bool) /\
                       (open_in:(real^N)topology->(real^N->bool)->bool)
                       ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                        (euclidean:(real^N)topology)
                       ((s:real^N->bool) DELETE (vec:num->real^N) 0))
                       (v:real^N->bool) /\
                       (homeomorphism:(real^N->bool)#(real^N->bool)->(real^N->real^N)#(real^N->real^N)->bool)
                       ((u:real^N->bool),(v:real^N->bool))
                       ((f:real^N->real^N),(q:real^N->real^N))) [240]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),7,6,5,4,3,17,16,19,23,111,110,204,239;
              ((subspace:(real^N->bool)->bool) (s:real^N->bool) /\
               (open_in:(real^N)topology->(real^N->bool)->bool)
               ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                (euclidean:(real^N)topology)
               (s:real^N->bool))
               ((s:real^N->bool) DELETE (vec:num->real^N) 0) /\
               (IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
               (f:real^N->real^N)
               ((s:real^N->bool) DELETE (vec:num->real^N) 0) SUBSET
               (s:real^N->bool) /\
               (a:real^N) IN
               (s:real^N->bool) DELETE (vec:num->real^N) 0 /\
               (!(x:real^N).
                    (x:real^N) IN
                    (s:real^N->bool) DELETE (vec:num->real^N) 0
                    ==> ((f:real^N->real^N) has_derivative
                         (\(x:real^N) (h:real^N).
                              (real_of_num:num->real)2 %
                              (m:real^N->real^N->real^N) (h:real^N)
                              (x:real^N))
                         (x:real^N))
                        ((at:real^N->(real^N)net) (x:real^N) within
                         (s:real^N->bool)) /\
                        (IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
                        ((\(x:real^N) (h:real^N).
                              (real_of_num:num->real)2 %
                              (m:real^N->real^N->real^N) (h:real^N)
                              (x:real^N))
                        (x:real^N))
                        (s:real^N->bool) =
                        (s:real^N->bool))
               ==> (?(t:real^N->bool) (u:real^N->bool) (g:real^N->real^N) 
                        (g':real^N->real^N->real^N).
                        (open_in:(real^N)topology->(real^N->bool)->bool)
                        ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                         (euclidean:(real^N)topology)
                        (s:real^N->bool))
                        (t:real^N->bool) /\
                        (a:real^N) IN (t:real^N->bool) /\
                        (t:real^N->bool) SUBSET
                        (s:real^N->bool) DELETE (vec:num->real^N) 0 /\
                        (open_in:(real^N)topology->(real^N->bool)->bool)
                        ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                         (euclidean:(real^N)topology)
                        (s:real^N->bool))
                        (u:real^N->bool) /\
                        (f:real^N->real^N) (a:real^N) IN
                        (u:real^N->bool) /\
                        (homeomorphism:(real^N->bool)#(real^N->bool)->(real^N->real^N)#(real^N->real^N)->bool)
                        ((t:real^N->bool),(u:real^N->bool))
                        ((f:real^N->real^N),(g:real^N->real^N)) /\
                        (!(x:real^N).
                             (x:real^N) IN (t:real^N->bool)
                             ==> ((f:real^N->real^N) has_derivative
                                  (\(x:real^N) (h:real^N).
                                       (real_of_num:num->real)2 %
                                       (m:real^N->real^N->real^N)
                                       (h:real^N)
                                       (x:real^N))
                                  (x:real^N))
                                 ((at:real^N->(real^N)net) (x:real^N) within
                                  (s:real^N->bool)) /\
                                 (!(h:real^N).
                                      (h:real^N) IN (s:real^N->bool)
                                      ==> (\(x:real^N) (h:real^N).
                                               (real_of_num:num->real)2 %
                                               (m:real^N->real^N->real^N)
                                               (h:real^N)
                                               (x:real^N))
                                          (x:real^N)
                                          ((g':real^N->real^N->real^N)
                                           ((f:real^N->real^N)
                                           (x:real^N))
                                          (h:real^N)) =
                                          (h:real^N) /\
                                          (g':real^N->real^N->real^N)
                                          ((f:real^N->real^N)
                                          (x:real^N))
                                          ((\(x:real^N) (h:real^N).
                                                (real_of_num:num->real)2 %
                                                (m:real^N->real^N->real^N)
                                                (h:real^N)
                                                (x:real^N))
                                           (x:real^N)
                                          (h:real^N)) =
                                          (h:real^N))) /\
                        (!(y:real^N).
                             (y:real^N) IN (u:real^N->bool)
                             ==> ((g:real^N->real^N) has_derivative
                                  (g':real^N->real^N->real^N)
                                  (y:real^N))
                                 ((at:real^N->(real^N)net) (y:real^N) within
                                  (s:real^N->bool)) /\
                                 (!(h:real^N).
                                      (h:real^N) IN (s:real^N->bool)
                                      ==> (\(x:real^N) (h:real^N).
                                               (real_of_num:num->real)2 %
                                               (m:real^N->real^N->real^N)
                                               (h:real^N)
                                               (x:real^N))
                                          ((g:real^N->real^N)
                                          (y:real^N))
                                          ((g':real^N->real^N->real^N)
                                           (y:real^N)
                                          (h:real^N)) =
                                          (h:real^N) /\
                                          (g':real^N->real^N->real^N)
                                          (y:real^N)
                                          ((\(x:real^N) (h:real^N).
                                                (real_of_num:num->real)2 %
                                                (m:real^N->real^N->real^N)
                                                (h:real^N)
                                                (x:real^N))
                                           ((g:real^N->real^N)
                                           (y:real^N))
                                          (h:real^N)) =
                                          (h:real^N)))))
              ==> (?(u:real^N->bool) (v:real^N->bool) (q:real^N->real^N).
                       (a:real^N) IN (u:real^N->bool) /\
                       (open_in:(real^N)topology->(real^N->bool)->bool)
                       ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                        (euclidean:(real^N)topology)
                       ((s:real^N->bool) DELETE (vec:num->real^N) 0))
                       (u:real^N->bool) /\
                       (open_in:(real^N)topology->(real^N->bool)->bool)
                       ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                        (euclidean:(real^N)topology)
                       ((s:real^N->bool) DELETE (vec:num->real^N) 0))
                       (v:real^N->bool) /\
                       (homeomorphism:(real^N->bool)#(real^N->bool)->(real^N->real^N)#(real^N->real^N)->bool)
                       ((u:real^N->bool),(v:real^N->bool))
                       ((f:real^N->real^N),(q:real^N->real^N))) [241]
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [OPEN_IN_DELETE; IN_DELETE; OPEN_IN_REFL])),7,6,5,4,3,17,16,19,23,111,110,240;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "f:real^N->real^N";
     parse_term "\\x h. &2 % (m:real^N->real^N->real^N) h x";
     parse_term "s DELETE (vec 0:real^N)";
     parse_term "s:real^N->bool";
     parse_term "a:real^N"] INVERSE_FUNCTION_THEOREM_SUBSPACE)),7,6,5,4,3,17,16,19,23,111,110,241;
            (a:real^N) IN (s:real^N->bool) /\
            ~((a:real^N) = (vec:num->real^N) 0)
            ==> (?(u:real^N->bool) (v:real^N->bool) (q:real^N->real^N).
                     (a:real^N) IN (u:real^N->bool) /\
                     (open_in:(real^N)topology->(real^N->bool)->bool)
                     ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                      (euclidean:(real^N)topology)
                     ((s:real^N->bool) DELETE (vec:num->real^N) 0))
                     (u:real^N->bool) /\
                     (open_in:(real^N)topology->(real^N->bool)->bool)
                     ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                      (euclidean:(real^N)topology)
                     ((s:real^N->bool) DELETE (vec:num->real^N) 0))
                     (v:real^N->bool) /\
                     (homeomorphism:(real^N->bool)#(real^N->bool)->(real^N->real^N)#(real^N->real^N)->bool)
                     ((u:real^N->bool),(v:real^N->bool))
                     ((f:real^N->real^N),(q:real^N->real^N))) [242]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),7,6,5,4,3,17,16,19,23,109;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_DELETE]),7,6,5,4,3,17,16,19,23,242;
          !(x:real^N).
              (x:real^N) IN (s:real^N->bool) DELETE (vec:num->real^N) 0
              ==> (?(u:real^N->bool) (v:real^N->bool) (q:real^N->real^N).
                       (x:real^N) IN (u:real^N->bool) /\
                       (open_in:(real^N)topology->(real^N->bool)->bool)
                       ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                        (euclidean:(real^N)topology)
                       ((s:real^N->bool) DELETE (vec:num->real^N) 0))
                       (u:real^N->bool) /\
                       (open_in:(real^N)topology->(real^N->bool)->bool)
                       ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                        (euclidean:(real^N)topology)
                       ((s:real^N->bool) DELETE (vec:num->real^N) 0))
                       (v:real^N->bool) /\
                       (homeomorphism:(real^N->bool)#(real^N->bool)->(real^N->real^N)#(real^N->real^N)->bool)
                       ((u:real^N->bool),(v:real^N->bool))
                       ((f:real^N->real^N),(q:real^N->real^N))) [243]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "a:real^N")),7,6,5,4,3,17,16,19,23,108;
          !(g:real^N->real^N).
              (homeomorphism:(real^N->bool)#(real^N->bool)->(real^N->real^N)#(real^N->real^N)->bool)
              ((s:real^N->bool) DELETE (vec:num->real^N) 0,
               (s:real^N->bool) DELETE (vec:num->real^N) 0)
              ((f:real^N->real^N),(g:real^N->real^N))
              ==> (F:bool) [244]
          proof
            let g be real^N->real^N;
            !(x:real^N).
                (x:real^N) IN (s:real^N->bool) /\
                ~((x:real^N) = (vec:num->real^N) 0)
                ==> ~(homeomorphism:(real^N->bool)#(real^N->bool)->(real^N->real^N)#(real^N->real^N)->bool)
                     ((s:real^N->bool) DELETE (vec:num->real^N) 0,
                      (s:real^N->bool) DELETE (vec:num->real^N) 0)
                     ((f:real^N->real^N),(g:real^N->real^N)) [245]
            proof
              let x be real^N;
              ~((x:real^N) = (vec:num->real^N) 0)
              ==> (x:real^N) IN (s:real^N->bool)
              ==> ~(homeomorphism:(real^N->bool)#(real^N->bool)->(real^N->real^N)#(real^N->real^N)->bool)
                   ((s:real^N->bool) DELETE (vec:num->real^N) 0,
                    (s:real^N->bool) DELETE (vec:num->real^N) 0)
                   ((f:real^N->real^N),(g:real^N->real^N)) [246]
              proof
                assume ~((x:real^N) = (vec:num->real^N) 0) [247];
                assume (x:real^N) IN (s:real^N->bool) [248];
                ~((x:real^N) = (vec:num->real^N) 0)
                ==> (x:real^N) IN (s:real^N->bool)
                ==> (!(x:real^N).
                         ((f:real^N->real^N) (x:real^N) =
                          (vec:num->real^N) 0) =
                         (x:real^N) =
                         (vec:num->real^N) 0)
                ==> (\(x:real^N).
                         (m:real^N->real^N->real^N) (x:real^N)
                         (x:real^N)) =
                    (f:real^N->real^N)
                ==> (!(x:real^N) (y:real^N) (z:real^N).
                         (m:real^N->real^N->real^N) (x:real^N)
                         ((vector_add:real^N->real^N->real^N)
                          (y:real^N)
                         (z:real^N)) =
                         (vector_add:real^N->real^N->real^N)
                         ((m:real^N->real^N->real^N) (x:real^N)
                         (y:real^N))
                         ((m:real^N->real^N->real^N) (x:real^N)
                         (z:real^N)))
                ==> (!(x:real^N) (y:real^N) (c:real).
                         (m:real^N->real^N->real^N) (x:real^N)
                         ((c:real) % (y:real^N)) =
                         (c:real) %
                         (m:real^N->real^N->real^N) (x:real^N)
                         (y:real^N))
                ==> 3 <= (dim:(real^N->bool)->num) (s:real^N->bool)
                ==> (!(x:real^N) (y:real^N).
                         (x:real^N) IN (s:real^N->bool) /\
                         (y:real^N) IN (s:real^N->bool)
                         ==> (m:real^N->real^N->real^N) (x:real^N)
                             (y:real^N) IN
                             (s:real^N->bool) /\
                             (m:real^N->real^N->real^N) (x:real^N)
                             (y:real^N) =
                             (m:real^N->real^N->real^N) (y:real^N)
                             (x:real^N))
                ==> (!(x:real^N) (y:real^N).
                         (m:real^N->real^N->real^N) (x:real^N)
                         (y:real^N) =
                         (vec:num->real^N) 0
                         ==> (x:real^N) = (vec:num->real^N) 0 \/
                             (y:real^N) = (vec:num->real^N) 0)
                ==> (subspace:(real^N->bool)->bool) (s:real^N->bool)
                ==> (!(x:real^N).
                         (!(x':real^N) (y:real^N).
                              (m:real^N->real^N->real^N) (x:real^N)
                              ((vector_add:real^N->real^N->real^N)
                               (x':real^N)
                              (y:real^N)) =
                              (vector_add:real^N->real^N->real^N)
                              ((m:real^N->real^N->real^N) (x:real^N)
                              (x':real^N))
                              ((m:real^N->real^N->real^N) (x:real^N)
                              (y:real^N))) /\
                         (!(c:real) (x':real^N).
                              (m:real^N->real^N->real^N) (x:real^N)
                              ((c:real) % (x':real^N)) =
                              (c:real) %
                              (m:real^N->real^N->real^N) (x:real^N)
                              (x':real^N))) /\
                    (!(y:real^N).
                         (!(x:real^N) (y':real^N).
                              (m:real^N->real^N->real^N)
                              ((vector_add:real^N->real^N->real^N)
                               (x:real^N)
                              (y':real^N))
                              (y:real^N) =
                              (vector_add:real^N->real^N->real^N)
                              ((m:real^N->real^N->real^N) (x:real^N)
                              (y:real^N))
                              ((m:real^N->real^N->real^N) (y':real^N)
                              (y:real^N))) /\
                         (!(c:real) (x:real^N).
                              (m:real^N->real^N->real^N)
                              ((c:real) % (x:real^N))
                              (y:real^N) =
                              (c:real) %
                              (m:real^N->real^N->real^N) (x:real^N)
                              (y:real^N)))
                ==> (g:real^N->real^N) ((f:real^N->real^N) (x:real^N)) =
                    (x:real^N)
                ==> ~((real_neg:real->real) ((real_of_num:num->real)1) %
                      (x:real^N) IN
                      (s:real^N->bool) /\
                      ~((real_neg:real->real)
                        ((real_of_num:num->real)1) =
                        (real_of_num:num->real)0)
                      ==> (g:real^N->real^N)
                          ((f:real^N->real^N)
                          ((real_neg:real->real)
                           ((real_of_num:num->real)1) %
                           (x:real^N))) =
                          (real_neg:real->real)
                          ((real_of_num:num->real)1) %
                          (x:real^N)) [249]
                proof
                  assume ~((x:real^N) = (vec:num->real^N) 0) [250];
                  assume (x:real^N) IN (s:real^N->bool) [251];
                  assume !(x:real^N).
                             ((f:real^N->real^N) (x:real^N) =
                              (vec:num->real^N) 0) =
                             (x:real^N) =
                             (vec:num->real^N) 0 [252];
                  assume (\(x:real^N).
                              (m:real^N->real^N->real^N) (x:real^N)
                              (x:real^N)) =
                         (f:real^N->real^N) [253];
                  assume !(x:real^N) (y:real^N) (z:real^N).
                             (m:real^N->real^N->real^N) (x:real^N)
                             ((vector_add:real^N->real^N->real^N)
                              (y:real^N)
                             (z:real^N)) =
                             (vector_add:real^N->real^N->real^N)
                             ((m:real^N->real^N->real^N) (x:real^N)
                             (y:real^N))
                             ((m:real^N->real^N->real^N) (x:real^N)
                             (z:real^N)) [254];
                  assume !(x:real^N) (y:real^N) (c:real).
                             (m:real^N->real^N->real^N) (x:real^N)
                             ((c:real) % (y:real^N)) =
                             (c:real) %
                             (m:real^N->real^N->real^N) (x:real^N)
                             (y:real^N) [255];
                  assume 3 <=
                         (dim:(real^N->bool)->num) (s:real^N->bool) [256];
                  assume !(x:real^N) (y:real^N).
                             (x:real^N) IN (s:real^N->bool) /\
                             (y:real^N) IN (s:real^N->bool)
                             ==> (m:real^N->real^N->real^N) (x:real^N)
                                 (y:real^N) IN
                                 (s:real^N->bool) /\
                                 (m:real^N->real^N->real^N) (x:real^N)
                                 (y:real^N) =
                                 (m:real^N->real^N->real^N) (y:real^N)
                                 (x:real^N) [257];
                  assume !(x:real^N) (y:real^N).
                             (m:real^N->real^N->real^N) (x:real^N)
                             (y:real^N) =
                             (vec:num->real^N) 0
                             ==> (x:real^N) = (vec:num->real^N) 0 \/
                                 (y:real^N) = (vec:num->real^N) 0 [258];
                  assume (subspace:(real^N->bool)->bool)
                         (s:real^N->bool) [259];
                  assume (!(x:real^N).
                              (!(x':real^N) (y:real^N).
                                   (m:real^N->real^N->real^N)
                                   (x:real^N)
                                   ((vector_add:real^N->real^N->real^N)
                                    (x':real^N)
                                   (y:real^N)) =
                                   (vector_add:real^N->real^N->real^N)
                                   ((m:real^N->real^N->real^N)
                                    (x:real^N)
                                   (x':real^N))
                                   ((m:real^N->real^N->real^N)
                                    (x:real^N)
                                   (y:real^N))) /\
                              (!(c:real) (x':real^N).
                                   (m:real^N->real^N->real^N)
                                   (x:real^N)
                                   ((c:real) % (x':real^N)) =
                                   (c:real) %
                                   (m:real^N->real^N->real^N)
                                   (x:real^N)
                                   (x':real^N))) /\
                         (!(y:real^N).
                              (!(x:real^N) (y':real^N).
                                   (m:real^N->real^N->real^N)
                                   ((vector_add:real^N->real^N->real^N)
                                    (x:real^N)
                                   (y':real^N))
                                   (y:real^N) =
                                   (vector_add:real^N->real^N->real^N)
                                   ((m:real^N->real^N->real^N)
                                    (x:real^N)
                                   (y:real^N))
                                   ((m:real^N->real^N->real^N)
                                    (y':real^N)
                                   (y:real^N))) /\
                              (!(c:real) (x:real^N).
                                   (m:real^N->real^N->real^N)
                                   ((c:real) % (x:real^N))
                                   (y:real^N) =
                                   (c:real) %
                                   (m:real^N->real^N->real^N)
                                   (x:real^N)
                                   (y:real^N))) [260];
                  (g:real^N->real^N)
                  ((m:real^N->real^N->real^N) (x:real^N) (x:real^N)) =
                  (x:real^N)
                  ==> ~((real_neg:real->real)
                        ((real_of_num:num->real)1) %
                        (x:real^N) IN
                        (s:real^N->bool)
                        ==> (g:real^N->real^N)
                            ((real_of_num:num->real)1 %
                             (m:real^N->real^N->real^N) (x:real^N)
                             (x:real^N)) =
                            (real_neg:real->real)
                            ((real_of_num:num->real)1) %
                            (x:real^N)) [261]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC
  [VECTOR_MUL_LID;
  SUBSPACE_MUL;
  VECTOR_ARITH (parse_term "x = --(&1) % x <=> x:real^N = vec 0")]),260,259,258,257,256,255,254,253,252,251,250;
                  (g:real^N->real^N)
                  ((m:real^N->real^N->real^N) (x:real^N) (x:real^N)) =
                  (x:real^N)
                  ==> ~((real_neg:real->real)
                        ((real_of_num:num->real)1) %
                        (x:real^N) IN
                        (s:real^N->bool) /\
                        ~((real_neg:real->real)
                          ((real_of_num:num->real)1) =
                          (real_of_num:num->real)0)
                        ==> (g:real^N->real^N)
                            ((real_mul:real->real->real)
                             ((real_neg:real->real)
                             ((real_of_num:num->real)1))
                             ((real_neg:real->real)
                             ((real_of_num:num->real)1)) %
                             (m:real^N->real^N->real^N) (x:real^N)
                             (x:real^N)) =
                            (real_neg:real->real)
                            ((real_of_num:num->real)1) %
                            (x:real^N)) [262]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),260,259,258,257,256,255,254,253,252,251,250,261;
                  (g:real^N->real^N)
                  ((m:real^N->real^N->real^N) (x:real^N) (x:real^N)) =
                  (x:real^N)
                  ==> ~((real_neg:real->real)
                        ((real_of_num:num->real)1) %
                        (x:real^N) IN
                        (s:real^N->bool) /\
                        ~((real_neg:real->real)
                          ((real_of_num:num->real)1) =
                          (real_of_num:num->real)0)
                        ==> (g:real^N->real^N)
                            ((m:real^N->real^N->real^N)
                             ((real_neg:real->real)
                              ((real_of_num:num->real)1) %
                              (x:real^N))
                            ((real_neg:real->real)
                             ((real_of_num:num->real)1) %
                             (x:real^N))) =
                            (real_neg:real->real)
                            ((real_of_num:num->real)1) %
                            (x:real^N)) [263]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [VECTOR_MUL_ASSOC]),260,259,258,257,256,255,254,253,252,251,250,262;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "f"),260,259,258,257,256,255,254,253,252,251,250,263;
                (g:real^N->real^N) ((f:real^N->real^N) (x:real^N)) =
                (x:real^N)
                ==> ~((real_neg:real->real) ((real_of_num:num->real)1) %
                      (x:real^N) IN
                      (s:real^N->bool) /\
                      ~((real_neg:real->real)
                        ((real_of_num:num->real)1) =
                        (real_of_num:num->real)0)
                      ==> (g:real^N->real^N)
                          ((f:real^N->real^N)
                          ((real_neg:real->real)
                           ((real_of_num:num->real)1) %
                           (x:real^N))) =
                          (real_neg:real->real)
                          ((real_of_num:num->real)1) %
                          (x:real^N)) [264]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [bilinear; linear])),7,6,5,4,3,17,16,19,23,248,247,249;
                ((x:real^N) IN
                 (s:real^N->bool) DELETE (vec:num->real^N) 0
                 ==> (g:real^N->real^N) ((f:real^N->real^N) (x:real^N)) =
                     (x:real^N))
                ==> ((real_neg:real->real) ((real_of_num:num->real)1) %
                     (x:real^N) IN
                     (s:real^N->bool) DELETE (vec:num->real^N) 0
                     ==> (g:real^N->real^N)
                         ((f:real^N->real^N)
                         ((real_neg:real->real)
                          ((real_of_num:num->real)1) %
                          (x:real^N))) =
                         (real_neg:real->real)
                         ((real_of_num:num->real)1) %
                         (x:real^N))
                ==> (F:bool) [265]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_DELETE; VECTOR_MUL_EQ_0]),7,6,5,4,3,17,16,19,23,248,247,264;
                (!(x:real^N).
                     (x:real^N) IN
                     (s:real^N->bool) DELETE (vec:num->real^N) 0
                     ==> (g:real^N->real^N)
                         ((f:real^N->real^N) (x:real^N)) =
                         (x:real^N))
                ==> (F:bool) [266]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (fun th ->
     then_ (MP_TAC (SPEC (parse_term "--(&1) % x:real^N") th))
       (MP_TAC (SPEC (parse_term "x:real^N") th)))),7,6,5,4,3,17,16,19,23,248,247,265;
                ~((!(x:real^N).
                       (x:real^N) IN
                       (s:real^N->bool) DELETE (vec:num->real^N) 0
                       ==> (g:real^N->real^N)
                           ((f:real^N->real^N) (x:real^N)) =
                           (x:real^N)) /\
                  (IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
                  (f:real^N->real^N)
                  ((s:real^N->bool) DELETE (vec:num->real^N) 0) =
                  (s:real^N->bool) DELETE (vec:num->real^N) 0 /\
                  (f:real^N->real^N) continuous_on
                  (s:real^N->bool) DELETE (vec:num->real^N) 0 /\
                  (!(y:real^N).
                       (y:real^N) IN
                       (s:real^N->bool) DELETE (vec:num->real^N) 0
                       ==> (f:real^N->real^N)
                           ((g:real^N->real^N) (y:real^N)) =
                           (y:real^N)) /\
                  (IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
                  (g:real^N->real^N)
                  ((s:real^N->bool) DELETE (vec:num->real^N) 0) =
                  (s:real^N->bool) DELETE (vec:num->real^N) 0 /\
                  (g:real^N->real^N) continuous_on
                  (s:real^N->bool) DELETE (vec:num->real^N) 0) [267]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC CONJUNCT1)),7,6,5,4,3,17,16,19,23,248,247,266;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [homeomorphism]),7,6,5,4,3,17,16,19,23,248,247,267;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),7,6,5,4,3,17,16,19,23,246;
            ~((dim:(real^N->bool)->num) (s:real^N->bool) = 0)
            ==> (homeomorphism:(real^N->bool)#(real^N->bool)->(real^N->real^N)#(real^N->real^N)->bool)
                ((s:real^N->bool) DELETE (vec:num->real^N) 0,
                 (s:real^N->bool) DELETE (vec:num->real^N) 0)
                ((f:real^N->real^N),(g:real^N->real^N))
            ==> (F:bool) [268]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [DIM_EQ_0;
  LEFT_IMP_EXISTS_THM;
  SET_RULE (parse_term "~(s SUBSET {a}) <=> ?x. x IN s /\\ ~(x = a)")]),7,6,5,4,3,17,16,19,23,245;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) MP_TAC (MATCH_MP (ARITH_RULE (parse_term "3 <= n ==> ~(n = 0)"))))),7,6,5,4,3,17,16,19,23,268;
          ~(?(g:real^N->real^N).
                (homeomorphism:(real^N->bool)#(real^N->bool)->(real^N->real^N)#(real^N->real^N)->bool)
                ((s:real^N->bool) DELETE (vec:num->real^N) 0,
                 (s:real^N->bool) DELETE (vec:num->real^N) 0)
                ((f:real^N->real^N),(g:real^N->real^N))) [269]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "g:real^N->real^N") MP_TAC)),7,6,5,4,3,17,16,19,23,244;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),7,6,5,4,3,17,16,19,23,24,243,269;
        ((!(k:real^N->bool).
              (k:real^N->bool) SUBSET
              (s:real^N->bool) DELETE (vec:num->real^N) 0 /\
              (compact:(real^N->bool)->bool) (k:real^N->bool)
              ==> (compact:(real^N->bool)->bool)
                  {(x:real^N) | (x:real^N) IN
                                (s:real^N->bool) DELETE
                                (vec:num->real^N) 0 /\
                                (f:real^N->real^N) (x:real^N) IN
                                (k:real^N->bool)}) /\
         (!(x:real^N).
              (x:real^N) IN (s:real^N->bool) DELETE (vec:num->real^N) 0
              ==> (?(u:real^N->bool) (v:real^N->bool) (q:real^N->real^N).
                       (x:real^N) IN (u:real^N->bool) /\
                       (open_in:(real^N)topology->(real^N->bool)->bool)
                       ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                        (euclidean:(real^N)topology)
                       ((s:real^N->bool) DELETE (vec:num->real^N) 0))
                       (u:real^N->bool) /\
                       (open_in:(real^N)topology->(real^N->bool)->bool)
                       ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                        (euclidean:(real^N)topology)
                       ((s:real^N->bool) DELETE (vec:num->real^N) 0))
                       (v:real^N->bool) /\
                       (homeomorphism:(real^N->bool)#(real^N->bool)->(real^N->real^N)#(real^N->real^N)->bool)
                       ((u:real^N->bool),(v:real^N->bool))
                       ((f:real^N->real^N),(q:real^N->real^N))))) /\
        ~(?(g:real^N->real^N).
              (homeomorphism:(real^N->bool)#(real^N->bool)->(real^N->real^N)#(real^N->real^N)->bool)
              ((s:real^N->bool) DELETE (vec:num->real^N) 0,
               (s:real^N->bool) DELETE (vec:num->real^N) 0)
              ((f:real^N->real^N),(g:real^N->real^N))) [270] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!x. (f:real^N->real^N) x = vec 0 <=> x = vec 0")
  ASSUME_TAC),7,6,5,4,3,17,16,19,20,22;
        ((path_connected:(real^N->bool)->bool)
         ((s:real^N->bool) DELETE (vec:num->real^N) 0) /\
         (simply_connected:(real^N->bool)->bool)
         ((s:real^N->bool) DELETE (vec:num->real^N) 0) /\
         ((s:real^N->bool) DELETE (vec:num->real^N) 0 = {}
          ==> (s:real^N->bool) DELETE (vec:num->real^N) 0 = {}) /\
         (!(k:real^N->bool).
              (k:real^N->bool) SUBSET
              (s:real^N->bool) DELETE (vec:num->real^N) 0 /\
              (compact:(real^N->bool)->bool) (k:real^N->bool)
              ==> (compact:(real^N->bool)->bool)
                  {(x:real^N) | (x:real^N) IN
                                (s:real^N->bool) DELETE
                                (vec:num->real^N) 0 /\
                                (f:real^N->real^N) (x:real^N) IN
                                (k:real^N->bool)}) /\
         (!(x:real^N).
              (x:real^N) IN (s:real^N->bool) DELETE (vec:num->real^N) 0
              ==> (?(u:real^N->bool) (v:real^N->bool) (q:real^N->real^N).
                       (x:real^N) IN (u:real^N->bool) /\
                       (open_in:(real^N)topology->(real^N->bool)->bool)
                       ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                        (euclidean:(real^N)topology)
                       ((s:real^N->bool) DELETE (vec:num->real^N) 0))
                       (u:real^N->bool) /\
                       (open_in:(real^N)topology->(real^N->bool)->bool)
                       ((subtopology:(real^N)topology->(real^N->bool)->(real^N)topology)
                        (euclidean:(real^N)topology)
                       ((s:real^N->bool) DELETE (vec:num->real^N) 0))
                       (v:real^N->bool) /\
                       (homeomorphism:(real^N->bool)#(real^N->bool)->(real^N->real^N)#(real^N->real^N)->bool)
                       ((u:real^N->bool),(v:real^N->bool))
                       ((f:real^N->real^N),(q:real^N->real^N))))
         ==> (?(g:real^N->real^N).
                  (homeomorphism:(real^N->bool)#(real^N->bool)->(real^N->real^N)#(real^N->real^N)->bool)
                  ((s:real^N->bool) DELETE (vec:num->real^N) 0,
                   (s:real^N->bool) DELETE (vec:num->real^N) 0)
                  ((f:real^N->real^N),(g:real^N->real^N))))
        ==> (F:bool) [271] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [SIMPLY_CONNECTED_PUNCTURED_CONVEX;
  INT_OF_NUM_LE;
  SUBSPACE_IMP_CONVEX;
  AFF_DIM_DIM_SUBSPACE;
  SIMPLY_CONNECTED_IMP_PATH_CONNECTED;
  NOT_IMP]),7,6,5,4,3,17,16,19,270;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "f:real^N->real^N";
     parse_term "s DELETE (vec 0:real^N)";
     parse_term "s DELETE (vec 0:real^N)"] PROPER_LOCAL_HOMEOMORPHISM_GLOBAL)),7,6,5,4,3,17,16,19,271;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "f:real^N->real^N = \\x. m x x")),7,6,5,4,3,17,16,18;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(!x y c. (m:real^N->real^N->real^N) x (c % y) = c % m x y) /\\\n    (!x y z. m x (y + z) = m x y + m x z)")
  STRIP_ASSUME_TAC),7,6,5,4,3,14,15;
  !(m:real^N->real^N->real^N) (s:real^N->bool).
      (bilinear:(real^N->real^N->real^N)->bool)
      (m:real^N->real^N->real^N) /\
      (subspace:(real^N->bool)->bool) (s:real^N->bool) /\
      (!(x:real^N) (y:real^N).
           (m:real^N->real^N->real^N) (x:real^N) (y:real^N) =
           (vec:num->real^N) 0
           ==> (x:real^N) = (vec:num->real^N) 0 \/
               (y:real^N) = (vec:num->real^N) 0) /\
      (!(x:real^N) (y:real^N).
           (x:real^N) IN (s:real^N->bool) /\
           (y:real^N) IN (s:real^N->bool)
           ==> (m:real^N->real^N->real^N) (x:real^N) (y:real^N) IN
               (s:real^N->bool) /\
               (m:real^N->real^N->real^N) (x:real^N) (y:real^N) =
               (m:real^N->real^N->real^N) (y:real^N) (x:real^N))
      ==> ~(3 <= (dim:(real^N->bool)->num) (s:real^N->bool)) [272]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ARITH_RULE (parse_term "n <= 2 <=> ~(3 <= n)")]),272;
|miz}));;

let COMMUTATIVE_DIVISION_ALGEBRA = Miz3_inline.prove
 (`!m:real^N->real^N->real^N.
        bilinear m /\
        (!x y. m x y = m y x) /\
        (!x y. m x y = vec 0 ==> x = vec 0 \/ y = vec 0)
        ==> dimindex(:N) IN {1,2}`,
  ("@binding:Examples/division_algebras.ml:256:4:COMMUTATIVE_DIVISION_ALGEBRA:0", {miz|!(m:real^N->real^N->real^N). (bilinear m /\
(forall x y. m x y = m y x) /\
(forall x y. m x y = vec 0 ==> x = vec 0 \/ y = vec 0)
==> dimindex (:N) IN {1, 2})
proof
  let m be real^N->real^N->real^N;
  assume bilinear m /\
  (forall x y. m x y = m y x) /\
  (forall x y. m x y = vec 0 ==> x = vec 0 \/ y = vec 0) [hyp];
  exists m.
      bilinear m /\
      subspace (:real^N) /\
      (forall x y. m x y = vec 0 ==> x = vec 0 \/ y = vec 0) /\
      (forall x y.
           x IN (:real^N) /\ y IN (:real^N)
           ==> m x y IN (:real^N) /\ m x y = m y x) [sufficient5] by (EXISTS_TAC `m:real^N->real^N->real^N` THEN ASM_REWRITE_TAC [SUBSPACE_UNIV; IN_UNIV]), hyp;
  dim (:real^N) <= 2 [sufficient4] by MATCH_MP_TAC COMMUTATIVE_DIVISION_ALGEBRA_GEN, sufficient5;
  dimindex (:N) <= 2 [sufficient3] by REWRITE_TAC [GSYM DIM_UNIV], sufficient4;
  1 <= dimindex (:N) /\ dimindex (:N) <= 2 [sufficient2] by REWRITE_TAC [DIMINDEX_GE_1], sufficient3;
  dimindex (:N) = 1 \/ dimindex (:N) = 2 [sufficient] by MATCH_MP_TAC
    (ARITH_RULE `1 <= n /\ n <= 2 ==> n = 1 \/ n = 2`), sufficient2;
qed by REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* First some proofs that associative, even alternative, division algebras   *)
(* have an identity and are quadratic. The latter essentially involves       *)
(* proving the Moufang identities.                                           *)
(* ------------------------------------------------------------------------- *)

let ALTERNATIVE_DIVISION_ALGEBRA_HAS_IDENTITY = Miz3_inline.prove
 (`!m:real^N->real^N->real^N.
        bilinear m /\
        (!x y. m (m x x) y = m x (m x y)) /\
        (!x y. m (m x y) y = m x (m y y)) /\
        (!x y. m x y = vec 0 ==> x = vec 0 \/ y = vec 0)
        ==> ?e. (!x. m e x = x) /\ (!x. m x e = x)`,
  ("@binding:Examples/division_algebras.ml:275:4:ALTERNATIVE_DIVISION_ALGEBRA_HAS_IDENTITY:0", {miz|!(m:real^N->real^N->real^N). (bilinear m /\
(forall x y. m (m x x) y = m x (m x y)) /\
(forall x y. m (m x y) y = m x (m y y)) /\
(forall x y. m x y = vec 0 ==> x = vec 0 \/ y = vec 0)
==> (exists e. (forall x. m e x = x) /\ (forall x. m x e = x)))
proof
  let m be real^N->real^N->real^N;
  assume bilinear m /\
  (forall x y. m (m x x) y = m x (m x y)) /\
  (forall x y. m (m x y) y = m x (m y y)) /\
  (forall x y. m x y = vec 0 ==> x = vec 0 \/ y = vec 0) [hyp];
  bilinear m [part] by MESON_TAC, hyp;
  forall x y. m (m x x) y = m x (m x y) [part2] by MESON_TAC, hyp;
  forall x y. m (m x y) y = m x (m y y) [part3] by MESON_TAC, hyp;
  forall x y. m x y = vec 0 ==> x = vec 0 \/ y = vec 0 [part4] by MESON_TAC, hyp;
  ((forall x x' y. m x (x' + y) = m x x' + m x y) /\
   (forall x c x'. m x (c % x') = c % m x x')) /\
  (forall y x y'. m (x + y') y = m x y + m y' y) /\
  (forall y c x. m (c % x) y = c % m x y)
  ==> (exists e. (forall x. m e x = x) /\ (forall x. m x e = x)) [sufficient2]
  proof
    assume ((forall x x' y. m x (x' + y) = m x x' + m x y) /\
     (forall x c x'. m x (c % x') = c % m x x')) /\
    (forall y x y'. m (x + y') y = m x y + m y' y) /\
    (forall y c x. m (c % x) y = c % m x y) [hyp2];
    forall x x' y. m x (x' + y) = m x x' + m x y [part5] by MESON_TAC, hyp2;
    forall x c x'. m x (c % x') = c % m x x' [part6] by MESON_TAC, hyp2;
    forall y x y'. m (x + y') y = m x y + m y' y [part7] by MESON_TAC, hyp2;
    forall y c x. m (c % x) y = c % m x y [part8] by MESON_TAC, hyp2;
    ~((basis :num->real^N) 1 = vec 0) [fact] by ASM_SIMP_TAC [BASIS_NONZERO; DIMINDEX_GE_1; LE_REFL];
    exists e. m (basis 1) e = basis 1 [first]
    proof
      linear (m (basis 1)) /\
      (forall x y. m (basis 1) x = m (basis 1) y ==> x = y) [first2]
      proof
        forall x y.
            m (basis 1) x + -- &1 % m (basis 1) y = m (basis 1) (x + -- &1 % y) [first3] by ASM_REWRITE_TAC [], part2, part3, part4, part5, part6, part7, part8, fact;
        forall x y.
            m (basis 1) (x + -- &1 % y) = vec 0 ==> x + -- &1 % y = vec 0 [second] by ASM_MESON_TAC [], part2, part3, part4, part5, part6, part7, part8, fact;
        forall x y.
            m (basis 1) x + -- &1 % m (basis 1) y = vec 0
            ==> x + -- &1 % y = vec 0 [sufficient5] by SUBGOAL_THEN
          `!x y. (m:real^N->real^N->real^N) (basis 1) x + -- &1 % m (basis 1) y =
                    m (basis 1) (x + -- &1 % y)`
          (fun th -> REWRITE_TAC [th]), part2, part3, part4, part5, part6, part7, part8, fact, first3, second;
        forall x y. m (basis 1) x = m (basis 1) y ==> x = y [sufficient4] by ONCE_REWRITE_TAC
          [VECTOR_ARITH `x:real^N = y <=> x + -- &1 % y = vec 0`], sufficient5;
      qed by ASM_REWRITE_TAC [linear], part2, part3, part4, part5, part6, part7, part8, fact, sufficient4;
      (forall y. exists x. m (basis 1) x = y)
      ==> (exists e. m (basis 1) e = basis 1) [second2] by MESON_TAC [], part2, part3, part4, part5, part6, part7, part8, fact;
      (linear (m (basis 1)) /\
       (forall x y. m (basis 1) x = m (basis 1) y ==> x = y)
       ==> (forall y. exists x. m (basis 1) x = y))
      ==> (exists e. m (basis 1) e = basis 1) [sufficient3] by ANTS_TAC, part2, part3, part4, part5, part6, part7, part8, fact, first2, second2;
    qed by MP_TAC
      (ISPEC `(m:real^N->real^N->real^N) (basis 1)`
         LINEAR_INJECTIVE_IMP_SURJECTIVE), part2, part3, part4, part5, part6, part7, part8, fact, sufficient3;
    (exists e. m (basis 1) e = basis 1)
    ==> (exists e. (forall x. m e x = x) /\ (forall x. m x e = x)) [second3]
    proof
      forall e.
          m (basis 1) e = basis 1
          ==> (forall x. m e x = x) /\ (forall x. m x e = x) [sufficient6]
      proof
        let e be real^N;
        cases;
        suppose e = vec 0 [case_hyp];
        qed by ASM_MESON_TAC [VECTOR_MUL_LZERO], part2, part3, part4, part5, part6, part7, part8, fact, case_hyp;
        suppose ~(e = vec 0) [case_hyp2];
          assume m (basis 1) e = basis 1 [hyp3];
          (basis :num->real^N) 1 = vec 0 \/ m e e + -- &1 % e = vec 0 [first4]
          proof
            m (basis 1) (m e e) + -- &1 % basis 1 = vec 0 [sufficient8] by (REWRITE_TAC
              [VECTOR_ARITH `x + --(&1) % y = vec 0 <=> x:real^N = y`] THEN ASM_MESON_TAC []), part2, part3, part5, part6, part7, part8, fact, case_hyp2, hyp3;
            m (basis 1) (m e e + -- &1 % e) = vec 0 [sufficient7] by ASM_REWRITE_TAC [], part2, part3, part5, part6, part7, part8, fact, case_hyp2, hyp3, sufficient8;
          qed by FIRST_X_ASSUM MATCH_MP_TAC, part2, part3, part4, part5, part6, part7, part8, fact, case_hyp2, hyp3, sufficient7;
          (basis :num->real^N) 1 = vec 0 \/ m e e + -- &1 % e = vec 0
          ==> (forall x. m e x = x) /\ (forall x. m x e = x) [second4]
          proof
            m e e = e ==> (forall x. m e x = x) /\ (forall x. m x e = x) [sufficient10]
            proof
              assume m e e = e [hyp4];
              forall x.
                  (e = vec 0 \/ m e x - x = vec 0) /\
                  (m x e - x = vec 0 \/ e = vec 0) [sufficient11]
              proof
                let x be real^N;
                thus e = vec 0 \/ m e x - x = vec 0
                proof
                  m e (m e x + -- &1 % x) = vec 0 [sufficient15] by ASM_MESON_TAC [VECTOR_ARITH `x + --(&1) % x:real^N = vec 0`], part2, part3, part5, part6, part7, part8, fact, case_hyp2, hyp3, hyp4;
                  m e (m e x - x) = vec 0 [sufficient14] by ONCE_REWRITE_TAC [VECTOR_ARITH `x - y:real^N = x + --(&1) % y`], sufficient15;
                qed by FIRST_X_ASSUM MATCH_MP_TAC, part2, part3, part4, part5, part6, part7, part8, fact, case_hyp2, hyp3, hyp4, sufficient14;
                thus m x e - x = vec 0 \/ e = vec 0
                proof
                  m (m x e + -- &1 % x) e = vec 0 [sufficient13] by ASM_MESON_TAC [VECTOR_ARITH `x + --(&1) % x:real^N = vec 0`], part2, part3, part5, part6, part7, part8, fact, case_hyp2, hyp3, hyp4;
                  m (m x e - x) e = vec 0 [sufficient12] by ONCE_REWRITE_TAC [VECTOR_ARITH `x - y:real^N = x + --(&1) % y`], sufficient13;
                qed by FIRST_X_ASSUM MATCH_MP_TAC, part2, part3, part4, part5, part6, part7, part8, fact, case_hyp2, hyp3, hyp4, sufficient12;
              end;
            qed by SUBGOAL_THEN
              `!x. (e:real^N = vec 0 \/ m e x - x:real^N = vec 0) /\
                    (m x e - x = vec 0 \/ e = vec 0)`
              (fun th -> ASM_MESON_TAC [VECTOR_SUB_EQ; th]), part2, part3, part4, part5, part6, part7, part8, fact, case_hyp2, hyp3, hyp4, sufficient11;
            (basis :num->real^N) 1 = vec 0 \/ m e e = e
            ==> (forall x. m e x = x) /\ (forall x. m x e = x) [sufficient9] by ASM_REWRITE_TAC [], part2, part3, part4, part5, part6, part7, part8, fact, case_hyp2, hyp3, sufficient10;
          qed by REWRITE_TAC
            [VECTOR_ARITH `x + --(&1) % y = vec 0 <=> x:real^N = y`], sufficient9;
        qed by SUBGOAL_THEN
          `basis 1:real^N = vec 0 \/
                        (m:real^N->real^N->real^N) e e + --(&1) % e = vec 0`
          MP_TAC, part2, part3, part4, part5, part6, part7, part8, fact, case_hyp2, hyp3, first4, second4;
      end;
    qed by MATCH_MP_TAC MONO_EXISTS, sufficient6;
  qed by SUBGOAL_THEN
    `?e. (m:real^N->real^N->real^N) (basis 1) e = basis 1` MP_TAC, part2, part3, part4, part5, part6, part7, part8, fact, first, second3;
  (forall x. linear (\y. m x y)) /\ (forall y. linear (\x. m x y))
  ==> (exists e. (forall x. m e x = x) /\ (forall x. m x e = x)) [sufficient] by REWRITE_TAC [linear; FORALL_AND_THM], sufficient2;
qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [bilinear])), part, part2, part3, part4, sufficient;
|miz}));;

let ASSOCIATIVE_DIVISION_ALGEBRA_HAS_IDENTITY = Miz3_inline.prove
 (`!m:real^N->real^N->real^N.
        bilinear m /\
        (!x y z. m (m x y) z = m x (m y z)) /\
        (!x y. m x y = vec 0 ==> x = vec 0 \/ y = vec 0)
        ==> ?e. (!x. m e x = x) /\ (!x. m x e = x)`,
  ("@binding:Examples/division_algebras.ml:317:4:ASSOCIATIVE_DIVISION_ALGEBRA_HAS_IDENTITY:0", {miz|!(m:real^N->real^N->real^N). (bilinear m /\
(forall x y z. m (m x y) z = m x (m y z)) /\
(forall x y. m x y = vec 0 ==> x = vec 0 \/ y = vec 0)
==> (exists e. (forall x. m e x = x) /\ (forall x. m x e = x)))
proof
  let m be real^N->real^N->real^N;
  assume bilinear m /\
  (forall x y z. m (m x y) z = m x (m y z)) /\
  (forall x y. m x y = vec 0 ==> x = vec 0 \/ y = vec 0) [hyp];
  bilinear m /\
  (forall x y. m (m x x) y = m x (m x y)) /\
  (forall x y. m (m x y) y = m x (m y y)) /\
  (forall x y. m x y = vec 0 ==> x = vec 0 \/ y = vec 0) [sufficient] by ASM_REWRITE_TAC [], hyp;
qed by MATCH_MP_TAC ALTERNATIVE_DIVISION_ALGEBRA_HAS_IDENTITY, sufficient;
|miz}));;

let ALTERNATIVE_DIVISION_ALGEBRA_IS_QUADRATIC = Miz3_inline.prove
 (`!m:real^N->real^N->real^N.
        bilinear m /\
        (!x y. m (m x x) y = m x (m x y)) /\
        (!x y. m (m x y) y = m x (m y y)) /\
        (!x y. m x y = vec 0 ==> x = vec 0 \/ y = vec 0)
        ==> ?e. (!x. m e x = x) /\ (!x. m x e = x) /\
                (!x. m x x IN span {e,x})`,
  ("@binding:Examples/division_algebras.ml:327:4:ALTERNATIVE_DIVISION_ALGEBRA_IS_QUADRATIC:0", {miz|!m:real^N->real^N->real^N.
        bilinear m /\
        (!x y. m (m x x) y = m x (m x y)) /\
        (!x y. m (m x y) y = m x (m y y)) /\
        (!x y. m x y = vec 0 ==> x = vec 0 \/ y = vec 0)
        ==> ?e. (!x. m e x = x) /\ (!x. m x e = x) /\
                (!x. m x x IN span {e,x}) by exec_tactic "REPEAT STRIP_TAC THEN MP_TAC(ISPEC `m:real^N->real^N->real^N`\n    ALTERNATIVE_DIVISION_ALGEBRA_HAS_IDENTITY) THEN\n  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [bilinear]) THEN\n  REWRITE_TAC[linear; FORALL_AND_THM] THEN STRIP_TAC THEN\n  ASM_REWRITE_TAC[] THEN\n  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `e:real^N` THEN\n  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN\n  SUBGOAL_THEN `!x y:real^N. m (m x y) x = m x (m y x)` ASSUME_TAC THENL\n   [REPEAT GEN_TAC THEN\n    UNDISCH_THEN `!x y:real^N. m (m x y) y = m x (m y y)`\n     (fun th -> MP_TAC(SPECL [`x:real^N`; `x + y:real^N`] th) THEN\n                ASM_REWRITE_TAC[] THEN REWRITE_TAC[th]) THEN\n    CONV_TAC VECTOR_ARITH;\n    ALL_TAC] THEN\n  SUBGOAL_THEN\n   `!x y z:real^N. m (m z x) (m y z) = m z (m (m x y) z)`\n  ASSUME_TAC THENL\n   [ABBREV_TAC `A = \\(x:real^N,y,z). m x (m y z) - m (m x y) z` THEN\n    SUBGOAL_THEN\n     `(!x y. (A:real^N#real^N#real^N->real^N)(x,x,y) = vec 0) /\\\n      (!x y. (A:real^N#real^N#real^N->real^N)(x,y,y) = vec 0) /\\\n      (!x y. (A:real^N#real^N#real^N->real^N)(x,y,x) = vec 0) /\\\n      (!w x y z. (A:real^N#real^N#real^N->real^N)(w + x,y,z) =\n                 A(w,y,z) + A(x,y,z)) /\\\n      (!w x y z. A(w,x + y,z) = A(w,x,z) + A(w,y,z)) /\\\n      (!w x y z. A(w,x,y + z) = A(w,x,y) + A(w,x,z))`\n    STRIP_ASSUME_TAC THENL\n     [EXPAND_TAC \"A\" THEN REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN\n      CONV_TAC VECTOR_ARITH;\n      ALL_TAC] THEN\n    SUBGOAL_THEN\n     `!x y z. --(A:real^N#real^N#real^N->real^N)(x,y,z) = A(y,x,z)`\n    ASSUME_TAC THENL\n     [REPEAT GEN_TAC THEN\n      SUBGOAL_THEN `(A:real^N#real^N#real^N->real^N)(x + y,x + y,z) = vec 0`\n      MP_TAC THENL\n       [EXPAND_TAC \"A\" THEN REWRITE_TAC[VECTOR_SUB_EQ] THEN ASM_MESON_TAC[];\n        ASM_REWRITE_TAC[] THEN CONV_TAC VECTOR_ARITH];\n      ALL_TAC] THEN\n    SUBGOAL_THEN\n     `!x y z. (A:real^N#real^N#real^N->real^N)(x,y,z) = A(y,z,x)`\n     (LABEL_TAC \"C\")\n    THENL\n     [REPEAT GEN_TAC THEN TRANS_TAC EQ_TRANS\n       `--(A:real^N#real^N#real^N->real^N)(z,y,x)` THEN\n      CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN\n      SUBGOAL_THEN `(A:real^N#real^N#real^N->real^N)(x + z,y,x + z) = vec 0`\n      MP_TAC THENL\n       [EXPAND_TAC \"A\" THEN REWRITE_TAC[VECTOR_SUB_EQ] THEN ASM_MESON_TAC[];\n        REWRITE_TAC[VECTOR_ARITH `x:real^N = --y <=> x + y = vec 0`] THEN\n        ASM_REWRITE_TAC[] THEN CONV_TAC VECTOR_ARITH];\n      ALL_TAC] THEN\n    SUBGOAL_THEN\n     `!x:real^N y:real^N z:real^N. A(m z x,y,z) = m (A(x,y,z)) z`\n    MP_TAC THENL\n     [REPEAT GEN_TAC THEN\n      FIRST_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN\n      TRANS_TAC EQ_TRANS\n       `(A:real^N#real^N#real^N->real^N)(y,m z z,x) - A(m y z,z,x)` THEN\n      CONJ_TAC THENL\n       [EXPAND_TAC \"A\" THEN REWRITE_TAC[] THEN\n        ASM_REWRITE_TAC[] THEN CONV_TAC VECTOR_ARITH;\n        ALL_TAC] THEN\n      USE_THEN \"C\"\n       (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM th]) THEN\n      TRANS_TAC EQ_TRANS\n       `(A:real^N#real^N#real^N->real^N)(y,m z z,x) +\n        m (A(x,y,z)) z - A(x,y,m z z)` THEN\n      CONJ_TAC THENL\n       [EXPAND_TAC \"A\" THEN REWRITE_TAC[] THEN\n        ASM_REWRITE_TAC[VECTOR_ARITH `x - y:real^N = x + --(&1) % y`] THEN\n        CONV_TAC VECTOR_ARITH;\n        REWRITE_TAC[VECTOR_ARITH `x + y - z:real^N = y <=> z = x`] THEN\n        ASM_MESON_TAC[]];\n      REPEAT(MATCH_MP_TAC MONO_FORALL THEN GEN_TAC) THEN\n      USE_THEN \"C\" (fun th -> GEN_REWRITE_TAC\n       (LAND_CONV o RAND_CONV o LAND_CONV) [GSYM th]) THEN\n      EXPAND_TAC \"A\" THEN REWRITE_TAC[] THEN\n      ASM_REWRITE_TAC[VECTOR_ARITH `x - y:real^N = x + --(&1) % y`] THEN\n      CONV_TAC VECTOR_ARITH];\n    ALL_TAC] THEN\n  X_GEN_TAC `i:real^N` THEN\n  ASM_CASES_TAC `i IN span {e:real^N}` THENL\n   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [SPAN_SING]) THEN\n    SIMP_TAC[IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN\n    ASM_REWRITE_TAC[] THEN\n    SIMP_TAC[SPAN_MUL; SPAN_SUPERSET; IN_INSERT];\n    ONCE_REWRITE_TAC[SET_RULE `{e,i} = {i,e}`]] THEN\n  (X_CHOOSE_THEN `C:real^N->bool` MP_TAC o prove_inductive_relations_exist)\n    `(!x:real^N. x IN {e} ==> C x) /\\\n     (!x. C x ==> C(m i x)) /\\\n     (!x. C x ==> C(m x i)) /\\\n     (!c x. C x ==> C(c % x)) /\\\n     (!x y. C x /\\ C y ==> C(x + y))` THEN\n  REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY] THEN\n  MP_TAC(SET_RULE `!x:real^N. C x <=> x IN C`) THEN\n  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN\n  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (MP_TAC o CONJUNCT1)) THEN\n  REWRITE_TAC[GSYM CONJ_ASSOC] THEN DISCH_TAC THEN\n  SUBGOAL_THEN `(i:real^N) IN C` ASSUME_TAC THENL\n   [ASM_MESON_TAC[]; ALL_TAC] THEN\n  MP_TAC(ISPECL [`m:real^N->real^N->real^N`; `C:real^N->bool`]\n        COMMUTATIVE_DIVISION_ALGEBRA_GEN) THEN\n  ASM_REWRITE_TAC[subspace] THEN ANTS_TAC THENL\n   [CONJ_TAC THENL [ASM_MESON_TAC[VECTOR_MUL_LZERO]; ALL_TAC] THEN\n    SUBGOAL_THEN\n     `!x. x IN C ==> (m:real^N->real^N->real^N) i x = m x i`\n    ASSUME_TAC THENL\n     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[] THEN\n      ASM_MESON_TAC[];\n      ALL_TAC] THEN\n    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN\n    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN\n    ONCE_REWRITE_TAC[CONJ_ASSOC] THEN\n    CONJ_TAC THENL [REWRITE_TAC[AND_FORALL_THM]; ASM_MESON_TAC[]] THEN\n    X_GEN_TAC `x:real^N` THEN\n    REWRITE_TAC[TAUT `(p ==> q) /\\ (p ==> r) <=> p ==> q /\\ r`] THEN\n    DISCH_TAC THEN\n    SUBGOAL_THEN `(x:real^N) IN C` ASSUME_TAC THENL\n     [ASM_MESON_TAC[]; ALL_TAC] THEN\n    MATCH_MP_TAC(TAUT `(p ==> q) /\\ p ==> p /\\ q`) THEN CONJ_TAC THENL\n     [MATCH_MP_TAC MONO_FORALL THEN ASM_MESON_TAC[]; ALL_TAC] THEN\n    ONCE_REWRITE_TAC[TAUT `p ==> q <=> p ==> p /\\ q`] THEN\n    FIRST_X_ASSUM MATCH_MP_TAC THEN\n    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN\n    MATCH_MP_TAC(TAUT `(r /\\ s) /\\ (p ==> q) /\\ p ==> p /\\ q /\\ r /\\ s`) THEN\n    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN CONJ_TAC THENL\n     [MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `y:real^N` THEN\n      MATCH_MP_TAC(TAUT `(p ==> (q <=> r)) ==> (p ==> q) ==> (p ==> r)`) THEN\n      STRIP_TAC THEN\n      SUBGOAL_THEN `(m:real^N->real^N->real^N) i x = m x i /\\ m i y = m y i`\n      MP_TAC THENL [ASM_MESON_TAC[]; SIMP_TAC[]];\n      ALL_TAC] THEN\n    X_GEN_TAC `y:real^N` THEN STRIP_TAC THEN\n    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN\n    SUBGOAL_THEN\n     `!w z:real^N. w IN C /\\ z IN C ==> m (m i w) (m i z) = m i (m (m w z) i)`\n    MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN DISCH_THEN(fun th ->\n      MP_TAC(ISPECL [`y:real^N`; `x:real^N`] th) THEN\n      MP_TAC(ISPECL [`x:real^N`; `y:real^N`] th)) THEN\n    REPEAT(ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC]) THEN\n    ASM_MESON_TAC[];\n    SUBGOAL_THEN `~(e:real^N = vec 0)` ASSUME_TAC THENL\n     [SUBGOAL_THEN `~(basis 1:real^N = vec 0)` ASSUME_TAC THENL\n       [SIMP_TAC[BASIS_NONZERO; LE_REFL; DIMINDEX_GE_1];\n        ASM_MESON_TAC[VECTOR_MUL_LZERO]];\n      ALL_TAC] THEN\n    GEN_REWRITE_TAC I [GSYM CONTRAPOS_THM] THEN DISCH_TAC THEN\n    REWRITE_TAC[NOT_LE] THEN MATCH_MP_TAC LTE_TRANS THEN\n    EXISTS_TAC `dim{m i i:real^N,i,e}` THEN CONJ_TAC THENL\n     [ASM_REWRITE_TAC[DIM_INSERT; SPAN_EMPTY; IN_SING; DIM_EMPTY] THEN\n      CONV_TAC NUM_REDUCE_CONV;\n      MATCH_MP_TAC DIM_SUBSET THEN\n      REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET] THEN ASM_MESON_TAC[]]]";
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Frobenius's theorem that there is no associative division algebra except  *)
(* in dimensions 1, 2 and 4. This has a more elementary purely algebraic     *)
(* proof, but since we have the commutative case proved above, we can make   *)
(* good use of it.                                                           *)
(* ------------------------------------------------------------------------- *)

let ASSOCIATIVE_DIVISION_ALGEBRA = Miz3_inline.prove
 (`!m:real^N->real^N->real^N.
        bilinear m /\
        (!x y z. m (m x y) z = m x (m y z)) /\
        (!x y. m x y = vec 0 ==> x = vec 0 \/ y = vec 0)
        ==> dimindex(:N) IN {1,2,4}`,
  ("@binding:Examples/division_algebras.ml:497:4:ASSOCIATIVE_DIVISION_ALGEBRA:0", {miz|!(m:real^N->real^N->real^N).
    (bilinear:(real^N->real^N->real^N)->bool)
    (m:real^N->real^N->real^N) /\
    (!(x:real^N) (y:real^N) (z:real^N).
         (m:real^N->real^N->real^N)
         ((m:real^N->real^N->real^N) (x:real^N) (y:real^N))
         (z:real^N) =
         (m:real^N->real^N->real^N) (x:real^N)
         ((m:real^N->real^N->real^N) (y:real^N) (z:real^N))) /\
    (!(x:real^N) (y:real^N).
         (m:real^N->real^N->real^N) (x:real^N) (y:real^N) =
         (vec:num->real^N) 0
         ==> (x:real^N) = (vec:num->real^N) 0 \/
             (y:real^N) = (vec:num->real^N) 0)
    ==> (dimindex:(N->bool)->num) (:N) IN {1, 2, 4} [1]
proof
  !(m:real^N->real^N->real^N).
      (!(x:real^N) (y:real^N).
           (m:real^N->real^N->real^N) (x:real^N) (y:real^N) =
           (vec:num->real^N) 0
           ==> (x:real^N) = (vec:num->real^N) 0 \/
               (y:real^N) = (vec:num->real^N) 0)
      ==> (!(x:real^N) (y:real^N) (z:real^N).
               (m:real^N->real^N->real^N)
               ((m:real^N->real^N->real^N) (x:real^N) (y:real^N))
               (z:real^N) =
               (m:real^N->real^N->real^N) (x:real^N)
               ((m:real^N->real^N->real^N) (y:real^N) (z:real^N)))
      ==> (bilinear:(real^N->real^N->real^N)->bool)
          (m:real^N->real^N->real^N)
      ==> (dimindex:(N->bool)->num) (:N) IN {1, 2, 4} [2]
  proof
    let m be real^N->real^N->real^N;
    assume !(x:real^N) (y:real^N).
               (m:real^N->real^N->real^N) (x:real^N) (y:real^N) =
               (vec:num->real^N) 0
               ==> (x:real^N) = (vec:num->real^N) 0 \/
                   (y:real^N) = (vec:num->real^N) 0 [3];
    assume !(x:real^N) (y:real^N) (z:real^N).
               (m:real^N->real^N->real^N)
               ((m:real^N->real^N->real^N) (x:real^N) (y:real^N))
               (z:real^N) =
               (m:real^N->real^N->real^N) (x:real^N)
               ((m:real^N->real^N->real^N) (y:real^N) (z:real^N)) [4];
    assume (bilinear:(real^N->real^N->real^N)->bool)
           (m:real^N->real^N->real^N) [5];
    (!(y:real^N) (c:real) (x:real^N).
    (m:real^N->real^N->real^N) ((c:real) % (x:real^N)) (y:real^N) =
    (c:real) % (m:real^N->real^N->real^N) (x:real^N) (y:real^N))
    ==> (!(y:real^N) (x:real^N) (y':real^N).
    (m:real^N->real^N->real^N)
    ((vector_add:real^N->real^N->real^N) (x:real^N) (y':real^N))
    (y:real^N) =
    (vector_add:real^N->real^N->real^N)
    ((m:real^N->real^N->real^N) (x:real^N) (y:real^N))
    ((m:real^N->real^N->real^N) (y':real^N) (y:real^N)))
    ==> (!(x:real^N) (c:real) (x':real^N).
    (m:real^N->real^N->real^N) (x:real^N) ((c:real) % (x':real^N)) =
    (c:real) % (m:real^N->real^N->real^N) (x:real^N) (x':real^N))
    ==> (!(x:real^N) (x':real^N) (y:real^N).
    (m:real^N->real^N->real^N) (x:real^N)
    ((vector_add:real^N->real^N->real^N) (x':real^N) (y:real^N)) =
    (vector_add:real^N->real^N->real^N)
    ((m:real^N->real^N->real^N) (x:real^N) (x':real^N))
    ((m:real^N->real^N->real^N) (x:real^N) (y:real^N)))
    ==> ((bilinear:(real^N->real^N->real^N)->bool) (m:real^N->real^N->real^N) /\
    (!(x:real^N) (y:real^N) (z:real^N).
    (m:real^N->real^N->real^N)
    ((m:real^N->real^N->real^N) (x:real^N) (y:real^N))
    (z:real^N) =
    (m:real^N->real^N->real^N) (x:real^N)
    ((m:real^N->real^N->real^N) (y:real^N) (z:real^N))) /\
    (!(x:real^N) (y:real^N).
    (m:real^N->real^N->real^N) (x:real^N) (y:real^N) =
    (vec:num->real^N) 0
    ==> (x:real^N) = (vec:num->real^N) 0 \/
        (y:real^N) = (vec:num->real^N) 0)
    ==> (?(e:real^N).
        (!(x:real^N).
             (m:real^N->real^N->real^N) (e:real^N) (x:real^N) =
             (x:real^N)) /\
        (!(x:real^N).
             (m:real^N->real^N->real^N) (x:real^N) (e:real^N) =
             (x:real^N))))
    ==> (dimindex:(N->bool)->num) (:N) IN {1, 2, 4} [6]
    proof
      assume !(y:real^N) (c:real) (x:real^N).
                 (m:real^N->real^N->real^N) ((c:real) % (x:real^N))
                 (y:real^N) =
                 (c:real) %
                 (m:real^N->real^N->real^N) (x:real^N) (y:real^N) [7];
      assume !(y:real^N) (x:real^N) (y':real^N).
                 (m:real^N->real^N->real^N)
                 ((vector_add:real^N->real^N->real^N) (x:real^N)
                 (y':real^N))
                 (y:real^N) =
                 (vector_add:real^N->real^N->real^N)
                 ((m:real^N->real^N->real^N) (x:real^N) (y:real^N))
                 ((m:real^N->real^N->real^N) (y':real^N) (y:real^N)) [8];
      assume !(x:real^N) (c:real) (x':real^N).
                 (m:real^N->real^N->real^N) (x:real^N)
                 ((c:real) % (x':real^N)) =
                 (c:real) %
                 (m:real^N->real^N->real^N) (x:real^N) (x':real^N) [9];
      assume !(x:real^N) (x':real^N) (y:real^N).
                 (m:real^N->real^N->real^N) (x:real^N)
                 ((vector_add:real^N->real^N->real^N) (x':real^N)
                 (y:real^N)) =
                 (vector_add:real^N->real^N->real^N)
                 ((m:real^N->real^N->real^N) (x:real^N) (x':real^N))
                 ((m:real^N->real^N->real^N) (x:real^N) (y:real^N)) [10];
      !(e:real^N).
          (!(x:real^N).
               (m:real^N->real^N->real^N) (x:real^N) (e:real^N) =
               (x:real^N))
          ==> (!(x:real^N).
                   (m:real^N->real^N->real^N) (e:real^N) (x:real^N) =
                   (x:real^N))
          ==> (dimindex:(N->bool)->num) (:N) IN {1, 2, 4} [11]
      proof
        let e be real^N;
        assume !(x:real^N).
                   (m:real^N->real^N->real^N) (x:real^N) (e:real^N) =
                   (x:real^N) [12];
        assume !(x:real^N).
                   (m:real^N->real^N->real^N) (e:real^N) (x:real^N) =
                   (x:real^N) [13];
        ~((basis:num->real^N) 1 = (vec:num->real^N) 0) [14]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC [BASIS_NONZERO; LE_REFL; DIMINDEX_GE_1]),5,4,3,10,9,8,7,13,12;
        ~((basis:num->real^N) 1 = (vec:num->real^N) 0)
        ==> ~((e:real^N) = (vec:num->real^N) 0) [15]
        proof
          assume ~((basis:num->real^N) 1 = (vec:num->real^N) 0) [16];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [VECTOR_MUL_LZERO]),5,4,3,10,9,8,7,13,12,16;
        ~((e:real^N) = (vec:num->real^N) 0) [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(basis 1:real^N = vec 0)") ASSUME_TAC),5,4,3,10,9,8,7,13,12,14,15;
        ~((e:real^N) = (vec:num->real^N) 0)
        ==> (dimindex:(N->bool)->num) (:N) IN {1, 2, 4} [18]
        proof
          assume ~((e:real^N) = (vec:num->real^N) 0) [19];
          (span:(real^N->bool)->real^N->bool) {(e:real^N)} = (:real^N)
          ==> (dimindex:(N->bool)->num) (:N) IN {1, 2, 4} [20]
          proof
            assume (span:(real^N->bool)->real^N->bool) {(e:real^N)} =
                   (:real^N) [21];
            (dim:(real^N->bool)->num) (:real^N) =
            (dim:(real^N->bool)->num)
            ((span:(real^N->bool)->real^N->bool) {(e:real^N)})
            ==> (dimindex:(N->bool)->num) (:N) IN {1, 2, 4} [22]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [DIM_SPAN; DIM_SING; DIM_UNIV; IN_INSERT]),5,4,3,10,9,8,7,13,12,19;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) ((o) MP_TAC SYM) (AP_TERM (parse_term "dim:(real^N->bool)->num")))),5,4,3,10,9,8,7,13,12,19,21,22;
          ~((span:(real^N->bool)->real^N->bool) {(e:real^N)} =
            (:real^N))
          ==> (dimindex:(N->bool)->num) (:N) IN {1, 2, 4} [23]
          proof
            assume ~((span:(real^N->bool)->real^N->bool) {(e:real^N)} =
                     (:real^N)) [24];
            !(j:real^N).
                ~((j:real^N) IN
                  (span:(real^N->bool)->real^N->bool) {(e:real^N)})
                ==> (dimindex:(N->bool)->num) (:N) IN {2, 4} [25]
            proof
              let j be real^N;
              assume ~((j:real^N) IN
                       (span:(real^N->bool)->real^N->bool) {(e:real^N)}) [26];
              !(s:real^N->bool).
                  (!(x:real^N) (y:real^N).
                       (x:real^N) IN (s:real^N->bool) /\
                       (y:real^N) IN (s:real^N->bool)
                       ==> (m:real^N->real^N->real^N) (x:real^N)
                           (y:real^N) =
                           (m:real^N->real^N->real^N) (y:real^N)
                           (x:real^N))
                  ==> (dim:(real^N->bool)->num) (s:real^N->bool) <= 2 [27]
              proof
                let s be real^N->bool;
                assume !(x:real^N) (y:real^N).
                           (x:real^N) IN (s:real^N->bool) /\
                           (y:real^N) IN (s:real^N->bool)
                           ==> (m:real^N->real^N->real^N) (x:real^N)
                               (y:real^N) =
                               (m:real^N->real^N->real^N) (y:real^N)
                               (x:real^N) [28];
                !(C:real^N->bool).
                    ((!(x:real^N).
                          (x:real^N) IN (s:real^N->bool)
                          ==> (C:real^N->bool) (x:real^N)) /\
                     (!(c:real) (x:real^N).
                          (C:real^N->bool) (x:real^N)
                          ==> (C:real^N->bool) ((c:real) % (x:real^N))) /\
                     (!(x:real^N) (y:real^N).
                          (C:real^N->bool) (x:real^N) /\
                          (C:real^N->bool) (y:real^N)
                          ==> (C:real^N->bool)
                              ((vector_add:real^N->real^N->real^N)
                               (x:real^N)
                              (y:real^N))) /\
                     (!(x:real^N) (y:real^N).
                          (C:real^N->bool) (x:real^N) /\
                          (C:real^N->bool) (y:real^N)
                          ==> (C:real^N->bool)
                              ((m:real^N->real^N->real^N) (x:real^N)
                              (y:real^N)))) /\
                    (!(C':real^N->bool).
                         (!(x:real^N).
                              (x:real^N) IN (s:real^N->bool)
                              ==> (C':real^N->bool) (x:real^N)) /\
                         (!(c:real) (x:real^N).
                              (C':real^N->bool) (x:real^N)
                              ==> (C':real^N->bool)
                                  ((c:real) % (x:real^N))) /\
                         (!(x:real^N) (y:real^N).
                              (C':real^N->bool) (x:real^N) /\
                              (C':real^N->bool) (y:real^N)
                              ==> (C':real^N->bool)
                                  ((vector_add:real^N->real^N->real^N)
                                   (x:real^N)
                                  (y:real^N))) /\
                         (!(x:real^N) (y:real^N).
                              (C':real^N->bool) (x:real^N) /\
                              (C':real^N->bool) (y:real^N)
                              ==> (C':real^N->bool)
                                  ((m:real^N->real^N->real^N)
                                   (x:real^N)
                                  (y:real^N)))
                         ==> (!(a:real^N).
                                  (C:real^N->bool) (a:real^N)
                                  ==> (C':real^N->bool) (a:real^N))) /\
                    (!(a:real^N).
                         (C:real^N->bool) (a:real^N) =
                         ((a:real^N) IN (s:real^N->bool) \/
                          (?(c:real) (x:real^N).
                               (a:real^N) = (c:real) % (x:real^N) /\
                               (C:real^N->bool) (x:real^N)) \/
                          (?(x:real^N) (y:real^N).
                               (a:real^N) =
                               (vector_add:real^N->real^N->real^N)
                               (x:real^N)
                               (y:real^N) /\
                               (C:real^N->bool) (x:real^N) /\
                               (C:real^N->bool) (y:real^N)) \/
                          (?(x:real^N) (y:real^N).
                               (a:real^N) =
                               (m:real^N->real^N->real^N) (x:real^N)
                               (y:real^N) /\
                               (C:real^N->bool) (x:real^N) /\
                               (C:real^N->bool) (y:real^N))))
                    ==> (dim:(real^N->bool)->num) (s:real^N->bool) <= 2 [29]
                proof
                  let C be real^N->bool;
                  (!(x:real^N) (y:real^N).
                       (x:real^N) IN (C:real^N->bool) /\
                       (y:real^N) IN (C:real^N->bool)
                       ==> (m:real^N->real^N->real^N) (x:real^N)
                           (y:real^N) IN
                           (C:real^N->bool))
                  ==> (!(x:real^N) (y:real^N).
                           (x:real^N) IN (C:real^N->bool) /\
                           (y:real^N) IN (C:real^N->bool)
                           ==> (vector_add:real^N->real^N->real^N)
                               (x:real^N)
                               (y:real^N) IN
                               (C:real^N->bool))
                  ==> (!(c:real) (x:real^N).
                           (x:real^N) IN (C:real^N->bool)
                           ==> (c:real) % (x:real^N) IN
                               (C:real^N->bool))
                  ==> (!(x:real^N).
                           (x:real^N) IN (s:real^N->bool)
                           ==> (x:real^N) IN (C:real^N->bool))
                  ==> (!(C':real^N->bool).
                           (!(x:real^N).
                                (x:real^N) IN (s:real^N->bool)
                                ==> (C':real^N->bool) (x:real^N)) /\
                           (!(c:real) (x:real^N).
                                (C':real^N->bool) (x:real^N)
                                ==> (C':real^N->bool)
                                    ((c:real) % (x:real^N))) /\
                           (!(x:real^N) (y:real^N).
                                (C':real^N->bool) (x:real^N) /\
                                (C':real^N->bool) (y:real^N)
                                ==> (C':real^N->bool)
                                    ((vector_add:real^N->real^N->real^N)
                                     (x:real^N)
                                    (y:real^N))) /\
                           (!(x:real^N) (y:real^N).
                                (C':real^N->bool) (x:real^N) /\
                                (C':real^N->bool) (y:real^N)
                                ==> (C':real^N->bool)
                                    ((m:real^N->real^N->real^N)
                                     (x:real^N)
                                    (y:real^N)))
                           ==> (!(a:real^N).
                                    (a:real^N) IN (C:real^N->bool)
                                    ==> (C':real^N->bool) (a:real^N)))
                  ==> (dim:(real^N->bool)->num) (s:real^N->bool) <= 2 [30]
                  proof
                    assume !(x:real^N) (y:real^N).
                               (x:real^N) IN (C:real^N->bool) /\
                               (y:real^N) IN (C:real^N->bool)
                               ==> (m:real^N->real^N->real^N)
                                   (x:real^N)
                                   (y:real^N) IN
                                   (C:real^N->bool) [31];
                    assume !(x:real^N) (y:real^N).
                               (x:real^N) IN (C:real^N->bool) /\
                               (y:real^N) IN (C:real^N->bool)
                               ==> (vector_add:real^N->real^N->real^N)
                                   (x:real^N)
                                   (y:real^N) IN
                                   (C:real^N->bool) [32];
                    assume !(c:real) (x:real^N).
                               (x:real^N) IN (C:real^N->bool)
                               ==> (c:real) % (x:real^N) IN
                                   (C:real^N->bool) [33];
                    assume !(x:real^N).
                               (x:real^N) IN (s:real^N->bool)
                               ==> (x:real^N) IN (C:real^N->bool) [34];
                    (!(C':real^N->bool).
                         (!(x:real^N).
                              (x:real^N) IN (s:real^N->bool)
                              ==> (C':real^N->bool) (x:real^N)) /\
                         (!(c:real) (x:real^N).
                              (C':real^N->bool) (x:real^N)
                              ==> (C':real^N->bool)
                                  ((c:real) % (x:real^N))) /\
                         (!(x:real^N) (y:real^N).
                              (C':real^N->bool) (x:real^N) /\
                              (C':real^N->bool) (y:real^N)
                              ==> (C':real^N->bool)
                                  ((vector_add:real^N->real^N->real^N)
                                   (x:real^N)
                                  (y:real^N))) /\
                         (!(x:real^N) (y:real^N).
                              (C':real^N->bool) (x:real^N) /\
                              (C':real^N->bool) (y:real^N)
                              ==> (C':real^N->bool)
                                  ((m:real^N->real^N->real^N)
                                   (x:real^N)
                                  (y:real^N)))
                         ==> (!(a:real^N).
                                  (a:real^N) IN (C:real^N->bool)
                                  ==> (C':real^N->bool) (a:real^N)))
                    ==> (dim:(real^N->bool)->num) (s:real^N->bool) <= 2 [35]
                    proof
                      assume !(C':real^N->bool).
                                 (!(x:real^N).
                                      (x:real^N) IN (s:real^N->bool)
                                      ==> (C':real^N->bool) (x:real^N)) /\
                                 (!(c:real) (x:real^N).
                                      (C':real^N->bool) (x:real^N)
                                      ==> (C':real^N->bool)
                                          ((c:real) % (x:real^N))) /\
                                 (!(x:real^N) (y:real^N).
                                      (C':real^N->bool) (x:real^N) /\
                                      (C':real^N->bool) (y:real^N)
                                      ==> (C':real^N->bool)
                                          ((vector_add:real^N->real^N->real^N)
                                           (x:real^N)
                                          (y:real^N))) /\
                                 (!(x:real^N) (y:real^N).
                                      (C':real^N->bool) (x:real^N) /\
                                      (C':real^N->bool) (y:real^N)
                                      ==> (C':real^N->bool)
                                          ((m:real^N->real^N->real^N)
                                           (x:real^N)
                                          (y:real^N)))
                                 ==> (!(a:real^N).
                                          (a:real^N) IN
                                          (C:real^N->bool)
                                          ==> (C':real^N->bool)
                                              (a:real^N)) [36];
                      !(z:real^N).
                          (z:real^N) IN (s:real^N->bool)
                          ==> (!(y:real^N).
                                   (y:real^N) IN (C:real^N->bool)
                                   ==> (m:real^N->real^N->real^N)
                                       (z:real^N)
                                       (y:real^N) =
                                       (m:real^N->real^N->real^N)
                                       (y:real^N)
                                       (z:real^N)) [37]
                      proof
                        let z be real^N;
                        (z:real^N) IN (s:real^N->bool)
                        ==> (!(y:real^N).
                                 (y:real^N) IN (C:real^N->bool)
                                 ==> (m:real^N->real^N->real^N)
                                     (z:real^N)
                                     (y:real^N) =
                                     (m:real^N->real^N->real^N)
                                     (y:real^N)
                                     (z:real^N)) [38]
                        proof
                          assume (z:real^N) IN (s:real^N->bool) [39];
                          !(x:real^N) (y:real^N).
                              (m:real^N->real^N->real^N) (z:real^N)
                              (x:real^N) =
                              (m:real^N->real^N->real^N) (x:real^N)
                              (z:real^N) /\
                              (m:real^N->real^N->real^N) (z:real^N)
                              (y:real^N) =
                              (m:real^N->real^N->real^N) (y:real^N)
                              (z:real^N)
                              ==> (m:real^N->real^N->real^N) (z:real^N)
                                  ((m:real^N->real^N->real^N)
                                   (x:real^N)
                                  (y:real^N)) =
                                  (m:real^N->real^N->real^N) (x:real^N)
                                  ((m:real^N->real^N->real^N)
                                   (y:real^N)
                                  (z:real^N)) [40]
                          proof
                            let x y be real^N;
                            (m:real^N->real^N->real^N) (z:real^N)
                            (y:real^N) =
                            (m:real^N->real^N->real^N) (y:real^N)
                            (z:real^N)
                            ==> (m:real^N->real^N->real^N) (z:real^N)
                                (x:real^N) =
                                (m:real^N->real^N->real^N) (x:real^N)
                                (z:real^N)
                            ==> (m:real^N->real^N->real^N) (z:real^N)
                                ((m:real^N->real^N->real^N) (x:real^N)
                                (y:real^N)) =
                                (m:real^N->real^N->real^N) (x:real^N)
                                ((m:real^N->real^N->real^N) (y:real^N)
                                (z:real^N)) [41]
                            proof
                              assume (m:real^N->real^N->real^N)
                                     (z:real^N)
                                     (y:real^N) =
                                     (m:real^N->real^N->real^N)
                                     (y:real^N)
                                     (z:real^N) [42];
                              assume (m:real^N->real^N->real^N)
                                     (z:real^N)
                                     (x:real^N) =
                                     (m:real^N->real^N->real^N)
                                     (x:real^N)
                                     (z:real^N) [43];
                              (m:real^N->real^N->real^N) (z:real^N)
                              ((m:real^N->real^N->real^N) (x:real^N)
                              (y:real^N)) =
                              (m:real^N->real^N->real^N)
                              ((m:real^N->real^N->real^N) (z:real^N)
                              (x:real^N))
                              (y:real^N) [44]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),5,4,3,10,9,8,7,13,12,19,26,28,34,33,32,31,39,43,42;
                              (m:real^N->real^N->real^N)
                              ((m:real^N->real^N->real^N) (z:real^N)
                              (x:real^N))
                              (y:real^N) =
                              (m:real^N->real^N->real^N)
                              ((m:real^N->real^N->real^N) (x:real^N)
                              (z:real^N))
                              (y:real^N) /\
                              (m:real^N->real^N->real^N)
                              ((m:real^N->real^N->real^N) (x:real^N)
                              (z:real^N))
                              (y:real^N) =
                              (m:real^N->real^N->real^N) (x:real^N)
                              ((m:real^N->real^N->real^N) (y:real^N)
                              (z:real^N)) [45]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),5,4,3,10,9,8,7,13,12,19,26,28,34,33,32,31,39,43,42;
                              (m:real^N->real^N->real^N)
                              ((m:real^N->real^N->real^N) (z:real^N)
                              (x:real^N))
                              (y:real^N) =
                              (m:real^N->real^N->real^N) (x:real^N)
                              ((m:real^N->real^N->real^N) (y:real^N)
                              (z:real^N)) [46]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC EQ_TRANS (parse_term "(m:real^N->real^N->real^N) (m x z) y")),5,4,3,10,9,8,7,13,12,19,26,28,34,33,32,31,39,43,42,45;
                              (m:real^N->real^N->real^N) (z:real^N)
                              ((m:real^N->real^N->real^N) (x:real^N)
                              (y:real^N)) =
                              (m:real^N->real^N->real^N)
                              ((m:real^N->real^N->real^N) (z:real^N)
                              (x:real^N))
                              (y:real^N) /\
                              (m:real^N->real^N->real^N)
                              ((m:real^N->real^N->real^N) (z:real^N)
                              (x:real^N))
                              (y:real^N) =
                              (m:real^N->real^N->real^N) (x:real^N)
                              ((m:real^N->real^N->real^N) (y:real^N)
                              (z:real^N)) [47]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,10,9,8,7,13,12,19,26,28,34,33,32,31,39,43,42,44,46;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC EQ_TRANS (parse_term "(m:real^N->real^N->real^N) (m z x) y")),5,4,3,10,9,8,7,13,12,19,26,28,34,33,32,31,39,43,42,47;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),5,4,3,10,9,8,7,13,12,19,26,28,34,33,32,31,39,41;
                          (!(x:real^N).
                               (x:real^N) IN (s:real^N->bool)
                               ==> (m:real^N->real^N->real^N)
                                   (z:real^N)
                                   (x:real^N) =
                                   (m:real^N->real^N->real^N)
                                   (x:real^N)
                                   (z:real^N)) /\
                          (!(c:real) (x:real^N).
                               (m:real^N->real^N->real^N) (z:real^N)
                               (x:real^N) =
                               (m:real^N->real^N->real^N) (x:real^N)
                               (z:real^N)
                               ==> (m:real^N->real^N->real^N)
                                   (z:real^N)
                                   ((c:real) % (x:real^N)) =
                                   (m:real^N->real^N->real^N)
                                   ((c:real) % (x:real^N))
                                   (z:real^N)) /\
                          (!(x:real^N) (y:real^N).
                               (m:real^N->real^N->real^N) (z:real^N)
                               (x:real^N) =
                               (m:real^N->real^N->real^N) (x:real^N)
                               (z:real^N) /\
                               (m:real^N->real^N->real^N) (z:real^N)
                               (y:real^N) =
                               (m:real^N->real^N->real^N) (y:real^N)
                               (z:real^N)
                               ==> (m:real^N->real^N->real^N)
                                   (z:real^N)
                                   ((vector_add:real^N->real^N->real^N)
                                    (x:real^N)
                                   (y:real^N)) =
                                   (m:real^N->real^N->real^N)
                                   ((vector_add:real^N->real^N->real^N)
                                    (x:real^N)
                                   (y:real^N))
                                   (z:real^N)) /\
                          (!(x:real^N) (y:real^N).
                               (m:real^N->real^N->real^N) (z:real^N)
                               (x:real^N) =
                               (m:real^N->real^N->real^N) (x:real^N)
                               (z:real^N) /\
                               (m:real^N->real^N->real^N) (z:real^N)
                               (y:real^N) =
                               (m:real^N->real^N->real^N) (y:real^N)
                               (z:real^N)
                               ==> (m:real^N->real^N->real^N)
                                   (z:real^N)
                                   ((m:real^N->real^N->real^N)
                                    (x:real^N)
                                   (y:real^N)) =
                                   (m:real^N->real^N->real^N)
                                   ((m:real^N->real^N->real^N)
                                    (x:real^N)
                                   (y:real^N))
                                   (z:real^N)) [48]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),5,4,3,10,9,8,7,13,12,19,26,28,34,33,32,31,39,40;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),5,4,3,10,9,8,7,13,12,19,26,28,34,33,32,31,36,39,48;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),5,4,3,10,9,8,7,13,12,19,26,28,34,33,32,31,36,38;
                      !(x:real^N).
                          (x:real^N) IN (s:real^N->bool)
                          ==> (!(y:real^N).
                                   (y:real^N) IN (C:real^N->bool)
                                   ==> (m:real^N->real^N->real^N)
                                       (x:real^N)
                                       (y:real^N) =
                                       (m:real^N->real^N->real^N)
                                       (y:real^N)
                                       (x:real^N)) [49]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "z:real^N")),5,4,3,10,9,8,7,13,12,19,26,28,34,33,32,31,36,37;
                      !(x:real^N) (y:real^N).
                          (!(y:real^N).
                               (y:real^N) IN (C:real^N->bool)
                               ==> (m:real^N->real^N->real^N)
                                   (x:real^N)
                                   (y:real^N) =
                                   (m:real^N->real^N->real^N)
                                   (y:real^N)
                                   (x:real^N)) /\
                          (!(y':real^N).
                               (y':real^N) IN (C:real^N->bool)
                               ==> (m:real^N->real^N->real^N)
                                   (y:real^N)
                                   (y':real^N) =
                                   (m:real^N->real^N->real^N)
                                   (y':real^N)
                                   (y:real^N))
                          ==> (!(y':real^N).
                                   (y':real^N) IN (C:real^N->bool)
                                   ==> (m:real^N->real^N->real^N)
                                       (x:real^N)
                                       ((m:real^N->real^N->real^N)
                                        (y':real^N)
                                       (y:real^N)) =
                                       (m:real^N->real^N->real^N)
                                       (y':real^N)
                                       ((m:real^N->real^N->real^N)
                                        (x:real^N)
                                       (y:real^N))) [50]
                      proof
                        let x y be real^N;
                        !(z:real^N).
                            ((z:real^N) IN (C:real^N->bool)
                             ==> (m:real^N->real^N->real^N) (x:real^N)
                                 (z:real^N) =
                                 (m:real^N->real^N->real^N) (z:real^N)
                                 (x:real^N)) /\
                            ((z:real^N) IN (C:real^N->bool)
                             ==> (m:real^N->real^N->real^N) (y:real^N)
                                 (z:real^N) =
                                 (m:real^N->real^N->real^N) (z:real^N)
                                 (y:real^N))
                            ==> (z:real^N) IN (C:real^N->bool)
                            ==> (m:real^N->real^N->real^N) (x:real^N)
                                ((m:real^N->real^N->real^N) (z:real^N)
                                (y:real^N)) =
                                (m:real^N->real^N->real^N) (z:real^N)
                                ((m:real^N->real^N->real^N) (x:real^N)
                                (y:real^N)) [51]
                        proof
                          let z be real^N;
                          (z:real^N) IN (C:real^N->bool)
                          ==> ((z:real^N) IN (C:real^N->bool)
                               ==> (m:real^N->real^N->real^N)
                                   (x:real^N)
                                   (z:real^N) =
                                   (m:real^N->real^N->real^N)
                                   (z:real^N)
                                   (x:real^N)) /\
                              ((z:real^N) IN (C:real^N->bool)
                               ==> (m:real^N->real^N->real^N)
                                   (y:real^N)
                                   (z:real^N) =
                                   (m:real^N->real^N->real^N)
                                   (z:real^N)
                                   (y:real^N))
                          ==> (z:real^N) IN (C:real^N->bool)
                          ==> (m:real^N->real^N->real^N) (x:real^N)
                              ((m:real^N->real^N->real^N) (z:real^N)
                              (y:real^N)) =
                              (m:real^N->real^N->real^N) (z:real^N)
                              ((m:real^N->real^N->real^N) (x:real^N)
                              (y:real^N)) [52]
                          proof
                            assume (z:real^N) IN (C:real^N->bool) [53];
                            (m:real^N->real^N->real^N) (x:real^N)
                            (z:real^N) =
                            (m:real^N->real^N->real^N) (z:real^N)
                            (x:real^N) /\
                            (m:real^N->real^N->real^N) (y:real^N)
                            (z:real^N) =
                            (m:real^N->real^N->real^N) (z:real^N)
                            (y:real^N)
                            ==> (m:real^N->real^N->real^N) (x:real^N)
                                ((m:real^N->real^N->real^N) (z:real^N)
                                (y:real^N)) =
                                (m:real^N->real^N->real^N) (z:real^N)
                                ((m:real^N->real^N->real^N) (x:real^N)
                                (y:real^N)) [54]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),5,4,3,10,9,8,7,13,12,19,26,28,34,33,32,31,36,53;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,10,9,8,7,13,12,19,26,28,34,33,32,31,36,53,54;
                          ~((z:real^N) IN (C:real^N->bool))
                          ==> ((z:real^N) IN (C:real^N->bool)
                               ==> (m:real^N->real^N->real^N)
                                   (x:real^N)
                                   (z:real^N) =
                                   (m:real^N->real^N->real^N)
                                   (z:real^N)
                                   (x:real^N)) /\
                              ((z:real^N) IN (C:real^N->bool)
                               ==> (m:real^N->real^N->real^N)
                                   (y:real^N)
                                   (z:real^N) =
                                   (m:real^N->real^N->real^N)
                                   (z:real^N)
                                   (y:real^N))
                          ==> (z:real^N) IN (C:real^N->bool)
                          ==> (m:real^N->real^N->real^N) (x:real^N)
                              ((m:real^N->real^N->real^N) (z:real^N)
                              (y:real^N)) =
                              (m:real^N->real^N->real^N) (z:real^N)
                              ((m:real^N->real^N->real^N) (x:real^N)
                              (y:real^N)) [55]
                          proof
                            assume ~((z:real^N) IN (C:real^N->bool)) [56];
                          qed
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,10,9,8,7,13,12,19,26,28,34,33,32,31,36,56;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(z:real^N) IN C")),5,4,3,10,9,8,7,13,12,19,26,28,34,33,32,31,36,52,55;
                        !(y':real^N).
                            ((y':real^N) IN (C:real^N->bool)
                             ==> (m:real^N->real^N->real^N) (x:real^N)
                                 (y':real^N) =
                                 (m:real^N->real^N->real^N) (y':real^N)
                                 (x:real^N)) /\
                            ((y':real^N) IN (C:real^N->bool)
                             ==> (m:real^N->real^N->real^N) (y:real^N)
                                 (y':real^N) =
                                 (m:real^N->real^N->real^N) (y':real^N)
                                 (y:real^N))
                            ==> (y':real^N) IN (C:real^N->bool)
                            ==> (m:real^N->real^N->real^N) (x:real^N)
                                ((m:real^N->real^N->real^N) (y':real^N)
                                (y:real^N)) =
                                (m:real^N->real^N->real^N) (y':real^N)
                                ((m:real^N->real^N->real^N) (x:real^N)
                                (y:real^N)) [57]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "z:real^N")),5,4,3,10,9,8,7,13,12,19,26,28,34,33,32,31,36,51;
                        (!(y':real^N).
                             ((y':real^N) IN (C:real^N->bool)
                              ==> (m:real^N->real^N->real^N) (x:real^N)
                                  (y':real^N) =
                                  (m:real^N->real^N->real^N)
                                  (y':real^N)
                                  (x:real^N)) /\
                             ((y':real^N) IN (C:real^N->bool)
                              ==> (m:real^N->real^N->real^N) (y:real^N)
                                  (y':real^N) =
                                  (m:real^N->real^N->real^N)
                                  (y':real^N)
                                  (y:real^N)))
                        ==> (!(y':real^N).
                                 (y':real^N) IN (C:real^N->bool)
                                 ==> (m:real^N->real^N->real^N)
                                     (x:real^N)
                                     ((m:real^N->real^N->real^N)
                                      (y':real^N)
                                     (y:real^N)) =
                                     (m:real^N->real^N->real^N)
                                     (y':real^N)
                                     ((m:real^N->real^N->real^N)
                                      (x:real^N)
                                     (y:real^N))) [58]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_FORALL),5,4,3,10,9,8,7,13,12,19,26,28,34,33,32,31,36,57;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [AND_FORALL_THM]),5,4,3,10,9,8,7,13,12,19,26,28,34,33,32,31,36,58;
                      (!(c:real) (x:real^N).
                           (!(y:real^N).
                                (y:real^N) IN (C:real^N->bool)
                                ==> (m:real^N->real^N->real^N)
                                    (x:real^N)
                                    (y:real^N) =
                                    (m:real^N->real^N->real^N)
                                    (y:real^N)
                                    (x:real^N))
                           ==> (!(y:real^N).
                                    (y:real^N) IN (C:real^N->bool)
                                    ==> (c:real) %
                                        (m:real^N->real^N->real^N)
                                        (x:real^N)
                                        (y:real^N) =
                                        (c:real) %
                                        (m:real^N->real^N->real^N)
                                        (y:real^N)
                                        (x:real^N))) /\
                      (!(x:real^N) (y:real^N).
                           (!(y:real^N).
                                (y:real^N) IN (C:real^N->bool)
                                ==> (m:real^N->real^N->real^N)
                                    (x:real^N)
                                    (y:real^N) =
                                    (m:real^N->real^N->real^N)
                                    (y:real^N)
                                    (x:real^N)) /\
                           (!(y':real^N).
                                (y':real^N) IN (C:real^N->bool)
                                ==> (m:real^N->real^N->real^N)
                                    (y:real^N)
                                    (y':real^N) =
                                    (m:real^N->real^N->real^N)
                                    (y':real^N)
                                    (y:real^N))
                           ==> (!(y':real^N).
                                    (y':real^N) IN (C:real^N->bool)
                                    ==> (vector_add:real^N->real^N->real^N)
                                        ((m:real^N->real^N->real^N)
                                         (x:real^N)
                                        (y':real^N))
                                        ((m:real^N->real^N->real^N)
                                         (y:real^N)
                                        (y':real^N)) =
                                        (vector_add:real^N->real^N->real^N)
                                        ((m:real^N->real^N->real^N)
                                         (y':real^N)
                                        (x:real^N))
                                        ((m:real^N->real^N->real^N)
                                         (y':real^N)
                                        (y:real^N)))) /\
                      (!(x:real^N) (y:real^N).
                           (!(y:real^N).
                                (y:real^N) IN (C:real^N->bool)
                                ==> (m:real^N->real^N->real^N)
                                    (x:real^N)
                                    (y:real^N) =
                                    (m:real^N->real^N->real^N)
                                    (y:real^N)
                                    (x:real^N)) /\
                           (!(y':real^N).
                                (y':real^N) IN (C:real^N->bool)
                                ==> (m:real^N->real^N->real^N)
                                    (y:real^N)
                                    (y':real^N) =
                                    (m:real^N->real^N->real^N)
                                    (y':real^N)
                                    (y:real^N))
                           ==> (!(y':real^N).
                                    (y':real^N) IN (C:real^N->bool)
                                    ==> (m:real^N->real^N->real^N)
                                        (x:real^N)
                                        ((m:real^N->real^N->real^N)
                                         (y:real^N)
                                        (y':real^N)) =
                                        (m:real^N->real^N->real^N)
                                        (y':real^N)
                                        ((m:real^N->real^N->real^N)
                                         (x:real^N)
                                        (y:real^N)))) [59]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC []),5,4,3,10,9,8,7,13,12,19,26,28,34,33,32,31,36,50;
                      (!(x:real^N).
                           (x:real^N) IN (s:real^N->bool)
                           ==> (!(y:real^N).
                                    (y:real^N) IN (C:real^N->bool)
                                    ==> (m:real^N->real^N->real^N)
                                        (x:real^N)
                                        (y:real^N) =
                                        (m:real^N->real^N->real^N)
                                        (y:real^N)
                                        (x:real^N))) /\
                      (!(c:real) (x:real^N).
                           (!(y:real^N).
                                (y:real^N) IN (C:real^N->bool)
                                ==> (m:real^N->real^N->real^N)
                                    (x:real^N)
                                    (y:real^N) =
                                    (m:real^N->real^N->real^N)
                                    (y:real^N)
                                    (x:real^N))
                           ==> (!(y:real^N).
                                    (y:real^N) IN (C:real^N->bool)
                                    ==> (c:real) %
                                        (m:real^N->real^N->real^N)
                                        (x:real^N)
                                        (y:real^N) =
                                        (c:real) %
                                        (m:real^N->real^N->real^N)
                                        (y:real^N)
                                        (x:real^N))) /\
                      (!(x:real^N) (y:real^N).
                           (!(y:real^N).
                                (y:real^N) IN (C:real^N->bool)
                                ==> (m:real^N->real^N->real^N)
                                    (x:real^N)
                                    (y:real^N) =
                                    (m:real^N->real^N->real^N)
                                    (y:real^N)
                                    (x:real^N)) /\
                           (!(y':real^N).
                                (y':real^N) IN (C:real^N->bool)
                                ==> (m:real^N->real^N->real^N)
                                    (y:real^N)
                                    (y':real^N) =
                                    (m:real^N->real^N->real^N)
                                    (y':real^N)
                                    (y:real^N))
                           ==> (!(y':real^N).
                                    (y':real^N) IN (C:real^N->bool)
                                    ==> (vector_add:real^N->real^N->real^N)
                                        ((m:real^N->real^N->real^N)
                                         (x:real^N)
                                        (y':real^N))
                                        ((m:real^N->real^N->real^N)
                                         (y:real^N)
                                        (y':real^N)) =
                                        (vector_add:real^N->real^N->real^N)
                                        ((m:real^N->real^N->real^N)
                                         (y':real^N)
                                        (x:real^N))
                                        ((m:real^N->real^N->real^N)
                                         (y':real^N)
                                        (y:real^N)))) /\
                      (!(x:real^N) (y:real^N).
                           (!(y:real^N).
                                (y:real^N) IN (C:real^N->bool)
                                ==> (m:real^N->real^N->real^N)
                                    (x:real^N)
                                    (y:real^N) =
                                    (m:real^N->real^N->real^N)
                                    (y:real^N)
                                    (x:real^N)) /\
                           (!(y':real^N).
                                (y':real^N) IN (C:real^N->bool)
                                ==> (m:real^N->real^N->real^N)
                                    (y:real^N)
                                    (y':real^N) =
                                    (m:real^N->real^N->real^N)
                                    (y':real^N)
                                    (y:real^N))
                           ==> (!(y':real^N).
                                    (y':real^N) IN (C:real^N->bool)
                                    ==> (m:real^N->real^N->real^N)
                                        (x:real^N)
                                        ((m:real^N->real^N->real^N)
                                         (y:real^N)
                                        (y':real^N)) =
                                        (m:real^N->real^N->real^N)
                                        (y':real^N)
                                        ((m:real^N->real^N->real^N)
                                         (x:real^N)
                                        (y:real^N)))) [60]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,10,9,8,7,13,12,19,26,28,34,33,32,31,36,49,59;
                      (!(x:real^N).
                           (x:real^N) IN (s:real^N->bool)
                           ==> (!(y:real^N).
                                    (y:real^N) IN (C:real^N->bool)
                                    ==> (m:real^N->real^N->real^N)
                                        (x:real^N)
                                        (y:real^N) =
                                        (m:real^N->real^N->real^N)
                                        (y:real^N)
                                        (x:real^N))) /\
                      (!(c:real) (x:real^N).
                           (!(y:real^N).
                                (y:real^N) IN (C:real^N->bool)
                                ==> (m:real^N->real^N->real^N)
                                    (x:real^N)
                                    (y:real^N) =
                                    (m:real^N->real^N->real^N)
                                    (y:real^N)
                                    (x:real^N))
                           ==> (!(y:real^N).
                                    (y:real^N) IN (C:real^N->bool)
                                    ==> (m:real^N->real^N->real^N)
                                        ((c:real) % (x:real^N))
                                        (y:real^N) =
                                        (m:real^N->real^N->real^N)
                                        (y:real^N)
                                        ((c:real) % (x:real^N)))) /\
                      (!(x:real^N) (y:real^N).
                           (!(y:real^N).
                                (y:real^N) IN (C:real^N->bool)
                                ==> (m:real^N->real^N->real^N)
                                    (x:real^N)
                                    (y:real^N) =
                                    (m:real^N->real^N->real^N)
                                    (y:real^N)
                                    (x:real^N)) /\
                           (!(y':real^N).
                                (y':real^N) IN (C:real^N->bool)
                                ==> (m:real^N->real^N->real^N)
                                    (y:real^N)
                                    (y':real^N) =
                                    (m:real^N->real^N->real^N)
                                    (y':real^N)
                                    (y:real^N))
                           ==> (!(y':real^N).
                                    (y':real^N) IN (C:real^N->bool)
                                    ==> (m:real^N->real^N->real^N)
                                        ((vector_add:real^N->real^N->real^N)
                                         (x:real^N)
                                        (y:real^N))
                                        (y':real^N) =
                                        (m:real^N->real^N->real^N)
                                        (y':real^N)
                                        ((vector_add:real^N->real^N->real^N)
                                         (x:real^N)
                                        (y:real^N)))) /\
                      (!(x:real^N) (y:real^N).
                           (!(y:real^N).
                                (y:real^N) IN (C:real^N->bool)
                                ==> (m:real^N->real^N->real^N)
                                    (x:real^N)
                                    (y:real^N) =
                                    (m:real^N->real^N->real^N)
                                    (y:real^N)
                                    (x:real^N)) /\
                           (!(y':real^N).
                                (y':real^N) IN (C:real^N->bool)
                                ==> (m:real^N->real^N->real^N)
                                    (y:real^N)
                                    (y':real^N) =
                                    (m:real^N->real^N->real^N)
                                    (y':real^N)
                                    (y:real^N))
                           ==> (!(y':real^N).
                                    (y':real^N) IN (C:real^N->bool)
                                    ==> (m:real^N->real^N->real^N)
                                        ((m:real^N->real^N->real^N)
                                         (x:real^N)
                                        (y:real^N))
                                        (y':real^N) =
                                        (m:real^N->real^N->real^N)
                                        (y':real^N)
                                        ((m:real^N->real^N->real^N)
                                         (x:real^N)
                                        (y:real^N)))) [61]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,10,9,8,7,13,12,19,26,28,34,33,32,31,36,60;
                      !(x:real^N).
                          (x:real^N) IN (C:real^N->bool)
                          ==> (!(y:real^N).
                                   (y:real^N) IN (C:real^N->bool)
                                   ==> (m:real^N->real^N->real^N)
                                       (x:real^N)
                                       (y:real^N) =
                                       (m:real^N->real^N->real^N)
                                       (y:real^N)
                                       (x:real^N)) [62]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),5,4,3,10,9,8,7,13,12,19,26,28,34,33,32,31,36,61;
                      !(x:real^N) (y:real^N).
                          (x:real^N) IN (C:real^N->bool) /\
                          (y:real^N) IN (C:real^N->bool)
                          ==> (m:real^N->real^N->real^N) (x:real^N)
                              (y:real^N) =
                              (m:real^N->real^N->real^N) (y:real^N)
                              (x:real^N) [63]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM]),5,4,3,10,9,8,7,13,12,19,26,28,34,33,32,31,36,62;
                      (!(x:real^N) (y:real^N).
                           (x:real^N) IN (C:real^N->bool) /\
                           (y:real^N) IN (C:real^N->bool)
                           ==> (m:real^N->real^N->real^N) (x:real^N)
                               (y:real^N) =
                               (m:real^N->real^N->real^N) (y:real^N)
                               (x:real^N))
                      ==> (dim:(real^N->bool)->num) (s:real^N->bool) <=
                          2 [64]
                      proof
                        assume !(x:real^N) (y:real^N).
                                   (x:real^N) IN (C:real^N->bool) /\
                                   (y:real^N) IN (C:real^N->bool)
                                   ==> (m:real^N->real^N->real^N)
                                       (x:real^N)
                                       (y:real^N) =
                                       (m:real^N->real^N->real^N)
                                       (y:real^N)
                                       (x:real^N) [65];
                        (s:real^N->bool) SUBSET (C:real^N->bool) [66]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [SUBSET]),5,4,3,10,9,8,7,13,12,19,26,28,34,33,32,31,36,65;
                        (dim:(real^N->bool)->num) (s:real^N->bool) <=
                        (dim:(real^N->bool)->num) (C:real^N->bool) [67]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIM_SUBSET),5,4,3,10,9,8,7,13,12,19,26,28,34,33,32,31,36,65,66;
                        (C:real^N->bool) = {}
                        ==> (dim:(real^N->bool)->num) (C:real^N->bool) <=
                            2 [68]
                        proof
                          assume (C:real^N->bool) = {} [69];
                        qed
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [DIM_EMPTY; ARITH]),5,4,3,10,9,8,7,13,12,19,26,28,34,33,32,31,36,65,69;
                        ~((C:real^N->bool) = {})
                        ==> (dim:(real^N->bool)->num) (C:real^N->bool) <=
                            2 [70]
                        proof
                          assume ~((C:real^N->bool) = {}) [71];
                          (vec:num->real^N) 0 IN (C:real^N->bool) /\
                          (!(x:real^N) (y:real^N).
                               (x:real^N) IN (C:real^N->bool) /\
                               (y:real^N) IN (C:real^N->bool)
                               ==> (m:real^N->real^N->real^N)
                                   (x:real^N)
                                   (y:real^N) IN
                                   (C:real^N->bool) /\
                                   (m:real^N->real^N->real^N)
                                   (x:real^N)
                                   (y:real^N) =
                                   (m:real^N->real^N->real^N)
                                   (y:real^N)
                                   (x:real^N)) [72]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [MEMBER_NOT_EMPTY; VECTOR_MUL_LZERO]),5,4,3,10,9,8,7,13,12,19,26,28,34,33,32,31,36,65,71;
                          (bilinear:(real^N->real^N->real^N)->bool)
                          (m:real^N->real^N->real^N) /\
                          (subspace:(real^N->bool)->bool)
                          (C:real^N->bool) /\
                          (!(x:real^N) (y:real^N).
                               (m:real^N->real^N->real^N) (x:real^N)
                               (y:real^N) =
                               (vec:num->real^N) 0
                               ==> (x:real^N) = (vec:num->real^N) 0 \/
                                   (y:real^N) = (vec:num->real^N) 0) /\
                          (!(x:real^N) (y:real^N).
                               (x:real^N) IN (C:real^N->bool) /\
                               (y:real^N) IN (C:real^N->bool)
                               ==> (m:real^N->real^N->real^N)
                                   (x:real^N)
                                   (y:real^N) IN
                                   (C:real^N->bool) /\
                                   (m:real^N->real^N->real^N)
                                   (x:real^N)
                                   (y:real^N) =
                                   (m:real^N->real^N->real^N)
                                   (y:real^N)
                                   (x:real^N)) [73]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [subspace]),5,4,3,10,9,8,7,13,12,19,26,28,34,33,32,31,36,65,71,72;
                          ?(m:real^N->real^N->real^N).
                              (bilinear:(real^N->real^N->real^N)->bool)
                              (m:real^N->real^N->real^N) /\
                              (subspace:(real^N->bool)->bool)
                              (C:real^N->bool) /\
                              (!(x:real^N) (y:real^N).
                                   (m:real^N->real^N->real^N)
                                   (x:real^N)
                                   (y:real^N) =
                                   (vec:num->real^N) 0
                                   ==> (x:real^N) = (vec:num->real^N) 0 \/
                                       (y:real^N) = (vec:num->real^N) 0) /\
                              (!(x:real^N) (y:real^N).
                                   (x:real^N) IN (C:real^N->bool) /\
                                   (y:real^N) IN (C:real^N->bool)
                                   ==> (m:real^N->real^N->real^N)
                                       (x:real^N)
                                       (y:real^N) IN
                                       (C:real^N->bool) /\
                                       (m:real^N->real^N->real^N)
                                       (x:real^N)
                                       (y:real^N) =
                                       (m:real^N->real^N->real^N)
                                       (y:real^N)
                                       (x:real^N)) [74]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "m:real^N->real^N->real^N")),5,4,3,10,9,8,7,13,12,19,26,28,34,33,32,31,36,65,71,73;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC COMMUTATIVE_DIVISION_ALGEBRA_GEN),5,4,3,10,9,8,7,13,12,19,26,28,34,33,32,31,36,65,71,74;
                        (dim:(real^N->bool)->num) (C:real^N->bool) <= 2 [75]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "C:real^N->bool = {}")),5,4,3,10,9,8,7,13,12,19,26,28,34,33,32,31,36,65,68,70;
                        (dim:(real^N->bool)->num) (s:real^N->bool) <=
                        (dim:(real^N->bool)->num) (C:real^N->bool) /\
                        (dim:(real^N->bool)->num) (C:real^N->bool) <= 2 [76]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,10,9,8,7,13,12,19,26,28,34,33,32,31,36,65,67,75;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC LE_TRANS (parse_term "dim(C:real^N->bool)")),5,4,3,10,9,8,7,13,12,19,26,28,34,33,32,31,36,65,76;
                    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!x y. x IN C /\\ y IN C ==> (m:real^N->real^N->real^N) x y = m y x")
  ASSUME_TAC),5,4,3,10,9,8,7,13,12,19,26,28,34,33,32,31,36,63,64;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),5,4,3,10,9,8,7,13,12,19,26,28,34,33,32,31,35;
                  ((!(x:real^N).
                        (x:real^N) IN (s:real^N->bool)
                        ==> (x:real^N) IN (C:real^N->bool)) /\
                   (!(c:real) (x:real^N).
                        (x:real^N) IN (C:real^N->bool)
                        ==> (c:real) % (x:real^N) IN (C:real^N->bool)) /\
                   (!(x:real^N) (y:real^N).
                        (x:real^N) IN (C:real^N->bool) /\
                        (y:real^N) IN (C:real^N->bool)
                        ==> (vector_add:real^N->real^N->real^N)
                            (x:real^N)
                            (y:real^N) IN
                            (C:real^N->bool)) /\
                   (!(x:real^N) (y:real^N).
                        (x:real^N) IN (C:real^N->bool) /\
                        (y:real^N) IN (C:real^N->bool)
                        ==> (m:real^N->real^N->real^N) (x:real^N)
                            (y:real^N) IN
                            (C:real^N->bool))) /\
                  (!(C':real^N->bool).
                       (!(x:real^N).
                            (x:real^N) IN (s:real^N->bool)
                            ==> (C':real^N->bool) (x:real^N)) /\
                       (!(c:real) (x:real^N).
                            (C':real^N->bool) (x:real^N)
                            ==> (C':real^N->bool)
                                ((c:real) % (x:real^N))) /\
                       (!(x:real^N) (y:real^N).
                            (C':real^N->bool) (x:real^N) /\
                            (C':real^N->bool) (y:real^N)
                            ==> (C':real^N->bool)
                                ((vector_add:real^N->real^N->real^N)
                                 (x:real^N)
                                (y:real^N))) /\
                       (!(x:real^N) (y:real^N).
                            (C':real^N->bool) (x:real^N) /\
                            (C':real^N->bool) (y:real^N)
                            ==> (C':real^N->bool)
                                ((m:real^N->real^N->real^N) (x:real^N)
                                (y:real^N)))
                       ==> (!(a:real^N).
                                (a:real^N) IN (C:real^N->bool)
                                ==> (C':real^N->bool) (a:real^N))) /\
                  (!(a:real^N).
                       ((a:real^N) IN (C:real^N->bool)) =
                       ((a:real^N) IN (s:real^N->bool) \/
                        (?(c:real) (x:real^N).
                             (a:real^N) = (c:real) % (x:real^N) /\
                             (x:real^N) IN (C:real^N->bool)) \/
                        (?(x:real^N) (y:real^N).
                             (a:real^N) =
                             (vector_add:real^N->real^N->real^N)
                             (x:real^N)
                             (y:real^N) /\
                             (x:real^N) IN (C:real^N->bool) /\
                             (y:real^N) IN (C:real^N->bool)) \/
                        (?(x:real^N) (y:real^N).
                             (a:real^N) =
                             (m:real^N->real^N->real^N) (x:real^N)
                             (y:real^N) /\
                             (x:real^N) IN (C:real^N->bool) /\
                             (y:real^N) IN (C:real^N->bool))))
                  ==> (dim:(real^N->bool)->num) (s:real^N->bool) <= 2 [77]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC ((o) MP_TAC CONJUNCT1))),5,4,3,10,9,8,7,13,12,19,26,28,30;
                  (!(x:real^N).
                       (C:real^N->bool) (x:real^N) =
                       ((x:real^N) IN (C:real^N->bool)))
                  ==> ((!(x:real^N).
                            (x:real^N) IN (s:real^N->bool)
                            ==> (C:real^N->bool) (x:real^N)) /\
                       (!(c:real) (x:real^N).
                            (C:real^N->bool) (x:real^N)
                            ==> (C:real^N->bool)
                                ((c:real) % (x:real^N))) /\
                       (!(x:real^N) (y:real^N).
                            (C:real^N->bool) (x:real^N) /\
                            (C:real^N->bool) (y:real^N)
                            ==> (C:real^N->bool)
                                ((vector_add:real^N->real^N->real^N)
                                 (x:real^N)
                                (y:real^N))) /\
                       (!(x:real^N) (y:real^N).
                            (C:real^N->bool) (x:real^N) /\
                            (C:real^N->bool) (y:real^N)
                            ==> (C:real^N->bool)
                                ((m:real^N->real^N->real^N) (x:real^N)
                                (y:real^N)))) /\
                      (!(C':real^N->bool).
                           (!(x:real^N).
                                (x:real^N) IN (s:real^N->bool)
                                ==> (C':real^N->bool) (x:real^N)) /\
                           (!(c:real) (x:real^N).
                                (C':real^N->bool) (x:real^N)
                                ==> (C':real^N->bool)
                                    ((c:real) % (x:real^N))) /\
                           (!(x:real^N) (y:real^N).
                                (C':real^N->bool) (x:real^N) /\
                                (C':real^N->bool) (y:real^N)
                                ==> (C':real^N->bool)
                                    ((vector_add:real^N->real^N->real^N)
                                     (x:real^N)
                                    (y:real^N))) /\
                           (!(x:real^N) (y:real^N).
                                (C':real^N->bool) (x:real^N) /\
                                (C':real^N->bool) (y:real^N)
                                ==> (C':real^N->bool)
                                    ((m:real^N->real^N->real^N)
                                     (x:real^N)
                                    (y:real^N)))
                           ==> (!(a:real^N).
                                    (C:real^N->bool) (a:real^N)
                                    ==> (C':real^N->bool) (a:real^N))) /\
                      (!(a:real^N).
                           (C:real^N->bool) (a:real^N) =
                           ((a:real^N) IN (s:real^N->bool) \/
                            (?(c:real) (x:real^N).
                                 (a:real^N) = (c:real) % (x:real^N) /\
                                 (C:real^N->bool) (x:real^N)) \/
                            (?(x:real^N) (y:real^N).
                                 (a:real^N) =
                                 (vector_add:real^N->real^N->real^N)
                                 (x:real^N)
                                 (y:real^N) /\
                                 (C:real^N->bool) (x:real^N) /\
                                 (C:real^N->bool) (y:real^N)) \/
                            (?(x:real^N) (y:real^N).
                                 (a:real^N) =
                                 (m:real^N->real^N->real^N) (x:real^N)
                                 (y:real^N) /\
                                 (C:real^N->bool) (x:real^N) /\
                                 (C:real^N->bool) (y:real^N))))
                  ==> (dim:(real^N->bool)->num) (s:real^N->bool) <= 2 [78]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> REWRITE_TAC [th])),5,4,3,10,9,8,7,13,12,19,26,28,77;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (SET_RULE (parse_term "!x:real^N. C x <=> x IN C"))),5,4,3,10,9,8,7,13,12,19,26,28,78;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 ((o) (X_CHOOSE_THEN (parse_term "C:real^N->bool") MP_TAC)
  prove_inductive_relations_exist
  (parse_term
     "(!x:real^N. x IN s ==> C x) /\\\n      (!c x. C x ==> C(c % x)) /\\\n      (!x y. C x /\\ C y ==> C(x + y)) /\\\n      (!x y. C x /\\ C y ==> C(m x y))")),5,4,3,10,9,8,7,13,12,19,26,28,29;
              (!(s:real^N->bool).
                   (!(x:real^N) (y:real^N).
                        (x:real^N) IN (s:real^N->bool) /\
                        (y:real^N) IN (s:real^N->bool)
                        ==> (m:real^N->real^N->real^N) (x:real^N)
                            (y:real^N) =
                            (m:real^N->real^N->real^N) (y:real^N)
                            (x:real^N))
                   ==> (dim:(real^N->bool)->num) (s:real^N->bool) <= 2)
              ==> (dimindex:(N->bool)->num) (:N) IN {2, 4} [79]
              proof
                assume !(s:real^N->bool).
                           (!(x:real^N) (y:real^N).
                                (x:real^N) IN (s:real^N->bool) /\
                                (y:real^N) IN (s:real^N->bool)
                                ==> (m:real^N->real^N->real^N)
                                    (x:real^N)
                                    (y:real^N) =
                                    (m:real^N->real^N->real^N)
                                    (y:real^N)
                                    (x:real^N))
                           ==> (dim:(real^N->bool)->num)
                               (s:real^N->bool) <=
                               2 [80];
                (!(x:real^N).
                     (m:real^N->real^N->real^N) (x:real^N)
                     ((vec:num->real^N) 0) =
                     (vec:num->real^N) 0) /\
                (!(x:real^N).
                     (m:real^N->real^N->real^N) ((vec:num->real^N) 0)
                     (x:real^N) =
                     (vec:num->real^N) 0) [81]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"] (ASM_MESON_TAC [VECTOR_MUL_LZERO]),5,4,3,10,9,8,7,13,12,19,26,80;
                (!(x:real^N).
                     (m:real^N->real^N->real^N) (x:real^N)
                     ((vec:num->real^N) 0) =
                     (vec:num->real^N) 0) /\
                (!(x:real^N).
                     (m:real^N->real^N->real^N) ((vec:num->real^N) 0)
                     (x:real^N) =
                     (vec:num->real^N) 0)
                ==> (dimindex:(N->bool)->num) (:N) IN {2, 4} [82]
                proof
                  assume (!(x:real^N).
                              (m:real^N->real^N->real^N) (x:real^N)
                              ((vec:num->real^N) 0) =
                              (vec:num->real^N) 0) /\
                         (!(x:real^N).
                              (m:real^N->real^N->real^N)
                              ((vec:num->real^N) 0)
                              (x:real^N) =
                              (vec:num->real^N) 0) [83];
                  !(C:real^N->bool).
                      (span:(real^N->bool)->real^N->bool)
                      {(j:real^N), (e:real^N)} =
                      (C:real^N->bool)
                      ==> (dimindex:(N->bool)->num) (:N) IN {2, 4} [84]
                  proof
                    let C be real^N->bool;
                    assume (span:(real^N->bool)->real^N->bool)
                           {(j:real^N), (e:real^N)} =
                           (C:real^N->bool) [85];
                    (e:real^N) IN
                    (span:(real^N->bool)->real^N->bool)
                    {(j:real^N), (e:real^N)} /\
                    (j:real^N) IN
                    (span:(real^N->bool)->real^N->bool)
                    {(j:real^N), (e:real^N)} [86]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""] (SIMP_TAC [SPAN_SUPERSET; IN_INSERT]),5,4,3,10,9,8,7,13,12,19,26,80,83,85;
                    (e:real^N) IN (C:real^N->bool) /\
                    (j:real^N) IN (C:real^N->bool) [87]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""] 1 (EXPAND_TAC "C"),5,4,3,10,9,8,7,13,12,19,26,80,83,85,86;
                    (j:real^N) IN (C:real^N->bool)
                    ==> (e:real^N) IN (C:real^N->bool)
                    ==> (dimindex:(N->bool)->num) (:N) IN {2, 4} [88]
                    proof
                      assume (j:real^N) IN (C:real^N->bool) [89];
                      assume (e:real^N) IN (C:real^N->bool) [90];
                      (subspace:(real^N->bool)->bool) (C:real^N->bool) [91]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""] (ASM_MESON_TAC [SUBSPACE_SPAN]),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89;
                      (!(c:real) (x:real^N).
                           (x:real^N) IN (C:real^N->bool)
                           ==> (c:real) % (x:real^N) IN
                               (C:real^N->bool))
                      ==> (!(x:real^N) (y:real^N).
                               (x:real^N) IN (C:real^N->bool) /\
                               (y:real^N) IN (C:real^N->bool)
                               ==> (vector_add:real^N->real^N->real^N)
                                   (x:real^N)
                                   (y:real^N) IN
                                   (C:real^N->bool))
                      ==> (vec:num->real^N) 0 IN (C:real^N->bool)
                      ==> (dimindex:(N->bool)->num) (:N) IN {2, 4} [92]
                      proof
                        assume !(c:real) (x:real^N).
                                   (x:real^N) IN (C:real^N->bool)
                                   ==> (c:real) % (x:real^N) IN
                                       (C:real^N->bool) [93];
                        assume !(x:real^N) (y:real^N).
                                   (x:real^N) IN (C:real^N->bool) /\
                                   (y:real^N) IN (C:real^N->bool)
                                   ==> (vector_add:real^N->real^N->real^N)
                                       (x:real^N)
                                       (y:real^N) IN
                                       (C:real^N->bool) [94];
                        assume (vec:num->real^N) 0 IN (C:real^N->bool) [95];
                        (0 + 1) + 1 = 2 [96]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""] (CONV_TAC NUM_REDUCE_CONV),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93;
                        (if (j:real^N) IN
                            (span:(real^N->bool)->real^N->bool)
                            {(e:real^N)}
                         then if (e:real^N) IN
                                 (span:(real^N->bool)->real^N->bool) {}
                              then (dim:(real^N->bool)->num) {}
                              else (dim:(real^N->bool)->num) {} + 1
                         else (if (e:real^N) IN
                                  (span:(real^N->bool)->real^N->bool)
                                  {}
                               then (dim:(real^N->bool)->num) {}
                               else (dim:(real^N->bool)->num) {} + 1) +
                              1) =
                        2 [97]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [SPAN_EMPTY; DIM_EMPTY; IN_SING]),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,96;
                        (dim:(real^N->bool)->num)
                        ((span:(real^N->bool)->real^N->bool)
                        {(j:real^N), (e:real^N)}) =
                        2 [98]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [DIM_INSERT; DIM_SPAN]),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,97;
                        (dim:(real^N->bool)->num) (C:real^N->bool) = 2 [99]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "C"),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,98;
                        (dim:(real^N->bool)->num) (C:real^N->bool) = 2
                        ==> (dimindex:(N->bool)->num) (:N) IN {2, 4} [100]
                        proof
                          assume (dim:(real^N->bool)->num)
                                 (C:real^N->bool) =
                                 2 [101];
                          ~((m:real^N->real^N->real^N) (j:real^N)
                            (j:real^N) IN
                            (span:(real^N->bool)->real^N->bool)
                            {(j:real^N), (e:real^N)})
                          ==> (F:bool) [102]
                          proof
                            assume ~((m:real^N->real^N->real^N)
                                     (j:real^N)
                                     (j:real^N) IN
                                     (span:(real^N->bool)->real^N->bool)
                                     {(j:real^N), (e:real^N)}) [103];
                            ((m:real^N->real^N->real^N)
                             ((m:real^N->real^N->real^N) (j:real^N)
                             (j:real^N))
                             (j:real^N) =
                             (m:real^N->real^N->real^N) (j:real^N)
                             ((m:real^N->real^N->real^N) (j:real^N)
                             (j:real^N)) /\
                             (m:real^N->real^N->real^N)
                             ((m:real^N->real^N->real^N) (j:real^N)
                             (j:real^N))
                             (e:real^N) =
                             (m:real^N->real^N->real^N) (e:real^N)
                             ((m:real^N->real^N->real^N) (j:real^N)
                             (j:real^N))) /\
                            ((m:real^N->real^N->real^N) (j:real^N)
                             ((m:real^N->real^N->real^N) (j:real^N)
                             (j:real^N)) =
                             (m:real^N->real^N->real^N)
                             ((m:real^N->real^N->real^N) (j:real^N)
                             (j:real^N))
                             (j:real^N) /\
                             (m:real^N->real^N->real^N) (j:real^N)
                             (e:real^N) =
                             (m:real^N->real^N->real^N) (e:real^N)
                             (j:real^N)) /\
                            (m:real^N->real^N->real^N) (e:real^N)
                            ((m:real^N->real^N->real^N) (j:real^N)
                            (j:real^N)) =
                            (m:real^N->real^N->real^N)
                            ((m:real^N->real^N->real^N) (j:real^N)
                            (j:real^N))
                            (e:real^N) /\
                            (m:real^N->real^N->real^N) (e:real^N)
                            (j:real^N) =
                            (m:real^N->real^N->real^N) (j:real^N)
                            (e:real^N) [104]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,10,9,8,7,13,12,19,26,83,85,90,89,95,94,93,101,103;
                            !(x:real^N).
                                (x:real^N) IN
                                {(m:real^N->real^N->real^N) (j:real^N)
                                 (j:real^N), (j:real^N), (e:real^N)}
                                ==> (!(y:real^N).
                                         (y:real^N) IN
                                         {(m:real^N->real^N->real^N)
                                          (j:real^N)
                                          (j:real^N), (j:real^N),
                                          (e:real^N)}
                                         ==> (m:real^N->real^N->real^N)
                                             (x:real^N)
                                             (y:real^N) =
                                             (m:real^N->real^N->real^N)
                                             (y:real^N)
                                             (x:real^N)) [105]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_IN_INSERT; NOT_IN_EMPTY]),5,4,3,10,9,8,7,13,12,19,26,83,85,90,89,95,94,93,101,103,104;
                            !(x:real^N) (y:real^N).
                                (x:real^N) IN
                                {(m:real^N->real^N->real^N) (j:real^N)
                                 (j:real^N), (j:real^N), (e:real^N)} /\
                                (y:real^N) IN
                                {(m:real^N->real^N->real^N) (j:real^N)
                                 (j:real^N), (j:real^N), (e:real^N)}
                                ==> (m:real^N->real^N->real^N)
                                    (x:real^N)
                                    (y:real^N) =
                                    (m:real^N->real^N->real^N)
                                    (y:real^N)
                                    (x:real^N) [106]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM]),5,4,3,10,9,8,7,13,12,19,26,83,85,90,89,95,94,93,101,103,105;
                            ~((!(x:real^N) (y:real^N).
                                   (x:real^N) IN
                                   {(m:real^N->real^N->real^N)
                                    (j:real^N)
                                    (j:real^N), (j:real^N), (e:real^N)} /\
                                   (y:real^N) IN
                                   {(m:real^N->real^N->real^N)
                                    (j:real^N)
                                    (j:real^N), (j:real^N), (e:real^N)}
                                   ==> (m:real^N->real^N->real^N)
                                       (x:real^N)
                                       (y:real^N) =
                                       (m:real^N->real^N->real^N)
                                       (y:real^N)
                                       (x:real^N))
                              ==> (1 + 1) + 1 <= 2) [107]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC NUM_REDUCE_CONV),5,4,3,10,9,8,7,13,12,19,26,83,85,90,89,95,94,93,101,103,106;
                            ((!(x:real^N) (y:real^N).
                                  (x:real^N) IN
                                  {(m:real^N->real^N->real^N)
                                   (j:real^N)
                                   (j:real^N), (j:real^N), (e:real^N)} /\
                                  (y:real^N) IN
                                  {(m:real^N->real^N->real^N)
                                   (j:real^N)
                                   (j:real^N), (j:real^N), (e:real^N)}
                                  ==> (m:real^N->real^N->real^N)
                                      (x:real^N)
                                      (y:real^N) =
                                      (m:real^N->real^N->real^N)
                                      (y:real^N)
                                      (x:real^N))
                             ==> (dim:(real^N->bool)->num)
                                 {(m:real^N->real^N->real^N) (j:real^N)
                                  (j:real^N), (j:real^N), (e:real^N)} <=
                                 2)
                            ==> (F:bool) [108]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [DIM_INSERT; DIM_SING]),5,4,3,10,9,8,7,13,12,19,26,83,85,90,89,95,94,93,101,103,107;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REMOVE_THEN "*" ((o) MP_TAC (SPEC (parse_term "{m j j:real^N,j,e}")))),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,103,108;
                          (m:real^N->real^N->real^N) (j:real^N)
                          (j:real^N) IN
                          (span:(real^N->bool)->real^N->bool)
                          {(j:real^N), (e:real^N)} [109]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "(~p ==> F) ==> p"))),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,102;
                          (m:real^N->real^N->real^N) (j:real^N)
                          (j:real^N) IN
                          (C:real^N->bool) [110]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "C"),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,109;
                          !(y:real^N).
                              (y:real^N) IN {(j:real^N), (e:real^N)}
                              ==> (m:real^N->real^N->real^N) (j:real^N)
                                  (y:real^N) IN
                                  (span:(real^N->bool)->real^N->bool)
                                  {(j:real^N), (e:real^N)} [111]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FORALL_IN_INSERT; NOT_IN_EMPTY]),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,110;
                          !(y:real^N).
                              (y:real^N) IN {(j:real^N), (e:real^N)}
                              ==> (m:real^N->real^N->real^N) (j:real^N)
                                  (y:real^N) IN
                                  (C:real^N->bool) [112]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "C"),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,111;
                          (!(y:real^N).
                               (y:real^N) IN {(j:real^N), (e:real^N)}
                               ==> (y:real^N) IN
                                   (\(y:real^N).
                                        (m:real^N->real^N->real^N)
                                        (j:real^N)
                                        (y:real^N) IN
                                        (span:(real^N->bool)->real^N->bool)
                                        {(j:real^N), (e:real^N)})) /\
                          (subspace:(real^N->bool)->bool)
                          (\(y:real^N).
                               (m:real^N->real^N->real^N) (j:real^N)
                               (y:real^N) IN
                               (span:(real^N->bool)->real^N->bool)
                               {(j:real^N), (e:real^N)}) [113]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [subspace; IN_ELIM_THM]),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,112;
                          !(y:real^N).
                              (y:real^N) IN
                              (span:(real^N->bool)->real^N->bool)
                              {(j:real^N), (e:real^N)}
                              ==> (m:real^N->real^N->real^N) (j:real^N)
                                  (y:real^N) IN
                                  (span:(real^N->bool)->real^N->bool)
                                  {(j:real^N), (e:real^N)} [114]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SPAN_INDUCT),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,113;
                          !(y:real^N).
                              (y:real^N) IN (C:real^N->bool)
                              ==> (m:real^N->real^N->real^N) (j:real^N)
                                  (y:real^N) IN
                                  (C:real^N->bool) [115]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "C"),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,114;
                          (!(y:real^N).
                               (y:real^N) IN
                               (span:(real^N->bool)->real^N->bool)
                               {(j:real^N), (e:real^N)}
                               ==> (m:real^N->real^N->real^N)
                                   (j:real^N)
                                   (y:real^N) IN
                                   (span:(real^N->bool)->real^N->bool)
                                   {(j:real^N), (e:real^N)}) /\
                          (!(y:real^N).
                               (y:real^N) IN
                               (span:(real^N->bool)->real^N->bool)
                               {(j:real^N), (e:real^N)}
                               ==> (m:real^N->real^N->real^N)
                                   (e:real^N)
                                   (y:real^N) IN
                                   (span:(real^N->bool)->real^N->bool)
                                   {(j:real^N), (e:real^N)}) [116]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,115;
                          !(x:real^N).
                              (x:real^N) IN {(j:real^N), (e:real^N)}
                              ==> (!(y:real^N).
                                       (y:real^N) IN
                                       (span:(real^N->bool)->real^N->bool)
                                       {(j:real^N), (e:real^N)}
                                       ==> (m:real^N->real^N->real^N)
                                           (x:real^N)
                                           (y:real^N) IN
                                           (span:(real^N->bool)->real^N->bool)
                                           {(j:real^N), (e:real^N)}) [117]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_IN_INSERT; NOT_IN_EMPTY]),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,116;
                          (!(x:real^N).
                               (x:real^N) IN {(j:real^N), (e:real^N)}
                               ==> (!(y:real^N).
                                        (y:real^N) IN
                                        (span:(real^N->bool)->real^N->bool)
                                        {(j:real^N), (e:real^N)}
                                        ==> (m:real^N->real^N->real^N)
                                            (x:real^N)
                                            (y:real^N) IN
                                            (span:(real^N->bool)->real^N->bool)
                                            {(j:real^N), (e:real^N)})) /\
                          (!(x:real^N) (y:real^N).
                               (!(y:real^N).
                                    (y:real^N) IN
                                    (span:(real^N->bool)->real^N->bool)
                                    {(j:real^N), (e:real^N)}
                                    ==> (m:real^N->real^N->real^N)
                                        (x:real^N)
                                        (y:real^N) IN
                                        (span:(real^N->bool)->real^N->bool)
                                        {(j:real^N), (e:real^N)}) /\
                               (!(y':real^N).
                                    (y':real^N) IN
                                    (span:(real^N->bool)->real^N->bool)
                                    {(j:real^N), (e:real^N)}
                                    ==> (m:real^N->real^N->real^N)
                                        (y:real^N)
                                        (y':real^N) IN
                                        (span:(real^N->bool)->real^N->bool)
                                        {(j:real^N), (e:real^N)})
                               ==> (!(y':real^N).
                                        (y':real^N) IN
                                        (span:(real^N->bool)->real^N->bool)
                                        {(j:real^N), (e:real^N)}
                                        ==> (vector_add:real^N->real^N->real^N)
                                            ((m:real^N->real^N->real^N)
                                             (x:real^N)
                                            (y':real^N))
                                            ((m:real^N->real^N->real^N)
                                             (y:real^N)
                                            (y':real^N)) IN
                                            (span:(real^N->bool)->real^N->bool)
                                            {(j:real^N), (e:real^N)})) /\
                          (!(c:real) (x:real^N).
                               (!(y:real^N).
                                    (y:real^N) IN
                                    (span:(real^N->bool)->real^N->bool)
                                    {(j:real^N), (e:real^N)}
                                    ==> (m:real^N->real^N->real^N)
                                        (x:real^N)
                                        (y:real^N) IN
                                        (span:(real^N->bool)->real^N->bool)
                                        {(j:real^N), (e:real^N)})
                               ==> (!(y:real^N).
                                        (y:real^N) IN
                                        (span:(real^N->bool)->real^N->bool)
                                        {(j:real^N), (e:real^N)}
                                        ==> (c:real) %
                                            (m:real^N->real^N->real^N)
                                            (x:real^N)
                                            (y:real^N) IN
                                            (span:(real^N->bool)->real^N->bool)
                                            {(j:real^N), (e:real^N)})) [118]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [SPAN_ADD; SPAN_MUL; SPAN_0]),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,117;
                          (!(x:real^N).
                               (x:real^N) IN {(j:real^N), (e:real^N)}
                               ==> (!(y:real^N).
                                        (y:real^N) IN (C:real^N->bool)
                                        ==> (m:real^N->real^N->real^N)
                                            (x:real^N)
                                            (y:real^N) IN
                                            (C:real^N->bool))) /\
                          (!(x:real^N) (y:real^N).
                               (!(y:real^N).
                                    (y:real^N) IN (C:real^N->bool)
                                    ==> (m:real^N->real^N->real^N)
                                        (x:real^N)
                                        (y:real^N) IN
                                        (C:real^N->bool)) /\
                               (!(y':real^N).
                                    (y':real^N) IN (C:real^N->bool)
                                    ==> (m:real^N->real^N->real^N)
                                        (y:real^N)
                                        (y':real^N) IN
                                        (C:real^N->bool))
                               ==> (!(y':real^N).
                                        (y':real^N) IN (C:real^N->bool)
                                        ==> (vector_add:real^N->real^N->real^N)
                                            ((m:real^N->real^N->real^N)
                                             (x:real^N)
                                            (y':real^N))
                                            ((m:real^N->real^N->real^N)
                                             (y:real^N)
                                            (y':real^N)) IN
                                            (C:real^N->bool))) /\
                          (!(c:real) (x:real^N).
                               (!(y:real^N).
                                    (y:real^N) IN (C:real^N->bool)
                                    ==> (m:real^N->real^N->real^N)
                                        (x:real^N)
                                        (y:real^N) IN
                                        (C:real^N->bool))
                               ==> (!(y:real^N).
                                        (y:real^N) IN (C:real^N->bool)
                                        ==> (c:real) %
                                            (m:real^N->real^N->real^N)
                                            (x:real^N)
                                            (y:real^N) IN
                                            (C:real^N->bool))) [119]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "C"),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,118;
                          (!(x:real^N).
                               (x:real^N) IN {(j:real^N), (e:real^N)}
                               ==> (x:real^N) IN
                                   (\(x:real^N).
                                        !(y:real^N).
                                            (y:real^N) IN
                                            (span:(real^N->bool)->real^N->bool)
                                            {(j:real^N), (e:real^N)}
                                            ==> (m:real^N->real^N->real^N)
                                                (x:real^N)
                                                (y:real^N) IN
                                                (span:(real^N->bool)->real^N->bool)
                                                {(j:real^N), (e:real^N)})) /\
                          (subspace:(real^N->bool)->bool)
                          (\(x:real^N).
                               !(y:real^N).
                                   (y:real^N) IN
                                   (span:(real^N->bool)->real^N->bool)
                                   {(j:real^N), (e:real^N)}
                                   ==> (m:real^N->real^N->real^N)
                                       (x:real^N)
                                       (y:real^N) IN
                                       (span:(real^N->bool)->real^N->bool)
                                       {(j:real^N), (e:real^N)}) [120]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [subspace; IN_ELIM_THM]),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,119;
                          !(x:real^N).
                              (x:real^N) IN
                              (span:(real^N->bool)->real^N->bool)
                              {(j:real^N), (e:real^N)}
                              ==> (!(y:real^N).
                                       (y:real^N) IN
                                       (span:(real^N->bool)->real^N->bool)
                                       {(j:real^N), (e:real^N)}
                                       ==> (m:real^N->real^N->real^N)
                                           (x:real^N)
                                           (y:real^N) IN
                                           (span:(real^N->bool)->real^N->bool)
                                           {(j:real^N), (e:real^N)}) [121]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SPAN_INDUCT),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,120;
                          !(x:real^N).
                              (x:real^N) IN (C:real^N->bool)
                              ==> (!(y:real^N).
                                       (y:real^N) IN (C:real^N->bool)
                                       ==> (m:real^N->real^N->real^N)
                                           (x:real^N)
                                           (y:real^N) IN
                                           (C:real^N->bool)) [122]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "C"),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,121;
                          !(x:real^N) (y:real^N).
                              (x:real^N) IN (C:real^N->bool) /\
                              (y:real^N) IN (C:real^N->bool)
                              ==> (m:real^N->real^N->real^N) (x:real^N)
                                  (y:real^N) IN
                                  (C:real^N->bool) [123]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM]),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,122;
                          (!(x:real^N) (y:real^N).
                               (x:real^N) IN (C:real^N->bool) /\
                               (y:real^N) IN (C:real^N->bool)
                               ==> (m:real^N->real^N->real^N)
                                   (x:real^N)
                                   (y:real^N) IN
                                   (C:real^N->bool))
                          ==> (dimindex:(N->bool)->num) (:N) IN {2, 4} [124]
                          proof
                            assume !(x:real^N) (y:real^N).
                                       (x:real^N) IN (C:real^N->bool) /\
                                       (y:real^N) IN (C:real^N->bool)
                                       ==> (m:real^N->real^N->real^N)
                                           (x:real^N)
                                           (y:real^N) IN
                                           (C:real^N->bool) [125];
                            !(a:real) (b:real).
                                (m:real^N->real^N->real^N) (j:real^N)
                                (j:real^N) =
                                (vector_add:real^N->real^N->real^N)
                                ((a:real) % (j:real^N))
                                ((b:real) % (e:real^N))
                                ==> (?(i:real^N).
                                         (i:real^N) IN (C:real^N->bool) /\
                                         (m:real^N->real^N->real^N)
                                         (i:real^N)
                                         (i:real^N) =
                                         (vector_neg:real^N->real^N)
                                         (e:real^N)) [126]
                            proof
                              let a b be real;
                              (m:real^N->real^N->real^N) (j:real^N)
                              (j:real^N) =
                              (vector_add:real^N->real^N->real^N)
                              ((a:real) % (j:real^N))
                              ((b:real) % (e:real^N))
                              ==> (?(i:real^N).
                                       (i:real^N) IN (C:real^N->bool) /\
                                       (m:real^N->real^N->real^N)
                                       (i:real^N)
                                       (i:real^N) =
                                       (vector_neg:real^N->real^N)
                                       (e:real^N)) [127]
                              proof
                                assume (m:real^N->real^N->real^N)
                                       (j:real^N)
                                       (j:real^N) =
                                       (vector_add:real^N->real^N->real^N)
                                       ((a:real) % (j:real^N))
                                       ((b:real) % (e:real^N)) [128];
                                !(k:real^N).
                                    (vector_add:real^N->real^N->real^N)
                                    (j:real^N)
                                    ((real_div:real->real->real)
                                     ((real_neg:real->real) (a:real))
                                     ((real_of_num:num->real)2) %
                                     (e:real^N)) =
                                    (k:real^N)
                                    ==> (?(i:real^N).
                                             (i:real^N) IN
                                             (C:real^N->bool) /\
                                             (m:real^N->real^N->real^N)
                                             (i:real^N)
                                             (i:real^N) =
                                             (vector_neg:real^N->real^N)
                                             (e:real^N)) [129]
                                proof
                                  let k be real^N;
                                  assume (vector_add:real^N->real^N->real^N)
                                         (j:real^N)
                                         ((real_div:real->real->real)
                                          ((real_neg:real->real)
                                          (a:real))
                                          ((real_of_num:num->real)2) %
                                          (e:real^N)) =
                                         (k:real^N) [130];
                                  (vector_add:real^N->real^N->real^N)
                                  ((vector_add:real^N->real^N->real^N)
                                   ((vector_add:real^N->real^N->real^N)
                                    ((a:real) % (j:real^N))
                                   ((b:real) % (e:real^N)))
                                  ((real_div:real->real->real)
                                   ((real_neg:real->real) (a:real))
                                   ((real_of_num:num->real)2) %
                                   (j:real^N)))
                                  ((vector_add:real^N->real^N->real^N)
                                   ((real_div:real->real->real)
                                    ((real_neg:real->real) (a:real))
                                    ((real_of_num:num->real)2) %
                                    (j:real^N))
                                  ((real_mul:real->real->real)
                                   ((real_div:real->real->real)
                                    ((real_neg:real->real) (a:real))
                                   ((real_of_num:num->real)2))
                                   ((real_div:real->real->real)
                                    ((real_neg:real->real) (a:real))
                                   ((real_of_num:num->real)2)) %
                                   (e:real^N))) =
                                  (real_add:real->real->real) (b:real)
                                  ((real_div:real->real->real)
                                   ((real_pow:real->num->real) (a:real)
                                   2)
                                  ((real_of_num:num->real)4)) %
                                  (e:real^N) [131]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (CONV_TAC VECTOR_ARITH),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,125,128,130;
                                  (vector_add:real^N->real^N->real^N)
                                  ((vector_add:real^N->real^N->real^N)
                                   ((vector_add:real^N->real^N->real^N)
                                    ((a:real) % (j:real^N))
                                   ((b:real) % (e:real^N)))
                                  ((real_div:real->real->real)
                                   ((real_neg:real->real) (a:real))
                                   ((real_of_num:num->real)2) %
                                   (j:real^N)))
                                  ((real_div:real->real->real)
                                   ((real_neg:real->real) (a:real))
                                   ((real_of_num:num->real)2) %
                                   (vector_add:real^N->real^N->real^N)
                                   (j:real^N)
                                   ((real_div:real->real->real)
                                    ((real_neg:real->real) (a:real))
                                    ((real_of_num:num->real)2) %
                                    (e:real^N))) =
                                  (real_add:real->real->real) (b:real)
                                  ((real_div:real->real->real)
                                   ((real_pow:real->num->real) (a:real)
                                   2)
                                  ((real_of_num:num->real)4)) %
                                  (e:real^N) [132]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [VECTOR_ADD_LDISTRIB; VECTOR_MUL_ASSOC]),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,125,128,130,131;
                                  (vector_add:real^N->real^N->real^N)
                                  ((vector_add:real^N->real^N->real^N)
                                   ((vector_add:real^N->real^N->real^N)
                                    ((a:real) % (j:real^N))
                                   ((b:real) % (e:real^N)))
                                  ((real_div:real->real->real)
                                   ((real_neg:real->real) (a:real))
                                   ((real_of_num:num->real)2) %
                                   (j:real^N)))
                                  ((real_div:real->real->real)
                                   ((real_neg:real->real) (a:real))
                                   ((real_of_num:num->real)2) %
                                   (k:real^N)) =
                                  (real_add:real->real->real) (b:real)
                                  ((real_div:real->real->real)
                                   ((real_pow:real->num->real) (a:real)
                                   2)
                                  ((real_of_num:num->real)4)) %
                                  (e:real^N) [133]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "k"),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,125,128,130,132;
                                  (m:real^N->real^N->real^N)
                                  ((vector_add:real^N->real^N->real^N)
                                   (j:real^N)
                                  ((real_div:real->real->real)
                                   ((real_neg:real->real) (a:real))
                                   ((real_of_num:num->real)2) %
                                   (e:real^N)))
                                  ((vector_add:real^N->real^N->real^N)
                                   (j:real^N)
                                  ((real_div:real->real->real)
                                   ((real_neg:real->real) (a:real))
                                   ((real_of_num:num->real)2) %
                                   (e:real^N))) =
                                  (real_add:real->real->real) (b:real)
                                  ((real_div:real->real->real)
                                   ((real_pow:real->num->real) (a:real)
                                   2)
                                  ((real_of_num:num->real)4)) %
                                  (e:real^N) [134]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,125,128,130,133;
                                  (m:real^N->real^N->real^N) (k:real^N)
                                  (k:real^N) =
                                  (real_add:real->real->real) (b:real)
                                  ((real_div:real->real->real)
                                   ((real_pow:real->num->real) (a:real)
                                   2)
                                  ((real_of_num:num->real)4)) %
                                  (e:real^N) [135]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "k"),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,125,128,130,134;
                                  (m:real^N->real^N->real^N) (k:real^N)
                                  (k:real^N) =
                                  (real_add:real->real->real) (b:real)
                                  ((real_div:real->real->real)
                                   ((real_pow:real->num->real) (a:real)
                                   2)
                                  ((real_of_num:num->real)4)) %
                                  (e:real^N)
                                  ==> (?(i:real^N).
                                           (i:real^N) IN
                                           (C:real^N->bool) /\
                                           (m:real^N->real^N->real^N)
                                           (i:real^N)
                                           (i:real^N) =
                                           (vector_neg:real^N->real^N)
                                           (e:real^N)) [136]
                                  proof
                                    assume (m:real^N->real^N->real^N)
                                           (k:real^N)
                                           (k:real^N) =
                                           (real_add:real->real->real)
                                           (b:real)
                                           ((real_div:real->real->real)
                                            ((real_pow:real->num->real)
                                             (a:real)
                                            2)
                                           ((real_of_num:num->real)4)) %
                                           (e:real^N) [137];
                                    (k:real^N) IN (C:real^N->bool) [138]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,125,128,130,137;
                                    (k:real^N) IN (C:real^N->bool)
                                    ==> (?(i:real^N).
                                             (i:real^N) IN
                                             (C:real^N->bool) /\
                                             (m:real^N->real^N->real^N)
                                             (i:real^N)
                                             (i:real^N) =
                                             (vector_neg:real^N->real^N)
                                             (e:real^N)) [139]
                                    proof
                                      assume (k:real^N) IN
                                             (C:real^N->bool) [140];
                                      (real_le:real->real->bool)
                                      ((real_of_num:num->real)0)
                                      ((real_add:real->real->real)
                                       (b:real)
                                      ((real_div:real->real->real)
                                       ((real_pow:real->num->real)
                                        (a:real)
                                       2)
                                      ((real_of_num:num->real)4)))
                                      ==> (F:bool) [141]
                                      proof
                                        assume (real_le:real->real->bool)
                                               ((real_of_num:num->real)0)
                                               ((real_add:real->real->real)
                                                (b:real)
                                               ((real_div:real->real->real)
                                                ((real_pow:real->num->real)
                                                 (a:real)
                                                2)
                                               ((real_of_num:num->real)4))) [142];
                                        (real_add:real->real->real)
                                        ((real_add:real->real->real)
                                         (b:real)
                                        ((real_div:real->real->real)
                                         ((real_pow:real->num->real)
                                          (a:real)
                                         2)
                                        ((real_of_num:num->real)4)))
                                        ((real_neg:real->real)
                                        ((real_mul:real->real->real)
                                         ((sqrt:real->real)
                                         ((real_add:real->real->real)
                                          (b:real)
                                         ((real_div:real->real->real)
                                          ((real_pow:real->num->real)
                                           (a:real)
                                          2)
                                         ((real_of_num:num->real)4))))
                                        ((sqrt:real->real)
                                        ((real_add:real->real->real)
                                         (b:real)
                                        ((real_div:real->real->real)
                                         ((real_pow:real->num->real)
                                          (a:real)
                                         2)
                                        ((real_of_num:num->real)4)))))) =
                                        (real_of_num:num->real)0 [143]
                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [GSYM REAL_POW_2; SQRT_POW_2; REAL_ADD_RINV]),5,4,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,125,128,130,137,140,142;
                                        (real_add:real->real->real)
                                        ((real_add:real->real->real)
                                         (b:real)
                                        ((real_div:real->real->real)
                                         ((real_pow:real->num->real)
                                          (a:real)
                                         2)
                                        ((real_of_num:num->real)4)))
                                        ((real_neg:real->real)
                                        ((real_mul:real->real->real)
                                         ((sqrt:real->real)
                                         ((real_add:real->real->real)
                                          (b:real)
                                         ((real_div:real->real->real)
                                          ((real_pow:real->num->real)
                                           (a:real)
                                          2)
                                         ((real_of_num:num->real)4))))
                                        ((sqrt:real->real)
                                        ((real_add:real->real->real)
                                         (b:real)
                                        ((real_div:real->real->real)
                                         ((real_pow:real->num->real)
                                          (a:real)
                                         2)
                                        ((real_of_num:num->real)4)))))) =
                                        (real_of_num:num->real)0 \/
                                        (e:real^N) =
                                        (vec:num->real^N) 0 [144]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ1_TAC),5,4,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,125,128,130,137,140,142,143;
                                        (real_add:real->real->real)
                                        ((real_add:real->real->real)
                                         (b:real)
                                        ((real_div:real->real->real)
                                         ((real_pow:real->num->real)
                                          (a:real)
                                         2)
                                        ((real_of_num:num->real)4)))
                                        ((real_mul:real->real->real)
                                         ((sqrt:real->real)
                                         ((real_add:real->real->real)
                                          (b:real)
                                         ((real_div:real->real->real)
                                          ((real_pow:real->num->real)
                                           (a:real)
                                          2)
                                         ((real_of_num:num->real)4))))
                                        ((real_neg:real->real)
                                        ((sqrt:real->real)
                                        ((real_add:real->real->real)
                                         (b:real)
                                        ((real_div:real->real->real)
                                         ((real_pow:real->num->real)
                                          (a:real)
                                         2)
                                        ((real_of_num:num->real)4)))))) %
                                        (e:real^N) =
                                        (vec:num->real^N) 0 [145]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [VECTOR_MUL_EQ_0; REAL_MUL_RNEG]),5,4,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,125,128,130,137,140,142,144;
                                        (vector_add:real^N->real^N->real^N)
                                        ((vector_add:real^N->real^N->real^N)
                                         ((real_add:real->real->real)
                                          (b:real)
                                          ((real_div:real->real->real)
                                           ((real_pow:real->num->real)
                                            (a:real)
                                           2)
                                          ((real_of_num:num->real)4)) %
                                          (e:real^N))
                                        ((real_neg:real->real)
                                         ((sqrt:real->real)
                                         ((real_add:real->real->real)
                                          (b:real)
                                         ((real_div:real->real->real)
                                          ((real_pow:real->num->real)
                                           (a:real)
                                          2)
                                         ((real_of_num:num->real)4)))) %
                                         (k:real^N)))
                                        ((vector_add:real^N->real^N->real^N)
                                         ((sqrt:real->real)
                                          ((real_add:real->real->real)
                                           (b:real)
                                          ((real_div:real->real->real)
                                           ((real_pow:real->num->real)
                                            (a:real)
                                           2)
                                          ((real_of_num:num->real)4))) %
                                          (k:real^N))
                                        ((sqrt:real->real)
                                         ((real_add:real->real->real)
                                          (b:real)
                                         ((real_div:real->real->real)
                                          ((real_pow:real->num->real)
                                           (a:real)
                                          2)
                                         ((real_of_num:num->real)4))) %
                                         (real_neg:real->real)
                                         ((sqrt:real->real)
                                         ((real_add:real->real->real)
                                          (b:real)
                                         ((real_div:real->real->real)
                                          ((real_pow:real->num->real)
                                           (a:real)
                                          2)
                                         ((real_of_num:num->real)4)))) %
                                         (e:real^N))) =
                                        (vec:num->real^N) 0 [146]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [VECTOR_ARITH
     (parse_term
        "(x % e + --y % k) + (y % k + w % z % e):real^N = (x + w * z) % e")]),5,4,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,125,128,130,137,140,142,145;
                                        (m:real^N->real^N->real^N)
                                        ((vector_add:real^N->real^N->real^N)
                                         (k:real^N)
                                        ((sqrt:real->real)
                                         ((real_add:real->real->real)
                                          (b:real)
                                         ((real_div:real->real->real)
                                          ((real_pow:real->num->real)
                                           (a:real)
                                          2)
                                         ((real_of_num:num->real)4))) %
                                         (e:real^N)))
                                        ((vector_add:real^N->real^N->real^N)
                                         (k:real^N)
                                        ((real_neg:real->real)
                                         ((sqrt:real->real)
                                         ((real_add:real->real->real)
                                          (b:real)
                                         ((real_div:real->real->real)
                                          ((real_pow:real->num->real)
                                           (a:real)
                                          2)
                                         ((real_of_num:num->real)4)))) %
                                         (e:real^N))) =
                                        (vec:num->real^N) 0 [147]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [VECTOR_ADD_LDISTRIB]),5,4,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,125,128,130,137,140,142,146;
                                        (vector_add:real^N->real^N->real^N)
                                        (k:real^N)
                                        ((sqrt:real->real)
                                         ((real_add:real->real->real)
                                          (b:real)
                                         ((real_div:real->real->real)
                                          ((real_pow:real->num->real)
                                           (a:real)
                                          2)
                                         ((real_of_num:num->real)4))) %
                                         (e:real^N)) =
                                        (vec:num->real^N) 0 \/
                                        (vector_add:real^N->real^N->real^N)
                                        (k:real^N)
                                        ((real_neg:real->real)
                                         ((sqrt:real->real)
                                         ((real_add:real->real->real)
                                          (b:real)
                                         ((real_div:real->real->real)
                                          ((real_pow:real->num->real)
                                           (a:real)
                                          2)
                                         ((real_of_num:num->real)4)))) %
                                         (e:real^N)) =
                                        (vec:num->real^N) 0 [148]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,125,128,130,137,140,142,147;
                                        ?(c:real).
                                            (vector_add:real^N->real^N->real^N)
                                            (k:real^N)
                                            ((c:real) % (e:real^N)) =
                                            (vec:num->real^N) 0 \/
                                            (vector_add:real^N->real^N->real^N)
                                            (k:real^N)
                                            ((real_neg:real->real)
                                             (c:real) %
                                             (e:real^N)) =
                                            (vec:num->real^N) 0 [149]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "sqrt(b + a pow 2 / &4)")),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,125,128,130,137,140,142,148;
                                        ?(c:real).
                                            (vector_add:real^N->real^N->real^N)
                                            (k:real^N)
                                            ((c:real) % (e:real^N)) =
                                            (vec:num->real^N) 0 [150]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (MESON [] (parse_term "(?c:real. P c \\/ P(--c)) ==> ?c. P c"))),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,125,128,130,137,140,142,149;
                                        ?(c:real).
                                            (k:real^N) =
                                            (real_neg:real->real)
                                            (c:real) %
                                            (e:real^N) [151]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [VECTOR_ARITH (parse_term "k:real^N = --c % e <=> k + c % e = vec 0")]),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,125,128,130,137,140,142,150;
                                        !(c:real).
                                            (real_le:real->real->bool)
                                            ((real_of_num:num->real)0)
                                            ((real_add:real->real->real)
                                             (b:real)
                                            ((real_div:real->real->real)
                                             ((real_pow:real->num->real)
                                              (a:real)
                                             2)
                                            ((real_of_num:num->real)4)))
                                            ==> (real_neg:real->real)
                                                (c:real) %
                                                (e:real^N) IN
                                                (C:real^N->bool)
                                            ==> (m:real^N->real^N->real^N)
                                                ((real_neg:real->real)
                                                 (c:real) %
                                                 (e:real^N))
                                                ((real_neg:real->real)
                                                 (c:real) %
                                                 (e:real^N)) =
                                                (real_add:real->real->real)
                                                (b:real)
                                                ((real_div:real->real->real)
                                                 ((real_pow:real->num->real)
                                                  (a:real)
                                                 2)
                                                ((real_of_num:num->real)4)) %
                                                (e:real^N)
                                            ==> (vector_add:real^N->real^N->real^N)
                                                (j:real^N)
                                                ((real_div:real->real->real)
                                                 ((real_neg:real->real)
                                                 (a:real))
                                                 ((real_of_num:num->real)2) %
                                                 (e:real^N)) =
                                                (real_neg:real->real)
                                                (c:real) %
                                                (e:real^N)
                                            ==> (F:bool) [152]
                                        proof
                                          let c be real;
                                          assume (real_le:real->real->bool)
                                                 ((real_of_num:num->real)0)
                                                 ((real_add:real->real->real)
                                                  (b:real)
                                                 ((real_div:real->real->real)
                                                  ((real_pow:real->num->real)
                                                   (a:real)
                                                  2)
                                                 ((real_of_num:num->real)4))) [153];
                                          assume (real_neg:real->real)
                                                 (c:real) %
                                                 (e:real^N) IN
                                                 (C:real^N->bool) [154];
                                          assume (m:real^N->real^N->real^N)
                                                 ((real_neg:real->real)
                                                  (c:real) %
                                                  (e:real^N))
                                                 ((real_neg:real->real)
                                                  (c:real) %
                                                  (e:real^N)) =
                                                 (real_add:real->real->real)
                                                 (b:real)
                                                 ((real_div:real->real->real)
                                                  ((real_pow:real->num->real)
                                                   (a:real)
                                                  2)
                                                 ((real_of_num:num->real)4)) %
                                                 (e:real^N) [155];
                                          assume (vector_add:real^N->real^N->real^N)
                                                 (j:real^N)
                                                 ((real_div:real->real->real)
                                                  ((real_neg:real->real)
                                                  (a:real))
                                                  ((real_of_num:num->real)2) %
                                                  (e:real^N)) =
                                                 (real_neg:real->real)
                                                 (c:real) %
                                                 (e:real^N) [156];
                                          ?(u:real).
                                              (j:real^N) =
                                              (u:real) % (e:real^N) [157]
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [VECTOR_ARITH (parse_term "j + x % e:real^N = y % e ==> j = (y - x) % e")]),5,4,3,10,9,8,7,13,12,19,80,83,85,90,89,95,94,93,101,125,128,156,155,154,153;
                                          ~((j:real^N) IN
                                            (span:(real^N->bool)->real^N->bool)
                                            {(e:real^N)})
                                          ==> (F:bool) [158]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SPAN_SING; IN_ELIM_THM; IN_UNIV]),5,4,3,10,9,8,7,13,12,19,80,83,85,90,89,95,94,93,101,125,128,156,155,154,153,157;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(j IN span{e:real^N})")),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,125,128,156,155,154,153,158;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?c. k:real^N = --c % e")
  (CHOOSE_THEN SUBST_ALL_TAC)),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,125,128,130,137,140,142,151,152;
                                      ~(real_le:real->real->bool)
                                       ((real_of_num:num->real)0)
                                       ((real_add:real->real->real)
                                        (b:real)
                                       ((real_div:real->real->real)
                                        ((real_pow:real->num->real)
                                         (a:real)
                                        2)
                                       ((real_of_num:num->real)4))) [159]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,125,128,130,137,140,141;
                                      (real_pow:real->num->real)
                                      ((sqrt:real->real)
                                      ((real_neg:real->real)
                                      ((real_add:real->real->real)
                                       (b:real)
                                      ((real_div:real->real->real)
                                       ((real_pow:real->num->real)
                                        (a:real)
                                       2)
                                      ((real_of_num:num->real)4)))))
                                      2 =
                                      (real_neg:real->real)
                                      ((real_add:real->real->real)
                                       (b:real)
                                      ((real_div:real->real->real)
                                       ((real_pow:real->num->real)
                                        (a:real)
                                       2)
                                      ((real_of_num:num->real)4))) /\
                                      ~((real_add:real->real->real)
                                        (b:real)
                                        ((real_div:real->real->real)
                                         ((real_pow:real->num->real)
                                          (a:real)
                                         2)
                                        ((real_of_num:num->real)4)) =
                                        (real_of_num:num->real)0) [160]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [SQRT_POW2;
  REAL_ARITH (parse_term "&0 <= --x /\\ ~(x = &0) <=> ~(&0 <= x)")]),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,125,128,130,137,140,159;
                                      (real_mul:real->real->real)
                                      ((real_pow:real->num->real)
                                       ((real_inv:real->real)
                                       ((sqrt:real->real)
                                       ((real_neg:real->real)
                                       ((real_add:real->real->real)
                                        (b:real)
                                       ((real_div:real->real->real)
                                        ((real_pow:real->num->real)
                                         (a:real)
                                        2)
                                       ((real_of_num:num->real)4))))))
                                      2)
                                      ((real_add:real->real->real)
                                       (b:real)
                                      ((real_div:real->real->real)
                                       ((real_pow:real->num->real)
                                        (a:real)
                                       2)
                                      ((real_of_num:num->real)4))) =
                                      (real_neg:real->real)
                                      ((real_of_num:num->real)1) [161]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_FIELD
     (parse_term "x pow 2 = --y /\\ ~(y = &0) ==> inv x pow 2 * y = --(&1)"))),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,125,128,130,137,140,160;
                                      ((%):real->real^N->real^N)
                                      ((real_mul:real->real->real)
                                       ((real_pow:real->num->real)
                                        ((real_inv:real->real)
                                        ((sqrt:real->real)
                                        ((real_neg:real->real)
                                        ((real_add:real->real->real)
                                         (b:real)
                                        ((real_div:real->real->real)
                                         ((real_pow:real->num->real)
                                          (a:real)
                                         2)
                                        ((real_of_num:num->real)4))))))
                                       2)
                                      ((real_add:real->real->real)
                                       (b:real)
                                      ((real_div:real->real->real)
                                       ((real_pow:real->num->real)
                                        (a:real)
                                       2)
                                      ((real_of_num:num->real)4)))) =
                                      ((%):real->real^N->real^N)
                                      ((real_neg:real->real)
                                      ((real_of_num:num->real)1)) [162]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,125,128,130,137,140,161;
                                      (real_mul:real->real->real)
                                      ((real_pow:real->num->real)
                                       ((real_inv:real->real)
                                       ((sqrt:real->real)
                                       ((real_neg:real->real)
                                       ((real_add:real->real->real)
                                        (b:real)
                                       ((real_div:real->real->real)
                                        ((real_pow:real->num->real)
                                         (a:real)
                                        2)
                                       ((real_of_num:num->real)4))))))
                                      2)
                                      ((real_add:real->real->real)
                                       (b:real)
                                      ((real_div:real->real->real)
                                       ((real_pow:real->num->real)
                                        (a:real)
                                       2)
                                      ((real_of_num:num->real)4))) %
                                      (e:real^N) =
                                      (real_neg:real->real)
                                      ((real_of_num:num->real)1) %
                                      (e:real^N) [163]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_THM_TAC),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,125,128,130,137,140,162;
                                      (real_mul:real->real->real)
                                      ((real_pow:real->num->real)
                                       ((real_inv:real->real)
                                       ((sqrt:real->real)
                                       ((real_neg:real->real)
                                       ((real_add:real->real->real)
                                        (b:real)
                                       ((real_div:real->real->real)
                                        ((real_pow:real->num->real)
                                         (a:real)
                                        2)
                                       ((real_of_num:num->real)4))))))
                                      2)
                                      ((real_add:real->real->real)
                                       (b:real)
                                      ((real_div:real->real->real)
                                       ((real_pow:real->num->real)
                                        (a:real)
                                       2)
                                      ((real_of_num:num->real)4))) %
                                      (e:real^N) =
                                      (vector_neg:real^N->real^N)
                                      (e:real^N) [164]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [VECTOR_NEG_MINUS1]),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,125,128,130,137,140,163;
                                      (real_inv:real->real)
                                      ((sqrt:real->real)
                                      ((real_neg:real->real)
                                      ((real_add:real->real->real)
                                       (b:real)
                                      ((real_div:real->real->real)
                                       ((real_pow:real->num->real)
                                        (a:real)
                                       2)
                                      ((real_of_num:num->real)4))))) %
                                      (k:real^N) IN
                                      (C:real^N->bool) /\
                                      (m:real^N->real^N->real^N)
                                      ((real_inv:real->real)
                                       ((sqrt:real->real)
                                       ((real_neg:real->real)
                                       ((real_add:real->real->real)
                                        (b:real)
                                       ((real_div:real->real->real)
                                        ((real_pow:real->num->real)
                                         (a:real)
                                        2)
                                       ((real_of_num:num->real)4))))) %
                                       (k:real^N))
                                      ((real_inv:real->real)
                                       ((sqrt:real->real)
                                       ((real_neg:real->real)
                                       ((real_add:real->real->real)
                                        (b:real)
                                       ((real_div:real->real->real)
                                        ((real_pow:real->num->real)
                                         (a:real)
                                        2)
                                       ((real_of_num:num->real)4))))) %
                                       (k:real^N)) =
                                      (vector_neg:real^N->real^N)
                                      (e:real^N) [165]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [VECTOR_MUL_ASSOC; GSYM REAL_POW_2; REAL_MUL_ASSOC]),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,125,128,130,137,140,164;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "inv(sqrt(--(b + a pow 2 / &4))) % k:real^N")),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,125,128,130,137,140,165;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(k:real^N) IN C") ASSUME_TAC),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,125,128,130,137,138,139;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "(m:real^N->real^N->real^N) k k = (b + a pow 2 / &4) % e")
  ASSUME_TAC),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,125,128,130,135,136;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "k:real^N = j + (--a / &2) % e")),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,125,128,129;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,125,127;
                            !(u:real) (v:real).
                                (m:real^N->real^N->real^N) (j:real^N)
                                (j:real^N) =
                                (vector_add:real^N->real^N->real^N)
                                ((u:real) % (j:real^N))
                                ((v:real) % (e:real^N))
                                ==> (?(i:real^N).
                                         (i:real^N) IN (C:real^N->bool) /\
                                         (m:real^N->real^N->real^N)
                                         (i:real^N)
                                         (i:real^N) =
                                         (vector_neg:real^N->real^N)
                                         (e:real^N)) [166]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "a:real"; parse_term "b:real"]),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,125,126;
                            (m:real^N->real^N->real^N) (j:real^N)
                            (j:real^N) IN
                            (span:(real^N->bool)->real^N->bool)
                            {(j:real^N), (e:real^N)}
                            ==> (?(i:real^N).
                                     (i:real^N) IN (C:real^N->bool) /\
                                     (m:real^N->real^N->real^N)
                                     (i:real^N)
                                     (i:real^N) =
                                     (vector_neg:real^N->real^N)
                                     (e:real^N)) [167]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SPAN_2; IN_ELIM_THM; LEFT_IMP_EXISTS_THM; IN_UNIV]),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,125,166;
                            (m:real^N->real^N->real^N) (j:real^N)
                            (j:real^N) IN
                            (C:real^N->bool)
                            ==> (?(i:real^N).
                                     (i:real^N) IN (C:real^N->bool) /\
                                     (m:real^N->real^N->real^N)
                                     (i:real^N)
                                     (i:real^N) =
                                     (vector_neg:real^N->real^N)
                                     (e:real^N)) [168]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM (fun th -> GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV) [SYM th])),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,125,167;
                            ?(i:real^N).
                                (i:real^N) IN (C:real^N->bool) /\
                                (m:real^N->real^N->real^N) (i:real^N)
                                (i:real^N) =
                                (vector_neg:real^N->real^N) (e:real^N) [169]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(m:real^N->real^N->real^N) j j IN C") MP_TAC),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,125,110,168;
                            !(i:real^N).
                                (m:real^N->real^N->real^N) (i:real^N)
                                (i:real^N) =
                                (vector_neg:real^N->real^N) (e:real^N)
                                ==> (i:real^N) IN (C:real^N->bool)
                                ==> (dimindex:(N->bool)->num) (:N) IN
                                    {2, 4} [170]
                            proof
                              let i be real^N;
                              assume (m:real^N->real^N->real^N)
                                     (i:real^N)
                                     (i:real^N) =
                                     (vector_neg:real^N->real^N)
                                     (e:real^N) [171];
                              assume (i:real^N) IN (C:real^N->bool) [172];
                              !(c:real).
                                  (i:real^N) = (c:real) % (e:real^N)
                                  ==> (F:bool) [173]
                              proof
                                let c be real;
                                assume (i:real^N) =
                                       (c:real) % (e:real^N) [174];
                                (real_le:real->real->bool)
                                ((real_of_num:num->real)0)
                                ((real_pow:real->num->real) (c:real) 2) [175]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [REAL_LE_POW_2]),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,125,172,174;
                                ~((real_add:real->real->real)
                                  ((real_pow:real->num->real) (c:real)
                                  2)
                                  ((real_of_num:num->real)1) =
                                  (real_of_num:num->real)0) [176]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "&0 <= x ==> ~(x + &1 = &0)"))),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,125,172,174,175;
                                ~((real_add:real->real->real)
                                  ((real_pow:real->num->real) (c:real)
                                  2)
                                  ((real_of_num:num->real)1) %
                                  (e:real^N) =
                                  (vec:num->real^N) 0) [177]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [VECTOR_MUL_EQ_0]),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,125,172,174,176;
                                (m:real^N->real^N->real^N) (i:real^N)
                                (i:real^N) =
                                (vector_neg:real^N->real^N) (e:real^N)
                                ==> (F:bool) [178]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [VECTOR_ARITH
     (parse_term "c % c % e:real^N = --e <=> (c pow 2 + &1) % e = vec 0")]),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,125,172,174,177;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "(m:real^N->real^N->real^N) i i = --e")),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,125,172,171,174,178;
                              ~(?(u:real).
                                    (i:real^N) = (u:real) % (e:real^N)) [179]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "c:real"))),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,125,172,171,173;
                              ~((i:real^N) IN
                                (span:(real^N->bool)->real^N->bool)
                                {(e:real^N)}) [180]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SPAN_SING; IN_ELIM_THM; IN_UNIV]),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,125,172,171,179;
                              ~((i:real^N) IN
                                (span:(real^N->bool)->real^N->bool)
                                {(e:real^N)})
                              ==> (dimindex:(N->bool)->num) (:N) IN
                                  {2, 4} [181]
                              proof
                                assume ~((i:real^N) IN
                                         (span:(real^N->bool)->real^N->bool)
                                         {(e:real^N)}) [182];
                                ~((i:real^N) = (vec:num->real^N) 0) [183]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SPAN_0]),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,125,172,171,182;
                                ~((i:real^N) = (vec:num->real^N) 0)
                                ==> (dimindex:(N->bool)->num) (:N) IN
                                    {2, 4} [184]
                                proof
                                  assume ~((i:real^N) =
                                           (vec:num->real^N) 0) [185];
                                  (i:real^N) IN
                                  (span:(real^N->bool)->real^N->bool)
                                  {(j:real^N), (e:real^N)} /\
                                  ~((i:real^N) IN
                                    (span:(real^N->bool)->real^N->bool)
                                    {(e:real^N)}) [186]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,125,172,171,182,185;
                                  (j:real^N) IN
                                  (span:(real^N->bool)->real^N->bool)
                                  {(i:real^N), (e:real^N)} [187]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC IN_SPAN_INSERT),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,125,172,171,182,185,186;
                                  (j:real^N) IN
                                  (span:(real^N->bool)->real^N->bool)
                                  {(i:real^N), (e:real^N)} /\
                                  (i:real^N) IN
                                  (span:(real^N->bool)->real^N->bool)
                                  {(j:real^N), (e:real^N)} [188]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,125,172,171,182,185,187;
                                  ((j:real^N) IN
                                   (span:(real^N->bool)->real^N->bool)
                                   {(i:real^N), (e:real^N)} /\
                                   (e:real^N) IN
                                   (span:(real^N->bool)->real^N->bool)
                                   {(i:real^N), (e:real^N)}) /\
                                  (i:real^N) IN
                                  (span:(real^N->bool)->real^N->bool)
                                  {(j:real^N), (e:real^N)} /\
                                  (e:real^N) IN
                                  (span:(real^N->bool)->real^N->bool)
                                  {(j:real^N), (e:real^N)} [189]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [SPAN_SUPERSET; IN_INSERT]),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,125,172,171,182,185,188;
                                  (span:(real^N->bool)->real^N->bool)
                                  {(j:real^N), (e:real^N)} =
                                  (span:(real^N->bool)->real^N->bool)
                                  {(i:real^N), (e:real^N)} [190]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SPAN_EQ; SUBSET; FORALL_IN_INSERT; NOT_IN_EMPTY]),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,125,172,171,182,185,189;
                                  ~((i:real^N) = (vec:num->real^N) 0)
                                  ==> ~((i:real^N) IN
                                        (span:(real^N->bool)->real^N->bool)
                                        {(e:real^N)})
                                  ==> (m:real^N->real^N->real^N)
                                      (i:real^N)
                                      (i:real^N) =
                                      (vector_neg:real^N->real^N)
                                      (e:real^N)
                                  ==> (i:real^N) IN (C:real^N->bool)
                                  ==> (!(x:real^N) (y:real^N).
                                           (x:real^N) IN
                                           (C:real^N->bool) /\
                                           (y:real^N) IN
                                           (C:real^N->bool)
                                           ==> (m:real^N->real^N->real^N)
                                               (x:real^N)
                                               (y:real^N) IN
                                               (C:real^N->bool))
                                  ==> (dim:(real^N->bool)->num)
                                      (C:real^N->bool) =
                                      2
                                  ==> (!(c:real) (x:real^N).
                                           (x:real^N) IN
                                           (C:real^N->bool)
                                           ==> (c:real) % (x:real^N) IN
                                               (C:real^N->bool))
                                  ==> (!(x:real^N) (y:real^N).
                                           (x:real^N) IN
                                           (C:real^N->bool) /\
                                           (y:real^N) IN
                                           (C:real^N->bool)
                                           ==> (vector_add:real^N->real^N->real^N)
                                               (x:real^N)
                                               (y:real^N) IN
                                               (C:real^N->bool))
                                  ==> (vec:num->real^N) 0 IN
                                      (C:real^N->bool)
                                  ==> (j:real^N) IN (C:real^N->bool)
                                  ==> (e:real^N) IN (C:real^N->bool)
                                  ==> (span:(real^N->bool)->real^N->bool)
                                      {(i:real^N), (e:real^N)} =
                                      (C:real^N->bool)
                                  ==> (dimindex:(N->bool)->num) (:N) IN
                                      {2, 4} [191]
                                  proof
                                    assume ~((i:real^N) =
                                             (vec:num->real^N) 0) [192];
                                    assume ~((i:real^N) IN
                                             (span:(real^N->bool)->real^N->bool)
                                             {(e:real^N)}) [193];
                                    assume (m:real^N->real^N->real^N)
                                           (i:real^N)
                                           (i:real^N) =
                                           (vector_neg:real^N->real^N)
                                           (e:real^N) [194];
                                    assume (i:real^N) IN
                                           (C:real^N->bool) [195];
                                    assume !(x:real^N) (y:real^N).
                                               (x:real^N) IN
                                               (C:real^N->bool) /\
                                               (y:real^N) IN
                                               (C:real^N->bool)
                                               ==> (m:real^N->real^N->real^N)
                                                   (x:real^N)
                                                   (y:real^N) IN
                                                   (C:real^N->bool) [196];
                                    assume (dim:(real^N->bool)->num)
                                           (C:real^N->bool) =
                                           2 [197];
                                    assume !(c:real) (x:real^N).
                                               (x:real^N) IN
                                               (C:real^N->bool)
                                               ==> (c:real) %
                                                   (x:real^N) IN
                                                   (C:real^N->bool) [198];
                                    assume !(x:real^N) (y:real^N).
                                               (x:real^N) IN
                                               (C:real^N->bool) /\
                                               (y:real^N) IN
                                               (C:real^N->bool)
                                               ==> (vector_add:real^N->real^N->real^N)
                                                   (x:real^N)
                                                   (y:real^N) IN
                                                   (C:real^N->bool) [199];
                                    assume (vec:num->real^N) 0 IN
                                           (C:real^N->bool) [200];
                                    assume (j:real^N) IN
                                           (C:real^N->bool) [201];
                                    assume (e:real^N) IN
                                           (C:real^N->bool) [202];
                                    assume (span:(real^N->bool)->real^N->bool)
                                           {(i:real^N), (e:real^N)} =
                                           (C:real^N->bool) [203];
                                    (!(x:real^N) (y:real^N).
                                         (m:real^N->real^N->real^N)
                                         (i:real^N)
                                         (x:real^N) =
                                         (m:real^N->real^N->real^N)
                                         (x:real^N)
                                         (i:real^N) /\
                                         (m:real^N->real^N->real^N)
                                         (i:real^N)
                                         (y:real^N) =
                                         (m:real^N->real^N->real^N)
                                         (y:real^N)
                                         (i:real^N)
                                         ==> (vector_add:real^N->real^N->real^N)
                                             ((m:real^N->real^N->real^N)
                                              (i:real^N)
                                             (x:real^N))
                                             ((m:real^N->real^N->real^N)
                                              (i:real^N)
                                             (y:real^N)) =
                                             (vector_add:real^N->real^N->real^N)
                                             ((m:real^N->real^N->real^N)
                                              (x:real^N)
                                             (i:real^N))
                                             ((m:real^N->real^N->real^N)
                                              (y:real^N)
                                             (i:real^N))) /\
                                    (!(c:real) (x:real^N).
                                         (m:real^N->real^N->real^N)
                                         (i:real^N)
                                         (x:real^N) =
                                         (m:real^N->real^N->real^N)
                                         (x:real^N)
                                         (i:real^N)
                                         ==> (c:real) %
                                             (m:real^N->real^N->real^N)
                                             (i:real^N)
                                             (x:real^N) =
                                             (c:real) %
                                             (m:real^N->real^N->real^N)
                                             (x:real^N)
                                             (i:real^N)) [204]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC []),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192;
                                    {(i:real^N), (e:real^N)} SUBSET
                                    {(x:real^N) | (m:real^N->real^N->real^N)
                                                  (i:real^N)
                                                  (x:real^N) =
                                                  (m:real^N->real^N->real^N)
                                                  (x:real^N)
                                                  (i:real^N)} /\
                                    (subspace:(real^N->bool)->bool)
                                    {(x:real^N) | (m:real^N->real^N->real^N)
                                                  (i:real^N)
                                                  (x:real^N) =
                                                  (m:real^N->real^N->real^N)
                                                  (x:real^N)
                                                  (i:real^N)} [205]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [INSERT_SUBSET; EMPTY_SUBSET; subspace; IN_ELIM_THM]),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,204;
                                    (span:(real^N->bool)->real^N->bool)
                                    {(i:real^N), (e:real^N)} SUBSET
                                    {(x:real^N) | (m:real^N->real^N->real^N)
                                                  (i:real^N)
                                                  (x:real^N) =
                                                  (m:real^N->real^N->real^N)
                                                  (x:real^N)
                                                  (i:real^N)} [206]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SPAN_SUBSET_SUBSPACE),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,205;
                                    (C:real^N->bool) SUBSET
                                    {(x:real^N) | (m:real^N->real^N->real^N)
                                                  (i:real^N)
                                                  (x:real^N) =
                                                  (m:real^N->real^N->real^N)
                                                  (x:real^N)
                                                  (i:real^N)} [207]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "C"),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,206;
                                    !(k:real^N).
                                        (k:real^N) IN
                                        {(x:real^N) | (m:real^N->real^N->real^N)
                                                      (i:real^N)
                                                      (x:real^N) =
                                                      (m:real^N->real^N->real^N)
                                                      (x:real^N)
                                                      (i:real^N)} /\
                                        ~((k:real^N) IN
                                          (C:real^N->bool))
                                        ==> (F:bool) [208]
                                    proof
                                      let k be real^N;
                                      ~((k:real^N) IN
                                        (span:(real^N->bool)->real^N->bool)
                                        {(i:real^N), (e:real^N)})
                                      ==> (m:real^N->real^N->real^N)
                                          (i:real^N)
                                          (k:real^N) =
                                          (m:real^N->real^N->real^N)
                                          (k:real^N)
                                          (i:real^N)
                                      ==> (F:bool) [209]
                                      proof
                                        assume ~((k:real^N) IN
                                                 (span:(real^N->bool)->real^N->bool)
                                                 {(i:real^N),
                                                  (e:real^N)}) [210];
                                        assume (m:real^N->real^N->real^N)
                                               (i:real^N)
                                               (k:real^N) =
                                               (m:real^N->real^N->real^N)
                                               (k:real^N)
                                               (i:real^N) [211];
                                        ((m:real^N->real^N->real^N)
                                         (k:real^N)
                                         (i:real^N) =
                                         (m:real^N->real^N->real^N)
                                         (i:real^N)
                                         (k:real^N) /\
                                         (m:real^N->real^N->real^N)
                                         (k:real^N)
                                         (e:real^N) =
                                         (m:real^N->real^N->real^N)
                                         (e:real^N)
                                         (k:real^N)) /\
                                        ((m:real^N->real^N->real^N)
                                         (i:real^N)
                                         (k:real^N) =
                                         (m:real^N->real^N->real^N)
                                         (k:real^N)
                                         (i:real^N) /\
                                         (m:real^N->real^N->real^N)
                                         (i:real^N)
                                         (e:real^N) =
                                         (m:real^N->real^N->real^N)
                                         (e:real^N)
                                         (i:real^N)) /\
                                        (m:real^N->real^N->real^N)
                                        (e:real^N)
                                        (k:real^N) =
                                        (m:real^N->real^N->real^N)
                                        (k:real^N)
                                        (e:real^N) /\
                                        (m:real^N->real^N->real^N)
                                        (e:real^N)
                                        (i:real^N) =
                                        (m:real^N->real^N->real^N)
                                        (i:real^N)
                                        (e:real^N) [212]
                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,10,9,8,7,13,12,19,83,203,202,200,199,198,197,196,195,194,193,192,211,210;
                                        !(x:real^N).
                                            (x:real^N) IN
                                            {(k:real^N), (i:real^N),
                                             (e:real^N)}
                                            ==> (!(y:real^N).
                                                     (y:real^N) IN
                                                     {(k:real^N),
                                                      (i:real^N),
                                                      (e:real^N)}
                                                     ==> (m:real^N->real^N->real^N)
                                                         (x:real^N)
                                                         (y:real^N) =
                                                         (m:real^N->real^N->real^N)
                                                         (y:real^N)
                                                         (x:real^N)) [213]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_IN_INSERT; NOT_IN_EMPTY]),5,4,3,10,9,8,7,13,12,19,83,203,202,200,199,198,197,196,195,194,193,192,211,210,212;
                                        !(x:real^N) (y:real^N).
                                            (x:real^N) IN
                                            {(k:real^N), (i:real^N),
                                             (e:real^N)} /\
                                            (y:real^N) IN
                                            {(k:real^N), (i:real^N),
                                             (e:real^N)}
                                            ==> (m:real^N->real^N->real^N)
                                                (x:real^N)
                                                (y:real^N) =
                                                (m:real^N->real^N->real^N)
                                                (y:real^N)
                                                (x:real^N) [214]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM]),5,4,3,10,9,8,7,13,12,19,83,203,202,200,199,198,197,196,195,194,193,192,211,210,213;
                                        ~((!(x:real^N) (y:real^N).
                                               (x:real^N) IN
                                               {(k:real^N), (i:real^N),
                                                (e:real^N)} /\
                                               (y:real^N) IN
                                               {(k:real^N), (i:real^N),
                                                (e:real^N)}
                                               ==> (m:real^N->real^N->real^N)
                                                   (x:real^N)
                                                   (y:real^N) =
                                                   (m:real^N->real^N->real^N)
                                                   (y:real^N)
                                                   (x:real^N))
                                          ==> ((0 + 1) + 1) + 1 <= 2) [215]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC NUM_REDUCE_CONV),5,4,3,10,9,8,7,13,12,19,83,203,202,200,199,198,197,196,195,194,193,192,211,210,214;
                                        ~((!(x:real^N) (y:real^N).
                                               (x:real^N) IN
                                               {(k:real^N), (i:real^N),
                                                (e:real^N)} /\
                                               (y:real^N) IN
                                               {(k:real^N), (i:real^N),
                                                (e:real^N)}
                                               ==> (m:real^N->real^N->real^N)
                                                   (x:real^N)
                                                   (y:real^N) =
                                                   (m:real^N->real^N->real^N)
                                                   (y:real^N)
                                                   (x:real^N))
                                          ==> ((if (e:real^N) IN
                                                   (span:(real^N->bool)->real^N->bool)
                                                   {}
                                                then (dim:(real^N->bool)->num)
                                                     {}
                                                else (dim:(real^N->bool)->num)
                                                     {} +
                                                     1) +
                                               1) +
                                              1 <=
                                              2) [216]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [SPAN_EMPTY; IN_SING; DIM_EMPTY]),5,4,3,10,9,8,7,13,12,19,83,203,202,200,199,198,197,196,195,194,193,192,211,210,215;
                                        ~((!(x:real^N) (y:real^N).
                                               (x:real^N) IN
                                               {(k:real^N), (i:real^N),
                                                (e:real^N)} /\
                                               (y:real^N) IN
                                               {(k:real^N), (i:real^N),
                                                (e:real^N)}
                                               ==> (m:real^N->real^N->real^N)
                                                   (x:real^N)
                                                   (y:real^N) =
                                                   (m:real^N->real^N->real^N)
                                                   (y:real^N)
                                                   (x:real^N))
                                          ==> (if (k:real^N) IN
                                                  (span:(real^N->bool)->real^N->bool)
                                                  {(i:real^N),
                                                   (e:real^N)}
                                               then if (i:real^N) IN
                                                       (span:(real^N->bool)->real^N->bool)
                                                       {(e:real^N)}
                                                    then if (e:real^N) IN
                                                            (span:(real^N->bool)->real^N->bool)
                                                            {}
                                                         then (dim:(real^N->bool)->num)
                                                              {}
                                                         else (dim:(real^N->bool)->num)
                                                              {} +
                                                              1
                                                    else (if (e:real^N) IN
                                                             (span:(real^N->bool)->real^N->bool)
                                                             {}
                                                          then 
                                                         (dim:(real^N->bool)->num)
                                                         {}
                                                          else 
                                                         (dim:(real^N->bool)->num)
                                                         {} +
                                                         1) +
                                                         1
                                               else (if (i:real^N) IN
                                                        (span:(real^N->bool)->real^N->bool)
                                                        {(e:real^N)}
                                                     then if (e:real^N) IN
                                                             (span:(real^N->bool)->real^N->bool)
                                                             {}
                                                          then 
                                                         (dim:(real^N->bool)->num)
                                                         {}
                                                          else 
                                                         (dim:(real^N->bool)->num)
                                                         {} +
                                                         1
                                                     else (if (e:real^N) IN
                                                              (span:(real^N->bool)->real^N->bool)
                                                              {}
                                                           then 
                                                          (dim:(real^N->bool)->num)
                                                          {}
                                                           else 
                                                          (dim:(real^N->bool)->num)
                                                          {} +
                                                          1) +
                                                          1) +
                                                    1) <=
                                              2) [217]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,10,9,8,7,13,12,19,83,203,202,200,199,198,197,196,195,194,193,192,211,210,216;
                                        ((!(x:real^N) (y:real^N).
                                              (x:real^N) IN
                                              {(k:real^N), (i:real^N),
                                               (e:real^N)} /\
                                              (y:real^N) IN
                                              {(k:real^N), (i:real^N),
                                               (e:real^N)}
                                              ==> (m:real^N->real^N->real^N)
                                                  (x:real^N)
                                                  (y:real^N) =
                                                  (m:real^N->real^N->real^N)
                                                  (y:real^N)
                                                  (x:real^N))
                                         ==> (dim:(real^N->bool)->num)
                                             {(k:real^N), (i:real^N),
                                              (e:real^N)} <=
                                             2)
                                        ==> (F:bool) [218]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [DIM_INSERT]),5,4,3,10,9,8,7,13,12,19,83,203,202,200,199,198,197,196,195,194,193,192,211,210,217;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REMOVE_THEN "*" ((o) MP_TAC (SPEC (parse_term "{k:real^N,i,e}")))),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,211,210,218;
                                      ~((m:real^N->real^N->real^N)
                                        (i:real^N)
                                        (k:real^N) =
                                        (m:real^N->real^N->real^N)
                                        (k:real^N)
                                        (i:real^N) /\
                                        ~((k:real^N) IN
                                          (span:(real^N->bool)->real^N->bool)
                                          {(i:real^N), (e:real^N)})) [219]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,209;
                                      (k:real^N) IN
                                      {(x:real^N) | (m:real^N->real^N->real^N)
                                                    (i:real^N)
                                                    (x:real^N) =
                                                    (m:real^N->real^N->real^N)
                                                    (x:real^N)
                                                    (i:real^N)} /\
                                      ~((k:real^N) IN
                                        (span:(real^N->bool)->real^N->bool)
                                        {(i:real^N), (e:real^N)})
                                      ==> (F:bool) [220]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,219;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "C"),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,220;
                                    !(a:real^N).
                                        (a:real^N) IN
                                        {(x:real^N) | (m:real^N->real^N->real^N)
                                                      (i:real^N)
                                                      (x:real^N) =
                                                      (m:real^N->real^N->real^N)
                                                      (x:real^N)
                                                      (i:real^N)} /\
                                        ~((a:real^N) IN
                                          (C:real^N->bool))
                                        ==> (F:bool) [221]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "k:real^N")),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,208;
                                    (C:real^N->bool) SUBSET
                                    {(x:real^N) | (m:real^N->real^N->real^N)
                                                  (i:real^N)
                                                  (x:real^N) =
                                                  (m:real^N->real^N->real^N)
                                                  (x:real^N)
                                                  (i:real^N)} /\
                                    (!(a:real^N).
                                         (a:real^N) IN
                                         {(x:real^N) | (m:real^N->real^N->real^N)
                                                       (i:real^N)
                                                       (x:real^N) =
                                                       (m:real^N->real^N->real^N)
                                                       (x:real^N)
                                                       (i:real^N)} /\
                                         ~((a:real^N) IN
                                           (C:real^N->bool))
                                         ==> (F:bool)) [222]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,207,221;
                                    {(x:real^N) | (m:real^N->real^N->real^N)
                                                  (i:real^N)
                                                  (x:real^N) =
                                                  (m:real^N->real^N->real^N)
                                                  (x:real^N)
                                                  (i:real^N)} =
                                    (C:real^N->bool) [223]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (SET_RULE
     (parse_term "t SUBSET s /\\ (!a. a IN s /\\ ~(a IN t) ==> F) ==> s = t"))),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,222;
                                    {(x:real^N) | (m:real^N->real^N->real^N)
                                                  (i:real^N)
                                                  (x:real^N) =
                                                  (m:real^N->real^N->real^N)
                                                  (x:real^N)
                                                  (i:real^N)} =
                                    (C:real^N->bool)
                                    ==> (dimindex:(N->bool)->num) (:N) IN
                                        {2, 4} [224]
                                    proof
                                      assume {(x:real^N) | (m:real^N->real^N->real^N)
                                                           (i:real^N)
                                                           (x:real^N) =
                                                           (m:real^N->real^N->real^N)
                                                           (x:real^N)
                                                           (i:real^N)} =
                                             (C:real^N->bool) [225];
                                      !(D:real^N->bool).
                                          {(x:real^N) | (vector_neg:real^N->real^N)
                                                        ((m:real^N->real^N->real^N)
                                                         (i:real^N)
                                                        (x:real^N)) =
                                                        (m:real^N->real^N->real^N)
                                                        (x:real^N)
                                                        (i:real^N)} =
                                          (D:real^N->bool)
                                          ==> (dimindex:(N->bool)->num)
                                              (:N) IN
                                              {2, 4} [226]
                                      proof
                                        let D be real^N->bool;
                                        assume {(x:real^N) | (vector_neg:real^N->real^N)
                                                             ((m:real^N->real^N->real^N)
                                                              (i:real^N)
                                                             (x:real^N)) =
                                                             (m:real^N->real^N->real^N)
                                                             (x:real^N)
                                                             (i:real^N)} =
                                               (D:real^N->bool) [227];
                                        (vec:num->real^N) 0 =
                                        (vector_neg:real^N->real^N)
                                        ((vec:num->real^N) 0) /\
                                        (!(x:real^N) (y:real^N).
                                             (m:real^N->real^N->real^N)
                                             (i:real^N)
                                             (x:real^N) =
                                             (vector_neg:real^N->real^N)
                                             ((m:real^N->real^N->real^N)
                                              (x:real^N)
                                             (i:real^N)) /\
                                             (m:real^N->real^N->real^N)
                                             (i:real^N)
                                             (y:real^N) =
                                             (vector_neg:real^N->real^N)
                                             ((m:real^N->real^N->real^N)
                                              (y:real^N)
                                             (i:real^N))
                                             ==> (vector_add:real^N->real^N->real^N)
                                                 ((vector_neg:real^N->real^N)
                                                 ((m:real^N->real^N->real^N)
                                                  (x:real^N)
                                                 (i:real^N)))
                                                 ((vector_neg:real^N->real^N)
                                                 ((m:real^N->real^N->real^N)
                                                  (y:real^N)
                                                 (i:real^N))) =
                                                 (vector_neg:real^N->real^N)
                                                 ((vector_add:real^N->real^N->real^N)
                                                  ((m:real^N->real^N->real^N)
                                                   (x:real^N)
                                                  (i:real^N))
                                                 ((m:real^N->real^N->real^N)
                                                  (y:real^N)
                                                 (i:real^N)))) /\
                                        (!(c:real) (x:real^N).
                                             (m:real^N->real^N->real^N)
                                             (i:real^N)
                                             (x:real^N) =
                                             (vector_neg:real^N->real^N)
                                             ((m:real^N->real^N->real^N)
                                              (x:real^N)
                                             (i:real^N))
                                             ==> (c:real) %
                                                 (vector_neg:real^N->real^N)
                                                 ((m:real^N->real^N->real^N)
                                                  (x:real^N)
                                                 (i:real^N)) =
                                                 (vector_neg:real^N->real^N)
                                                 ((c:real) %
                                                  (m:real^N->real^N->real^N)
                                                  (x:real^N)
                                                  (i:real^N))) [228]
                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (CONV_TAC VECTOR_ARITH),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227;
                                        ((!(x:real^N) (y:real^N).
                                              (m:real^N->real^N->real^N)
                                              (i:real^N)
                                              (x:real^N) =
                                              (m:real^N->real^N->real^N)
                                              (x:real^N)
                                              (i:real^N) /\
                                              (m:real^N->real^N->real^N)
                                              (i:real^N)
                                              (y:real^N) =
                                              (m:real^N->real^N->real^N)
                                              (y:real^N)
                                              (i:real^N)
                                              ==> (vector_add:real^N->real^N->real^N)
                                                  ((m:real^N->real^N->real^N)
                                                   (i:real^N)
                                                  (x:real^N))
                                                  ((m:real^N->real^N->real^N)
                                                   (i:real^N)
                                                  (y:real^N)) =
                                                  (vector_add:real^N->real^N->real^N)
                                                  ((m:real^N->real^N->real^N)
                                                   (x:real^N)
                                                  (i:real^N))
                                                  ((m:real^N->real^N->real^N)
                                                   (y:real^N)
                                                  (i:real^N))) /\
                                         (!(c:real) (x:real^N).
                                              (m:real^N->real^N->real^N)
                                              (i:real^N)
                                              (x:real^N) =
                                              (m:real^N->real^N->real^N)
                                              (x:real^N)
                                              (i:real^N)
                                              ==> (c:real) %
                                                  (m:real^N->real^N->real^N)
                                                  (i:real^N)
                                                  (x:real^N) =
                                                  (c:real) %
                                                  (m:real^N->real^N->real^N)
                                                  (x:real^N)
                                                  (i:real^N))) /\
                                        (vec:num->real^N) 0 =
                                        (vector_neg:real^N->real^N)
                                        ((vec:num->real^N) 0) /\
                                        (!(x:real^N) (y:real^N).
                                             (m:real^N->real^N->real^N)
                                             (i:real^N)
                                             (x:real^N) =
                                             (vector_neg:real^N->real^N)
                                             ((m:real^N->real^N->real^N)
                                              (x:real^N)
                                             (i:real^N)) /\
                                             (m:real^N->real^N->real^N)
                                             (i:real^N)
                                             (y:real^N) =
                                             (vector_neg:real^N->real^N)
                                             ((m:real^N->real^N->real^N)
                                              (y:real^N)
                                             (i:real^N))
                                             ==> (vector_add:real^N->real^N->real^N)
                                                 ((m:real^N->real^N->real^N)
                                                  (i:real^N)
                                                 (x:real^N))
                                                 ((m:real^N->real^N->real^N)
                                                  (i:real^N)
                                                 (y:real^N)) =
                                                 (vector_neg:real^N->real^N)
                                                 ((vector_add:real^N->real^N->real^N)
                                                  ((m:real^N->real^N->real^N)
                                                   (x:real^N)
                                                  (i:real^N))
                                                 ((m:real^N->real^N->real^N)
                                                  (y:real^N)
                                                 (i:real^N)))) /\
                                        (!(c:real) (x:real^N).
                                             (m:real^N->real^N->real^N)
                                             (i:real^N)
                                             (x:real^N) =
                                             (vector_neg:real^N->real^N)
                                             ((m:real^N->real^N->real^N)
                                              (x:real^N)
                                             (i:real^N))
                                             ==> (c:real) %
                                                 (m:real^N->real^N->real^N)
                                                 (i:real^N)
                                                 (x:real^N) =
                                                 (vector_neg:real^N->real^N)
                                                 ((c:real) %
                                                  (m:real^N->real^N->real^N)
                                                  (x:real^N)
                                                  (i:real^N))) [229]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC []),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,228;
                                        ((!(x:real^N) (y:real^N).
                                              (m:real^N->real^N->real^N)
                                              (i:real^N)
                                              (x:real^N) =
                                              (m:real^N->real^N->real^N)
                                              (x:real^N)
                                              (i:real^N) /\
                                              (m:real^N->real^N->real^N)
                                              (i:real^N)
                                              (y:real^N) =
                                              (m:real^N->real^N->real^N)
                                              (y:real^N)
                                              (i:real^N)
                                              ==> (vector_add:real^N->real^N->real^N)
                                                  ((m:real^N->real^N->real^N)
                                                   (i:real^N)
                                                  (x:real^N))
                                                  ((m:real^N->real^N->real^N)
                                                   (i:real^N)
                                                  (y:real^N)) =
                                                  (vector_add:real^N->real^N->real^N)
                                                  ((m:real^N->real^N->real^N)
                                                   (x:real^N)
                                                  (i:real^N))
                                                  ((m:real^N->real^N->real^N)
                                                   (y:real^N)
                                                  (i:real^N))) /\
                                         (!(c:real) (x:real^N).
                                              (m:real^N->real^N->real^N)
                                              (i:real^N)
                                              (x:real^N) =
                                              (m:real^N->real^N->real^N)
                                              (x:real^N)
                                              (i:real^N)
                                              ==> (c:real) %
                                                  (m:real^N->real^N->real^N)
                                                  (i:real^N)
                                                  (x:real^N) =
                                                  (c:real) %
                                                  (m:real^N->real^N->real^N)
                                                  (x:real^N)
                                                  (i:real^N))) /\
                                        (vector_neg:real^N->real^N)
                                        ((vec:num->real^N) 0) =
                                        (vec:num->real^N) 0 /\
                                        (!(x:real^N) (y:real^N).
                                             (vector_neg:real^N->real^N)
                                             ((m:real^N->real^N->real^N)
                                              (i:real^N)
                                             (x:real^N)) =
                                             (m:real^N->real^N->real^N)
                                             (x:real^N)
                                             (i:real^N) /\
                                             (vector_neg:real^N->real^N)
                                             ((m:real^N->real^N->real^N)
                                              (i:real^N)
                                             (y:real^N)) =
                                             (m:real^N->real^N->real^N)
                                             (y:real^N)
                                             (i:real^N)
                                             ==> (vector_neg:real^N->real^N)
                                                 ((vector_add:real^N->real^N->real^N)
                                                  ((m:real^N->real^N->real^N)
                                                   (i:real^N)
                                                  (x:real^N))
                                                 ((m:real^N->real^N->real^N)
                                                  (i:real^N)
                                                 (y:real^N))) =
                                                 (vector_add:real^N->real^N->real^N)
                                                 ((m:real^N->real^N->real^N)
                                                  (x:real^N)
                                                 (i:real^N))
                                                 ((m:real^N->real^N->real^N)
                                                  (y:real^N)
                                                 (i:real^N))) /\
                                        (!(c:real) (x:real^N).
                                             (vector_neg:real^N->real^N)
                                             ((m:real^N->real^N->real^N)
                                              (i:real^N)
                                             (x:real^N)) =
                                             (m:real^N->real^N->real^N)
                                             (x:real^N)
                                             (i:real^N)
                                             ==> (vector_neg:real^N->real^N)
                                                 ((c:real) %
                                                  (m:real^N->real^N->real^N)
                                                  (i:real^N)
                                                  (x:real^N)) =
                                                 (c:real) %
                                                 (m:real^N->real^N->real^N)
                                                 (x:real^N)
                                                 (i:real^N)) [230]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [VECTOR_ARITH (parse_term "--x:real^N = y <=> x = --y")]),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,229;
                                        ((m:real^N->real^N->real^N)
                                         (i:real^N)
                                         ((vec:num->real^N) 0) =
                                         (m:real^N->real^N->real^N)
                                         ((vec:num->real^N) 0)
                                         (i:real^N) /\
                                         (!(x:real^N) (y:real^N).
                                              (m:real^N->real^N->real^N)
                                              (i:real^N)
                                              (x:real^N) =
                                              (m:real^N->real^N->real^N)
                                              (x:real^N)
                                              (i:real^N) /\
                                              (m:real^N->real^N->real^N)
                                              (i:real^N)
                                              (y:real^N) =
                                              (m:real^N->real^N->real^N)
                                              (y:real^N)
                                              (i:real^N)
                                              ==> (m:real^N->real^N->real^N)
                                                  (i:real^N)
                                                  ((vector_add:real^N->real^N->real^N)
                                                   (x:real^N)
                                                  (y:real^N)) =
                                                  (m:real^N->real^N->real^N)
                                                  ((vector_add:real^N->real^N->real^N)
                                                   (x:real^N)
                                                  (y:real^N))
                                                  (i:real^N)) /\
                                         (!(c:real) (x:real^N).
                                              (m:real^N->real^N->real^N)
                                              (i:real^N)
                                              (x:real^N) =
                                              (m:real^N->real^N->real^N)
                                              (x:real^N)
                                              (i:real^N)
                                              ==> (m:real^N->real^N->real^N)
                                                  (i:real^N)
                                                  ((c:real) %
                                                   (x:real^N)) =
                                                  (m:real^N->real^N->real^N)
                                                  ((c:real) %
                                                   (x:real^N))
                                                  (i:real^N))) /\
                                        (vector_neg:real^N->real^N)
                                        ((m:real^N->real^N->real^N)
                                         (i:real^N)
                                        ((vec:num->real^N) 0)) =
                                        (m:real^N->real^N->real^N)
                                        ((vec:num->real^N) 0)
                                        (i:real^N) /\
                                        (!(x:real^N) (y:real^N).
                                             (vector_neg:real^N->real^N)
                                             ((m:real^N->real^N->real^N)
                                              (i:real^N)
                                             (x:real^N)) =
                                             (m:real^N->real^N->real^N)
                                             (x:real^N)
                                             (i:real^N) /\
                                             (vector_neg:real^N->real^N)
                                             ((m:real^N->real^N->real^N)
                                              (i:real^N)
                                             (y:real^N)) =
                                             (m:real^N->real^N->real^N)
                                             (y:real^N)
                                             (i:real^N)
                                             ==> (vector_neg:real^N->real^N)
                                                 ((m:real^N->real^N->real^N)
                                                  (i:real^N)
                                                 ((vector_add:real^N->real^N->real^N)
                                                  (x:real^N)
                                                 (y:real^N))) =
                                                 (m:real^N->real^N->real^N)
                                                 ((vector_add:real^N->real^N->real^N)
                                                  (x:real^N)
                                                 (y:real^N))
                                                 (i:real^N)) /\
                                        (!(c:real) (x:real^N).
                                             (vector_neg:real^N->real^N)
                                             ((m:real^N->real^N->real^N)
                                              (i:real^N)
                                             (x:real^N)) =
                                             (m:real^N->real^N->real^N)
                                             (x:real^N)
                                             (i:real^N)
                                             ==> (vector_neg:real^N->real^N)
                                                 ((m:real^N->real^N->real^N)
                                                  (i:real^N)
                                                 ((c:real) %
                                                  (x:real^N))) =
                                                 (m:real^N->real^N->real^N)
                                                 ((c:real) %
                                                  (x:real^N))
                                                 (i:real^N)) [231]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,230;
                                        (subspace:(real^N->bool)->bool)
                                        {(x:real^N) | (m:real^N->real^N->real^N)
                                                      (i:real^N)
                                                      (x:real^N) =
                                                      (m:real^N->real^N->real^N)
                                                      (x:real^N)
                                                      (i:real^N)} /\
                                        (subspace:(real^N->bool)->bool)
                                        {(x:real^N) | (vector_neg:real^N->real^N)
                                                      ((m:real^N->real^N->real^N)
                                                       (i:real^N)
                                                      (x:real^N)) =
                                                      (m:real^N->real^N->real^N)
                                                      (x:real^N)
                                                      (i:real^N)} [232]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [subspace; IN_ELIM_THM]),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,231;
                                        (subspace:(real^N->bool)->bool)
                                        (C:real^N->bool) /\
                                        (subspace:(real^N->bool)->bool)
                                        (D:real^N->bool) [233]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXPAND_TAC ["C"; "D"]),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,232;
                                        (subspace:(real^N->bool)->bool)
                                        (D:real^N->bool)
                                        ==> (subspace:(real^N->bool)->bool)
                                            (C:real^N->bool)
                                        ==> (dimindex:(N->bool)->num)
                                            (:N) IN
                                            {2, 4} [234]
                                        proof
                                          assume (subspace:(real^N->bool)->bool)
                                                 (D:real^N->bool) [235];
                                          assume (subspace:(real^N->bool)->bool)
                                                 (C:real^N->bool) [236];
                                          (!(c:real) (x:real^N).
                                               (x:real^N) IN
                                               (D:real^N->bool)
                                               ==> (c:real) %
                                                   (x:real^N) IN
                                                   (D:real^N->bool))
                                          ==> (!(x:real^N) (y:real^N).
                                                   (x:real^N) IN
                                                   (D:real^N->bool) /\
                                                   (y:real^N) IN
                                                   (D:real^N->bool)
                                                   ==> (vector_add:real^N->real^N->real^N)
                                                       (x:real^N)
                                                       (y:real^N) IN
                                                       (D:real^N->bool))
                                          ==> (vec:num->real^N) 0 IN
                                              (D:real^N->bool)
                                          ==> (dimindex:(N->bool)->num)
                                              (:N) IN
                                              {2, 4} [237]
                                          proof
                                            assume !(c:real) (x:real^N).
                                                       (x:real^N) IN
                                                       (D:real^N->bool)
                                                       ==> (c:real) %
                                                           (x:real^N) IN
                                                           (D:real^N->bool) [238];
                                            assume !(x:real^N) 
                                                       (y:real^N).
                                                       (x:real^N) IN
                                                       (D:real^N->bool) /\
                                                       (y:real^N) IN
                                                       (D:real^N->bool)
                                                       ==> (vector_add:real^N->real^N->real^N)
                                                           (x:real^N)
                                                           (y:real^N) IN
                                                           (D:real^N->bool) [239];
                                            assume (vec:num->real^N) 0 IN
                                                   (D:real^N->bool) [240];
                                            !(x:real^N).
                                                ((m:real^N->real^N->real^N)
                                                 (i:real^N)
                                                 (x:real^N) =
                                                 (vec:num->real^N) 0 /\
                                                 (m:real^N->real^N->real^N)
                                                 (x:real^N)
                                                 (i:real^N) =
                                                 (vec:num->real^N) 0) =
                                                (x:real^N) =
                                                (vec:num->real^N) 0 [241]
                                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238;
                                            !(x:real^N).
                                                ((m:real^N->real^N->real^N)
                                                 (i:real^N)
                                                 (x:real^N) =
                                                 (m:real^N->real^N->real^N)
                                                 (x:real^N)
                                                 (i:real^N) /\
                                                 (vector_neg:real^N->real^N)
                                                 ((m:real^N->real^N->real^N)
                                                  (i:real^N)
                                                 (x:real^N)) =
                                                 (m:real^N->real^N->real^N)
                                                 (x:real^N)
                                                 (i:real^N)) =
                                                (x:real^N) =
                                                (vec:num->real^N) 0 [242]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [VECTOR_ARITH
     (parse_term "a:real^N = b /\\ --a = b <=> a = vec 0 /\\ b = vec 0")]),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,241;
                                            {(x:real^N) | (m:real^N->real^N->real^N)
                                                          (i:real^N)
                                                          (x:real^N) =
                                                          (m:real^N->real^N->real^N)
                                                          (x:real^N)
                                                          (i:real^N)} INTER
                                            {(x:real^N) | (vector_neg:real^N->real^N)
                                                          ((m:real^N->real^N->real^N)
                                                           (i:real^N)
                                                          (x:real^N)) =
                                                          (m:real^N->real^N->real^N)
                                                          (x:real^N)
                                                          (i:real^N)} =
                                            {(vec:num->real^N) 0} [243]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM; EXTENSION; IN_INTER; IN_SING; NOT_IN_EMPTY]),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,242;
                                            (C:real^N->bool) INTER
                                            (D:real^N->bool) =
                                            {(vec:num->real^N) 0} [244]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXPAND_TAC ["C"; "D"]),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,243;
                                            !(x:real^N).
                                                (x:real^N) IN
                                                {(vector_add:real^N->real^N->real^N)
                                                 (x:real^N)
                                                 (y:real^N) | (x:real^N) IN
                                                              (span:(real^N->bool)->real^N->bool)
                                                              (C:real^N->bool) /\
                                                              (y:real^N) IN
                                                              (span:(real^N->bool)->real^N->bool)
                                                              (D:real^N->bool)} [245]
                                            proof
                                              let x be real^N;
                                              (vector_add:real^N->real^N->real^N)
                                              ((m:real^N->real^N->real^N)
                                               (i:real^N)
                                              (x:real^N))
                                              ((real_neg:real->real)
                                               ((real_of_num:num->real)1) %
                                               (real_neg:real->real)
                                               ((real_of_num:num->real)1) %
                                               (m:real^N->real^N->real^N)
                                               (x:real^N)
                                               (i:real^N)) =
                                              (vector_add:real^N->real^N->real^N)
                                              ((m:real^N->real^N->real^N)
                                               (x:real^N)
                                              (i:real^N))
                                              ((real_neg:real->real)
                                               ((real_of_num:num->real)1) %
                                               (real_neg:real->real)
                                               ((real_of_num:num->real)1) %
                                               (m:real^N->real^N->real^N)
                                               (i:real^N)
                                               (x:real^N)) [246]
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (CONV_TAC VECTOR_ARITH),5,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238;
                                              (vector_add:real^N->real^N->real^N)
                                              ((m:real^N->real^N->real^N)
                                               (i:real^N)
                                              (x:real^N))
                                              ((real_neg:real->real)
                                               ((real_of_num:num->real)1) %
                                               (m:real^N->real^N->real^N)
                                               ((m:real^N->real^N->real^N)
                                                ((m:real^N->real^N->real^N)
                                                 (i:real^N)
                                                (i:real^N))
                                               (x:real^N))
                                               (i:real^N)) =
                                              (vector_add:real^N->real^N->real^N)
                                              ((m:real^N->real^N->real^N)
                                               (x:real^N)
                                              (i:real^N))
                                              ((real_neg:real->real)
                                               ((real_of_num:num->real)1) %
                                               (real_neg:real->real)
                                               ((real_of_num:num->real)1) %
                                               (m:real^N->real^N->real^N)
                                               (i:real^N)
                                               (x:real^N)) [247]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [VECTOR_NEG_MINUS1]),5,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,246;
                                              (vector_add:real^N->real^N->real^N)
                                              ((m:real^N->real^N->real^N)
                                               (i:real^N)
                                              (x:real^N))
                                              ((real_neg:real->real)
                                               ((real_of_num:num->real)1) %
                                               (m:real^N->real^N->real^N)
                                               (i:real^N)
                                               ((m:real^N->real^N->real^N)
                                                (i:real^N)
                                               ((m:real^N->real^N->real^N)
                                                (x:real^N)
                                               (i:real^N)))) =
                                              (vector_add:real^N->real^N->real^N)
                                              ((m:real^N->real^N->real^N)
                                               (x:real^N)
                                              (i:real^N))
                                              ((real_neg:real->real)
                                               ((real_of_num:num->real)1) %
                                               (real_neg:real->real)
                                               ((real_of_num:num->real)1) %
                                               (m:real^N->real^N->real^N)
                                               (i:real^N)
                                               (x:real^N)) [248]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_THEN
  (parse_term "!x y z. (m:real^N->real^N->real^N) (m x y) z = m x (m y z)")
  (fun th -> REWRITE_TAC [GSYM th])),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,247;
                                              (m:real^N->real^N->real^N)
                                              (i:real^N)
                                              ((vector_add:real^N->real^N->real^N)
                                               (x:real^N)
                                              ((real_neg:real->real)
                                               ((real_of_num:num->real)1) %
                                               (m:real^N->real^N->real^N)
                                               (i:real^N)
                                               ((m:real^N->real^N->real^N)
                                                (x:real^N)
                                               (i:real^N)))) =
                                              (m:real^N->real^N->real^N)
                                              ((vector_add:real^N->real^N->real^N)
                                               (x:real^N)
                                              ((real_neg:real->real)
                                               ((real_of_num:num->real)1) %
                                               (m:real^N->real^N->real^N)
                                               (i:real^N)
                                               ((m:real^N->real^N->real^N)
                                                (x:real^N)
                                               (i:real^N))))
                                              (i:real^N) [249]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [VECTOR_NEG_MINUS1]),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,248;
                                              (vector_add:real^N->real^N->real^N)
                                              (x:real^N)
                                              ((real_neg:real->real)
                                               ((real_of_num:num->real)1) %
                                               (m:real^N->real^N->real^N)
                                               (i:real^N)
                                               ((m:real^N->real^N->real^N)
                                                (x:real^N)
                                               (i:real^N))) IN
                                              {(x:real^N) | (m:real^N->real^N->real^N)
                                                            (i:real^N)
                                                            (x:real^N) =
                                                            (m:real^N->real^N->real^N)
                                                            (x:real^N)
                                                            (i:real^N)} [250]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,249;
                                              (vector_add:real^N->real^N->real^N)
                                              (x:real^N)
                                              ((real_neg:real->real)
                                               ((real_of_num:num->real)1) %
                                               (m:real^N->real^N->real^N)
                                               (i:real^N)
                                               ((m:real^N->real^N->real^N)
                                                (x:real^N)
                                               (i:real^N))) IN
                                              (C:real^N->bool) [251]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXPAND_TAC ["C"; "D"]),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,250;
                                              (vector_add:real^N->real^N->real^N)
                                              (x:real^N)
                                              ((real_neg:real->real)
                                               ((real_of_num:num->real)1) %
                                               (m:real^N->real^N->real^N)
                                               (i:real^N)
                                               ((m:real^N->real^N->real^N)
                                                (x:real^N)
                                               (i:real^N))) IN
                                              (span:(real^N->bool)->real^N->bool)
                                              (C:real^N->bool) [252]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SPAN_SUPERSET),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,251;
                                              (real_inv:real->real)
                                              ((real_of_num:num->real)2) %
                                              (vector_add:real^N->real^N->real^N)
                                              (x:real^N)
                                              ((real_neg:real->real)
                                               ((real_of_num:num->real)1) %
                                               (m:real^N->real^N->real^N)
                                               (i:real^N)
                                               ((m:real^N->real^N->real^N)
                                                (x:real^N)
                                               (i:real^N))) IN
                                              (span:(real^N->bool)->real^N->bool)
                                              (C:real^N->bool) [253]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SPAN_MUL),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,252;
                                              (real_neg:real->real)
                                              ((real_of_num:num->real)1) %
                                              (vector_add:real^N->real^N->real^N)
                                              ((m:real^N->real^N->real^N)
                                               (i:real^N)
                                              (x:real^N))
                                              ((real_neg:real->real)
                                               ((real_of_num:num->real)1) %
                                               (m:real^N->real^N->real^N)
                                               (x:real^N)
                                               (i:real^N)) =
                                              (vector_add:real^N->real^N->real^N)
                                              ((m:real^N->real^N->real^N)
                                               (x:real^N)
                                              (i:real^N))
                                              ((real_neg:real->real)
                                               ((real_of_num:num->real)1) %
                                               (m:real^N->real^N->real^N)
                                               (i:real^N)
                                               (x:real^N)) [254]
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (CONV_TAC VECTOR_ARITH),5,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238;
                                              (real_neg:real->real)
                                              ((real_of_num:num->real)1) %
                                              (vector_add:real^N->real^N->real^N)
                                              ((m:real^N->real^N->real^N)
                                               (i:real^N)
                                              (x:real^N))
                                              ((m:real^N->real^N->real^N)
                                               ((m:real^N->real^N->real^N)
                                                ((m:real^N->real^N->real^N)
                                                 (i:real^N)
                                                (i:real^N))
                                               (x:real^N))
                                              (i:real^N)) =
                                              (vector_add:real^N->real^N->real^N)
                                              ((m:real^N->real^N->real^N)
                                               (x:real^N)
                                              (i:real^N))
                                              ((real_neg:real->real)
                                               ((real_of_num:num->real)1) %
                                               (m:real^N->real^N->real^N)
                                               (i:real^N)
                                               (x:real^N)) [255]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [VECTOR_NEG_MINUS1]),5,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,254;
                                              (real_neg:real->real)
                                              ((real_of_num:num->real)1) %
                                              (vector_add:real^N->real^N->real^N)
                                              ((m:real^N->real^N->real^N)
                                               (i:real^N)
                                              (x:real^N))
                                              ((m:real^N->real^N->real^N)
                                               (i:real^N)
                                              ((m:real^N->real^N->real^N)
                                               (i:real^N)
                                              ((m:real^N->real^N->real^N)
                                               (x:real^N)
                                              (i:real^N)))) =
                                              (vector_add:real^N->real^N->real^N)
                                              ((m:real^N->real^N->real^N)
                                               (x:real^N)
                                              (i:real^N))
                                              ((real_neg:real->real)
                                               ((real_of_num:num->real)1) %
                                               (m:real^N->real^N->real^N)
                                               (i:real^N)
                                               (x:real^N)) [256]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_THEN
  (parse_term "!x y z. (m:real^N->real^N->real^N) (m x y) z = m x (m y z)")
  (fun th -> REWRITE_TAC [GSYM th])),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,255;
                                              (vector_neg:real^N->real^N)
                                              ((m:real^N->real^N->real^N)
                                               (i:real^N)
                                              ((vector_add:real^N->real^N->real^N)
                                               (x:real^N)
                                              ((m:real^N->real^N->real^N)
                                               (i:real^N)
                                              ((m:real^N->real^N->real^N)
                                               (x:real^N)
                                              (i:real^N))))) =
                                              (m:real^N->real^N->real^N)
                                              ((vector_add:real^N->real^N->real^N)
                                               (x:real^N)
                                              ((m:real^N->real^N->real^N)
                                               (i:real^N)
                                              ((m:real^N->real^N->real^N)
                                               (x:real^N)
                                              (i:real^N))))
                                              (i:real^N) [257]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [VECTOR_NEG_MINUS1]),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,256;
                                              (vector_add:real^N->real^N->real^N)
                                              (x:real^N)
                                              ((m:real^N->real^N->real^N)
                                               (i:real^N)
                                              ((m:real^N->real^N->real^N)
                                               (x:real^N)
                                              (i:real^N))) IN
                                              {(x:real^N) | (vector_neg:real^N->real^N)
                                                            ((m:real^N->real^N->real^N)
                                                             (i:real^N)
                                                            (x:real^N)) =
                                                            (m:real^N->real^N->real^N)
                                                            (x:real^N)
                                                            (i:real^N)} [258]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,257;
                                              (vector_add:real^N->real^N->real^N)
                                              (x:real^N)
                                              ((m:real^N->real^N->real^N)
                                               (i:real^N)
                                              ((m:real^N->real^N->real^N)
                                               (x:real^N)
                                              (i:real^N))) IN
                                              (D:real^N->bool) [259]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXPAND_TAC ["C"; "D"]),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,258;
                                              (vector_add:real^N->real^N->real^N)
                                              (x:real^N)
                                              ((m:real^N->real^N->real^N)
                                               (i:real^N)
                                              ((m:real^N->real^N->real^N)
                                               (x:real^N)
                                              (i:real^N))) IN
                                              (span:(real^N->bool)->real^N->bool)
                                              (D:real^N->bool) [260]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SPAN_SUPERSET),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,259;
                                              (real_inv:real->real)
                                              ((real_of_num:num->real)2) %
                                              (vector_add:real^N->real^N->real^N)
                                              (x:real^N)
                                              ((m:real^N->real^N->real^N)
                                               (i:real^N)
                                              ((m:real^N->real^N->real^N)
                                               (x:real^N)
                                              (i:real^N))) IN
                                              (span:(real^N->bool)->real^N->bool)
                                              (D:real^N->bool) [261]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SPAN_MUL),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,260;
                                              (real_inv:real->real)
                                              ((real_of_num:num->real)2) %
                                              (vector_add:real^N->real^N->real^N)
                                              (x:real^N)
                                              ((real_neg:real->real)
                                               ((real_of_num:num->real)1) %
                                               (m:real^N->real^N->real^N)
                                               (i:real^N)
                                               ((m:real^N->real^N->real^N)
                                                (x:real^N)
                                               (i:real^N))) IN
                                              (span:(real^N->bool)->real^N->bool)
                                              (C:real^N->bool) /\
                                              (real_inv:real->real)
                                              ((real_of_num:num->real)2) %
                                              (vector_add:real^N->real^N->real^N)
                                              (x:real^N)
                                              ((m:real^N->real^N->real^N)
                                               (i:real^N)
                                              ((m:real^N->real^N->real^N)
                                               (x:real^N)
                                              (i:real^N))) IN
                                              (span:(real^N->bool)->real^N->bool)
                                              (D:real^N->bool) [262]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,253,261;
                                              (x:real^N) =
                                              (vector_add:real^N->real^N->real^N)
                                              ((real_inv:real->real)
                                               ((real_of_num:num->real)2) %
                                               (vector_add:real^N->real^N->real^N)
                                               (x:real^N)
                                               ((real_neg:real->real)
                                                ((real_of_num:num->real)1) %
                                                (m:real^N->real^N->real^N)
                                                (i:real^N)
                                                ((m:real^N->real^N->real^N)
                                                 (x:real^N)
                                                (i:real^N))))
                                              ((real_inv:real->real)
                                               ((real_of_num:num->real)2) %
                                               (vector_add:real^N->real^N->real^N)
                                               (x:real^N)
                                               ((m:real^N->real^N->real^N)
                                                (i:real^N)
                                               ((m:real^N->real^N->real^N)
                                                (x:real^N)
                                               (i:real^N)))) [263]
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (CONV_TAC VECTOR_ARITH),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238;
                                              ((real_inv:real->real)
                                               ((real_of_num:num->real)2) %
                                               (vector_add:real^N->real^N->real^N)
                                               (x:real^N)
                                               ((real_neg:real->real)
                                                ((real_of_num:num->real)1) %
                                                (m:real^N->real^N->real^N)
                                                (i:real^N)
                                                ((m:real^N->real^N->real^N)
                                                 (x:real^N)
                                                (i:real^N))) IN
                                               (span:(real^N->bool)->real^N->bool)
                                               (C:real^N->bool) /\
                                               (real_inv:real->real)
                                               ((real_of_num:num->real)2) %
                                               (vector_add:real^N->real^N->real^N)
                                               (x:real^N)
                                               ((m:real^N->real^N->real^N)
                                                (i:real^N)
                                               ((m:real^N->real^N->real^N)
                                                (x:real^N)
                                               (i:real^N))) IN
                                               (span:(real^N->bool)->real^N->bool)
                                               (D:real^N->bool)) /\
                                              (x:real^N) =
                                              (vector_add:real^N->real^N->real^N)
                                              ((real_inv:real->real)
                                               ((real_of_num:num->real)2) %
                                               (vector_add:real^N->real^N->real^N)
                                               (x:real^N)
                                               ((real_neg:real->real)
                                                ((real_of_num:num->real)1) %
                                                (m:real^N->real^N->real^N)
                                                (i:real^N)
                                                ((m:real^N->real^N->real^N)
                                                 (x:real^N)
                                                (i:real^N))))
                                              ((real_inv:real->real)
                                               ((real_of_num:num->real)2) %
                                               (vector_add:real^N->real^N->real^N)
                                               (x:real^N)
                                               ((m:real^N->real^N->real^N)
                                                (i:real^N)
                                               ((m:real^N->real^N->real^N)
                                                (x:real^N)
                                               (i:real^N)))) [264]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,262,263;
                                              ?(y:real^N).
                                                  ((real_inv:real->real)
                                                   ((real_of_num:num->real)2) %
                                                   (vector_add:real^N->real^N->real^N)
                                                   (x:real^N)
                                                   ((real_neg:real->real)
                                                    ((real_of_num:num->real)1) %
                                                    (m:real^N->real^N->real^N)
                                                    (i:real^N)
                                                    ((m:real^N->real^N->real^N)
                                                     (x:real^N)
                                                    (i:real^N))) IN
                                                   (span:(real^N->bool)->real^N->bool)
                                                   (C:real^N->bool) /\
                                                   (y:real^N) IN
                                                   (span:(real^N->bool)->real^N->bool)
                                                   (D:real^N->bool)) /\
                                                  (x:real^N) =
                                                  (vector_add:real^N->real^N->real^N)
                                                  ((real_inv:real->real)
                                                   ((real_of_num:num->real)2) %
                                                   (vector_add:real^N->real^N->real^N)
                                                   (x:real^N)
                                                   ((real_neg:real->real)
                                                    ((real_of_num:num->real)1) %
                                                    (m:real^N->real^N->real^N)
                                                    (i:real^N)
                                                    ((m:real^N->real^N->real^N)
                                                     (x:real^N)
                                                    (i:real^N))))
                                                  (y:real^N) [265]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "inv(&2) % (x + m i (m x i)):real^N")),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,264;
                                              ?(x':real^N) (y:real^N).
                                                  ((x':real^N) IN
                                                   (span:(real^N->bool)->real^N->bool)
                                                   (C:real^N->bool) /\
                                                   (y:real^N) IN
                                                   (span:(real^N->bool)->real^N->bool)
                                                   (D:real^N->bool)) /\
                                                  (x:real^N) =
                                                  (vector_add:real^N->real^N->real^N)
                                                  (x':real^N)
                                                  (y:real^N) [266]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "inv(&2) % (x + --(&1) % m i (m x i)):real^N")),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,265;
                                            qed
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,266;
                                            (span:(real^N->bool)->real^N->bool)
                                            ((C:real^N->bool) UNION
                                             (D:real^N->bool)) =
                                            (:real^N) [267]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SPAN_UNION; SET_RULE (parse_term "s = UNIV <=> !x. x IN s")]),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,245;
                                            (dim:(real^N->bool)->num)
                                            ((span:(real^N->bool)->real^N->bool)
                                            ((C:real^N->bool) UNION
                                             (D:real^N->bool))) =
                                            (dim:(real^N->bool)->num)
                                            (:real^N) [268]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,267;
                                            (dim:(real^N->bool)->num)
                                            ((C:real^N->bool) UNION
                                             (D:real^N->bool)) =
                                            (dimindex:(N->bool)->num)
                                            (:N) [269]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM DIM_SPAN; GSYM DIM_UNIV]),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,268;
                                            (dim:(real^N->bool)->num)
                                            (D:real^N->bool) =
                                            0
                                            ==> (dimindex:(N->bool)->num)
                                                (:N) =
                                                2 +
                                                (dim:(real^N->bool)->num)
                                                (D:real^N->bool)
                                            ==> (dimindex:(N->bool)->num)
                                                (:N) IN
                                                {2, 4} [270]
                                            proof
                                              assume (dim:(real^N->bool)->num)
                                                     (D:real^N->bool) =
                                                     0 [271];
                                            qed
                                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [ADD_CLAUSES; IN_INSERT]),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,271;
                                            ~((dim:(real^N->bool)->num)
                                              (D:real^N->bool) =
                                              0)
                                            ==> (dimindex:(N->bool)->num)
                                                (:N) =
                                                2 +
                                                (dim:(real^N->bool)->num)
                                                (D:real^N->bool)
                                            ==> (dimindex:(N->bool)->num)
                                                (:N) IN
                                                {2, 4} [272]
                                            proof
                                              assume ~((dim:(real^N->bool)->num)
                                                       (D:real^N->bool) =
                                                       0) [273];
                                              (dimindex:(N->bool)->num)
                                              (:N) =
                                              2 +
                                              (dim:(real^N->bool)->num)
                                              (D:real^N->bool)
                                              ==> 2 +
                                                  (dim:(real^N->bool)->num)
                                                  (D:real^N->bool) =
                                                  2 \/
                                                  2 +
                                                  (dim:(real^N->bool)->num)
                                                  (D:real^N->bool) =
                                                  4 \/
                                                  2 +
                                                  (dim:(real^N->bool)->num)
                                                  (D:real^N->bool) IN
                                                  {} [274]
                                              proof
                                                assume (dimindex:(N->bool)->num)
                                                       (:N) =
                                                       2 +
                                                       (dim:(real^N->bool)->num)
                                                       (D:real^N->bool) [275];
                                                !(k:real^N).
                                                    ~((k:real^N) =
                                                      (vec:num->real^N)
                                                      0)
                                                    ==> (k:real^N) IN
                                                        (D:real^N->bool)
                                                    ==> (dim:(real^N->bool)->num)
                                                        (D:real^N->bool) =
                                                        2 [276]
                                                proof
                                                  let k be real^N;
                                                  assume ~((k:real^N) =
                                                           (vec:num->real^N)
                                                           0) [277];
                                                  assume (k:real^N) IN
                                                         (D:real^N->bool) [278];
                                                  (linear:(real^N->real^N)->bool)
                                                  ((m:real^N->real^N->real^N)
                                                  (k:real^N)) [279]
                                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [linear]),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,275,278,277;
                                                  (linear:(real^N->real^N)->bool)
                                                  ((m:real^N->real^N->real^N)
                                                  (k:real^N))
                                                  ==> (dim:(real^N->bool)->num)
                                                      (D:real^N->bool) =
                                                      2 [280]
                                                  proof
                                                    assume (linear:(real^N->real^N)->bool)
                                                           ((m:real^N->real^N->real^N)
                                                           (k:real^N)) [281];
                                                    !(x:real^N) 
                                                        (y:real^N).
                                                        (m:real^N->real^N->real^N)
                                                        (k:real^N)
                                                        (x:real^N) =
                                                        (m:real^N->real^N->real^N)
                                                        (k:real^N)
                                                        (y:real^N)
                                                        ==> (x:real^N) =
                                                            (y:real^N) [282]
                                                    proof
                                                      let x y be real^N;
                                                      (m:real^N->real^N->real^N)
                                                      (k:real^N)
                                                      (x:real^N) =
                                                      (m:real^N->real^N->real^N)
                                                      (k:real^N)
                                                      (y:real^N)
                                                      ==> (x:real^N) =
                                                          (y:real^N) [283]
                                                      proof
                                                        assume (m:real^N->real^N->real^N)
                                                               (k:real^N)
                                                               (x:real^N) =
                                                               (m:real^N->real^N->real^N)
                                                               (k:real^N)
                                                               (y:real^N) [284];
                                                        (vector_add:real^N->real^N->real^N)
                                                        ((m:real^N->real^N->real^N)
                                                         (k:real^N)
                                                        (y:real^N))
                                                        ((real_neg:real->real)
                                                         ((real_of_num:num->real)1) %
                                                         (m:real^N->real^N->real^N)
                                                         (k:real^N)
                                                         (y:real^N)) =
                                                        (vec:num->real^N)
                                                        0 [285]
                                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (CONV_TAC VECTOR_ARITH),5,4,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,275,278,277,281,284;
                                                        (m:real^N->real^N->real^N)
                                                        (k:real^N)
                                                        ((vector_add:real^N->real^N->real^N)
                                                         (x:real^N)
                                                        ((real_neg:real->real)
                                                         ((real_of_num:num->real)1) %
                                                         (y:real^N))) =
                                                        (vec:num->real^N)
                                                        0 [286]
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,275,278,277,281,284,285;
                                                        (k:real^N) =
                                                        (vec:num->real^N)
                                                        0 \/
                                                        (vector_add:real^N->real^N->real^N)
                                                        (x:real^N)
                                                        ((real_neg:real->real)
                                                         ((real_of_num:num->real)1) %
                                                         (y:real^N)) =
                                                        (vec:num->real^N)
                                                        0 [287]
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,275,278,277,281,284,286;
                                                        (vector_add:real^N->real^N->real^N)
                                                        (x:real^N)
                                                        ((real_neg:real->real)
                                                         ((real_of_num:num->real)1) %
                                                         (y:real^N)) =
                                                        (vec:num->real^N)
                                                        0
                                                        ==> (x:real^N) =
                                                            (y:real^N) [288]
                                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (CONV_TAC VECTOR_ARITH),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,275,278,277,281,284;
                                                        (k:real^N) =
                                                        (vec:num->real^N)
                                                        0 \/
                                                        (vector_add:real^N->real^N->real^N)
                                                        (x:real^N)
                                                        ((real_neg:real->real)
                                                         ((real_of_num:num->real)1) %
                                                         (y:real^N)) =
                                                        (vec:num->real^N)
                                                        0
                                                        ==> (x:real^N) =
                                                            (y:real^N) [289]
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,275,278,277,281,284,288;
                                                      qed
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "k:real^N = vec 0 \\/ x + --(&1) % y:real^N = vec 0") MP_TAC),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,275,278,277,281,284,287,289;
                                                    qed
                                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,275,278,277,281,283;
                                                    !(x:real^N) 
                                                        (y:real^N).
                                                        ((m:real^N->real^N->real^N)
                                                         (k:real^N)
                                                         (x:real^N) =
                                                         (m:real^N->real^N->real^N)
                                                         (k:real^N)
                                                         (y:real^N)) =
                                                        (x:real^N) =
                                                        (y:real^N) [290]
                                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM INJECTIVE_ALT]),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,275,278,277,281,282;
                                                    (!(x:real^N) 
                                                         (y:real^N).
                                                         ((m:real^N->real^N->real^N)
                                                          (k:real^N)
                                                          (x:real^N) =
                                                          (m:real^N->real^N->real^N)
                                                          (k:real^N)
                                                          (y:real^N)) =
                                                         (x:real^N) =
                                                         (y:real^N))
                                                    ==> (dim:(real^N->bool)->num)
                                                        (D:real^N->bool) =
                                                        2 [291]
                                                    proof
                                                      assume !(x:real^N) 
                                                                 (y:real^N).
                                                                 ((m:real^N->real^N->real^N)
                                                                  (k:real^N)
                                                                  (x:real^N) =
                                                                  (m:real^N->real^N->real^N)
                                                                  (k:real^N)
                                                                  (y:real^N)) =
                                                                 (x:real^N) =
                                                                 (y:real^N) [292];
                                                      !(x:real^N).
                                                          (m:real^N->real^N->real^N)
                                                          (i:real^N)
                                                          (x:real^N) =
                                                          (real_neg:real->real)
                                                          ((real_of_num:num->real)1) %
                                                          (m:real^N->real^N->real^N)
                                                          (x:real^N)
                                                          (i:real^N)
                                                          ==> (m:real^N->real^N->real^N)
                                                              (i:real^N)
                                                              (k:real^N) =
                                                              (real_neg:real->real)
                                                              ((real_of_num:num->real)1) %
                                                              (m:real^N->real^N->real^N)
                                                              (k:real^N)
                                                              (i:real^N)
                                                          ==> (real_neg:real->real)
                                                              ((real_of_num:num->real)1) %
                                                              (real_neg:real->real)
                                                              ((real_of_num:num->real)1) %
                                                              (m:real^N->real^N->real^N)
                                                              (k:real^N)
                                                              ((m:real^N->real^N->real^N)
                                                               (x:real^N)
                                                              (i:real^N)) =
                                                              (m:real^N->real^N->real^N)
                                                              (k:real^N)
                                                              ((m:real^N->real^N->real^N)
                                                               (x:real^N)
                                                              (i:real^N)) [293]
                                                      proof
                                                        let x be real^N;
                                                        assume (m:real^N->real^N->real^N)
                                                               (i:real^N)
                                                               (x:real^N) =
                                                               (real_neg:real->real)
                                                               ((real_of_num:num->real)1) %
                                                               (m:real^N->real^N->real^N)
                                                               (x:real^N)
                                                               (i:real^N) [294];
                                                        assume (m:real^N->real^N->real^N)
                                                               (i:real^N)
                                                               (k:real^N) =
                                                               (real_neg:real->real)
                                                               ((real_of_num:num->real)1) %
                                                               (m:real^N->real^N->real^N)
                                                               (k:real^N)
                                                               (i:real^N) [295];
                                                      qed
                                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (CONV_TAC VECTOR_ARITH),5,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,275,277,281,292,4,295,294;
                                                      (m:real^N->real^N->real^N)
                                                      (i:real^N)
                                                      (k:real^N) =
                                                      (real_neg:real->real)
                                                      ((real_of_num:num->real)1) %
                                                      (m:real^N->real^N->real^N)
                                                      (k:real^N)
                                                      (i:real^N)
                                                      ==> (!(x:real^N).
                                                               (m:real^N->real^N->real^N)
                                                               (i:real^N)
                                                               (x:real^N) =
                                                               (real_neg:real->real)
                                                               (
                                                               (real_of_num:num->real)1) %
                                                               (m:real^N->real^N->real^N)
                                                               (x:real^N)
                                                               (i:real^N)
                                                               ==> 
                                                               (real_neg:real->real)
                                                               (
                                                               (real_of_num:num->real)1) %
                                                               (real_neg:real->real)
                                                               (
                                                               (real_of_num:num->real)1) %
                                                               (m:real^N->real^N->real^N)
                                                               (k:real^N)
                                                               (
                                                               (m:real^N->real^N->real^N)
                                                               (x:real^N)
                                                               (i:real^N)) =
                                                               (m:real^N->real^N->real^N)
                                                               (k:real^N)
                                                               (
                                                               (m:real^N->real^N->real^N)
                                                               (x:real^N)
                                                               (i:real^N))) [296]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),5,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,275,277,281,292,4,293;
                                                      (m:real^N->real^N->real^N)
                                                      (i:real^N)
                                                      (k:real^N) =
                                                      (real_neg:real->real)
                                                      ((real_of_num:num->real)1) %
                                                      (m:real^N->real^N->real^N)
                                                      (k:real^N)
                                                      (i:real^N)
                                                      ==> (!(x:real^N).
                                                               (m:real^N->real^N->real^N)
                                                               (i:real^N)
                                                               (x:real^N) =
                                                               (m:real^N->real^N->real^N)
                                                               (x:real^N)
                                                               (i:real^N)
                                                               ==> 
                                                               (real_neg:real->real)
                                                               (
                                                               (real_of_num:num->real)1) %
                                                               (m:real^N->real^N->real^N)
                                                               (
                                                               (m:real^N->real^N->real^N)
                                                               (k:real^N)
                                                               (i:real^N))
                                                               (x:real^N) =
                                                               (real_neg:real->real)
                                                               (
                                                               (real_of_num:num->real)1) %
                                                               (m:real^N->real^N->real^N)
                                                               (
                                                               (m:real^N->real^N->real^N)
                                                               (k:real^N)
                                                               (x:real^N))
                                                               (i:real^N)) /\
                                                          (!(x:real^N).
                                                               (m:real^N->real^N->real^N)
                                                               (i:real^N)
                                                               (x:real^N) =
                                                               (real_neg:real->real)
                                                               (
                                                               (real_of_num:num->real)1) %
                                                               (m:real^N->real^N->real^N)
                                                               (x:real^N)
                                                               (i:real^N)
                                                               ==> 
                                                               (real_neg:real->real)
                                                               (
                                                               (real_of_num:num->real)1) %
                                                               (m:real^N->real^N->real^N)
                                                               (
                                                               (m:real^N->real^N->real^N)
                                                               (k:real^N)
                                                               (i:real^N))
                                                               (x:real^N) =
                                                               (m:real^N->real^N->real^N)
                                                               (
                                                               (m:real^N->real^N->real^N)
                                                               (k:real^N)
                                                               (x:real^N))
                                                               (i:real^N)) [297]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),5,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,275,277,281,292,4,296;
                                                      (m:real^N->real^N->real^N)
                                                      (i:real^N)
                                                      (k:real^N) =
                                                      (vector_neg:real^N->real^N)
                                                      ((m:real^N->real^N->real^N)
                                                       (k:real^N)
                                                      (i:real^N))
                                                      ==> (!(x:real^N).
                                                               (m:real^N->real^N->real^N)
                                                               (i:real^N)
                                                               (x:real^N) =
                                                               (m:real^N->real^N->real^N)
                                                               (x:real^N)
                                                               (i:real^N)
                                                               ==> 
                                                               (m:real^N->real^N->real^N)
                                                               (i:real^N)
                                                               (
                                                               (m:real^N->real^N->real^N)
                                                               (k:real^N)
                                                               (x:real^N)) =
                                                               (vector_neg:real^N->real^N)
                                                               (
                                                               (m:real^N->real^N->real^N)
                                                               (
                                                               (m:real^N->real^N->real^N)
                                                               (k:real^N)
                                                               (x:real^N))
                                                               (i:real^N))) /\
                                                          (!(x:real^N).
                                                               (m:real^N->real^N->real^N)
                                                               (i:real^N)
                                                               (x:real^N) =
                                                               (vector_neg:real^N->real^N)
                                                               (
                                                               (m:real^N->real^N->real^N)
                                                               (x:real^N)
                                                               (i:real^N))
                                                               ==> 
                                                               (m:real^N->real^N->real^N)
                                                               (i:real^N)
                                                               (
                                                               (m:real^N->real^N->real^N)
                                                               (k:real^N)
                                                               (x:real^N)) =
                                                               (m:real^N->real^N->real^N)
                                                               (
                                                               (m:real^N->real^N->real^N)
                                                               (k:real^N)
                                                               (x:real^N))
                                                               (i:real^N)) [298]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_THEN
  (parse_term "!x y z. (m:real^N->real^N->real^N) (m x y) z = m x (m y z)")
  (fun th ->
     then_ (then_ (REWRITE_TAC [GSYM th]) (ASM_SIMP_TAC [VECTOR_NEG_MINUS1]))
       (ASSUME_TAC th))),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,275,277,281,292,297;
                                                      (k:real^N) IN
                                                      {(x:real^N) | 
                                                      (m:real^N->real^N->real^N)
                                                      (i:real^N)
                                                      (x:real^N) =
                                                      (vector_neg:real^N->real^N)
                                                      ((m:real^N->real^N->real^N)
                                                       (x:real^N)
                                                      (i:real^N))}
                                                      ==> (!(x:real^N).
                                                               (x:real^N) IN
                                                               {
                                                               (x:real^N) | 
                                                               (m:real^N->real^N->real^N)
                                                               (i:real^N)
                                                               (x:real^N) =
                                                               (m:real^N->real^N->real^N)
                                                               (x:real^N)
                                                               (i:real^N)}
                                                               ==> 
                                                               (m:real^N->real^N->real^N)
                                                               (k:real^N)
                                                               (x:real^N) IN
                                                               {
                                                               (x:real^N) | 
                                                               (m:real^N->real^N->real^N)
                                                               (i:real^N)
                                                               (x:real^N) =
                                                               (vector_neg:real^N->real^N)
                                                               (
                                                               (m:real^N->real^N->real^N)
                                                               (x:real^N)
                                                               (i:real^N))}) /\
                                                          (!(x:real^N).
                                                               (x:real^N) IN
                                                               {
                                                               (x:real^N) | 
                                                               (m:real^N->real^N->real^N)
                                                               (i:real^N)
                                                               (x:real^N) =
                                                               (vector_neg:real^N->real^N)
                                                               (
                                                               (m:real^N->real^N->real^N)
                                                               (x:real^N)
                                                               (i:real^N))}
                                                               ==> 
                                                               (m:real^N->real^N->real^N)
                                                               (k:real^N)
                                                               (x:real^N) IN
                                                               {
                                                               (x:real^N) | 
                                                               (m:real^N->real^N->real^N)
                                                               (i:real^N)
                                                               (x:real^N) =
                                                               (m:real^N->real^N->real^N)
                                                               (x:real^N)
                                                               (i:real^N)}) [299]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [IN_ELIM_THM]),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,275,277,281,292,298;
                                                      (k:real^N) IN
                                                      {(x:real^N) | 
                                                      (vector_neg:real^N->real^N)
                                                      ((m:real^N->real^N->real^N)
                                                       (i:real^N)
                                                      (x:real^N)) =
                                                      (m:real^N->real^N->real^N)
                                                      (x:real^N)
                                                      (i:real^N)}
                                                      ==> (!(x:real^N).
                                                               (x:real^N) IN
                                                               {
                                                               (x:real^N) | 
                                                               (m:real^N->real^N->real^N)
                                                               (i:real^N)
                                                               (x:real^N) =
                                                               (m:real^N->real^N->real^N)
                                                               (x:real^N)
                                                               (i:real^N)}
                                                               ==> 
                                                               (m:real^N->real^N->real^N)
                                                               (k:real^N)
                                                               (x:real^N) IN
                                                               {
                                                               (x:real^N) | 
                                                               (vector_neg:real^N->real^N)
                                                               (
                                                               (m:real^N->real^N->real^N)
                                                               (i:real^N)
                                                               (x:real^N)) =
                                                               (m:real^N->real^N->real^N)
                                                               (x:real^N)
                                                               (i:real^N)}) /\
                                                          (!(x:real^N).
                                                               (x:real^N) IN
                                                               {
                                                               (x:real^N) | 
                                                               (vector_neg:real^N->real^N)
                                                               (
                                                               (m:real^N->real^N->real^N)
                                                               (i:real^N)
                                                               (x:real^N)) =
                                                               (m:real^N->real^N->real^N)
                                                               (x:real^N)
                                                               (i:real^N)}
                                                               ==> 
                                                               (m:real^N->real^N->real^N)
                                                               (k:real^N)
                                                               (x:real^N) IN
                                                               {
                                                               (x:real^N) | 
                                                               (m:real^N->real^N->real^N)
                                                               (i:real^N)
                                                               (x:real^N) =
                                                               (m:real^N->real^N->real^N)
                                                               (x:real^N)
                                                               (i:real^N)}) [300]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [VECTOR_ARITH (parse_term "--x:real^N = y <=> x = --y")]),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,275,277,281,292,299;
                                                      (k:real^N) IN
                                                      (D:real^N->bool)
                                                      ==> (!(x:real^N).
                                                               (x:real^N) IN
                                                               (C:real^N->bool)
                                                               ==> 
                                                               (m:real^N->real^N->real^N)
                                                               (k:real^N)
                                                               (x:real^N) IN
                                                               (D:real^N->bool)) /\
                                                          (!(x:real^N).
                                                               (x:real^N) IN
                                                               (D:real^N->bool)
                                                               ==> 
                                                               (m:real^N->real^N->real^N)
                                                               (k:real^N)
                                                               (x:real^N) IN
                                                               (C:real^N->bool)) [301]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXPAND_TAC ["C"; "D"]),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,275,277,281,292,300;
                                                      (!(x:real^N).
                                                           (x:real^N) IN
                                                           (C:real^N->bool)
                                                           ==> (m:real^N->real^N->real^N)
                                                               (k:real^N)
                                                               (x:real^N) IN
                                                               (D:real^N->bool)) /\
                                                      (!(x:real^N).
                                                           (x:real^N) IN
                                                           (D:real^N->bool)
                                                           ==> (m:real^N->real^N->real^N)
                                                               (k:real^N)
                                                               (x:real^N) IN
                                                               (C:real^N->bool)) [302]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "(k:real^N) IN D")),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,275,278,277,281,292,301;
                                                      (IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
                                                      ((m:real^N->real^N->real^N)
                                                      (k:real^N))
                                                      (C:real^N->bool) SUBSET
                                                      (D:real^N->bool) /\
                                                      (IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
                                                      ((m:real^N->real^N->real^N)
                                                      (k:real^N))
                                                      (D:real^N->bool) SUBSET
                                                      (C:real^N->bool) [303]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; FORALL_IN_IMAGE]),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,275,278,277,281,292,302;
                                                      (IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
                                                      ((m:real^N->real^N->real^N)
                                                      (k:real^N))
                                                      (D:real^N->bool) SUBSET
                                                      (C:real^N->bool)
                                                      ==> (IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
                                                          ((m:real^N->real^N->real^N)
                                                          (k:real^N))
                                                          (C:real^N->bool) SUBSET
                                                          (D:real^N->bool)
                                                      ==> (D:real^N->bool) =
                                                          (IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
                                                          ((m:real^N->real^N->real^N)
                                                          (k:real^N))
                                                          (C:real^N->bool) [304]
                                                      proof
                                                        assume (IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
                                                               ((m:real^N->real^N->real^N)
                                                               (k:real^N))
                                                               (D:real^N->bool) SUBSET
                                                               (C:real^N->bool) [305];
                                                        assume (IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
                                                               ((m:real^N->real^N->real^N)
                                                               (k:real^N))
                                                               (C:real^N->bool) SUBSET
                                                               (D:real^N->bool) [306];
                                                        (IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
                                                        ((m:real^N->real^N->real^N)
                                                        (k:real^N))
                                                        ((IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
                                                         ((m:real^N->real^N->real^N)
                                                         (k:real^N))
                                                        (C:real^N->bool)) SUBSET
                                                        (C:real^N->bool) [307]
                                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,275,278,277,281,292,306,305;
                                                        (IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
                                                        ((m:real^N->real^N->real^N)
                                                        (k:real^N))
                                                        ((IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
                                                         ((m:real^N->real^N->real^N)
                                                         (k:real^N))
                                                        (C:real^N->bool)) SUBSET
                                                        (C:real^N->bool) /\
                                                        (dim:(real^N->bool)->num)
                                                        (C:real^N->bool) <=
                                                        (dim:(real^N->bool)->num)
                                                        ((IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
                                                         ((m:real^N->real^N->real^N)
                                                         (k:real^N))
                                                        ((IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
                                                         ((m:real^N->real^N->real^N)
                                                         (k:real^N))
                                                        (C:real^N->bool))) [308]
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [DIM_INJECTIVE_LINEAR_IMAGE; LE_REFL]),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,275,278,277,281,292,306,305,307;
                                                        (span:(real^N->bool)->real^N->bool)
                                                        ((IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
                                                         ((m:real^N->real^N->real^N)
                                                         (k:real^N))
                                                        ((IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
                                                         ((m:real^N->real^N->real^N)
                                                         (k:real^N))
                                                        (C:real^N->bool))) =
                                                        (span:(real^N->bool)->real^N->bool)
                                                        (C:real^N->bool) [309]
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIM_EQ_SPAN),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,275,278,277,281,292,306,305,308;
                                                        (subspace:(real^N->bool)->bool)
                                                        ((IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
                                                         ((m:real^N->real^N->real^N)
                                                         (k:real^N))
                                                        ((IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
                                                         ((m:real^N->real^N->real^N)
                                                         (k:real^N))
                                                        (C:real^N->bool))) /\
                                                        (subspace:(real^N->bool)->bool)
                                                        (C:real^N->bool) /\
                                                        (span:(real^N->bool)->real^N->bool)
                                                        ((IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
                                                         ((m:real^N->real^N->real^N)
                                                         (k:real^N))
                                                        ((IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
                                                         ((m:real^N->real^N->real^N)
                                                         (k:real^N))
                                                        (C:real^N->bool))) =
                                                        (span:(real^N->bool)->real^N->bool)
                                                        (C:real^N->bool) [310]
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [SUBSPACE_LINEAR_IMAGE]),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,275,278,277,281,292,306,305,309;
                                                        (IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
                                                        ((m:real^N->real^N->real^N)
                                                        (k:real^N))
                                                        ((IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
                                                         ((m:real^N->real^N->real^N)
                                                         (k:real^N))
                                                        (C:real^N->bool)) =
                                                        (C:real^N->bool) [311]
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (MESON [SPAN_EQ_SELF]
     (parse_term "subspace s /\\ subspace t /\\ span s = span t ==> s = t"))),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,275,278,277,281,292,306,305,310;
                                                        (IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
                                                        ((m:real^N->real^N->real^N)
                                                        (k:real^N))
                                                        (C:real^N->bool) SUBSET
                                                        (D:real^N->bool) /\
                                                        (IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
                                                        ((m:real^N->real^N->real^N)
                                                        (k:real^N))
                                                        (D:real^N->bool) SUBSET
                                                        (C:real^N->bool) /\
                                                        (!(x:real^N) 
                                                             (y:real^N).
                                                             (m:real^N->real^N->real^N)
                                                             (k:real^N)
                                                             (x:real^N) =
                                                             (m:real^N->real^N->real^N)
                                                             (k:real^N)
                                                             (y:real^N)
                                                             ==> 
                                                             (x:real^N) =
                                                             (y:real^N)) /\
                                                        (IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
                                                        ((m:real^N->real^N->real^N)
                                                        (k:real^N))
                                                        ((IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
                                                         ((m:real^N->real^N->real^N)
                                                         (k:real^N))
                                                        (C:real^N->bool)) =
                                                        (C:real^N->bool) [312]
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,275,278,277,281,292,306,305,311;
                                                      qed
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (SET_RULE
     (parse_term
        "IMAGE f c SUBSET d /\\ IMAGE f d SUBSET c /\\\n   (!x y. f x = f y ==> x = y) /\\\n   IMAGE f (IMAGE f c) = c\n   ==> d = IMAGE f c"))),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,275,278,277,281,292,306,305,312;
                                                      (D:real^N->bool) =
                                                      (IMAGE:(real^N->real^N)->(real^N->bool)->real^N->bool)
                                                      ((m:real^N->real^N->real^N)
                                                      (k:real^N))
                                                      (C:real^N->bool) [313]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "IMAGE ((m:real^N->real^N->real^N) k) C SUBSET D /\\\n    IMAGE ((m:real^N->real^N->real^N) k) D SUBSET C")
  STRIP_ASSUME_TAC),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,275,278,277,281,292,303,304;
                                                    qed
                                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "D = IMAGE ((m:real^N->real^N->real^N) k) C")
  (fun th -> ASM_SIMP_TAC [th; DIM_INJECTIVE_LINEAR_IMAGE])),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,275,278,277,281,292,313;
                                                  qed
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "!x y. (m:real^N->real^N->real^N) k x = m k y <=> x = y")
  ASSUME_TAC),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,275,278,277,281,290,291;
                                                qed
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "linear((m:real^N->real^N->real^N) k)") ASSUME_TAC),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,275,278,277,279,280;
                                                (?(a:real^N).
                                                     (a:real^N) IN
                                                     (D:real^N->bool) /\
                                                     ~((a:real^N) =
                                                       (vec:num->real^N)
                                                       0))
                                                ==> (dim:(real^N->bool)->num)
                                                    (D:real^N->bool) =
                                                    2 [314]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "k:real^N") STRIP_ASSUME_TAC)),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,275,276;
                                                ~((D:real^N->bool) SUBSET
                                                  {(vec:num->real^N) 0})
                                                ==> (dim:(real^N->bool)->num)
                                                    (D:real^N->bool) =
                                                    2 [315]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [SET_RULE (parse_term "~(s SUBSET {z}) <=> ?a. a IN s /\\ ~(a = z)")]),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,275,314;
                                                (dim:(real^N->bool)->num)
                                                (D:real^N->bool) =
                                                2 [316]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [DIM_EQ_0]))),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,273,275,315;
                                                2 +
                                                (dim:(real^N->bool)->num)
                                                (D:real^N->bool) =
                                                4 [317]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "2 + d = 4 <=> d = 2")]),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,273,275,316;
                                                2 +
                                                (dim:(real^N->bool)->num)
                                                (D:real^N->bool) =
                                                4 \/
                                                2 +
                                                (dim:(real^N->bool)->num)
                                                (D:real^N->bool) IN
                                                {} [318]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ1_TAC),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,273,275,317;
                                              qed
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ2_TAC),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,273,275,318;
                                            qed
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [ADD_CLAUSES; IN_INSERT]),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,273,274;
                                            (dimindex:(N->bool)->num)
                                            (:N) =
                                            2 +
                                            (dim:(real^N->bool)->num)
                                            (D:real^N->bool)
                                            ==> (dimindex:(N->bool)->num)
                                                (:N) IN
                                                {2, 4} [319]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "dim(D:real^N->bool) = 0")),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,270,272;
                                            (dim:(real^N->bool)->num)
                                            ((C:real^N->bool) UNION
                                             (D:real^N->bool)) =
                                            2 +
                                            (dim:(real^N->bool)->num)
                                            (D:real^N->bool)
                                            ==> (dimindex:(N->bool)->num)
                                                (:N) IN
                                                {2, 4} [320]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "dim(C UNION D:real^N->bool) = dimindex(:N)")
  SUBST1_TAC),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,269,319;
                                            (dim:(real^N->bool)->num)
                                            ((C:real^N->bool) UNION
                                             (D:real^N->bool)) +
                                            (dim:(real^N->bool)->num)
                                            {(vec:num->real^N) 0} =
                                            2 +
                                            (dim:(real^N->bool)->num)
                                            (D:real^N->bool)
                                            ==> (dimindex:(N->bool)->num)
                                                (:N) IN
                                                {2, 4} [321]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [DIM_SING; ADD_CLAUSES]),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,320;
                                            (dim:(real^N->bool)->num)
                                            ((C:real^N->bool) UNION
                                             (D:real^N->bool)) +
                                            (dim:(real^N->bool)->num)
                                            ((C:real^N->bool) INTER
                                             (D:real^N->bool)) =
                                            2 +
                                            (dim:(real^N->bool)->num)
                                            (D:real^N->bool)
                                            ==> (dimindex:(N->bool)->num)
                                                (:N) IN
                                                {2, 4} [322]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "C INTER D:real^N->bool = {vec 0}") SUBST1_TAC),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,244,321;
                                            ((subspace:(real^N->bool)->bool)
                                             (C:real^N->bool) /\
                                             (subspace:(real^N->bool)->bool)
                                             (D:real^N->bool)
                                             ==> (dim:(real^N->bool)->num)
                                                 ((C:real^N->bool) UNION
                                                  (D:real^N->bool)) +
                                                 (dim:(real^N->bool)->num)
                                                 ((C:real^N->bool) INTER
                                                  (D:real^N->bool)) =
                                                 (dim:(real^N->bool)->num)
                                                 (C:real^N->bool) +
                                                 (dim:(real^N->bool)->num)
                                                 (D:real^N->bool))
                                            ==> (dimindex:(N->bool)->num)
                                                (:N) IN
                                                {2, 4} [323]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,322;
                                          qed
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL [parse_term "C:real^N->bool"; parse_term "D:real^N->bool"]
     DIM_UNION_INTER)),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,240,239,238,323;
                                          (vec:num->real^N) 0 IN
                                          (D:real^N->bool) /\
                                          (!(x:real^N) (y:real^N).
                                               (x:real^N) IN
                                               (D:real^N->bool) /\
                                               (y:real^N) IN
                                               (D:real^N->bool)
                                               ==> (vector_add:real^N->real^N->real^N)
                                                   (x:real^N)
                                                   (y:real^N) IN
                                                   (D:real^N->bool)) /\
                                          (!(c:real) (x:real^N).
                                               (x:real^N) IN
                                               (D:real^N->bool)
                                               ==> (c:real) %
                                                   (x:real^N) IN
                                                   (D:real^N->bool))
                                          ==> (dimindex:(N->bool)->num)
                                              (:N) IN
                                              {2, 4} [324]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,237;
                                          (subspace:(real^N->bool)->bool)
                                          (D:real^N->bool)
                                          ==> (dimindex:(N->bool)->num)
                                              (:N) IN
                                              {2, 4} [325]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [subspace]),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,324;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (ASSUME (parse_term "subspace(D:real^N->bool)"))),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,236,235,325;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "subspace(C:real^N->bool) /\\ subspace(D:real^N->bool)")
  STRIP_ASSUME_TAC),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,227,233,234;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC
  (parse_term "D = {x | --((m:real^N->real^N->real^N) i x) = m x i}")),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,225,226;
                                    (dimindex:(N->bool)->num) (:N) IN
                                    {2, 4} [326]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "{x | (m:real^N->real^N->real^N) i x = m x i} = C")
  ASSUME_TAC),5,4,3,10,9,8,7,13,12,19,80,83,203,202,200,199,198,197,196,195,194,193,192,223,224;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) ((o) (K ALL_TAC) (check (free_in (parse_term "j:real^N")))) concl))),5,4,3,10,9,8,7,13,12,19,26,80,83,203,202,201,200,199,198,197,196,195,194,193,192,326;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "span{j:real^N,e} = span{i,e}") SUBST_ALL_TAC),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,125,172,171,182,185,190,191;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(i:real^N = vec 0)") ASSUME_TAC),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,125,172,171,182,183,184;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(i IN span {e:real^N})") ASSUME_TAC),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,125,172,171,180,181;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "?i. i IN C /\\ (m:real^N->real^N->real^N) i i = --e")
  STRIP_ASSUME_TAC),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,125,169,170;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!x y:real^N. x IN C /\\ y IN C ==> m x y IN C")
  ASSUME_TAC),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,101,123,124;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "dim(C:real^N->bool) = 2") ASSUME_TAC),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,95,94,93,99,100;
                      (vec:num->real^N) 0 IN (C:real^N->bool) /\
                      (!(x:real^N) (y:real^N).
                           (x:real^N) IN (C:real^N->bool) /\
                           (y:real^N) IN (C:real^N->bool)
                           ==> (vector_add:real^N->real^N->real^N)
                               (x:real^N)
                               (y:real^N) IN
                               (C:real^N->bool)) /\
                      (!(c:real) (x:real^N).
                           (x:real^N) IN (C:real^N->bool)
                           ==> (c:real) % (x:real^N) IN
                               (C:real^N->bool))
                      ==> (dimindex:(N->bool)->num) (:N) IN {2, 4} [327]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""] 1 (STRIP_TAC),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,92;
                      (subspace:(real^N->bool)->bool) (C:real^N->bool)
                      ==> (dimindex:(N->bool)->num) (:N) IN {2, 4} [328]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""] 1 (REWRITE_TAC [subspace]),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,327;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "subspace(C:real^N->bool)") MP_TAC),5,4,3,10,9,8,7,13,12,19,26,80,83,85,90,89,91,328;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""] 2 (SUBGOAL_THEN (parse_term "(e:real^N) IN C /\\ j IN C") STRIP_ASSUME_TAC),5,4,3,10,9,8,7,13,12,19,26,80,83,85,87,88;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""] 1 (ABBREV_TAC (parse_term "C = span{j:real^N,e}")),5,4,3,10,9,8,7,13,12,19,26,80,83,84;
              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"] 2 (SUBGOAL_THEN
  (parse_term
     "(!x. (m:real^N->real^N->real^N) x (vec 0) = vec 0) /\\\n    (!x. (m:real^N->real^N->real^N) (vec 0) x = vec 0)")
  ASSUME_TAC),5,4,3,10,9,8,7,13,12,19,26,80,81,82;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!s. (!x y. x IN s /\\ y IN s ==> (m:real^N->real^N->real^N) x y = m y x)\n        ==> dim s <= 2")
  (LABEL_TAC "*")),5,4,3,10,9,8,7,13,12,19,26,27,79;
            (?(x:real^N).
                 ~((x:real^N) IN
                   (span:(real^N->bool)->real^N->bool) {(e:real^N)}))
            ==> (dimindex:(N->bool)->num) (:N) IN {2, 4} [329]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "j:real^N"))),5,4,3,10,9,8,7,13,12,19,25;
            (dimindex:(N->bool)->num) (:N) IN {2, 4} [330]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC
     (MATCH_MP (SET_RULE (parse_term "~(s = UNIV) ==> ?x. ~(x IN s)"))))),5,4,3,10,9,8,7,13,12,19,24,329;
            (dimindex:(N->bool)->num) (:N) = 1 \/
            (dimindex:(N->bool)->num) (:N) IN {2, 4} [331]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ2_TAC),5,4,3,10,9,8,7,13,12,19,24,330;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [IN_INSERT]),5,4,3,10,9,8,7,13,12,19,24,331;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "span {e} = (:real^N)")),5,4,3,10,9,8,7,13,12,19,20,23;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(e:real^N = vec 0)") ASSUME_TAC),5,4,3,10,9,8,7,13,12,17,18;
      (?(e:real^N).
           (!(x:real^N).
                (m:real^N->real^N->real^N) (e:real^N) (x:real^N) =
                (x:real^N)) /\
           (!(x:real^N).
                (m:real^N->real^N->real^N) (x:real^N) (e:real^N) =
                (x:real^N)))
      ==> (dimindex:(N->bool)->num) (:N) IN {1, 2, 4} [332]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "e:real^N") STRIP_ASSUME_TAC)),5,4,3,10,9,8,7,11;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,10,9,8,7,332;
    ((!(x:real^N) (x':real^N) (y:real^N).
    (m:real^N->real^N->real^N) (x:real^N)
    ((vector_add:real^N->real^N->real^N) (x':real^N) (y:real^N)) =
    (vector_add:real^N->real^N->real^N)
    ((m:real^N->real^N->real^N) (x:real^N) (x':real^N))
    ((m:real^N->real^N->real^N) (x:real^N) (y:real^N))) /\
    (!(x:real^N) (c:real) (x':real^N).
    (m:real^N->real^N->real^N) (x:real^N) ((c:real) % (x':real^N)) =
    (c:real) % (m:real^N->real^N->real^N) (x:real^N) (x':real^N))) /\
    (!(y:real^N) (x:real^N) (y':real^N).
    (m:real^N->real^N->real^N)
    ((vector_add:real^N->real^N->real^N) (x:real^N) (y':real^N))
    (y:real^N) =
    (vector_add:real^N->real^N->real^N)
    ((m:real^N->real^N->real^N) (x:real^N) (y:real^N))
    ((m:real^N->real^N->real^N) (y':real^N) (y:real^N))) /\
    (!(y:real^N) (c:real) (x:real^N).
    (m:real^N->real^N->real^N) ((c:real) % (x:real^N)) (y:real^N) =
    (c:real) % (m:real^N->real^N->real^N) (x:real^N) (y:real^N))
    ==> ((bilinear:(real^N->real^N->real^N)->bool) (m:real^N->real^N->real^N) /\
    (!(x:real^N) (y:real^N) (z:real^N).
    (m:real^N->real^N->real^N)
    ((m:real^N->real^N->real^N) (x:real^N) (y:real^N))
    (z:real^N) =
    (m:real^N->real^N->real^N) (x:real^N)
    ((m:real^N->real^N->real^N) (y:real^N) (z:real^N))) /\
    (!(x:real^N) (y:real^N).
    (m:real^N->real^N->real^N) (x:real^N) (y:real^N) =
    (vec:num->real^N) 0
    ==> (x:real^N) = (vec:num->real^N) 0 \/
        (y:real^N) = (vec:num->real^N) 0)
    ==> (?(e:real^N).
        (!(x:real^N).
             (m:real^N->real^N->real^N) (e:real^N) (x:real^N) =
             (x:real^N)) /\
        (!(x:real^N).
             (m:real^N->real^N->real^N) (x:real^N) (e:real^N) =
             (x:real^N))))
    ==> (dimindex:(N->bool)->num) (:N) IN {1, 2, 4} [333]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),5,4,3,6;
    (!(x:real^N).
    (linear:(real^N->real^N)->bool)
    (\(y:real^N). (m:real^N->real^N->real^N) (x:real^N) (y:real^N))) /\
    (!(y:real^N).
    (linear:(real^N->real^N)->bool)
    (\(x:real^N). (m:real^N->real^N->real^N) (x:real^N) (y:real^N)))
    ==> ((bilinear:(real^N->real^N->real^N)->bool) (m:real^N->real^N->real^N) /\
    (!(x:real^N) (y:real^N) (z:real^N).
    (m:real^N->real^N->real^N)
    ((m:real^N->real^N->real^N) (x:real^N) (y:real^N))
    (z:real^N) =
    (m:real^N->real^N->real^N) (x:real^N)
    ((m:real^N->real^N->real^N) (y:real^N) (z:real^N))) /\
    (!(x:real^N) (y:real^N).
    (m:real^N->real^N->real^N) (x:real^N) (y:real^N) =
    (vec:num->real^N) 0
    ==> (x:real^N) = (vec:num->real^N) 0 \/
        (y:real^N) = (vec:num->real^N) 0)
    ==> (?(e:real^N).
        (!(x:real^N).
             (m:real^N->real^N->real^N) (e:real^N) (x:real^N) =
             (x:real^N)) /\
        (!(x:real^N).
             (m:real^N->real^N->real^N) (x:real^N) (e:real^N) =
             (x:real^N))))
    ==> (dimindex:(N->bool)->num) (:N) IN {1, 2, 4} [334]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [linear; FORALL_AND_THM]),5,4,3,333;
    ((bilinear:(real^N->real^N->real^N)->bool) (m:real^N->real^N->real^N) /\
    (!(x:real^N) (y:real^N) (z:real^N).
    (m:real^N->real^N->real^N)
    ((m:real^N->real^N->real^N) (x:real^N) (y:real^N))
    (z:real^N) =
    (m:real^N->real^N->real^N) (x:real^N)
    ((m:real^N->real^N->real^N) (y:real^N) (z:real^N))) /\
    (!(x:real^N) (y:real^N).
    (m:real^N->real^N->real^N) (x:real^N) (y:real^N) = (vec:num->real^N) 0
    ==> (x:real^N) = (vec:num->real^N) 0 \/
    (y:real^N) = (vec:num->real^N) 0)
    ==> (?(e:real^N).
    (!(x:real^N).
         (m:real^N->real^N->real^N) (e:real^N) (x:real^N) = (x:real^N)) /\
    (!(x:real^N).
         (m:real^N->real^N->real^N) (x:real^N) (e:real^N) = (x:real^N))))
    ==> (dimindex:(N->bool)->num) (:N) IN {1, 2, 4} [335]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [bilinear]))),5,4,3,334;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC
  (ISPEC (parse_term "m:real^N->real^N->real^N")
     ASSOCIATIVE_DIVISION_ALGEBRA_HAS_IDENTITY)),5,4,3,335;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

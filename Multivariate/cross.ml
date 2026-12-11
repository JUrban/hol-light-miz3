(* ========================================================================= *)
(* Cross products in real^3.                                                 *)
(* ========================================================================= *)

needs "Multivariate/topology.ml";;

prioritize_vector();;

(* ------------------------------------------------------------------------- *)
(* The definition.                                                           *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("cross",(20,"right"));;

let cross = new_definition
 `(a:real^3) cross (b:real^3) =
    vector [a$2 * b$3 - a$3 * b$2;
            a$3 * b$1 - a$1 * b$3;
            a$1 * b$2 - a$2 * b$1] :real^3`;;

(* ------------------------------------------------------------------------- *)
(* Some simple automation.                                                   *)
(* ------------------------------------------------------------------------- *)

let VEC3_TAC =
  SIMP_TAC[CART_EQ; LAMBDA_BETA; FORALL_3; SUM_3; DIMINDEX_3; VECTOR_3;
           vector_add; vec; dot; cross; orthogonal; basis; DET_3;
           vector_neg; vector_sub; vector_mul; ARITH] THEN
  CONV_TAC REAL_RING;;

let VEC3_RULE tm = prove(tm,VEC3_TAC);;

(* ------------------------------------------------------------------------- *)
(* Basic lemmas.                                                             *)
(* ------------------------------------------------------------------------- *)

let ORTHOGONAL_CROSS = Miz3_inline.prove
 (`!x y. orthogonal (x cross y) x /\ orthogonal (x cross y) y /\
         orthogonal x (x cross y) /\ orthogonal y (x cross y)`,
  ("@binding:Multivariate/cross.ml:37:4:ORTHOGONAL_CROSS:0", {miz|!x y. (orthogonal (x cross y) x /\
orthogonal (x cross y) y /\
orthogonal x (x cross y) /\
orthogonal y (x cross y)) by VEC3_TAC;
|miz}));;

let CROSS_LZERO = Miz3_inline.prove
 (`!x. (vec 0) cross x = vec 0`,
  ("@binding:Multivariate/cross.ml:42:4:CROSS_LZERO:0", {miz|forall x. vec 0 cross x = vec 0 by VEC3_TAC;
|miz}));;

let CROSS_RZERO = Miz3_inline.prove
 (`!x. x cross (vec 0) = vec 0`,
  ("@binding:Multivariate/cross.ml:46:4:CROSS_RZERO:0", {miz|forall x. x cross vec 0 = vec 0 by VEC3_TAC;
|miz}));;

let CROSS_SKEW = Miz3_inline.prove
 (`!x y. (x cross y) = --(y cross x)`,
  ("@binding:Multivariate/cross.ml:50:4:CROSS_SKEW:0", {miz|forall x y. x cross y = --(y cross x) by VEC3_TAC;
|miz}));;

let CROSS_REFL = Miz3_inline.prove
 (`!x. x cross x = vec 0`,
  ("@binding:Multivariate/cross.ml:54:4:CROSS_REFL:0", {miz|forall x. x cross x = vec 0 by VEC3_TAC;
|miz}));;

let CROSS_LADD = Miz3_inline.prove
 (`!x y z. (x + y) cross z = (x cross z) + (y cross z)`,
  ("@binding:Multivariate/cross.ml:58:4:CROSS_LADD:0", {miz|forall x y z. (x + y) cross z = x cross z + y cross z by VEC3_TAC;
|miz}));;

let CROSS_RADD = Miz3_inline.prove
 (`!x y z. x cross (y + z) = (x cross y) + (x cross z)`,
  ("@binding:Multivariate/cross.ml:62:4:CROSS_RADD:0", {miz|forall x y z. x cross (y + z) = x cross y + x cross z by VEC3_TAC;
|miz}));;

let CROSS_LMUL = Miz3_inline.prove
 (`!c x y. (c % x) cross y = c % (x cross y)`,
  ("@binding:Multivariate/cross.ml:66:4:CROSS_LMUL:0", {miz|forall c x y. c % x cross y = c % (x cross y) by VEC3_TAC;
|miz}));;

let CROSS_RMUL = Miz3_inline.prove
 (`!c x y. x cross (c % y) = c % (x cross y)`,
  ("@binding:Multivariate/cross.ml:70:4:CROSS_RMUL:0", {miz|forall c x y. x cross c % y = c % (x cross y) by VEC3_TAC;
|miz}));;

let CROSS_LNEG = Miz3_inline.prove
 (`!x y. (--x) cross y = --(x cross y)`,
  ("@binding:Multivariate/cross.ml:74:4:CROSS_LNEG:0", {miz|forall x y. --x cross y = --(x cross y) by VEC3_TAC;
|miz}));;

let CROSS_RNEG = Miz3_inline.prove
 (`!x y. x cross (--y) = --(x cross y)`,
  ("@binding:Multivariate/cross.ml:78:4:CROSS_RNEG:0", {miz|forall x y. x cross --y = --(x cross y) by VEC3_TAC;
|miz}));;

let CROSS_LSUB = Miz3_inline.prove
 (`!x y z. (x - y) cross z = x cross z - y cross z`,
  ("@binding:Multivariate/cross.ml:82:4:CROSS_LSUB:0", {miz|forall x y z. (x - y) cross z = x cross z - y cross z by VEC3_TAC;
|miz}));;

let CROSS_RSUB = Miz3_inline.prove
 (`!x y z. x cross (y - z) = x cross y - x cross z`,
  ("@binding:Multivariate/cross.ml:86:4:CROSS_RSUB:0", {miz|forall x y z. x cross (y - z) = x cross y - x cross z by VEC3_TAC;
|miz}));;

let CROSS_JACOBI = Miz3_inline.prove
 (`!x y z.
    x cross (y cross z) + y cross (z cross x) + z cross (x cross y) = vec 0`,
  ("@binding:Multivariate/cross.ml:90:4:CROSS_JACOBI:0", {miz|forall x y z.
    x cross y cross z + y cross z cross x + z cross x cross y = vec 0 by VEC3_TAC;
|miz}));;

let CROSS_LAGRANGE = Miz3_inline.prove
 (`!x y z. x cross (y cross z) = (x dot z) % y - (x dot y) % z`,
  ("@binding:Multivariate/cross.ml:95:4:CROSS_LAGRANGE:0", {miz|forall x y z. x cross y cross z = (x dot z) % y - (x dot y) % z by VEC3_TAC;
|miz}));;

let CROSS_TRIPLE = Miz3_inline.prove
 (`!x y z.  (x cross y) dot z = (y cross z) dot x`,
  ("@binding:Multivariate/cross.ml:99:4:CROSS_TRIPLE:0", {miz|forall x y z. (x cross y) dot z = (y cross z) dot x by VEC3_TAC;
|miz}));;

let DOT_CROSS_SELF = Miz3_inline.prove
 (`(!x y. x dot (x cross y) = &0) /\
   (!x y. x dot (y cross x) = &0) /\
   (!x y. (x cross y) dot y = &0) /\
   (!x y. (y cross x) dot y = &0)`,
  ("@binding:Multivariate/cross.ml:103:4:DOT_CROSS_SELF:0", {miz|(forall x y. x dot (x cross y) = &0) /\
(forall x y. x dot (y cross x) = &0) /\
(forall x y. (x cross y) dot y = &0) /\
(forall x y. (y cross x) dot y = &0) by VEC3_TAC;
|miz}));;

let CROSS_COMPONENTS = Miz3_inline.prove
 (`!x y. (x cross y)$1 = x$2 * y$3 - y$2 * x$3 /\
         (x cross y)$2 = x$3 * y$1 - y$3 * x$1 /\
         (x cross y)$3 = x$1 * y$2 - y$1 * x$2`,
  ("@binding:Multivariate/cross.ml:110:4:CROSS_COMPONENTS:0", {miz|forall x y.
    (x cross y)$1 = x$2 * y$3 - y$2 * x$3 /\
    (x cross y)$2 = x$3 * y$1 - y$3 * x$1 /\
    (x cross y)$3 = x$1 * y$2 - y$1 * x$2 by VEC3_TAC;
|miz}));;

let CROSS_BASIS = Miz3_inline.prove
 (`(basis 1) cross (basis 2) = basis 3 /\
   (basis 2) cross (basis 1) = --(basis 3) /\
   (basis 2) cross (basis 3) = basis 1 /\
   (basis 3) cross (basis 2) = --(basis 1) /\
   (basis 3) cross (basis 1) = basis 2 /\
   (basis 1) cross (basis 3) = --(basis 2)`,
  ("@binding:Multivariate/cross.ml:116:4:CROSS_BASIS:0", {miz|basis 1 cross basis 2 = basis 3 /\
basis 2 cross basis 1 = --basis 3 /\
basis 2 cross basis 3 = basis 1 /\
basis 3 cross basis 2 = --basis 1 /\
basis 3 cross basis 1 = basis 2 /\
basis 1 cross basis 3 = --basis 2 by VEC3_TAC;
|miz}));;

let CROSS_BASIS_NONZERO = Miz3_inline.prove
 (`!u. ~(u = vec 0)
       ==> ~(u cross basis 1 = vec 0) \/
           ~(u cross basis 2 = vec 0) \/
           ~(u cross basis 3 = vec 0)`,
  ("@binding:Multivariate/cross.ml:125:4:CROSS_BASIS_NONZERO:0", {miz|!u. (~(u = vec 0)
==> ~(u cross basis 1 = vec 0) \/
    ~(u cross basis 2 = vec 0) \/
    ~(u cross basis 3 = vec 0)) by VEC3_TAC;
|miz}));;

let CROSS_DOT_CANCEL = Miz3_inline.prove
 (`!x y z.
     x dot y = x dot z /\ x cross y = x cross z /\ ~(x = vec 0) ==> y = z`,
  ("@binding:Multivariate/cross.ml:132:4:CROSS_DOT_CANCEL:0", {miz|forall x y z.
    x dot y = x dot z /\ x cross y = x cross z /\ ~(x = vec 0)
    ==> y = z
proof
  forall x y z.
      x dot y = x dot z /\
      x cross y - x cross z = vec 0 /\
      ~(x - vec 0 = vec 0)
      ==> y - z = vec 0 [sufficient] by (REWRITE_TAC [GSYM DOT_EQ_0] THEN VEC3_TAC);
qed by ONCE_REWRITE_TAC [GSYM VECTOR_SUB_EQ], sufficient;
|miz}));;

let NORM_CROSS_DOT = Miz3_inline.prove
 (`!x y. norm(x cross y) pow 2 + (x dot y) pow 2 = (norm(x) * norm y) pow 2`,
  ("@binding:Multivariate/cross.ml:138:4:NORM_CROSS_DOT:0", {miz|forall x y.
    norm (x cross y) pow 2 + (x dot y) pow 2 = (norm x * norm y) pow 2 by (REWRITE_TAC [REAL_POW_MUL; NORM_POW_2] THEN VEC3_TAC);
|miz}));;

let DOT_CROSS_DET = Miz3_inline.prove
 (`!x y z. x dot (y cross z) = det(vector[x;y;z]:real^3^3)`,
  ("@binding:Multivariate/cross.ml:142:4:DOT_CROSS_DET:0", {miz|forall x y z. x dot (y cross z) = det (vector [x; y; z]) by VEC3_TAC;
|miz}));;

let CROSS_CROSS_DET = Miz3_inline.prove
 (`!w x y z. (w cross x) cross (y cross z) =
                det(vector[w;x;z]:real^3^3) % y -
                det(vector[w;x;y]:real^3^3) % z`,
  ("@binding:Multivariate/cross.ml:146:4:CROSS_CROSS_DET:0", {miz|forall w x y z.
    (w cross x) cross y cross z =
    det (vector [w; x; z]) % y - det (vector [w; x; y]) % z by VEC3_TAC;
|miz}));;

let DOT_CROSS = Miz3_inline.prove
 (`!w x y z. (w cross x) dot (y cross z) =
                (w dot y) * (x dot z) - (w dot z) * (x dot y)`,
  ("@binding:Multivariate/cross.ml:152:4:DOT_CROSS:0", {miz|forall w x y z.
    (w cross x) dot (y cross z) =
    (w dot y) * (x dot z) - (w dot z) * (x dot y) by VEC3_TAC;
|miz}));;

let NORM_CROSS = Miz3_inline.prove
 (`!x y. norm(x cross y) pow 2 =
           norm(x) pow 2 * norm(y) pow 2 - (x dot y) pow 2`,
  ("@binding:Multivariate/cross.ml:157:4:NORM_CROSS:0", {miz|forall x y.
    norm (x cross y) pow 2 =
    norm x pow 2 * norm y pow 2 - (x dot y) pow 2 by (REWRITE_TAC [NORM_POW_2] THEN VEC3_TAC);
|miz}));;

let CROSS_EQ_0 = Miz3_inline.prove
 (`!x y. x cross y = vec 0 <=> collinear{vec 0,x,y}`,
  ("@binding:Multivariate/cross.ml:162:4:CROSS_EQ_0:0", {miz|forall x y. x cross y = vec 0 <=> collinear {vec 0, x, y}
proof
  let x y be real^3;
  (norm x * norm y) pow 2 = (x dot y) pow 2 <=> collinear {vec 0, x, y} [sufficient3] by (REWRITE_TAC [GSYM REAL_EQ_SQUARE_ABS; GSYM NORM_CAUCHY_SCHWARZ_EQUAL] THEN SIMP_TAC [real_abs; REAL_LE_MUL; NORM_POS_LE; EQ_SYM_EQ]);
  norm (x cross y) pow 2 = &0 <=> collinear {vec 0, x, y} [sufficient2] by REWRITE_TAC [NORM_CROSS; REAL_SUB_0; GSYM REAL_POW_MUL], sufficient3;
  norm (x cross y) = &0 <=> collinear {vec 0, x, y} [sufficient] by ONCE_REWRITE_TAC [REAL_RING `x = &0 <=> x pow 2 = &0`], sufficient2;
qed by REWRITE_TAC [GSYM NORM_EQ_0], sufficient;
|miz}));;

let CROSS_0 = Miz3_inline.prove
 (`(!x. vec 0 cross x = vec 0) /\
   (!x. x cross vec 0 = vec 0)`,
  ("@binding:Multivariate/cross.ml:170:4:CROSS_0:0", {miz|(forall x. vec 0 cross x = vec 0) /\ (forall x. x cross vec 0 = vec 0) by VEC3_TAC;
|miz}));;

let CROSS_EQ_SELF = Miz3_inline.prove
 (`(!x y. x cross y = x <=> x = vec 0) /\
   (!x y. x cross y = y <=> y = vec 0)`,
  ("@binding:Multivariate/cross.ml:175:4:CROSS_EQ_SELF:0", {miz|(forall x y. x cross y = x <=> x = vec 0) /\
(forall x y. x cross y = y <=> y = vec 0) by MESON_TAC [ORTHOGONAL_CROSS; CROSS_0; ORTHOGONAL_REFL];
|miz}));;

let NORM_AND_CROSS_EQ_0 = Miz3_inline.prove
 (`!x y. x dot y = &0 /\ x cross y = vec 0 <=> x = vec 0 \/ y = vec 0`,
  ("@binding:Multivariate/cross.ml:180:4:NORM_AND_CROSS_EQ_0:0", {miz|forall x y.
    x dot y = &0 /\ x cross y = vec 0 <=> x = vec 0 \/ y = vec 0
proof
  let x y be real^3;
  cases;
  suppose x = vec 0 [case_hyp];
  qed by ASM_REWRITE_TAC [CROSS_0; DOT_LZERO], case_hyp;
  suppose ~(x = vec 0) [case_hyp2];
    x dot y = &0 /\ x cross y = vec 0 <=> y = vec 0 [sufficient]
    proof
      cases;
      suppose y = vec 0 [case_hyp3];
      qed by ASM_REWRITE_TAC [CROSS_0; DOT_RZERO], case_hyp3;
      suppose ~(y = vec 0) [case_hyp4];
        now [sufficient3]
          assume x dot y = &0 [hyp];
          thus x cross y = vec 0 ==> false by (ASM_REWRITE_TAC [GSYM DOT_EQ_0; DOT_CROSS; REAL_MUL_LZERO] THEN ASM_REWRITE_TAC [REAL_SUB_RZERO; REAL_ENTIRE; DOT_EQ_0]), case_hyp2, case_hyp4, hyp;
        end;
        ~(x dot y = &0 /\ x cross y = vec 0) [sufficient2] by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), case_hyp2, case_hyp4, sufficient3;
      qed by ASM_REWRITE_TAC [CROSS_0; DOT_RZERO], case_hyp2, case_hyp4, sufficient2;
    end;
  qed by ASM_REWRITE_TAC [CROSS_0; DOT_LZERO], case_hyp2, sufficient;
end;
|miz}));;

let BILINEAR_CROSS = Miz3_inline.prove
 (`bilinear(cross)`,
  ("@binding:Multivariate/cross.ml:189:4:BILINEAR_CROSS:0", {miz|bilinear (cross) by REWRITE_TAC
  [linear; bilinear; CROSS_LADD; CROSS_RADD; CROSS_LMUL; CROSS_RMUL];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Preservation by rotation, or other orthogonal transformation up to sign.  *)
(* ------------------------------------------------------------------------- *)

let CROSS_MATRIX_MUL = Miz3_inline.prove
 (`!A x y. transp A ** ((A ** x) cross (A ** y)) = det A % (x cross y)`,
  ("@binding:Multivariate/cross.ml:198:4:CROSS_MATRIX_MUL:0", {miz|forall A x y.
    transp A ** ((A ** x) cross (A ** y)) = det A % (x cross y)
proof
  (((!) :(real^3^3->bool)->bool)
   (\(A :real^3^3).
    (((!) :(real^3->bool)->bool)
     (\(x :real^3).
      (((!) :(real^3->bool)->bool)
       (\(y :real^3).
        ((((/\) :bool->bool->bool)
          ((((=) :real->real->bool)
            (((real_add :real->real->real)
              (((real_mul :real->real->real)
                (((($) :real^3->num->real)
                  (((($) :real^3^3->num->real^3) (A :real^3^3))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
               (((real_sub :real->real->real)
                 (((real_mul :real->real->real)
                   (((real_add :real->real->real)
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3) (A :real^3^3))
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))))
                      (((($) :real^3->num->real) (x :real^3))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                    (((real_add :real->real->real)
                      (((real_mul :real->real->real)
                        (((($) :real^3->num->real)
                          (((($) :real^3^3->num->real^3) (A :real^3^3))
                           ((NUMERAL :num->num)
                            ((BIT0 :num->num)
                             ((BIT1 :num->num) (_0 :num))))))
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       (((($) :real^3->num->real) (x :real^3))
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3) (A :real^3^3))
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      (((($) :real^3->num->real) (x :real^3))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                  (((real_add :real->real->real)
                    (((real_mul :real->real->real)
                      (((($) :real^3->num->real)
                        (((($) :real^3^3->num->real^3) (A :real^3^3))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                     (((($) :real^3->num->real) (y :real^3))
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                   (((real_add :real->real->real)
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3) (A :real^3^3))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      (((($) :real^3->num->real) (y :real^3))
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                    (((real_mul :real->real->real)
                      (((($) :real^3->num->real)
                        (((($) :real^3^3->num->real^3) (A :real^3^3))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     (((($) :real^3->num->real) (y :real^3))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))))
                (((real_mul :real->real->real)
                  (((real_add :real->real->real)
                    (((real_mul :real->real->real)
                      (((($) :real^3->num->real)
                        (((($) :real^3^3->num->real^3) (A :real^3^3))
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                     (((($) :real^3->num->real) (y :real^3))
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                   (((real_add :real->real->real)
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3) (A :real^3^3))
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      (((($) :real^3->num->real) (y :real^3))
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                    (((real_mul :real->real->real)
                      (((($) :real^3->num->real)
                        (((($) :real^3^3->num->real^3) (A :real^3^3))
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     (((($) :real^3->num->real) (y :real^3))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                 (((real_add :real->real->real)
                   (((real_mul :real->real->real)
                     (((($) :real^3->num->real)
                       (((($) :real^3^3->num->real^3) (A :real^3^3))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                    (((($) :real^3->num->real) (x :real^3))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (((real_add :real->real->real)
                    (((real_mul :real->real->real)
                      (((($) :real^3->num->real)
                        (((($) :real^3^3->num->real^3) (A :real^3^3))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     (((($) :real^3->num->real) (x :real^3))
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                   (((real_mul :real->real->real)
                     (((($) :real^3->num->real)
                       (((($) :real^3^3->num->real^3) (A :real^3^3))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    (((($) :real^3->num->real) (x :real^3))
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
             (((real_add :real->real->real)
               (((real_mul :real->real->real)
                 (((($) :real^3->num->real)
                   (((($) :real^3^3->num->real^3) (A :real^3^3))
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                (((real_sub :real->real->real)
                  (((real_mul :real->real->real)
                    (((real_add :real->real->real)
                      (((real_mul :real->real->real)
                        (((($) :real^3->num->real)
                          (((($) :real^3^3->num->real^3) (A :real^3^3))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num)
                             ((BIT1 :num->num) (_0 :num))))))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))))
                       (((($) :real^3->num->real) (x :real^3))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num))))))
                     (((real_add :real->real->real)
                       (((real_mul :real->real->real)
                         (((($) :real^3->num->real)
                           (((($) :real^3^3->num->real^3) (A :real^3^3))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        (((($) :real^3->num->real) (x :real^3))
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                      (((real_mul :real->real->real)
                        (((($) :real^3->num->real)
                          (((($) :real^3^3->num->real^3) (A :real^3^3))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num)
                             ((BIT1 :num->num) (_0 :num))))))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       (((($) :real^3->num->real) (x :real^3))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                   (((real_add :real->real->real)
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3) (A :real^3^3))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))))
                      (((($) :real^3->num->real) (y :real^3))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                    (((real_add :real->real->real)
                      (((real_mul :real->real->real)
                        (((($) :real^3->num->real)
                          (((($) :real^3^3->num->real^3) (A :real^3^3))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))))
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       (((($) :real^3->num->real) (y :real^3))
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3) (A :real^3^3))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      (((($) :real^3->num->real) (y :real^3))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))))
                 (((real_mul :real->real->real)
                   (((real_add :real->real->real)
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3) (A :real^3^3))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))))
                      (((($) :real^3->num->real) (y :real^3))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                    (((real_add :real->real->real)
                      (((real_mul :real->real->real)
                        (((($) :real^3->num->real)
                          (((($) :real^3^3->num->real^3) (A :real^3^3))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num)
                             ((BIT1 :num->num) (_0 :num))))))
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       (((($) :real^3->num->real) (y :real^3))
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3) (A :real^3^3))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      (((($) :real^3->num->real) (y :real^3))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                  (((real_add :real->real->real)
                    (((real_mul :real->real->real)
                      (((($) :real^3->num->real)
                        (((($) :real^3^3->num->real^3) (A :real^3^3))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                     (((($) :real^3->num->real) (x :real^3))
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                   (((real_add :real->real->real)
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3) (A :real^3^3))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))))
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      (((($) :real^3->num->real) (x :real^3))
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                    (((real_mul :real->real->real)
                      (((($) :real^3->num->real)
                        (((($) :real^3^3->num->real^3) (A :real^3^3))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     (((($) :real^3->num->real) (x :real^3))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
              (((real_mul :real->real->real)
                (((($) :real^3->num->real)
                  (((($) :real^3^3->num->real^3) (A :real^3^3))
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
               (((real_sub :real->real->real)
                 (((real_mul :real->real->real)
                   (((real_add :real->real->real)
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3) (A :real^3^3))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))))
                      (((($) :real^3->num->real) (x :real^3))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                    (((real_add :real->real->real)
                      (((real_mul :real->real->real)
                        (((($) :real^3->num->real)
                          (((($) :real^3^3->num->real^3) (A :real^3^3))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))))
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       (((($) :real^3->num->real) (x :real^3))
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3) (A :real^3^3))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      (((($) :real^3->num->real) (x :real^3))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                  (((real_add :real->real->real)
                    (((real_mul :real->real->real)
                      (((($) :real^3->num->real)
                        (((($) :real^3^3->num->real^3) (A :real^3^3))
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                     (((($) :real^3->num->real) (y :real^3))
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                   (((real_add :real->real->real)
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3) (A :real^3^3))
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      (((($) :real^3->num->real) (y :real^3))
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                    (((real_mul :real->real->real)
                      (((($) :real^3->num->real)
                        (((($) :real^3^3->num->real^3) (A :real^3^3))
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     (((($) :real^3->num->real) (y :real^3))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))))
                (((real_mul :real->real->real)
                  (((real_add :real->real->real)
                    (((real_mul :real->real->real)
                      (((($) :real^3->num->real)
                        (((($) :real^3^3->num->real^3) (A :real^3^3))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                     (((($) :real^3->num->real) (y :real^3))
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                   (((real_add :real->real->real)
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3) (A :real^3^3))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))))
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      (((($) :real^3->num->real) (y :real^3))
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                    (((real_mul :real->real->real)
                      (((($) :real^3->num->real)
                        (((($) :real^3^3->num->real^3) (A :real^3^3))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     (((($) :real^3->num->real) (y :real^3))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                 (((real_add :real->real->real)
                   (((real_mul :real->real->real)
                     (((($) :real^3->num->real)
                       (((($) :real^3^3->num->real^3) (A :real^3^3))
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                    (((($) :real^3->num->real) (x :real^3))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (((real_add :real->real->real)
                    (((real_mul :real->real->real)
                      (((($) :real^3->num->real)
                        (((($) :real^3^3->num->real^3) (A :real^3^3))
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     (((($) :real^3->num->real) (x :real^3))
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                   (((real_mul :real->real->real)
                     (((($) :real^3->num->real)
                       (((($) :real^3^3->num->real^3) (A :real^3^3))
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    (((($) :real^3->num->real) (x :real^3))
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))))
           (((real_mul :real->real->real)
             (((real_add :real->real->real)
               (((real_mul :real->real->real)
                 (((($) :real^3->num->real)
                   (((($) :real^3^3->num->real^3) (A :real^3^3))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                (((real_mul :real->real->real)
                  (((($) :real^3->num->real)
                    (((($) :real^3^3->num->real^3) (A :real^3^3))
                     ((NUMERAL :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (((($) :real^3->num->real)
                   (((($) :real^3^3->num->real^3) (A :real^3^3))
                    ((NUMERAL :num->num)
                     ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((NUMERAL :num->num)
                   ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))
              (((real_add :real->real->real)
                (((real_mul :real->real->real)
                  (((($) :real^3->num->real)
                    (((($) :real^3^3->num->real^3) (A :real^3^3))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (((real_mul :real->real->real)
                   (((($) :real^3->num->real)
                     (((($) :real^3^3->num->real^3) (A :real^3^3))
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    ((NUMERAL :num->num)
                     ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (((($) :real^3->num->real)
                    (((($) :real^3^3->num->real^3) (A :real^3^3))
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
               (((real_sub :real->real->real)
                 (((real_sub :real->real->real)
                   (((real_sub :real->real->real)
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3) (A :real^3^3))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      (((real_mul :real->real->real)
                        (((($) :real^3->num->real)
                          (((($) :real^3^3->num->real^3) (A :real^3^3))
                           ((NUMERAL :num->num)
                            ((BIT0 :num->num)
                             ((BIT1 :num->num) (_0 :num))))))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))))
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3) (A :real^3^3))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
                    (((real_mul :real->real->real)
                      (((($) :real^3->num->real)
                        (((($) :real^3^3->num->real^3) (A :real^3^3))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3) (A :real^3^3))
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      (((($) :real^3->num->real)
                        (((($) :real^3^3->num->real^3) (A :real^3^3))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                  (((real_mul :real->real->real)
                    (((($) :real^3->num->real)
                      (((($) :real^3^3->num->real^3) (A :real^3^3))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                     ((NUMERAL :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   (((real_mul :real->real->real)
                     (((($) :real^3->num->real)
                       (((($) :real^3^3->num->real^3) (A :real^3^3))
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                    (((($) :real^3->num->real)
                      (((($) :real^3^3->num->real^3) (A :real^3^3))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                (((real_mul :real->real->real)
                  (((($) :real^3->num->real)
                    (((($) :real^3^3->num->real^3) (A :real^3^3))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (((real_mul :real->real->real)
                   (((($) :real^3->num->real)
                     (((($) :real^3^3->num->real^3) (A :real^3^3))
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (((($) :real^3->num->real)
                    (((($) :real^3^3->num->real^3) (A :real^3^3))
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))
            (((real_sub :real->real->real)
              (((real_mul :real->real->real)
                (((($) :real^3->num->real) (x :real^3))
                 ((NUMERAL :num->num)
                  ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
               (((($) :real^3->num->real) (y :real^3))
                ((NUMERAL :num->num)
                 ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))
             (((real_mul :real->real->real)
               (((($) :real^3->num->real) (y :real^3))
                ((NUMERAL :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
              (((($) :real^3->num->real) (x :real^3))
               ((NUMERAL :num->num)
                ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))))
         ((((/\) :bool->bool->bool)
           ((((=) :real->real->bool)
             (((real_add :real->real->real)
               (((real_mul :real->real->real)
                 (((($) :real^3->num->real)
                   (((($) :real^3^3->num->real^3) (A :real^3^3))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                (((real_sub :real->real->real)
                  (((real_mul :real->real->real)
                    (((real_add :real->real->real)
                      (((real_mul :real->real->real)
                        (((($) :real^3->num->real)
                          (((($) :real^3^3->num->real^3) (A :real^3^3))
                           ((NUMERAL :num->num)
                            ((BIT0 :num->num)
                             ((BIT1 :num->num) (_0 :num))))))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))))
                       (((($) :real^3->num->real) (x :real^3))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num))))))
                     (((real_add :real->real->real)
                       (((real_mul :real->real->real)
                         (((($) :real^3->num->real)
                           (((($) :real^3^3->num->real^3) (A :real^3^3))
                            ((NUMERAL :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        (((($) :real^3->num->real) (x :real^3))
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                      (((real_mul :real->real->real)
                        (((($) :real^3->num->real)
                          (((($) :real^3^3->num->real^3) (A :real^3^3))
                           ((NUMERAL :num->num)
                            ((BIT0 :num->num)
                             ((BIT1 :num->num) (_0 :num))))))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       (((($) :real^3->num->real) (x :real^3))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                   (((real_add :real->real->real)
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3) (A :real^3^3))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))))
                      (((($) :real^3->num->real) (y :real^3))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                    (((real_add :real->real->real)
                      (((real_mul :real->real->real)
                        (((($) :real^3->num->real)
                          (((($) :real^3^3->num->real^3) (A :real^3^3))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num)
                             ((BIT1 :num->num) (_0 :num))))))
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       (((($) :real^3->num->real) (y :real^3))
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3) (A :real^3^3))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      (((($) :real^3->num->real) (y :real^3))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))))
                 (((real_mul :real->real->real)
                   (((real_add :real->real->real)
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3) (A :real^3^3))
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))))
                      (((($) :real^3->num->real) (y :real^3))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                    (((real_add :real->real->real)
                      (((real_mul :real->real->real)
                        (((($) :real^3->num->real)
                          (((($) :real^3^3->num->real^3) (A :real^3^3))
                           ((NUMERAL :num->num)
                            ((BIT0 :num->num)
                             ((BIT1 :num->num) (_0 :num))))))
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       (((($) :real^3->num->real) (y :real^3))
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3) (A :real^3^3))
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      (((($) :real^3->num->real) (y :real^3))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                  (((real_add :real->real->real)
                    (((real_mul :real->real->real)
                      (((($) :real^3->num->real)
                        (((($) :real^3^3->num->real^3) (A :real^3^3))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                     (((($) :real^3->num->real) (x :real^3))
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                   (((real_add :real->real->real)
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3) (A :real^3^3))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      (((($) :real^3->num->real) (x :real^3))
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                    (((real_mul :real->real->real)
                      (((($) :real^3->num->real)
                        (((($) :real^3^3->num->real^3) (A :real^3^3))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     (((($) :real^3->num->real) (x :real^3))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
              (((real_add :real->real->real)
                (((real_mul :real->real->real)
                  (((($) :real^3->num->real)
                    (((($) :real^3^3->num->real^3) (A :real^3^3))
                     ((NUMERAL :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (((real_sub :real->real->real)
                   (((real_mul :real->real->real)
                     (((real_add :real->real->real)
                       (((real_mul :real->real->real)
                         (((($) :real^3->num->real)
                           (((($) :real^3^3->num->real^3) (A :real^3^3))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))))
                        (((($) :real^3->num->real) (x :real^3))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num))))))
                      (((real_add :real->real->real)
                        (((real_mul :real->real->real)
                          (((($) :real^3->num->real)
                            (((($) :real^3^3->num->real^3) (A :real^3^3))
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           ((NUMERAL :num->num)
                            ((BIT0 :num->num)
                             ((BIT1 :num->num) (_0 :num))))))
                         (((($) :real^3->num->real) (x :real^3))
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num)))))))
                       (((real_mul :real->real->real)
                         (((($) :real^3->num->real)
                           (((($) :real^3^3->num->real^3) (A :real^3^3))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        (((($) :real^3->num->real) (x :real^3))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                    (((real_add :real->real->real)
                      (((real_mul :real->real->real)
                        (((($) :real^3->num->real)
                          (((($) :real^3^3->num->real^3) (A :real^3^3))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))))
                       (((($) :real^3->num->real) (y :real^3))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num))))))
                     (((real_add :real->real->real)
                       (((real_mul :real->real->real)
                         (((($) :real^3->num->real)
                           (((($) :real^3^3->num->real^3) (A :real^3^3))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num)))))
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        (((($) :real^3->num->real) (y :real^3))
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                      (((real_mul :real->real->real)
                        (((($) :real^3->num->real)
                          (((($) :real^3^3->num->real^3) (A :real^3^3))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       (((($) :real^3->num->real) (y :real^3))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))))
                  (((real_mul :real->real->real)
                    (((real_add :real->real->real)
                      (((real_mul :real->real->real)
                        (((($) :real^3->num->real)
                          (((($) :real^3^3->num->real^3) (A :real^3^3))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num)
                             ((BIT1 :num->num) (_0 :num))))))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))))
                       (((($) :real^3->num->real) (y :real^3))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num))))))
                     (((real_add :real->real->real)
                       (((real_mul :real->real->real)
                         (((($) :real^3->num->real)
                           (((($) :real^3^3->num->real^3) (A :real^3^3))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        (((($) :real^3->num->real) (y :real^3))
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                      (((real_mul :real->real->real)
                        (((($) :real^3->num->real)
                          (((($) :real^3^3->num->real^3) (A :real^3^3))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num)
                             ((BIT1 :num->num) (_0 :num))))))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       (((($) :real^3->num->real) (y :real^3))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                   (((real_add :real->real->real)
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3) (A :real^3^3))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))))
                      (((($) :real^3->num->real) (x :real^3))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                    (((real_add :real->real->real)
                      (((real_mul :real->real->real)
                        (((($) :real^3->num->real)
                          (((($) :real^3^3->num->real^3) (A :real^3^3))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))))
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       (((($) :real^3->num->real) (x :real^3))
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3) (A :real^3^3))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      (((($) :real^3->num->real) (x :real^3))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
               (((real_mul :real->real->real)
                 (((($) :real^3->num->real)
                   (((($) :real^3^3->num->real^3) (A :real^3^3))
                    ((NUMERAL :num->num)
                     ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                (((real_sub :real->real->real)
                  (((real_mul :real->real->real)
                    (((real_add :real->real->real)
                      (((real_mul :real->real->real)
                        (((($) :real^3->num->real)
                          (((($) :real^3^3->num->real^3) (A :real^3^3))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))))
                       (((($) :real^3->num->real) (x :real^3))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num))))))
                     (((real_add :real->real->real)
                       (((real_mul :real->real->real)
                         (((($) :real^3->num->real)
                           (((($) :real^3^3->num->real^3) (A :real^3^3))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num)))))
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        (((($) :real^3->num->real) (x :real^3))
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                      (((real_mul :real->real->real)
                        (((($) :real^3->num->real)
                          (((($) :real^3^3->num->real^3) (A :real^3^3))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       (((($) :real^3->num->real) (x :real^3))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                   (((real_add :real->real->real)
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3) (A :real^3^3))
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))))
                      (((($) :real^3->num->real) (y :real^3))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                    (((real_add :real->real->real)
                      (((real_mul :real->real->real)
                        (((($) :real^3->num->real)
                          (((($) :real^3^3->num->real^3) (A :real^3^3))
                           ((NUMERAL :num->num)
                            ((BIT0 :num->num)
                             ((BIT1 :num->num) (_0 :num))))))
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       (((($) :real^3->num->real) (y :real^3))
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3) (A :real^3^3))
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      (((($) :real^3->num->real) (y :real^3))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))))
                 (((real_mul :real->real->real)
                   (((real_add :real->real->real)
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3) (A :real^3^3))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))))
                      (((($) :real^3->num->real) (y :real^3))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                    (((real_add :real->real->real)
                      (((real_mul :real->real->real)
                        (((($) :real^3->num->real)
                          (((($) :real^3^3->num->real^3) (A :real^3^3))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))))
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       (((($) :real^3->num->real) (y :real^3))
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3) (A :real^3^3))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      (((($) :real^3->num->real) (y :real^3))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                  (((real_add :real->real->real)
                    (((real_mul :real->real->real)
                      (((($) :real^3->num->real)
                        (((($) :real^3^3->num->real^3) (A :real^3^3))
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                     (((($) :real^3->num->real) (x :real^3))
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                   (((real_add :real->real->real)
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3) (A :real^3^3))
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      (((($) :real^3->num->real) (x :real^3))
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                    (((real_mul :real->real->real)
                      (((($) :real^3->num->real)
                        (((($) :real^3^3->num->real^3) (A :real^3^3))
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     (((($) :real^3->num->real) (x :real^3))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))))
            (((real_mul :real->real->real)
              (((real_add :real->real->real)
                (((real_mul :real->real->real)
                  (((($) :real^3->num->real)
                    (((($) :real^3^3->num->real^3) (A :real^3^3))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                 (((real_mul :real->real->real)
                   (((($) :real^3->num->real)
                     (((($) :real^3^3->num->real^3) (A :real^3^3))
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (((($) :real^3->num->real)
                    (((($) :real^3^3->num->real^3) (A :real^3^3))
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))
               (((real_add :real->real->real)
                 (((real_mul :real->real->real)
                   (((($) :real^3->num->real)
                     (((($) :real^3^3->num->real^3) (A :real^3^3))
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (((real_mul :real->real->real)
                    (((($) :real^3->num->real)
                      (((($) :real^3^3->num->real^3) (A :real^3^3))
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   (((($) :real^3->num->real)
                     (((($) :real^3^3->num->real^3) (A :real^3^3))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                (((real_sub :real->real->real)
                  (((real_sub :real->real->real)
                    (((real_sub :real->real->real)
                      (((real_mul :real->real->real)
                        (((($) :real^3->num->real)
                          (((($) :real^3^3->num->real^3) (A :real^3^3))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       (((real_mul :real->real->real)
                         (((($) :real^3->num->real)
                           (((($) :real^3^3->num->real^3) (A :real^3^3))
                            ((NUMERAL :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))))
                        (((($) :real^3->num->real)
                          (((($) :real^3^3->num->real^3) (A :real^3^3))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num)
                             ((BIT1 :num->num) (_0 :num))))))
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3) (A :real^3^3))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))))
                      (((real_mul :real->real->real)
                        (((($) :real^3->num->real)
                          (((($) :real^3^3->num->real^3) (A :real^3^3))
                           ((NUMERAL :num->num)
                            ((BIT0 :num->num)
                             ((BIT1 :num->num) (_0 :num))))))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3) (A :real^3^3))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                   (((real_mul :real->real->real)
                     (((($) :real^3->num->real)
                       (((($) :real^3^3->num->real^3) (A :real^3^3))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))))
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    (((real_mul :real->real->real)
                      (((($) :real^3->num->real)
                        (((($) :real^3^3->num->real^3) (A :real^3^3))
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                     (((($) :real^3->num->real)
                       (((($) :real^3^3->num->real^3) (A :real^3^3))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                 (((real_mul :real->real->real)
                   (((($) :real^3->num->real)
                     (((($) :real^3^3->num->real^3) (A :real^3^3))
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                    ((NUMERAL :num->num)
                     ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (((real_mul :real->real->real)
                    (((($) :real^3->num->real)
                      (((($) :real^3^3->num->real^3) (A :real^3^3))
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     ((NUMERAL :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   (((($) :real^3->num->real)
                     (((($) :real^3^3->num->real^3) (A :real^3^3))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))
             (((real_sub :real->real->real)
               (((real_mul :real->real->real)
                 (((($) :real^3->num->real) (x :real^3))
                  ((NUMERAL :num->num)
                   ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                (((($) :real^3->num->real) (y :real^3))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
              (((real_mul :real->real->real)
                (((($) :real^3->num->real) (y :real^3))
                 ((NUMERAL :num->num)
                  ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
               (((($) :real^3->num->real) (x :real^3))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))
          ((((=) :real->real->bool)
            (((real_add :real->real->real)
              (((real_mul :real->real->real)
                (((($) :real^3->num->real)
                  (((($) :real^3^3->num->real^3) (A :real^3^3))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                 ((NUMERAL :num->num)
                  ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
               (((real_sub :real->real->real)
                 (((real_mul :real->real->real)
                   (((real_add :real->real->real)
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3) (A :real^3^3))
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))))
                      (((($) :real^3->num->real) (x :real^3))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                    (((real_add :real->real->real)
                      (((real_mul :real->real->real)
                        (((($) :real^3->num->real)
                          (((($) :real^3^3->num->real^3) (A :real^3^3))
                           ((NUMERAL :num->num)
                            ((BIT0 :num->num)
                             ((BIT1 :num->num) (_0 :num))))))
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       (((($) :real^3->num->real) (x :real^3))
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3) (A :real^3^3))
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      (((($) :real^3->num->real) (x :real^3))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                  (((real_add :real->real->real)
                    (((real_mul :real->real->real)
                      (((($) :real^3->num->real)
                        (((($) :real^3^3->num->real^3) (A :real^3^3))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                     (((($) :real^3->num->real) (y :real^3))
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                   (((real_add :real->real->real)
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3) (A :real^3^3))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      (((($) :real^3->num->real) (y :real^3))
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                    (((real_mul :real->real->real)
                      (((($) :real^3->num->real)
                        (((($) :real^3^3->num->real^3) (A :real^3^3))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     (((($) :real^3->num->real) (y :real^3))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))))
                (((real_mul :real->real->real)
                  (((real_add :real->real->real)
                    (((real_mul :real->real->real)
                      (((($) :real^3->num->real)
                        (((($) :real^3^3->num->real^3) (A :real^3^3))
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                     (((($) :real^3->num->real) (y :real^3))
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                   (((real_add :real->real->real)
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3) (A :real^3^3))
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      (((($) :real^3->num->real) (y :real^3))
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                    (((real_mul :real->real->real)
                      (((($) :real^3->num->real)
                        (((($) :real^3^3->num->real^3) (A :real^3^3))
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     (((($) :real^3->num->real) (y :real^3))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                 (((real_add :real->real->real)
                   (((real_mul :real->real->real)
                     (((($) :real^3->num->real)
                       (((($) :real^3^3->num->real^3) (A :real^3^3))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                    (((($) :real^3->num->real) (x :real^3))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (((real_add :real->real->real)
                    (((real_mul :real->real->real)
                      (((($) :real^3->num->real)
                        (((($) :real^3^3->num->real^3) (A :real^3^3))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     (((($) :real^3->num->real) (x :real^3))
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                   (((real_mul :real->real->real)
                     (((($) :real^3->num->real)
                       (((($) :real^3^3->num->real^3) (A :real^3^3))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    (((($) :real^3->num->real) (x :real^3))
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
             (((real_add :real->real->real)
               (((real_mul :real->real->real)
                 (((($) :real^3->num->real)
                   (((($) :real^3^3->num->real^3) (A :real^3^3))
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((NUMERAL :num->num)
                   ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                (((real_sub :real->real->real)
                  (((real_mul :real->real->real)
                    (((real_add :real->real->real)
                      (((real_mul :real->real->real)
                        (((($) :real^3->num->real)
                          (((($) :real^3^3->num->real^3) (A :real^3^3))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num)
                             ((BIT1 :num->num) (_0 :num))))))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))))
                       (((($) :real^3->num->real) (x :real^3))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num))))))
                     (((real_add :real->real->real)
                       (((real_mul :real->real->real)
                         (((($) :real^3->num->real)
                           (((($) :real^3^3->num->real^3) (A :real^3^3))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        (((($) :real^3->num->real) (x :real^3))
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                      (((real_mul :real->real->real)
                        (((($) :real^3->num->real)
                          (((($) :real^3^3->num->real^3) (A :real^3^3))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num)
                             ((BIT1 :num->num) (_0 :num))))))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       (((($) :real^3->num->real) (x :real^3))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                   (((real_add :real->real->real)
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3) (A :real^3^3))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))))
                      (((($) :real^3->num->real) (y :real^3))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                    (((real_add :real->real->real)
                      (((real_mul :real->real->real)
                        (((($) :real^3->num->real)
                          (((($) :real^3^3->num->real^3) (A :real^3^3))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))))
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       (((($) :real^3->num->real) (y :real^3))
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3) (A :real^3^3))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      (((($) :real^3->num->real) (y :real^3))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))))
                 (((real_mul :real->real->real)
                   (((real_add :real->real->real)
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3) (A :real^3^3))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))))
                      (((($) :real^3->num->real) (y :real^3))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                    (((real_add :real->real->real)
                      (((real_mul :real->real->real)
                        (((($) :real^3->num->real)
                          (((($) :real^3^3->num->real^3) (A :real^3^3))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num)
                             ((BIT1 :num->num) (_0 :num))))))
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       (((($) :real^3->num->real) (y :real^3))
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3) (A :real^3^3))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      (((($) :real^3->num->real) (y :real^3))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                  (((real_add :real->real->real)
                    (((real_mul :real->real->real)
                      (((($) :real^3->num->real)
                        (((($) :real^3^3->num->real^3) (A :real^3^3))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                     (((($) :real^3->num->real) (x :real^3))
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                   (((real_add :real->real->real)
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3) (A :real^3^3))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))))
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      (((($) :real^3->num->real) (x :real^3))
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                    (((real_mul :real->real->real)
                      (((($) :real^3->num->real)
                        (((($) :real^3^3->num->real^3) (A :real^3^3))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     (((($) :real^3->num->real) (x :real^3))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
              (((real_mul :real->real->real)
                (((($) :real^3->num->real)
                  (((($) :real^3^3->num->real^3) (A :real^3^3))
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((NUMERAL :num->num)
                  ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
               (((real_sub :real->real->real)
                 (((real_mul :real->real->real)
                   (((real_add :real->real->real)
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3) (A :real^3^3))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))))
                      (((($) :real^3->num->real) (x :real^3))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                    (((real_add :real->real->real)
                      (((real_mul :real->real->real)
                        (((($) :real^3->num->real)
                          (((($) :real^3^3->num->real^3) (A :real^3^3))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))))
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       (((($) :real^3->num->real) (x :real^3))
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3) (A :real^3^3))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      (((($) :real^3->num->real) (x :real^3))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                  (((real_add :real->real->real)
                    (((real_mul :real->real->real)
                      (((($) :real^3->num->real)
                        (((($) :real^3^3->num->real^3) (A :real^3^3))
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                     (((($) :real^3->num->real) (y :real^3))
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                   (((real_add :real->real->real)
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3) (A :real^3^3))
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      (((($) :real^3->num->real) (y :real^3))
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                    (((real_mul :real->real->real)
                      (((($) :real^3->num->real)
                        (((($) :real^3^3->num->real^3) (A :real^3^3))
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     (((($) :real^3->num->real) (y :real^3))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))))
                (((real_mul :real->real->real)
                  (((real_add :real->real->real)
                    (((real_mul :real->real->real)
                      (((($) :real^3->num->real)
                        (((($) :real^3^3->num->real^3) (A :real^3^3))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                     (((($) :real^3->num->real) (y :real^3))
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                   (((real_add :real->real->real)
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3) (A :real^3^3))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))))
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      (((($) :real^3->num->real) (y :real^3))
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                    (((real_mul :real->real->real)
                      (((($) :real^3->num->real)
                        (((($) :real^3^3->num->real^3) (A :real^3^3))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     (((($) :real^3->num->real) (y :real^3))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                 (((real_add :real->real->real)
                   (((real_mul :real->real->real)
                     (((($) :real^3->num->real)
                       (((($) :real^3^3->num->real^3) (A :real^3^3))
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                    (((($) :real^3->num->real) (x :real^3))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (((real_add :real->real->real)
                    (((real_mul :real->real->real)
                      (((($) :real^3->num->real)
                        (((($) :real^3^3->num->real^3) (A :real^3^3))
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     (((($) :real^3->num->real) (x :real^3))
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                   (((real_mul :real->real->real)
                     (((($) :real^3->num->real)
                       (((($) :real^3^3->num->real^3) (A :real^3^3))
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    (((($) :real^3->num->real) (x :real^3))
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))))
           (((real_mul :real->real->real)
             (((real_add :real->real->real)
               (((real_mul :real->real->real)
                 (((($) :real^3->num->real)
                   (((($) :real^3^3->num->real^3) (A :real^3^3))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                (((real_mul :real->real->real)
                  (((($) :real^3->num->real)
                    (((($) :real^3^3->num->real^3) (A :real^3^3))
                     ((NUMERAL :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (((($) :real^3->num->real)
                   (((($) :real^3^3->num->real^3) (A :real^3^3))
                    ((NUMERAL :num->num)
                     ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((NUMERAL :num->num)
                   ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))
              (((real_add :real->real->real)
                (((real_mul :real->real->real)
                  (((($) :real^3->num->real)
                    (((($) :real^3^3->num->real^3) (A :real^3^3))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (((real_mul :real->real->real)
                   (((($) :real^3->num->real)
                     (((($) :real^3^3->num->real^3) (A :real^3^3))
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    ((NUMERAL :num->num)
                     ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (((($) :real^3->num->real)
                    (((($) :real^3^3->num->real^3) (A :real^3^3))
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
               (((real_sub :real->real->real)
                 (((real_sub :real->real->real)
                   (((real_sub :real->real->real)
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3) (A :real^3^3))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      (((real_mul :real->real->real)
                        (((($) :real^3->num->real)
                          (((($) :real^3^3->num->real^3) (A :real^3^3))
                           ((NUMERAL :num->num)
                            ((BIT0 :num->num)
                             ((BIT1 :num->num) (_0 :num))))))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))))
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3) (A :real^3^3))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
                    (((real_mul :real->real->real)
                      (((($) :real^3->num->real)
                        (((($) :real^3^3->num->real^3) (A :real^3^3))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                     (((real_mul :real->real->real)
                       (((($) :real^3->num->real)
                         (((($) :real^3^3->num->real^3) (A :real^3^3))
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      (((($) :real^3->num->real)
                        (((($) :real^3^3->num->real^3) (A :real^3^3))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                  (((real_mul :real->real->real)
                    (((($) :real^3->num->real)
                      (((($) :real^3^3->num->real^3) (A :real^3^3))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                     ((NUMERAL :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   (((real_mul :real->real->real)
                     (((($) :real^3->num->real)
                       (((($) :real^3^3->num->real^3) (A :real^3^3))
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                    (((($) :real^3->num->real)
                      (((($) :real^3^3->num->real^3) (A :real^3^3))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                (((real_mul :real->real->real)
                  (((($) :real^3->num->real)
                    (((($) :real^3^3->num->real^3) (A :real^3^3))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (((real_mul :real->real->real)
                   (((($) :real^3->num->real)
                     (((($) :real^3^3->num->real^3) (A :real^3^3))
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (((($) :real^3->num->real)
                    (((($) :real^3^3->num->real^3) (A :real^3^3))
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))
            (((real_sub :real->real->real)
              (((real_mul :real->real->real)
                (((($) :real^3->num->real) (x :real^3))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
               (((($) :real^3->num->real) (y :real^3))
                ((NUMERAL :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
             (((real_mul :real->real->real)
               (((($) :real^3->num->real) (y :real^3))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
              (((($) :real^3->num->real) (x :real^3))
               ((NUMERAL :num->num)
                ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))))))) [sufficient] by REAL_ARITH_TAC;
qed by SIMP_TAC
  [CART_EQ;
  DIMINDEX_3;
  FORALL_3;
  SUM_3;
  matrix_vector_mul;
  CROSS_COMPONENTS;
  LAMBDA_BETA;
  ARITH;
  transp;
  DET_3;
  VECTOR_MUL_COMPONENT], sufficient;
|miz}));;

let CROSS_ORTHOGONAL_MATRIX = Miz3_inline.prove
 (`!A x y. orthogonal_matrix A
           ==> (A ** x) cross (A ** y) = det A % (A ** (x cross y))`,
  ("@binding:Multivariate/cross.ml:205:4:CROSS_ORTHOGONAL_MATRIX:0", {miz|forall A x y.
    orthogonal_matrix A
    ==> (A ** x) cross (A ** y) = det A % (A ** (x cross y))
proof
  now [sufficient2]
    let A be real^3^3;
    let x y be real^3;
    thus transp A ** ((A ** x) cross (A ** y)) = det A % (x cross y)
    ==> orthogonal_matrix A
    ==> (A ** x) cross (A ** y) = det A % (A ** (x cross y))
    proof
      now [sufficient4]
        assume transp A ** A = mat 1 /\ A ** transp A = mat 1 [hyp];
        thus transp A ** ((A ** x) cross (A ** y)) = det A % (x cross y)
        ==> (A ** x) cross (A ** y) = det A % (A ** (x cross y))
        proof
          (A ** x) cross (A ** y) = A ** det A % (x cross y)
          ==> (A ** x) cross (A ** y) = det A % (A ** (x cross y)) [sufficient6] by (DISCH_THEN SUBST1_TAC THEN REWRITE_TAC [MATRIX_VECTOR_MUL_RMUL]), hyp;
          A ** transp A ** ((A ** x) cross (A ** y)) = A ** det A % (x cross y)
          ==> (A ** x) cross (A ** y) = det A % (A ** (x cross y)) [sufficient5] by ASM_REWRITE_TAC [MATRIX_VECTOR_MUL_ASSOC; MATRIX_VECTOR_MUL_LID], hyp, sufficient6;
        qed by DISCH_THEN
          ((o) MP_TAC (AP_TERM `matrix_vector_mul (A:real^3^3)`)), hyp, sufficient5;
      end;
      transp A ** ((A ** x) cross (A ** y)) = det A % (x cross y)
      ==> transp A ** A = mat 1 /\ A ** transp A = mat 1
      ==> (A ** x) cross (A ** y) = det A % (A ** (x cross y)) [sufficient3] by DISCH_THEN (fun th -> then_ DISCH_TAC (MP_TAC th)), sufficient4;
    qed by REWRITE_TAC [orthogonal_matrix], sufficient3;
  end;
  (forall A x y.
       transp A ** ((A ** x) cross (A ** y)) = det A % (x cross y))
  ==> (forall A x y.
           orthogonal_matrix A
           ==> (A ** x) cross (A ** y) = det A % (A ** (x cross y))) [sufficient] by REPEAT (then_ (MATCH_MP_TAC MONO_FORALL) GEN_TAC), sufficient2;
qed by MP_TAC CROSS_MATRIX_MUL, sufficient;
|miz}));;

let CROSS_ROTATION_MATRIX = Miz3_inline.prove
 (`!A x y. rotation_matrix A
           ==> (A ** x) cross (A ** y) =  A ** (x cross y)`,
  ("@binding:Multivariate/cross.ml:216:4:CROSS_ROTATION_MATRIX:0", {miz|forall A x y.
    rotation_matrix A ==> (A ** x) cross (A ** y) = A ** (x cross y) by SIMP_TAC [rotation_matrix; CROSS_ORTHOGONAL_MATRIX; VECTOR_MUL_LID];
|miz}));;

let CROSS_ROTOINVERSION_MATRIX = Miz3_inline.prove
 (`!A x y. rotoinversion_matrix A
           ==> (A ** x) cross (A ** y) =  --(A ** (x cross y))`,
  ("@binding:Multivariate/cross.ml:221:4:CROSS_ROTOINVERSION_MATRIX:0", {miz|forall A x y.
    rotoinversion_matrix A
    ==> (A ** x) cross (A ** y) = --(A ** (x cross y)) by SIMP_TAC
  [rotoinversion_matrix;
  CROSS_ORTHOGONAL_MATRIX;
  VECTOR_MUL_LID;
  VECTOR_MUL_LNEG];
|miz}));;

let CROSS_ORTHOGONAL_TRANSFORMATION = Miz3_inline.prove
 (`!f x y.
        orthogonal_transformation f
        ==> (f x) cross (f y) = det(matrix f) % f(x cross y)`,
  ("@binding:Multivariate/cross.ml:227:4:CROSS_ORTHOGONAL_TRANSFORMATION:0", {miz|forall f x y.
    orthogonal_transformation f
    ==> f x cross f y = det (matrix f) % f (x cross y)
proof
  let f be real^3->real^3;
  now [sufficient2]
    let x y be real^3;
    thus (orthogonal_matrix (matrix f)
     ==> (matrix f ** x) cross (matrix f ** y) =
         det (matrix f) % (matrix f ** (x cross y)))
    ==> orthogonal_transformation f
    ==> f x cross f y = det (matrix f) % f (x cross y)
    proof
      now [sufficient3]
        assume orthogonal_transformation f [hyp];
        thus (orthogonal_matrix (matrix f)
         ==> (matrix f ** x) cross (matrix f ** y) =
             det (matrix f) % (matrix f ** (x cross y)))
        ==> f x cross f y = det (matrix f) % f (x cross y)
        proof
          orthogonal_matrix (matrix f) [first] by ASM_MESON_TAC
            [ORTHOGONAL_TRANSFORMATION_MATRIX; ORTHOGONAL_TRANSFORMATION_LINEAR], hyp;
          (matrix f ** x) cross (matrix f ** y) =
          det (matrix f) % (matrix f ** (x cross y))
          ==> f x cross f y = det (matrix f) % f (x cross y) [second] by ASM_SIMP_TAC [MATRIX_WORKS; ORTHOGONAL_TRANSFORMATION_LINEAR], hyp;
        qed by ANTS_TAC, hyp, first, second;
      end;
    qed by DISCH_THEN (fun th -> then_ DISCH_TAC (MP_TAC th)), sufficient3;
  end;
  (forall x y.
       orthogonal_matrix (matrix f)
       ==> (matrix f ** x) cross (matrix f ** y) =
           det (matrix f) % (matrix f ** (x cross y)))
  ==> (forall x y.
           orthogonal_transformation f
           ==> f x cross f y = det (matrix f) % f (x cross y)) [sufficient] by REPEAT (then_ (MATCH_MP_TAC MONO_FORALL) GEN_TAC), sufficient2;
qed by MP_TAC
  (ISPEC `matrix(f:real^3->real^3)` CROSS_ORTHOGONAL_MATRIX), sufficient;
|miz}));;

let CROSS_LINEAR_IMAGE = Miz3_inline.prove
 (`!f x y. linear f /\ (!x. norm(f x) = norm x) /\ det(matrix f) = &1
           ==> (f x) cross (f y) = f(x cross y)`,
  ("@binding:Multivariate/cross.ml:240:4:CROSS_LINEAR_IMAGE:0", {miz|forall f x y.
    linear f /\ (forall x. norm (f x) = norm x) /\ det (matrix f) = &1
    ==> f x cross f y = f (x cross y) by SIMP_TAC
  [ORTHOGONAL_TRANSFORMATION;
  CONJ_ASSOC;
  VECTOR_MUL_LID;
  CROSS_ORTHOGONAL_TRANSFORMATION];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Continuity.                                                               *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_CROSS = Miz3_inline.prove
 (`!net:(A)net f g.
        f continuous net /\ g continuous net
        ==> (\x. (f x) cross (g x)) continuous net`,
  ("@binding:Multivariate/cross.ml:250:4:CONTINUOUS_CROSS:0", {miz|!(net:(A)net) f g. (f continuous net /\ g continuous net
==> (\x. f x cross g x) continuous net)
proof
  let net be (A)net;
  let f g be A->real^3;
  assume f continuous net /\ g continuous net [hyp];
  (\x. lift (f x$2 * g x$3) - lift (f x$3 * g x$2)) continuous net [branch]
  proof
    (\x. f x$2 % lift (g x$3)) continuous net /\
    (\x. f x$3 % lift (g x$2)) continuous net [sufficient4]
    proof
      thus (\x. f x$2 % lift (g x$3)) continuous net
      proof
        lift o (\x. f x$2) continuous net /\ (\x. lift (g x$3)) continuous net [sufficient6] by ASM_SIMP_TAC [o_DEF; CONTINUOUS_LIFT_COMPONENT_COMPOSE], hyp;
      qed by MATCH_MP_TAC CONTINUOUS_MUL, sufficient6;
      thus (\x. f x$3 % lift (g x$2)) continuous net
      proof
        lift o (\x. f x$3) continuous net /\ (\x. lift (g x$2)) continuous net [sufficient5] by ASM_SIMP_TAC [o_DEF; CONTINUOUS_LIFT_COMPONENT_COMPOSE], hyp;
      qed by MATCH_MP_TAC CONTINUOUS_MUL, sufficient5;
    end;
    (\x. lift (f x$2 * g x$3)) continuous net /\
    (\x. lift (f x$3 * g x$2)) continuous net [sufficient3] by REWRITE_TAC [LIFT_CMUL], sufficient4;
  qed by MATCH_MP_TAC CONTINUOUS_SUB, sufficient3;
  (\x. lift (f x$3 * g x$1) - lift (f x$1 * g x$3)) continuous net [branch2]
  proof
    (\x. f x$3 % lift (g x$1)) continuous net /\
    (\x. f x$1 % lift (g x$3)) continuous net [sufficient8]
    proof
      thus (\x. f x$3 % lift (g x$1)) continuous net
      proof
        lift o (\x. f x$3) continuous net /\ (\x. lift (g x$1)) continuous net [sufficient10] by ASM_SIMP_TAC [o_DEF; CONTINUOUS_LIFT_COMPONENT_COMPOSE], hyp;
      qed by MATCH_MP_TAC CONTINUOUS_MUL, sufficient10;
      thus (\x. f x$1 % lift (g x$3)) continuous net
      proof
        lift o (\x. f x$1) continuous net /\ (\x. lift (g x$3)) continuous net [sufficient9] by ASM_SIMP_TAC [o_DEF; CONTINUOUS_LIFT_COMPONENT_COMPOSE], hyp;
      qed by MATCH_MP_TAC CONTINUOUS_MUL, sufficient9;
    end;
    (\x. lift (f x$3 * g x$1)) continuous net /\
    (\x. lift (f x$1 * g x$3)) continuous net [sufficient7] by REWRITE_TAC [LIFT_CMUL], sufficient8;
  qed by MATCH_MP_TAC CONTINUOUS_SUB, sufficient7;
  (\x. lift (f x$1 * g x$2) - lift (f x$2 * g x$1)) continuous net [branch3]
  proof
    (\x. f x$1 % lift (g x$2)) continuous net /\
    (\x. f x$2 % lift (g x$1)) continuous net [sufficient12]
    proof
      thus (\x. f x$1 % lift (g x$2)) continuous net
      proof
        lift o (\x. f x$1) continuous net /\ (\x. lift (g x$2)) continuous net [sufficient14] by ASM_SIMP_TAC [o_DEF; CONTINUOUS_LIFT_COMPONENT_COMPOSE], hyp;
      qed by MATCH_MP_TAC CONTINUOUS_MUL, sufficient14;
      thus (\x. f x$2 % lift (g x$1)) continuous net
      proof
        lift o (\x. f x$2) continuous net /\ (\x. lift (g x$1)) continuous net [sufficient13] by ASM_SIMP_TAC [o_DEF; CONTINUOUS_LIFT_COMPONENT_COMPOSE], hyp;
      qed by MATCH_MP_TAC CONTINUOUS_MUL, sufficient13;
    end;
    (\x. lift (f x$1 * g x$2)) continuous net /\
    (\x. lift (f x$2 * g x$1)) continuous net [sufficient11] by REWRITE_TAC [LIFT_CMUL], sufficient12;
  qed by MATCH_MP_TAC CONTINUOUS_SUB, sufficient11;
  (\x. lift (f x$2 * g x$3) - lift (f x$3 * g x$2)) continuous net /\
  (\x. lift (f x$3 * g x$1) - lift (f x$1 * g x$3)) continuous net /\
  (\x. lift (f x$1 * g x$2) - lift (f x$2 * g x$1)) continuous net [sufficient2] by REPEAT CONJ_TAC, hyp, branch, branch2, branch3;
  forall i.
      1 <= i /\ i <= dimindex (:3)
      ==> (\x. lift ((\x. f x cross g x) x$i)) continuous net [sufficient] by REWRITE_TAC [cross; VECTOR_3; DIMINDEX_3; FORALL_3; LIFT_SUB], sufficient2;
qed by ONCE_REWRITE_TAC [CONTINUOUS_COMPONENTWISE_LIFT], sufficient;
|miz}));;

let CONTINUOUS_ON_CROSS = Miz3_inline.prove
 (`!f:real^N->real^3 g s.
        f continuous_on s /\ g continuous_on s
        ==> (\x. (f x) cross (g x)) continuous_on s`,
  ("@binding:Multivariate/cross.ml:260:4:CONTINUOUS_ON_CROSS:0", {miz|!(f:real^N->real^3) g s. (f continuous_on s /\ g continuous_on s
==> (\x. f x cross g x) continuous_on s) by SIMP_TAC [CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN; CONTINUOUS_CROSS];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Prove a weaker variant for more convenient interface with functions       *)
(* intended to work in 1 dimension.                                          *)
(* ------------------------------------------------------------------------- *)

let CROSS_LINEAR_IMAGE_WEAK = Miz3_inline.prove
 (`!f x y. linear f /\ (!x. norm(f x) = norm x) /\
           (2 <= dimindex(:3) ==> det(matrix f) = &1)
           ==> (f x) cross (f y) = f(x cross y)`,
  ("@binding:Multivariate/cross.ml:271:4:CROSS_LINEAR_IMAGE_WEAK:0", {miz|!f x y. (linear f /\
(forall x. norm (f x) = norm x) /\
(2 <= dimindex (:3) ==> det (matrix f) = &1)
==> f x cross f y = f (x cross y))
proof
  forall f x y.
      linear f /\ (forall x. norm (f x) = norm x) /\ det (matrix f) = &1
      ==> f x cross f y = f (x cross y) [sufficient] by SIMP_TAC
    [ORTHOGONAL_TRANSFORMATION;
    CONJ_ASSOC;
    VECTOR_MUL_LID;
    CROSS_ORTHOGONAL_TRANSFORMATION];
qed by REWRITE_TAC [DIMINDEX_3; ARITH], sufficient;
|miz}));;

add_linear_invariants [CROSS_LINEAR_IMAGE_WEAK];;

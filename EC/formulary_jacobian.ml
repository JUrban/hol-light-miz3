(* ========================================================================= *)
(* Specific formulas for evaluating Jacobian coordinate point operations.    *)
(* ========================================================================= *)

needs "EC/jacobian.ml";;

(* ------------------------------------------------------------------------- *)
(* Point doubling in Jacobian coordinates.                                   *)
(*                                                                           *)
(* Source: Bernstein-Lange [2007] "Faster addition and doubling..."          *)
(* ------------------------------------------------------------------------- *)

(***
 *** http://hyperelliptic.org/EFD/g1p/auto-code/shortw/jacobian/doubling/dbl-2007-bl.op3
 ***)

let ja_dbl_2007_bl = new_definition
 `ja_dbl_2007_bl (f:A ring,a:A,b:A) (x1,y1,z1) =
      let xx = ring_pow f x1 2 in
      let yy = ring_pow f y1 2 in
      let yyyy = ring_pow f yy 2 in
      let zz = ring_pow f z1 2 in
      let t0 = ring_add f x1 yy in
      let t1 = ring_pow f t0 2 in
      let t2 = ring_sub f t1 xx in
      let t3 = ring_sub f t2 yyyy in
      let s = ring_mul f (ring_of_num f 2) t3 in
      let t4 = ring_pow f zz 2 in
      let t5 = ring_mul f a t4 in
      let t6 = ring_mul f (ring_of_num f 3) xx in
      let m = ring_add f t6 t5 in
      let t7 = ring_pow f m 2 in
      let t8 = ring_mul f (ring_of_num f 2) s in
      let t = ring_sub f t7 t8 in
      let x3 = t in
      let t9 = ring_sub f s t in
      let t10 = ring_mul f (ring_of_num f 8) yyyy in
      let t11 = ring_mul f m t9 in
      let y3 = ring_sub f t11 t10 in
      let t12 = ring_add f y1 z1 in
      let t13 = ring_pow f t12 2 in
      let t14 = ring_sub f t13 yy in
      let z3 = ring_sub f t14 zz in
      (x3,y3,z3)`;;

let JA_DBL_2007_BL = Miz3_inline.prove
 (`!f a b x1 y1 z1:A.
        field f /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        jacobian_point f (x1,y1,z1)
        ==> jacobian_eq f (ja_dbl_2007_bl (f,a,b) (x1,y1,z1))
                          (jacobian_add (f,a,b) (x1,y1,z1) (x1,y1,z1))`,
  ("@binding:EC/formulary_jacobian.ml:46:4:JA_DBL_2007_BL:0", {miz|!(f:(A)ring) a b x1 y1 z1. (field f /\
a IN ring_carrier f /\
b IN ring_carrier f /\
jacobian_point f (x1,y1,z1)
==> jacobian_eq f (ja_dbl_2007_bl (f,a,b) (x1,y1,z1))
    (jacobian_add (f,a,b) (x1,y1,z1) (x1,y1,z1)))
proof
  let f be (A)ring;
  let a b x1 y1 z1 be A;
  field f /\
  a IN ring_carrier f /\
  b IN ring_carrier f /\
  x1 IN ring_carrier f /\
  y1 IN ring_carrier f /\
  z1 IN ring_carrier f
  ==> jacobian_eq f (ja_dbl_2007_bl (f,a,b) (x1,y1,z1))
      (jacobian_add (f,a,b) (x1,y1,z1) (x1,y1,z1)) [sufficient]
  proof
    assume field f /\
    a IN ring_carrier f /\
    b IN ring_carrier f /\
    x1 IN ring_carrier f /\
    y1 IN ring_carrier f /\
    z1 IN ring_carrier f [hyp];
    jacobian_eq f
    (let xx = ring_pow f x1 2 in
     let yy = ring_pow f y1 2 in
     let yyyy = ring_pow f yy 2 in
     let zz = ring_pow f z1 2 in
     let t0 = ring_add f x1 yy in
     let t1 = ring_pow f t0 2 in
     let t2 = ring_sub f t1 xx in
     let t3 = ring_sub f t2 yyyy in
     let s = ring_mul f (ring_of_num f 2) t3 in
     let t4 = ring_pow f zz 2 in
     let t5 = ring_mul f a t4 in
     let t6 = ring_mul f (ring_of_num f 3) xx in
     let m = ring_add f t6 t5 in
     let t7 = ring_pow f m 2 in
     let t8 = ring_mul f (ring_of_num f 2) s in
     let t = ring_sub f t7 t8 in
     let x3 = t in
     let t9 = ring_sub f s t in
     let t10 = ring_mul f (ring_of_num f 8) yyyy in
     let t11 = ring_mul f m t9 in
     let y3 = ring_sub f t11 t10 in
     let t12 = ring_add f y1 z1 in
     let t13 = ring_pow f t12 2 in
     let t14 = ring_sub f t13 yy in let z3 = ring_sub f t14 zz in x3,y3,z3)
    (if z1 = ring_0 f
     then x1,y1,z1
     else if z1 = ring_0 f
          then x1,y1,z1
          else let v =
                   ring_mul f (ring_of_num f 4)
                   (ring_mul f x1 (ring_pow f y1 2))
               and w =
                   ring_add f
                   (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                   (ring_mul f a (ring_pow f z1 4)) in
               let x3 =
                   ring_add f (ring_mul f (ring_neg f (ring_of_num f 2)) v)
                   (ring_pow f w 2) in
               x3,
               ring_add f
               (ring_mul f (ring_neg f (ring_of_num f 8))
               (ring_pow f y1 4))
               (ring_mul f (ring_sub f v x3) w),
               ring_mul f (ring_of_num f 2) (ring_mul f y1 z1)) [sufficient2]
    proof
      cases;
      suppose z1 = ring_0 f [case_hyp];
        jacobian_eq f
        (let xx = ring_pow f x1 2 in
         let yy = ring_pow f y1 2 in
         let yyyy = ring_pow f yy 2 in
         let zz = ring_pow f (ring_0 f) 2 in
         let t0 = ring_add f x1 yy in
         let t1 = ring_pow f t0 2 in
         let t2 = ring_sub f t1 xx in
         let t3 = ring_sub f t2 yyyy in
         let s = ring_mul f (ring_of_num f 2) t3 in
         let t4 = ring_pow f zz 2 in
         let t5 = ring_mul f a t4 in
         let t6 = ring_mul f (ring_of_num f 3) xx in
         let m = ring_add f t6 t5 in
         let t7 = ring_pow f m 2 in
         let t8 = ring_mul f (ring_of_num f 2) s in
         let t = ring_sub f t7 t8 in
         let x3 = t in
         let t9 = ring_sub f s t in
         let t10 = ring_mul f (ring_of_num f 8) yyyy in
         let t11 = ring_mul f m t9 in
         let y3 = ring_sub f t11 t10 in
         let t12 = ring_add f y1 (ring_0 f) in
         let t13 = ring_pow f t12 2 in
         let t14 = ring_sub f t13 yy in let z3 = ring_sub f t14 zz in x3,y3,z3)
        (x1,y1,ring_0 f) [sufficient3] by (ASM_REWRITE_TAC [LET_DEF; LET_END_DEF; PAIR_EQ; jacobian_eq] THEN FIELD_TAC), hyp, case_hyp;
      qed by ASM_REWRITE_TAC [jacobian_add; jacobian_eq; jacobian_neg; jacobian_0], hyp, case_hyp, sufficient3;
      suppose ~(z1 = ring_0 f) [case_hyp2];
        jacobian_eq f
        (let xx = ring_pow f x1 2 in
         let yy = ring_pow f y1 2 in
         let yyyy = ring_pow f yy 2 in
         let zz = ring_pow f z1 2 in
         let t0 = ring_add f x1 yy in
         let t1 = ring_pow f t0 2 in
         let t2 = ring_sub f t1 xx in
         let t3 = ring_sub f t2 yyyy in
         let s = ring_mul f (ring_of_num f 2) t3 in
         let t4 = ring_pow f zz 2 in
         let t5 = ring_mul f a t4 in
         let t6 = ring_mul f (ring_of_num f 3) xx in
         let m = ring_add f t6 t5 in
         let t7 = ring_pow f m 2 in
         let t8 = ring_mul f (ring_of_num f 2) s in
         let t = ring_sub f t7 t8 in
         let x3 = t in
         let t9 = ring_sub f s t in
         let t10 = ring_mul f (ring_of_num f 8) yyyy in
         let t11 = ring_mul f m t9 in
         let y3 = ring_sub f t11 t10 in
         let t12 = ring_add f y1 z1 in
         let t13 = ring_pow f t12 2 in
         let t14 = ring_sub f t13 yy in let z3 = ring_sub f t14 zz in x3,y3,z3)
        (let v = ring_mul f (ring_of_num f 4) (ring_mul f x1 (ring_pow f y1 2))
         and w =
             ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
             (ring_mul f a (ring_pow f z1 4)) in
         let x3 =
             ring_add f (ring_mul f (ring_neg f (ring_of_num f 2)) v)
             (ring_pow f w 2) in
         x3,
         ring_add f
         (ring_mul f (ring_neg f (ring_of_num f 8)) (ring_pow f y1 4))
         (ring_mul f (ring_sub f v x3) w),
         ring_mul f (ring_of_num f 2) (ring_mul f y1 z1)) [sufficient4] by (ASM_REWRITE_TAC [LET_DEF; LET_END_DEF; PAIR_EQ; jacobian_eq] THEN FIELD_TAC), hyp, case_hyp2;
      qed by ASM_REWRITE_TAC [jacobian_add; jacobian_eq; jacobian_neg; jacobian_0], hyp, case_hyp2, sufficient4;
    end;
  qed by REWRITE_TAC
    [ja_dbl_2007_bl; jacobian_add; jacobian_eq; jacobian_neg; jacobian_0], sufficient2;
qed by REWRITE_TAC [jacobian_point], sufficient;
|miz}));;

let JA_DBL_2007_BL' = Miz3_inline.prove
 (`!f a b x1 y1 z1:A.
        field f /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        jacobian_point f (x1,y1,z1) /\
        (z1 = ring_0 f ==> (x1,y1,z1) = jacobian_0 (f,a,b))
        ==> ja_dbl_2007_bl (f,a,b) (x1,y1,z1) =
            jacobian_add (f,a,b) (x1,y1,z1) (x1,y1,z1)`,
  ("@binding:EC/formulary_jacobian.ml:62:4:JA_DBL_2007_BL':0", {miz|!(f:(A)ring) a b x1 y1 z1. (field f /\
a IN ring_carrier f /\
b IN ring_carrier f /\
jacobian_point f (x1,y1,z1) /\
(z1 = ring_0 f ==> x1,y1,z1 = jacobian_0 (f,a,b))
==> ja_dbl_2007_bl (f,a,b) (x1,y1,z1) =
    jacobian_add (f,a,b) (x1,y1,z1) (x1,y1,z1))
proof
  let f be (A)ring;
  let a b x1 y1 z1 be A;
  field f /\
  a IN ring_carrier f /\
  b IN ring_carrier f /\
  (x1 IN ring_carrier f /\ y1 IN ring_carrier f /\ z1 IN ring_carrier f) /\
  (z1 = ring_0 f ==> x1,y1,z1 = jacobian_0 (f,a,b))
  ==> ja_dbl_2007_bl (f,a,b) (x1,y1,z1) =
      jacobian_add (f,a,b) (x1,y1,z1) (x1,y1,z1) [sufficient]
  proof
    cases;
    suppose z1 = ring_0 f [case_hyp];
      field f /\
      a IN ring_carrier f /\
      b IN ring_carrier f /\
      (x1 IN ring_carrier f /\
       y1 IN ring_carrier f /\
       ring_0 f IN ring_carrier f) /\
      x1 = ring_1 f /\
      y1 = ring_1 f
      ==> (let xx = ring_pow f x1 2 in
           let yy = ring_pow f y1 2 in
           let yyyy = ring_pow f yy 2 in
           let zz = ring_pow f (ring_0 f) 2 in
           let t0 = ring_add f x1 yy in
           let t1 = ring_pow f t0 2 in
           let t2 = ring_sub f t1 xx in
           let t3 = ring_sub f t2 yyyy in
           let s = ring_mul f (ring_of_num f 2) t3 in
           let t4 = ring_pow f zz 2 in
           let t5 = ring_mul f a t4 in
           let t6 = ring_mul f (ring_of_num f 3) xx in
           let m = ring_add f t6 t5 in
           let t7 = ring_pow f m 2 in
           let t8 = ring_mul f (ring_of_num f 2) s in
           let t = ring_sub f t7 t8 in
           let x3 = t in
           let t9 = ring_sub f s t in
           let t10 = ring_mul f (ring_of_num f 8) yyyy in
           let t11 = ring_mul f m t9 in
           let y3 = ring_sub f t11 t10 in
           let t12 = ring_add f y1 (ring_0 f) in
           let t13 = ring_pow f t12 2 in
           let t14 = ring_sub f t13 yy in
           let z3 = ring_sub f t14 zz in x3,y3,z3) =
          x1,y1,ring_0 f [sufficient2]
      proof
        assume field f /\
        a IN ring_carrier f /\
        b IN ring_carrier f /\
        (x1 IN ring_carrier f /\
         y1 IN ring_carrier f /\
         ring_0 f IN ring_carrier f) /\
        x1 = ring_1 f /\
        y1 = ring_1 f [hyp];
        field f [part] by MESON_TAC, hyp;
        a IN ring_carrier f [part2] by MESON_TAC, hyp;
        b IN ring_carrier f [part3] by MESON_TAC, hyp;
        x1 IN ring_carrier f [part4] by MESON_TAC, hyp;
        y1 IN ring_carrier f [part5] by MESON_TAC, hyp;
        ring_0 f IN ring_carrier f [part6] by MESON_TAC, hyp;
        x1 = ring_1 f [part7] by MESON_TAC, hyp;
        y1 = ring_1 f [part8] by MESON_TAC, hyp;
        now [sufficient3]
          assume ring_1 f IN ring_carrier f [hyp3];
          thus (let xx = ring_pow f (ring_1 f) 2 in
           let yy = ring_pow f (ring_1 f) 2 in
           let yyyy = ring_pow f yy 2 in
           let zz = ring_pow f (ring_0 f) 2 in
           let t0 = ring_add f (ring_1 f) yy in
           let t1 = ring_pow f t0 2 in
           let t2 = ring_sub f t1 xx in
           let t3 = ring_sub f t2 yyyy in
           let s = ring_mul f (ring_of_num f 2) t3 in
           let t4 = ring_pow f zz 2 in
           let t5 = ring_mul f a t4 in
           let t6 = ring_mul f (ring_of_num f 3) xx in
           let m = ring_add f t6 t5 in
           let t7 = ring_pow f m 2 in
           let t8 = ring_mul f (ring_of_num f 2) s in
           let t = ring_sub f t7 t8 in
           let x3 = t in
           let t9 = ring_sub f s t in
           let t10 = ring_mul f (ring_of_num f 8) yyyy in
           let t11 = ring_mul f m t9 in
           let y3 = ring_sub f t11 t10 in
           let t12 = ring_add f (ring_1 f) (ring_0 f) in
           let t13 = ring_pow f t12 2 in
           let t14 = ring_sub f t13 yy in let z3 = ring_sub f t14 zz in x3,y3,z3) =
          ring_1 f,ring_1 f,ring_0 f by (ASM_REWRITE_TAC [LET_DEF; LET_END_DEF; PAIR_EQ; jacobian_eq] THEN FIELD_TAC), part, part2, part3, hyp3, hyp3, part6;
        end;
      qed by REPEAT (FIRST_X_ASSUM SUBST_ALL_TAC), case_hyp, part, part2, part3, part4, part5, part6, part7, part8, sufficient3;
    qed by ASM_REWRITE_TAC
      [jacobian_add;
      jacobian_eq;
      jacobian_0;
      PAIR_EQ;
      jacobian_neg;
      jacobian_0;
      ja_dbl_2007_bl], case_hyp, sufficient2;
    suppose ~(z1 = ring_0 f) [case_hyp2];
      field f /\
      a IN ring_carrier f /\
      b IN ring_carrier f /\
      x1 IN ring_carrier f /\
      y1 IN ring_carrier f /\
      z1 IN ring_carrier f
      ==> (let xx = ring_pow f x1 2 in
           let yy = ring_pow f y1 2 in
           let yyyy = ring_pow f yy 2 in
           let zz = ring_pow f z1 2 in
           let t0 = ring_add f x1 yy in
           let t1 = ring_pow f t0 2 in
           let t2 = ring_sub f t1 xx in
           let t3 = ring_sub f t2 yyyy in
           let s = ring_mul f (ring_of_num f 2) t3 in
           let t4 = ring_pow f zz 2 in
           let t5 = ring_mul f a t4 in
           let t6 = ring_mul f (ring_of_num f 3) xx in
           let m = ring_add f t6 t5 in
           let t7 = ring_pow f m 2 in
           let t8 = ring_mul f (ring_of_num f 2) s in
           let t = ring_sub f t7 t8 in
           let x3 = t in
           let t9 = ring_sub f s t in
           let t10 = ring_mul f (ring_of_num f 8) yyyy in
           let t11 = ring_mul f m t9 in
           let y3 = ring_sub f t11 t10 in
           let t12 = ring_add f y1 z1 in
           let t13 = ring_pow f t12 2 in
           let t14 = ring_sub f t13 yy in
           let z3 = ring_sub f t14 zz in x3,y3,z3) =
          (let v =
               ring_mul f (ring_of_num f 4) (ring_mul f x1 (ring_pow f y1 2))
           and w =
               ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
               (ring_mul f a (ring_pow f z1 4)) in
           let x3 =
               ring_add f (ring_mul f (ring_neg f (ring_of_num f 2)) v)
               (ring_pow f w 2) in
           x3,
           ring_add f
           (ring_mul f (ring_neg f (ring_of_num f 8)) (ring_pow f y1 4))
           (ring_mul f (ring_sub f v x3) w),
           ring_mul f (ring_of_num f 2) (ring_mul f y1 z1)) [sufficient4]
      proof
        assume field f /\
        a IN ring_carrier f /\
        b IN ring_carrier f /\
        x1 IN ring_carrier f /\
        y1 IN ring_carrier f /\
        z1 IN ring_carrier f [hyp4];
        field f [part9] by MESON_TAC, hyp4;
        a IN ring_carrier f [part10] by MESON_TAC, hyp4;
        b IN ring_carrier f [part11] by MESON_TAC, hyp4;
        x1 IN ring_carrier f [part12] by MESON_TAC, hyp4;
        y1 IN ring_carrier f [part13] by MESON_TAC, hyp4;
        z1 IN ring_carrier f [part14] by MESON_TAC, hyp4;
      qed by (ASM_REWRITE_TAC [LET_DEF; LET_END_DEF; PAIR_EQ; jacobian_eq] THEN FIELD_TAC), case_hyp2, part9, part10, part11, part12, part13, part14;
    qed by ASM_REWRITE_TAC
      [jacobian_add;
      jacobian_eq;
      jacobian_0;
      PAIR_EQ;
      jacobian_neg;
      jacobian_0;
      ja_dbl_2007_bl], case_hyp2, sufficient4;
  end;
qed by REWRITE_TAC [jacobian_point], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Point doubling in Jacobian coordinates assuming a = -3.                   *)
(*                                                                           *)
(* Source: Bernstein [2001] "A software implementation of NIST P-224".       *)
(* ------------------------------------------------------------------------- *)

(***
 *** http://hyperelliptic.org/EFD/g1p/auto-code/shortw/jacobian-3/doubling/dbl-2001-b.op3
 ***)

let j3_dbl_2001_b = new_definition
 `j3_dbl_2001_b (f:A ring,a:A,b:A) (x1,y1,z1) =
      let delta = ring_pow f z1 2 in
      let gamma = ring_pow f y1 2 in
      let beta = ring_mul f x1 gamma in
      let t0 = ring_sub f x1 delta in
      let t1 = ring_add f x1 delta in
      let t2 = ring_mul f t0 t1 in
      let alpha = ring_mul f (ring_of_num f 3) t2 in
      let t3 = ring_pow f alpha 2 in
      let t4 = ring_mul f (ring_of_num f 8) beta in
      let x3 = ring_sub f t3 t4 in
      let t5 = ring_add f y1 z1 in
      let t6 = ring_pow f t5 2 in
      let t7 = ring_sub f t6 gamma in
      let z3 = ring_sub f t7 delta in
      let t8 = ring_mul f (ring_of_num f 4) beta in
      let t9 = ring_sub f t8 x3 in
      let t10 = ring_pow f gamma 2 in
      let t11 = ring_mul f (ring_of_num f 8) t10 in
      let t12 = ring_mul f alpha t9 in
      let y3 = ring_sub f t12 t11 in
      (x3,y3,z3)`;;

let J3_DBL_2001_B = Miz3_inline.prove
 (`!f a b x1 y1 z1:A.
        field f /\
        a = ring_of_int f (-- &3) /\ b IN ring_carrier f /\
        jacobian_point f (x1,y1,z1)
        ==> jacobian_eq f (j3_dbl_2001_b (f,a,b) (x1,y1,z1))
                          (jacobian_add (f,a,b) (x1,y1,z1) (x1,y1,z1))`,
  ("@binding:EC/formulary_jacobian.ml:114:4:J3_DBL_2001_B:0", {miz|!(f:(A)ring) a b x1 y1 z1. (field f /\
a = ring_of_int f (-- &3) /\
b IN ring_carrier f /\
jacobian_point f (x1,y1,z1)
==> jacobian_eq f (j3_dbl_2001_b (f,a,b) (x1,y1,z1))
    (jacobian_add (f,a,b) (x1,y1,z1) (x1,y1,z1)))
proof
  let f be (A)ring;
  let a b x1 y1 z1 be A;
  field f /\
  a = ring_of_int f (-- &3) /\
  b IN ring_carrier f /\
  x1 IN ring_carrier f /\
  y1 IN ring_carrier f /\
  z1 IN ring_carrier f
  ==> jacobian_eq f (j3_dbl_2001_b (f,a,b) (x1,y1,z1))
      (jacobian_add (f,a,b) (x1,y1,z1) (x1,y1,z1)) [sufficient]
  proof
    assume field f /\
    a = ring_of_int f (-- &3) /\
    b IN ring_carrier f /\
    x1 IN ring_carrier f /\
    y1 IN ring_carrier f /\
    z1 IN ring_carrier f [hyp];
    field f [part] by MESON_TAC, hyp;
    a = ring_of_int f (-- &3) [part2] by MESON_TAC, hyp;
    b IN ring_carrier f [part3] by MESON_TAC, hyp;
    x1 IN ring_carrier f [part4] by MESON_TAC, hyp;
    y1 IN ring_carrier f [part5] by MESON_TAC, hyp;
    z1 IN ring_carrier f [part6] by MESON_TAC, hyp;
    jacobian_eq f
    (let delta = ring_pow f z1 2 in
     let gamma = ring_pow f y1 2 in
     let beta = ring_mul f x1 gamma in
     let t0 = ring_sub f x1 delta in
     let t1 = ring_add f x1 delta in
     let t2 = ring_mul f t0 t1 in
     let alpha = ring_mul f (ring_of_num f 3) t2 in
     let t3 = ring_pow f alpha 2 in
     let t4 = ring_mul f (ring_of_num f 8) beta in
     let x3 = ring_sub f t3 t4 in
     let t5 = ring_add f y1 z1 in
     let t6 = ring_pow f t5 2 in
     let t7 = ring_sub f t6 gamma in
     let z3 = ring_sub f t7 delta in
     let t8 = ring_mul f (ring_of_num f 4) beta in
     let t9 = ring_sub f t8 x3 in
     let t10 = ring_pow f gamma 2 in
     let t11 = ring_mul f (ring_of_num f 8) t10 in
     let t12 = ring_mul f alpha t9 in
     let y3 = ring_sub f t12 t11 in x3,y3,z3)
    (if z1 = ring_0 f
     then x1,y1,z1
     else if z1 = ring_0 f
          then x1,y1,z1
          else let v =
                   ring_mul f (ring_of_num f 4)
                   (ring_mul f x1 (ring_pow f y1 2))
               and w =
                   ring_add f
                   (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                   (ring_mul f (ring_of_int f (-- &3)) (ring_pow f z1 4)) in
               let x3 =
                   ring_add f (ring_mul f (ring_neg f (ring_of_num f 2)) v)
                   (ring_pow f w 2) in
               x3,
               ring_add f
               (ring_mul f (ring_neg f (ring_of_num f 8))
               (ring_pow f y1 4))
               (ring_mul f (ring_sub f v x3) w),
               ring_mul f (ring_of_num f 2) (ring_mul f y1 z1)) [sufficient3]
    proof
      cases;
      suppose z1 = ring_0 f [case_hyp];
        jacobian_eq f
        (let delta = ring_pow f (ring_0 f) 2 in
         let gamma = ring_pow f y1 2 in
         let beta = ring_mul f x1 gamma in
         let t0 = ring_sub f x1 delta in
         let t1 = ring_add f x1 delta in
         let t2 = ring_mul f t0 t1 in
         let alpha = ring_mul f (ring_of_num f 3) t2 in
         let t3 = ring_pow f alpha 2 in
         let t4 = ring_mul f (ring_of_num f 8) beta in
         let x3 = ring_sub f t3 t4 in
         let t5 = ring_add f y1 (ring_0 f) in
         let t6 = ring_pow f t5 2 in
         let t7 = ring_sub f t6 gamma in
         let z3 = ring_sub f t7 delta in
         let t8 = ring_mul f (ring_of_num f 4) beta in
         let t9 = ring_sub f t8 x3 in
         let t10 = ring_pow f gamma 2 in
         let t11 = ring_mul f (ring_of_num f 8) t10 in
         let t12 = ring_mul f alpha t9 in
         let y3 = ring_sub f t12 t11 in x3,y3,z3)
        (x1,y1,ring_0 f) [sufficient4] by (ASM_REWRITE_TAC [LET_DEF; LET_END_DEF; PAIR_EQ; jacobian_eq] THEN FIELD_TAC), part, part3, part4, part5, part6, case_hyp;
      qed by ASM_REWRITE_TAC [jacobian_add; jacobian_eq; jacobian_neg; jacobian_0], part, part3, part4, part5, part6, case_hyp, sufficient4;
      suppose ~(z1 = ring_0 f) [case_hyp2];
        jacobian_eq f
        (let delta = ring_pow f z1 2 in
         let gamma = ring_pow f y1 2 in
         let beta = ring_mul f x1 gamma in
         let t0 = ring_sub f x1 delta in
         let t1 = ring_add f x1 delta in
         let t2 = ring_mul f t0 t1 in
         let alpha = ring_mul f (ring_of_num f 3) t2 in
         let t3 = ring_pow f alpha 2 in
         let t4 = ring_mul f (ring_of_num f 8) beta in
         let x3 = ring_sub f t3 t4 in
         let t5 = ring_add f y1 z1 in
         let t6 = ring_pow f t5 2 in
         let t7 = ring_sub f t6 gamma in
         let z3 = ring_sub f t7 delta in
         let t8 = ring_mul f (ring_of_num f 4) beta in
         let t9 = ring_sub f t8 x3 in
         let t10 = ring_pow f gamma 2 in
         let t11 = ring_mul f (ring_of_num f 8) t10 in
         let t12 = ring_mul f alpha t9 in
         let y3 = ring_sub f t12 t11 in x3,y3,z3)
        (let v = ring_mul f (ring_of_num f 4) (ring_mul f x1 (ring_pow f y1 2))
         and w =
             ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
             (ring_mul f (ring_of_int f (-- &3)) (ring_pow f z1 4)) in
         let x3 =
             ring_add f (ring_mul f (ring_neg f (ring_of_num f 2)) v)
             (ring_pow f w 2) in
         x3,
         ring_add f
         (ring_mul f (ring_neg f (ring_of_num f 8)) (ring_pow f y1 4))
         (ring_mul f (ring_sub f v x3) w),
         ring_mul f (ring_of_num f 2) (ring_mul f y1 z1)) [sufficient5] by (ASM_REWRITE_TAC [LET_DEF; LET_END_DEF; PAIR_EQ; jacobian_eq] THEN FIELD_TAC), part, part3, part4, part5, part6, case_hyp2;
      qed by ASM_REWRITE_TAC [jacobian_add; jacobian_eq; jacobian_neg; jacobian_0], part, part3, part4, part5, part6, case_hyp2, sufficient5;
    end;
    jacobian_eq f (j3_dbl_2001_b (f,ring_of_int f (-- &3),b) (x1,y1,z1))
    (jacobian_add (f,ring_of_int f (-- &3),b) (x1,y1,z1) (x1,y1,z1)) [sufficient2] by REWRITE_TAC
      [j3_dbl_2001_b; jacobian_add; jacobian_eq; jacobian_neg; jacobian_0], sufficient3;
  qed by FIRST_X_ASSUM SUBST_ALL_TAC, part, part2, part3, part4, part5, part6, sufficient2;
qed by REWRITE_TAC [jacobian_point], sufficient;
|miz}));;

let J3_DBL_2001_B' = Miz3_inline.prove
 (`!f a b x1 y1 z1:A.
        field f /\
        a = ring_of_int f (-- &3) /\ b IN ring_carrier f /\
        jacobian_point f (x1,y1,z1) /\
        (z1 = ring_0 f ==> (x1,y1,z1) = jacobian_0 (f,a,b))
        ==> j3_dbl_2001_b (f,a,b) (x1,y1,z1) =
            jacobian_add (f,a,b) (x1,y1,z1) (x1,y1,z1)`,
  ("@binding:EC/formulary_jacobian.ml:131:4:J3_DBL_2001_B':0", {miz|!(f:(A)ring) a b x1 y1 z1. (field f /\
a = ring_of_int f (-- &3) /\
b IN ring_carrier f /\
jacobian_point f (x1,y1,z1) /\
(z1 = ring_0 f ==> x1,y1,z1 = jacobian_0 (f,a,b))
==> j3_dbl_2001_b (f,a,b) (x1,y1,z1) =
    jacobian_add (f,a,b) (x1,y1,z1) (x1,y1,z1))
proof
  let f be (A)ring;
  let a b x1 y1 z1 be A;
  field f /\
  a = ring_of_int f (-- &3) /\
  b IN ring_carrier f /\
  (x1 IN ring_carrier f /\ y1 IN ring_carrier f /\ z1 IN ring_carrier f) /\
  (z1 = ring_0 f ==> x1,y1,z1 = jacobian_0 (f,a,b))
  ==> j3_dbl_2001_b (f,a,b) (x1,y1,z1) =
      jacobian_add (f,a,b) (x1,y1,z1) (x1,y1,z1) [sufficient]
  proof
    cases;
    suppose z1 = ring_0 f [case_hyp];
      field f /\
      a = ring_of_int f (-- &3) /\
      b IN ring_carrier f /\
      (x1 IN ring_carrier f /\
       y1 IN ring_carrier f /\
       ring_0 f IN ring_carrier f) /\
      x1 = ring_1 f /\
      y1 = ring_1 f
      ==> (let delta = ring_pow f (ring_0 f) 2 in
           let gamma = ring_pow f y1 2 in
           let beta = ring_mul f x1 gamma in
           let t0 = ring_sub f x1 delta in
           let t1 = ring_add f x1 delta in
           let t2 = ring_mul f t0 t1 in
           let alpha = ring_mul f (ring_of_num f 3) t2 in
           let t3 = ring_pow f alpha 2 in
           let t4 = ring_mul f (ring_of_num f 8) beta in
           let x3 = ring_sub f t3 t4 in
           let t5 = ring_add f y1 (ring_0 f) in
           let t6 = ring_pow f t5 2 in
           let t7 = ring_sub f t6 gamma in
           let z3 = ring_sub f t7 delta in
           let t8 = ring_mul f (ring_of_num f 4) beta in
           let t9 = ring_sub f t8 x3 in
           let t10 = ring_pow f gamma 2 in
           let t11 = ring_mul f (ring_of_num f 8) t10 in
           let t12 = ring_mul f alpha t9 in
           let y3 = ring_sub f t12 t11 in x3,y3,z3) =
          x1,y1,ring_0 f [sufficient2]
      proof
        assume field f /\
        a = ring_of_int f (-- &3) /\
        b IN ring_carrier f /\
        (x1 IN ring_carrier f /\
         y1 IN ring_carrier f /\
         ring_0 f IN ring_carrier f) /\
        x1 = ring_1 f /\
        y1 = ring_1 f [hyp];
        field f [part] by MESON_TAC, hyp;
        a = ring_of_int f (-- &3) [part2] by MESON_TAC, hyp;
        b IN ring_carrier f [part3] by MESON_TAC, hyp;
        x1 IN ring_carrier f [part4] by MESON_TAC, hyp;
        y1 IN ring_carrier f [part5] by MESON_TAC, hyp;
        ring_0 f IN ring_carrier f [part6] by MESON_TAC, hyp;
        x1 = ring_1 f [part7] by MESON_TAC, hyp;
        y1 = ring_1 f [part8] by MESON_TAC, hyp;
        now [sufficient3]
          assume ring_1 f IN ring_carrier f [hyp3];
          thus (let delta = ring_pow f (ring_0 f) 2 in
           let gamma = ring_pow f (ring_1 f) 2 in
           let beta = ring_mul f (ring_1 f) gamma in
           let t0 = ring_sub f (ring_1 f) delta in
           let t1 = ring_add f (ring_1 f) delta in
           let t2 = ring_mul f t0 t1 in
           let alpha = ring_mul f (ring_of_num f 3) t2 in
           let t3 = ring_pow f alpha 2 in
           let t4 = ring_mul f (ring_of_num f 8) beta in
           let x3 = ring_sub f t3 t4 in
           let t5 = ring_add f (ring_1 f) (ring_0 f) in
           let t6 = ring_pow f t5 2 in
           let t7 = ring_sub f t6 gamma in
           let z3 = ring_sub f t7 delta in
           let t8 = ring_mul f (ring_of_num f 4) beta in
           let t9 = ring_sub f t8 x3 in
           let t10 = ring_pow f gamma 2 in
           let t11 = ring_mul f (ring_of_num f 8) t10 in
           let t12 = ring_mul f alpha t9 in
           let y3 = ring_sub f t12 t11 in x3,y3,z3) =
          ring_1 f,ring_1 f,ring_0 f by (ASM_REWRITE_TAC [LET_DEF; LET_END_DEF; PAIR_EQ; jacobian_eq] THEN FIELD_TAC), part, part3, hyp3, hyp3, part6;
        end;
      qed by REPEAT (FIRST_X_ASSUM SUBST_ALL_TAC), case_hyp, part, part2, part3, part4, part5, part6, part7, part8, sufficient3;
    qed by ASM_REWRITE_TAC
      [jacobian_add;
      jacobian_eq;
      jacobian_0;
      PAIR_EQ;
      jacobian_neg;
      jacobian_0;
      j3_dbl_2001_b], case_hyp, sufficient2;
    suppose ~(z1 = ring_0 f) [case_hyp2];
      field f /\
      a = ring_of_int f (-- &3) /\
      b IN ring_carrier f /\
      x1 IN ring_carrier f /\
      y1 IN ring_carrier f /\
      z1 IN ring_carrier f
      ==> (let delta = ring_pow f z1 2 in
           let gamma = ring_pow f y1 2 in
           let beta = ring_mul f x1 gamma in
           let t0 = ring_sub f x1 delta in
           let t1 = ring_add f x1 delta in
           let t2 = ring_mul f t0 t1 in
           let alpha = ring_mul f (ring_of_num f 3) t2 in
           let t3 = ring_pow f alpha 2 in
           let t4 = ring_mul f (ring_of_num f 8) beta in
           let x3 = ring_sub f t3 t4 in
           let t5 = ring_add f y1 z1 in
           let t6 = ring_pow f t5 2 in
           let t7 = ring_sub f t6 gamma in
           let z3 = ring_sub f t7 delta in
           let t8 = ring_mul f (ring_of_num f 4) beta in
           let t9 = ring_sub f t8 x3 in
           let t10 = ring_pow f gamma 2 in
           let t11 = ring_mul f (ring_of_num f 8) t10 in
           let t12 = ring_mul f alpha t9 in
           let y3 = ring_sub f t12 t11 in x3,y3,z3) =
          (let v =
               ring_mul f (ring_of_num f 4) (ring_mul f x1 (ring_pow f y1 2))
           and w =
               ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
               (ring_mul f a (ring_pow f z1 4)) in
           let x3 =
               ring_add f (ring_mul f (ring_neg f (ring_of_num f 2)) v)
               (ring_pow f w 2) in
           x3,
           ring_add f
           (ring_mul f (ring_neg f (ring_of_num f 8)) (ring_pow f y1 4))
           (ring_mul f (ring_sub f v x3) w),
           ring_mul f (ring_of_num f 2) (ring_mul f y1 z1)) [sufficient4]
      proof
        assume field f /\
        a = ring_of_int f (-- &3) /\
        b IN ring_carrier f /\
        x1 IN ring_carrier f /\
        y1 IN ring_carrier f /\
        z1 IN ring_carrier f [hyp4];
        field f [part9] by MESON_TAC, hyp4;
        a = ring_of_int f (-- &3) [part10] by MESON_TAC, hyp4;
        b IN ring_carrier f [part11] by MESON_TAC, hyp4;
        x1 IN ring_carrier f [part12] by MESON_TAC, hyp4;
        y1 IN ring_carrier f [part13] by MESON_TAC, hyp4;
        z1 IN ring_carrier f [part14] by MESON_TAC, hyp4;
        (let delta = ring_pow f z1 2 in
         let gamma = ring_pow f y1 2 in
         let beta = ring_mul f x1 gamma in
         let t0 = ring_sub f x1 delta in
         let t1 = ring_add f x1 delta in
         let t2 = ring_mul f t0 t1 in
         let alpha = ring_mul f (ring_of_num f 3) t2 in
         let t3 = ring_pow f alpha 2 in
         let t4 = ring_mul f (ring_of_num f 8) beta in
         let x3 = ring_sub f t3 t4 in
         let t5 = ring_add f y1 z1 in
         let t6 = ring_pow f t5 2 in
         let t7 = ring_sub f t6 gamma in
         let z3 = ring_sub f t7 delta in
         let t8 = ring_mul f (ring_of_num f 4) beta in
         let t9 = ring_sub f t8 x3 in
         let t10 = ring_pow f gamma 2 in
         let t11 = ring_mul f (ring_of_num f 8) t10 in
         let t12 = ring_mul f alpha t9 in
         let y3 = ring_sub f t12 t11 in x3,y3,z3) =
        (let v = ring_mul f (ring_of_num f 4) (ring_mul f x1 (ring_pow f y1 2))
         and w =
             ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
             (ring_mul f (ring_of_int f (-- &3)) (ring_pow f z1 4)) in
         let x3 =
             ring_add f (ring_mul f (ring_neg f (ring_of_num f 2)) v)
             (ring_pow f w 2) in
         x3,
         ring_add f
         (ring_mul f (ring_neg f (ring_of_num f 8)) (ring_pow f y1 4))
         (ring_mul f (ring_sub f v x3) w),
         ring_mul f (ring_of_num f 2) (ring_mul f y1 z1)) [sufficient5] by (ASM_REWRITE_TAC [LET_DEF; LET_END_DEF; PAIR_EQ; jacobian_eq] THEN FIELD_TAC), case_hyp2, part9, part11, part12, part13, part14;
      qed by REPEAT (FIRST_X_ASSUM SUBST_ALL_TAC), case_hyp2, part9, part10, part11, part12, part13, part14, sufficient5;
    qed by ASM_REWRITE_TAC
      [jacobian_add;
      jacobian_eq;
      jacobian_0;
      PAIR_EQ;
      jacobian_neg;
      jacobian_0;
      j3_dbl_2001_b], case_hyp2, sufficient4;
  end;
qed by REWRITE_TAC [jacobian_point], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Point doubling in Jacobian coordinates assuming a = 0.                    *)
(*                                                                           *)
(* Source: Lange [2009].                                                     *)
(* ------------------------------------------------------------------------- *)

(***
 *** https://hyperelliptic.org/EFD/g1p/auto-code/shortw/jacobian-0/doubling/dbl-2009-l.op3
 ***)

let j0_dbl_2009_l = new_definition
 `j0_dbl_2009_l (f:A ring,a:A,b:A) (x1,y1,z1) =
      let a = ring_pow f x1 2 in
      let b = ring_pow f y1 2 in
      let c = ring_pow f b 2 in
      let t0 = ring_add f x1 b in
      let t1 = ring_pow f t0 2 in
      let t2 = ring_sub f t1 a in
      let t3 = ring_sub f t2 c in
      let d = ring_mul f (ring_of_num f 2) t3 in
      let e = ring_mul f (ring_of_num f 3) a in
      let g = ring_pow f e 2 in
      let t4 = ring_mul f (ring_of_num f 2) d in
      let x3 = ring_sub f g t4 in
      let t5 = ring_sub f d x3 in
      let t6 = ring_mul f (ring_of_num f 8) c in
      let t7 = ring_mul f e t5 in
      let y3 = ring_sub f t7 t6 in
      let t8 = ring_mul f y1 z1 in
      let z3 = ring_mul f (ring_of_num f 2) t8 in
      (x3,y3,z3)`;;

let J0_DBL_2009_L = Miz3_inline.prove
 (`!f a b x1 y1 z1:A.
        field f /\
        a = ring_0 f /\ b IN ring_carrier f /\
        jacobian_point f (x1,y1,z1)
        ==> jacobian_eq f (j0_dbl_2009_l (f,a,b) (x1,y1,z1))
                          (jacobian_add (f,a,b) (x1,y1,z1) (x1,y1,z1))`,
  ("@binding:EC/formulary_jacobian.ml:181:4:J0_DBL_2009_L:0", {miz|!(f:(A)ring) a b x1 y1 z1. (field f /\
a = ring_0 f /\
b IN ring_carrier f /\
jacobian_point f (x1,y1,z1)
==> jacobian_eq f (j0_dbl_2009_l (f,a,b) (x1,y1,z1))
    (jacobian_add (f,a,b) (x1,y1,z1) (x1,y1,z1)))
proof
  let f be (A)ring;
  let a b x1 y1 z1 be A;
  field f /\
  a = ring_0 f /\
  b IN ring_carrier f /\
  x1 IN ring_carrier f /\
  y1 IN ring_carrier f /\
  z1 IN ring_carrier f
  ==> jacobian_eq f (j0_dbl_2009_l (f,a,b) (x1,y1,z1))
      (jacobian_add (f,a,b) (x1,y1,z1) (x1,y1,z1)) [sufficient]
  proof
    assume field f /\
    a = ring_0 f /\
    b IN ring_carrier f /\
    x1 IN ring_carrier f /\
    y1 IN ring_carrier f /\
    z1 IN ring_carrier f [hyp];
    field f [part] by MESON_TAC, hyp;
    a = ring_0 f [part2] by MESON_TAC, hyp;
    b IN ring_carrier f [part3] by MESON_TAC, hyp;
    x1 IN ring_carrier f [part4] by MESON_TAC, hyp;
    y1 IN ring_carrier f [part5] by MESON_TAC, hyp;
    z1 IN ring_carrier f [part6] by MESON_TAC, hyp;
    jacobian_eq f
    (let a = ring_pow f x1 2 in
     let b = ring_pow f y1 2 in
     let c = ring_pow f b 2 in
     let t0 = ring_add f x1 b in
     let t1 = ring_pow f t0 2 in
     let t2 = ring_sub f t1 a in
     let t3 = ring_sub f t2 c in
     let d = ring_mul f (ring_of_num f 2) t3 in
     let e = ring_mul f (ring_of_num f 3) a in
     let g = ring_pow f e 2 in
     let t4 = ring_mul f (ring_of_num f 2) d in
     let x3 = ring_sub f g t4 in
     let t5 = ring_sub f d x3 in
     let t6 = ring_mul f (ring_of_num f 8) c in
     let t7 = ring_mul f e t5 in
     let y3 = ring_sub f t7 t6 in
     let t8 = ring_mul f y1 z1 in
     let z3 = ring_mul f (ring_of_num f 2) t8 in x3,y3,z3)
    (if z1 = ring_0 f
     then x1,y1,z1
     else if z1 = ring_0 f
          then x1,y1,z1
          else let v =
                   ring_mul f (ring_of_num f 4)
                   (ring_mul f x1 (ring_pow f y1 2))
               and w =
                   ring_add f
                   (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                   (ring_mul f (ring_0 f) (ring_pow f z1 4)) in
               let x3 =
                   ring_add f (ring_mul f (ring_neg f (ring_of_num f 2)) v)
                   (ring_pow f w 2) in
               x3,
               ring_add f
               (ring_mul f (ring_neg f (ring_of_num f 8))
               (ring_pow f y1 4))
               (ring_mul f (ring_sub f v x3) w),
               ring_mul f (ring_of_num f 2) (ring_mul f y1 z1)) [sufficient3]
    proof
      cases;
      suppose z1 = ring_0 f [case_hyp];
        jacobian_eq f
        (let a = ring_pow f x1 2 in
         let b = ring_pow f y1 2 in
         let c = ring_pow f b 2 in
         let t0 = ring_add f x1 b in
         let t1 = ring_pow f t0 2 in
         let t2 = ring_sub f t1 a in
         let t3 = ring_sub f t2 c in
         let d = ring_mul f (ring_of_num f 2) t3 in
         let e = ring_mul f (ring_of_num f 3) a in
         let g = ring_pow f e 2 in
         let t4 = ring_mul f (ring_of_num f 2) d in
         let x3 = ring_sub f g t4 in
         let t5 = ring_sub f d x3 in
         let t6 = ring_mul f (ring_of_num f 8) c in
         let t7 = ring_mul f e t5 in
         let y3 = ring_sub f t7 t6 in
         let t8 = ring_mul f y1 (ring_0 f) in
         let z3 = ring_mul f (ring_of_num f 2) t8 in x3,y3,z3)
        (x1,y1,ring_0 f) [sufficient4] by (ASM_REWRITE_TAC [LET_DEF; LET_END_DEF; PAIR_EQ; jacobian_eq] THEN FIELD_TAC), part, part3, part4, part5, part6, case_hyp;
      qed by ASM_REWRITE_TAC [jacobian_add; jacobian_eq; jacobian_neg; jacobian_0], part, part3, part4, part5, part6, case_hyp, sufficient4;
      suppose ~(z1 = ring_0 f) [case_hyp2];
        jacobian_eq f
        (let a = ring_pow f x1 2 in
         let b = ring_pow f y1 2 in
         let c = ring_pow f b 2 in
         let t0 = ring_add f x1 b in
         let t1 = ring_pow f t0 2 in
         let t2 = ring_sub f t1 a in
         let t3 = ring_sub f t2 c in
         let d = ring_mul f (ring_of_num f 2) t3 in
         let e = ring_mul f (ring_of_num f 3) a in
         let g = ring_pow f e 2 in
         let t4 = ring_mul f (ring_of_num f 2) d in
         let x3 = ring_sub f g t4 in
         let t5 = ring_sub f d x3 in
         let t6 = ring_mul f (ring_of_num f 8) c in
         let t7 = ring_mul f e t5 in
         let y3 = ring_sub f t7 t6 in
         let t8 = ring_mul f y1 z1 in
         let z3 = ring_mul f (ring_of_num f 2) t8 in x3,y3,z3)
        (let v = ring_mul f (ring_of_num f 4) (ring_mul f x1 (ring_pow f y1 2))
         and w =
             ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
             (ring_mul f (ring_0 f) (ring_pow f z1 4)) in
         let x3 =
             ring_add f (ring_mul f (ring_neg f (ring_of_num f 2)) v)
             (ring_pow f w 2) in
         x3,
         ring_add f
         (ring_mul f (ring_neg f (ring_of_num f 8)) (ring_pow f y1 4))
         (ring_mul f (ring_sub f v x3) w),
         ring_mul f (ring_of_num f 2) (ring_mul f y1 z1)) [sufficient5] by (ASM_REWRITE_TAC [LET_DEF; LET_END_DEF; PAIR_EQ; jacobian_eq] THEN FIELD_TAC), part, part3, part4, part5, part6, case_hyp2;
      qed by ASM_REWRITE_TAC [jacobian_add; jacobian_eq; jacobian_neg; jacobian_0], part, part3, part4, part5, part6, case_hyp2, sufficient5;
    end;
    jacobian_eq f (j0_dbl_2009_l (f,ring_0 f,b) (x1,y1,z1))
    (jacobian_add (f,ring_0 f,b) (x1,y1,z1) (x1,y1,z1)) [sufficient2] by REWRITE_TAC
      [j0_dbl_2009_l; jacobian_add; jacobian_eq; jacobian_neg; jacobian_0], sufficient3;
  qed by FIRST_X_ASSUM SUBST_ALL_TAC, part, part2, part3, part4, part5, part6, sufficient2;
qed by REWRITE_TAC [jacobian_point], sufficient;
|miz}));;

let J0_DBL_2009_L' = Miz3_inline.prove
 (`!f a b x1 y1 z1:A.
        field f /\
        a = ring_0 f /\ b IN ring_carrier f /\
        jacobian_point f (x1,y1,z1) /\
        (z1 = ring_0 f ==> (x1,y1,z1) = jacobian_0 (f,a,b))
        ==> j0_dbl_2009_l (f,a,b) (x1,y1,z1) =
            jacobian_add (f,a,b) (x1,y1,z1) (x1,y1,z1)`,
  ("@binding:EC/formulary_jacobian.ml:198:4:J0_DBL_2009_L':0", {miz|!(f:(A)ring) a b x1 y1 z1. (field f /\
a = ring_0 f /\
b IN ring_carrier f /\
jacobian_point f (x1,y1,z1) /\
(z1 = ring_0 f ==> x1,y1,z1 = jacobian_0 (f,a,b))
==> j0_dbl_2009_l (f,a,b) (x1,y1,z1) =
    jacobian_add (f,a,b) (x1,y1,z1) (x1,y1,z1))
proof
  let f be (A)ring;
  let a b x1 y1 z1 be A;
  field f /\
  a = ring_0 f /\
  b IN ring_carrier f /\
  (x1 IN ring_carrier f /\ y1 IN ring_carrier f /\ z1 IN ring_carrier f) /\
  (z1 = ring_0 f ==> x1,y1,z1 = jacobian_0 (f,a,b))
  ==> j0_dbl_2009_l (f,a,b) (x1,y1,z1) =
      jacobian_add (f,a,b) (x1,y1,z1) (x1,y1,z1) [sufficient]
  proof
    cases;
    suppose z1 = ring_0 f [case_hyp];
      field f /\
      a = ring_0 f /\
      b IN ring_carrier f /\
      (x1 IN ring_carrier f /\
       y1 IN ring_carrier f /\
       ring_0 f IN ring_carrier f) /\
      x1 = ring_1 f /\
      y1 = ring_1 f
      ==> (let a = ring_pow f x1 2 in
           let b = ring_pow f y1 2 in
           let c = ring_pow f b 2 in
           let t0 = ring_add f x1 b in
           let t1 = ring_pow f t0 2 in
           let t2 = ring_sub f t1 a in
           let t3 = ring_sub f t2 c in
           let d = ring_mul f (ring_of_num f 2) t3 in
           let e = ring_mul f (ring_of_num f 3) a in
           let g = ring_pow f e 2 in
           let t4 = ring_mul f (ring_of_num f 2) d in
           let x3 = ring_sub f g t4 in
           let t5 = ring_sub f d x3 in
           let t6 = ring_mul f (ring_of_num f 8) c in
           let t7 = ring_mul f e t5 in
           let y3 = ring_sub f t7 t6 in
           let t8 = ring_mul f y1 (ring_0 f) in
           let z3 = ring_mul f (ring_of_num f 2) t8 in x3,y3,z3) =
          x1,y1,ring_0 f [sufficient2]
      proof
        assume field f /\
        a = ring_0 f /\
        b IN ring_carrier f /\
        (x1 IN ring_carrier f /\
         y1 IN ring_carrier f /\
         ring_0 f IN ring_carrier f) /\
        x1 = ring_1 f /\
        y1 = ring_1 f [hyp];
        field f [part] by MESON_TAC, hyp;
        a = ring_0 f [part2] by MESON_TAC, hyp;
        b IN ring_carrier f [part3] by MESON_TAC, hyp;
        x1 IN ring_carrier f [part4] by MESON_TAC, hyp;
        y1 IN ring_carrier f [part5] by MESON_TAC, hyp;
        ring_0 f IN ring_carrier f [part6] by MESON_TAC, hyp;
        x1 = ring_1 f [part7] by MESON_TAC, hyp;
        y1 = ring_1 f [part8] by MESON_TAC, hyp;
        now [sufficient3]
          assume ring_1 f IN ring_carrier f [hyp3];
          thus (let a = ring_pow f (ring_1 f) 2 in
           let b = ring_pow f (ring_1 f) 2 in
           let c = ring_pow f b 2 in
           let t0 = ring_add f (ring_1 f) b in
           let t1 = ring_pow f t0 2 in
           let t2 = ring_sub f t1 a in
           let t3 = ring_sub f t2 c in
           let d = ring_mul f (ring_of_num f 2) t3 in
           let e = ring_mul f (ring_of_num f 3) a in
           let g = ring_pow f e 2 in
           let t4 = ring_mul f (ring_of_num f 2) d in
           let x3 = ring_sub f g t4 in
           let t5 = ring_sub f d x3 in
           let t6 = ring_mul f (ring_of_num f 8) c in
           let t7 = ring_mul f e t5 in
           let y3 = ring_sub f t7 t6 in
           let t8 = ring_mul f (ring_1 f) (ring_0 f) in
           let z3 = ring_mul f (ring_of_num f 2) t8 in x3,y3,z3) =
          ring_1 f,ring_1 f,ring_0 f by (ASM_REWRITE_TAC [LET_DEF; LET_END_DEF; PAIR_EQ; jacobian_eq] THEN FIELD_TAC), part, part3, hyp3, hyp3, part6;
        end;
      qed by REPEAT (FIRST_X_ASSUM SUBST_ALL_TAC), case_hyp, part, part2, part3, part4, part5, part6, part7, part8, sufficient3;
    qed by ASM_REWRITE_TAC
      [jacobian_add;
      jacobian_eq;
      jacobian_0;
      PAIR_EQ;
      jacobian_neg;
      jacobian_0;
      j0_dbl_2009_l], case_hyp, sufficient2;
    suppose ~(z1 = ring_0 f) [case_hyp2];
      field f /\
      a = ring_0 f /\
      b IN ring_carrier f /\
      x1 IN ring_carrier f /\
      y1 IN ring_carrier f /\
      z1 IN ring_carrier f
      ==> (let a = ring_pow f x1 2 in
           let b = ring_pow f y1 2 in
           let c = ring_pow f b 2 in
           let t0 = ring_add f x1 b in
           let t1 = ring_pow f t0 2 in
           let t2 = ring_sub f t1 a in
           let t3 = ring_sub f t2 c in
           let d = ring_mul f (ring_of_num f 2) t3 in
           let e = ring_mul f (ring_of_num f 3) a in
           let g = ring_pow f e 2 in
           let t4 = ring_mul f (ring_of_num f 2) d in
           let x3 = ring_sub f g t4 in
           let t5 = ring_sub f d x3 in
           let t6 = ring_mul f (ring_of_num f 8) c in
           let t7 = ring_mul f e t5 in
           let y3 = ring_sub f t7 t6 in
           let t8 = ring_mul f y1 z1 in
           let z3 = ring_mul f (ring_of_num f 2) t8 in x3,y3,z3) =
          (let v =
               ring_mul f (ring_of_num f 4) (ring_mul f x1 (ring_pow f y1 2))
           and w =
               ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
               (ring_mul f a (ring_pow f z1 4)) in
           let x3 =
               ring_add f (ring_mul f (ring_neg f (ring_of_num f 2)) v)
               (ring_pow f w 2) in
           x3,
           ring_add f
           (ring_mul f (ring_neg f (ring_of_num f 8)) (ring_pow f y1 4))
           (ring_mul f (ring_sub f v x3) w),
           ring_mul f (ring_of_num f 2) (ring_mul f y1 z1)) [sufficient4]
      proof
        assume field f /\
        a = ring_0 f /\
        b IN ring_carrier f /\
        x1 IN ring_carrier f /\
        y1 IN ring_carrier f /\
        z1 IN ring_carrier f [hyp4];
        field f [part9] by MESON_TAC, hyp4;
        a = ring_0 f [part10] by MESON_TAC, hyp4;
        b IN ring_carrier f [part11] by MESON_TAC, hyp4;
        x1 IN ring_carrier f [part12] by MESON_TAC, hyp4;
        y1 IN ring_carrier f [part13] by MESON_TAC, hyp4;
        z1 IN ring_carrier f [part14] by MESON_TAC, hyp4;
        (let a = ring_pow f x1 2 in
         let b = ring_pow f y1 2 in
         let c = ring_pow f b 2 in
         let t0 = ring_add f x1 b in
         let t1 = ring_pow f t0 2 in
         let t2 = ring_sub f t1 a in
         let t3 = ring_sub f t2 c in
         let d = ring_mul f (ring_of_num f 2) t3 in
         let e = ring_mul f (ring_of_num f 3) a in
         let g = ring_pow f e 2 in
         let t4 = ring_mul f (ring_of_num f 2) d in
         let x3 = ring_sub f g t4 in
         let t5 = ring_sub f d x3 in
         let t6 = ring_mul f (ring_of_num f 8) c in
         let t7 = ring_mul f e t5 in
         let y3 = ring_sub f t7 t6 in
         let t8 = ring_mul f y1 z1 in
         let z3 = ring_mul f (ring_of_num f 2) t8 in x3,y3,z3) =
        (let v = ring_mul f (ring_of_num f 4) (ring_mul f x1 (ring_pow f y1 2))
         and w =
             ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
             (ring_mul f (ring_0 f) (ring_pow f z1 4)) in
         let x3 =
             ring_add f (ring_mul f (ring_neg f (ring_of_num f 2)) v)
             (ring_pow f w 2) in
         x3,
         ring_add f
         (ring_mul f (ring_neg f (ring_of_num f 8)) (ring_pow f y1 4))
         (ring_mul f (ring_sub f v x3) w),
         ring_mul f (ring_of_num f 2) (ring_mul f y1 z1)) [sufficient5] by (ASM_REWRITE_TAC [LET_DEF; LET_END_DEF; PAIR_EQ; jacobian_eq] THEN FIELD_TAC), case_hyp2, part9, part11, part12, part13, part14;
      qed by REPEAT (FIRST_X_ASSUM SUBST_ALL_TAC), case_hyp2, part9, part10, part11, part12, part13, part14, sufficient5;
    qed by ASM_REWRITE_TAC
      [jacobian_add;
      jacobian_eq;
      jacobian_0;
      PAIR_EQ;
      jacobian_neg;
      jacobian_0;
      j0_dbl_2009_l], case_hyp2, sufficient4;
  end;
qed by REWRITE_TAC [jacobian_point], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Pure point addition in Jacobian coordinates. This sequence never uses     *)
(* the value of "a" so there's no special optimized version for special "a". *)
(*                                                                           *)
(* Source: Bernstein-Lange [2007] "Faster addition and doubling..."          *)
(*                                                                           *)
(* Note the correctness is not proved in cases where the points are equal    *)
(* (or projectively equivalent), or either input is 0 (point at infinity).   *)
(* ------------------------------------------------------------------------- *)

(***
 *** http://hyperelliptic.org/EFD/g1p/auto-code/shortw/jacobian/addition/add-2007-bl.op3
 ***)

let ja_add_2007_bl = new_definition
 `ja_add_2007_bl (f:A ring,a:A,b:A) (x1,y1,z1) (x2,y2,z2) =
      let z1z1 = ring_pow f z1 2 in
      let z2z2 = ring_pow f z2 2 in
      let u1 = ring_mul f x1 z2z2 in
      let u2 = ring_mul f x2 z1z1 in
      let t0 = ring_mul f z2 z2z2 in
      let s1 = ring_mul f y1 t0 in
      let t1 = ring_mul f z1 z1z1 in
      let s2 = ring_mul f y2 t1 in
      let h = ring_sub f u2 u1 in
      let t2 = ring_mul f (ring_of_num f 2) h in
      let i = ring_pow f t2 2 in
      let j = ring_mul f h i in
      let t3 = ring_sub f s2 s1 in
      let r = ring_mul f (ring_of_num f 2) t3 in
      let v = ring_mul f u1 i in
      let t4 = ring_pow f r 2 in
      let t5 = ring_mul f (ring_of_num f 2) v in
      let t6 = ring_sub f t4 j in
      let x3 = ring_sub f t6 t5 in
      let t7 = ring_sub f v x3 in
      let t8 = ring_mul f s1 j in
      let t9 = ring_mul f (ring_of_num f 2) t8 in
      let t10 = ring_mul f r t7 in
      let y3 = ring_sub f t10 t9 in
      let t11 = ring_add f z1 z2 in
      let t12 = ring_pow f t11 2 in
      let t13 = ring_sub f t12 z1z1 in
      let t14 = ring_sub f t13 z2z2 in
      let z3 = ring_mul f t14 h in
      (x3,y3,z3)`;;

let JA_ADD_2007_BL = Miz3_inline.prove
 (`!f a b x1 y1 z1 x2 y2 z2:A.
        field f /\ ~(ring_char f = 2) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        jacobian_point f (x1,y1,z1) /\ jacobian_point f (x2,y2,z2) /\
        ~(z1 = ring_0 f) /\ ~(z2 = ring_0 f) /\
        ~(jacobian_eq f (x1,y1,z1) (x2,y2,z2))
        ==> jacobian_eq f (ja_add_2007_bl (f,a,b) (x1,y1,z1) (x2,y2,z2))
                          (jacobian_add (f,a,b) (x1,y1,z1) (x2,y2,z2))`,
  ("@binding:EC/formulary_jacobian.ml:263:4:JA_ADD_2007_BL:0", {miz|!(f :(A)ring) a b x1 y1 z1 x2 y2 z2.
    field (f :(A)ring) /\
    ~(ring_char (f :(A)ring) = 2) /\
    a IN ring_carrier (f :(A)ring) /\
    b IN ring_carrier (f :(A)ring) /\
    jacobian_point (f :(A)ring) (x1,y1,z1) /\
    jacobian_point (f :(A)ring) (x2,y2,z2) /\
    ~(z1 = ring_0 (f :(A)ring)) /\
    ~(z2 = ring_0 (f :(A)ring)) /\
    ~jacobian_eq (f :(A)ring) (x1,y1,z1) (x2,y2,z2)
    ==> jacobian_eq (f :(A)ring)
        (ja_add_2007_bl ((f :(A)ring),a,b) (x1,y1,z1) (x2,y2,z2))
        (jacobian_add ((f :(A)ring),a,b) (x1,y1,z1) (x2,y2,z2)) [1]
proof
  let f be (A)ring;
  let a b x1 y1 z1 x2 y2 z2 be A;
  field f
  ==> ~(ring_char f = 2) /\
      a IN ring_carrier f /\
      b IN ring_carrier f /\
      (x1 IN ring_carrier f /\
       y1 IN ring_carrier f /\
       z1 IN ring_carrier f) /\
      (x2 IN ring_carrier f /\
       y2 IN ring_carrier f /\
       z2 IN ring_carrier f) /\
      ~(z1 = ring_0 f) /\
      ~(z2 = ring_0 f) /\
      ~jacobian_eq f (x1,y1,z1) (x2,y2,z2)
  ==> jacobian_eq f (ja_add_2007_bl (f,a,b) (x1,y1,z1) (x2,y2,z2))
      (jacobian_add (f,a,b) (x1,y1,z1) (x2,y2,z2)) [2]
  proof
    assume field f [3];
    ~(z2 = ring_0 f)
    ==> ~(z1 = ring_0 f)
    ==> z2 IN ring_carrier f
    ==> y2 IN ring_carrier f
    ==> x2 IN ring_carrier f
    ==> z1 IN ring_carrier f
    ==> y1 IN ring_carrier f
    ==> x1 IN ring_carrier f
    ==> b IN ring_carrier f
    ==> a IN ring_carrier f
    ==> ~num_divides (ring_char f) 2
    ==> ~jacobian_eq f (x1,y1,z1) (x2,y2,z2)
    ==> jacobian_eq f (ja_add_2007_bl (f,a,b) (x1,y1,z1) (x2,y2,z2))
    (jacobian_add (f,a,b) (x1,y1,z1) (x2,y2,z2)) [4]
    proof
      assume ~(z2 = ring_0 f) [5];
      assume ~(z1 = ring_0 f) [6];
      assume z2 IN ring_carrier f [7];
      assume y2 IN ring_carrier f [8];
      assume x2 IN ring_carrier f [9];
      assume z1 IN ring_carrier f [10];
      assume y1 IN ring_carrier f [11];
      assume x1 IN ring_carrier f [12];
      assume b IN ring_carrier f [13];
      assume a IN ring_carrier f [14];
      assume ~num_divides (ring_char f) 2 [15];
      ring_mul f x1 (ring_pow f z2 2) = ring_mul f x2 (ring_pow f z1 2) /\
      ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
      ring_mul f y2 (ring_pow f z1 3)
      ==> ~(ring_mul f x1 (ring_pow f z2 2) =
            ring_mul f x2 (ring_pow f z1 2) /\
            ring_mul f y1 (ring_pow f z2 3) =
            ring_mul f y2 (ring_pow f z1 3))
      ==> ring_mul f
          (ring_sub f
           (ring_sub f (ring_pow f (ring_add f z1 z2) 2)
           (ring_pow f z1 2))
          (ring_pow f z2 2))
          (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
          (ring_mul f x2 (ring_pow f z1 2))) =
          ring_0 f /\
          ring_mul f
          (ring_sub f
           (ring_sub f
            (ring_pow f
             (ring_mul f (ring_of_num f 2)
             (ring_sub f
              (ring_mul f y2 (ring_mul f z1 (ring_pow f z1 2)))
             (ring_mul f y1 (ring_mul f z2 (ring_pow f z2 2)))))
            2)
           (ring_mul f
            (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
            (ring_mul f x2 (ring_pow f z1 2)))
           (ring_pow f
            (ring_mul f (ring_of_num f 2)
            (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
            (ring_mul f x2 (ring_pow f z1 2))))
           2)))
          (ring_mul f (ring_of_num f 2)
          (ring_mul f (ring_mul f x2 (ring_pow f z1 2))
          (ring_pow f
           (ring_mul f (ring_of_num f 2)
           (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
           (ring_mul f x2 (ring_pow f z1 2))))
          2))))
          (ring_pow f (ring_0 f) 2) =
          ring_mul f (ring_1 f)
          (ring_pow f
           (ring_mul f
            (ring_sub f
             (ring_sub f (ring_pow f (ring_add f z1 z2) 2)
             (ring_pow f z1 2))
            (ring_pow f z2 2))
           (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
           (ring_mul f x2 (ring_pow f z1 2))))
          2) /\
          ring_mul f
          (ring_sub f
           (ring_mul f
            (ring_mul f (ring_of_num f 2)
            (ring_sub f
             (ring_mul f y2 (ring_mul f z1 (ring_pow f z1 2)))
            (ring_mul f y1 (ring_mul f z2 (ring_pow f z2 2)))))
           (ring_sub f
            (ring_mul f (ring_mul f x2 (ring_pow f z1 2))
            (ring_pow f
             (ring_mul f (ring_of_num f 2)
             (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
             (ring_mul f x2 (ring_pow f z1 2))))
            2))
           (ring_sub f
            (ring_sub f
             (ring_pow f
              (ring_mul f (ring_of_num f 2)
              (ring_sub f
               (ring_mul f y2 (ring_mul f z1 (ring_pow f z1 2)))
              (ring_mul f y1 (ring_mul f z2 (ring_pow f z2 2)))))
             2)
            (ring_mul f
             (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
             (ring_mul f x2 (ring_pow f z1 2)))
            (ring_pow f
             (ring_mul f (ring_of_num f 2)
             (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
             (ring_mul f x2 (ring_pow f z1 2))))
            2)))
           (ring_mul f (ring_of_num f 2)
           (ring_mul f (ring_mul f x2 (ring_pow f z1 2))
           (ring_pow f
            (ring_mul f (ring_of_num f 2)
            (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
            (ring_mul f x2 (ring_pow f z1 2))))
           2))))))
          (ring_mul f (ring_of_num f 2)
          (ring_mul f (ring_mul f y1 (ring_mul f z2 (ring_pow f z2 2)))
          (ring_mul f
           (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
           (ring_mul f x2 (ring_pow f z1 2)))
          (ring_pow f
           (ring_mul f (ring_of_num f 2)
           (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
           (ring_mul f x2 (ring_pow f z1 2))))
          2)))))
          (ring_pow f (ring_0 f) 3) =
          ring_mul f (ring_1 f)
          (ring_pow f
           (ring_mul f
            (ring_sub f
             (ring_sub f (ring_pow f (ring_add f z1 z2) 2)
             (ring_pow f z1 2))
            (ring_pow f z2 2))
           (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
           (ring_mul f x2 (ring_pow f z1 2))))
          3) [16]
      proof
        assume ring_mul f x1 (ring_pow f z2 2) =
               ring_mul f x2 (ring_pow f z1 2) /\
               ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
               ring_mul f y2 (ring_pow f z1 3) [17];
        assume ~(ring_mul f x1 (ring_pow f z2 2) =
                 ring_mul f x2 (ring_pow f z1 2) /\
                 ring_mul f y1 (ring_pow f z2 3) =
                 ring_mul f y2 (ring_pow f z1 3)) [18];
        ~(z1 = ring_0 f)
        ==> ~(z2 = ring_0 f)
        ==> ~(ring_mul f x1 (ring_pow f z2 2) =
              ring_mul f x2 (ring_pow f z1 2) /\
              ring_mul f y1 (ring_pow f z2 3) =
              ring_mul f y2 (ring_pow f z1 3))
        ==> ring_mul f x1 (ring_pow f z2 2) =
            ring_mul f x2 (ring_pow f z1 2) /\
            ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
            ring_mul f y2 (ring_pow f z1 3)
        ==> ring_mul f
            (ring_sub f
             (ring_sub f (ring_pow f (ring_add f z1 z2) 2)
             (ring_pow f z1 2))
            (ring_pow f z2 2))
            (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
            (ring_mul f x2 (ring_pow f z1 2))) =
            ring_0 f /\
            ring_mul f
            (ring_sub f
             (ring_sub f
              (ring_pow f
               (ring_mul f (ring_of_num f 2)
               (ring_sub f
                (ring_mul f y2 (ring_mul f z1 (ring_pow f z1 2)))
               (ring_mul f y1 (ring_mul f z2 (ring_pow f z2 2)))))
              2)
             (ring_mul f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x2 (ring_pow f z1 2)))
             (ring_pow f
              (ring_mul f (ring_of_num f 2)
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x2 (ring_pow f z1 2))))
             2)))
            (ring_mul f (ring_of_num f 2)
            (ring_mul f (ring_mul f x2 (ring_pow f z1 2))
            (ring_pow f
             (ring_mul f (ring_of_num f 2)
             (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
             (ring_mul f x2 (ring_pow f z1 2))))
            2))))
            (ring_pow f (ring_0 f) 2) =
            ring_mul f (ring_1 f)
            (ring_pow f
             (ring_mul f
              (ring_sub f
               (ring_sub f (ring_pow f (ring_add f z1 z2) 2)
               (ring_pow f z1 2))
              (ring_pow f z2 2))
             (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
             (ring_mul f x2 (ring_pow f z1 2))))
            2) /\
            ring_mul f
            (ring_sub f
             (ring_mul f
              (ring_mul f (ring_of_num f 2)
              (ring_sub f
               (ring_mul f y2 (ring_mul f z1 (ring_pow f z1 2)))
              (ring_mul f y1 (ring_mul f z2 (ring_pow f z2 2)))))
             (ring_sub f
              (ring_mul f (ring_mul f x2 (ring_pow f z1 2))
              (ring_pow f
               (ring_mul f (ring_of_num f 2)
               (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
               (ring_mul f x2 (ring_pow f z1 2))))
              2))
             (ring_sub f
              (ring_sub f
               (ring_pow f
                (ring_mul f (ring_of_num f 2)
                (ring_sub f
                 (ring_mul f y2 (ring_mul f z1 (ring_pow f z1 2)))
                (ring_mul f y1 (ring_mul f z2 (ring_pow f z2 2)))))
               2)
              (ring_mul f
               (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
               (ring_mul f x2 (ring_pow f z1 2)))
              (ring_pow f
               (ring_mul f (ring_of_num f 2)
               (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
               (ring_mul f x2 (ring_pow f z1 2))))
              2)))
             (ring_mul f (ring_of_num f 2)
             (ring_mul f (ring_mul f x2 (ring_pow f z1 2))
             (ring_pow f
              (ring_mul f (ring_of_num f 2)
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x2 (ring_pow f z1 2))))
             2))))))
            (ring_mul f (ring_of_num f 2)
            (ring_mul f
             (ring_mul f y1 (ring_mul f z2 (ring_pow f z2 2)))
            (ring_mul f
             (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
             (ring_mul f x2 (ring_pow f z1 2)))
            (ring_pow f
             (ring_mul f (ring_of_num f 2)
             (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
             (ring_mul f x2 (ring_pow f z1 2))))
            2)))))
            (ring_pow f (ring_0 f) 3) =
            ring_mul f (ring_1 f)
            (ring_pow f
             (ring_mul f
              (ring_sub f
               (ring_sub f (ring_pow f (ring_add f z1 z2) 2)
               (ring_pow f z1 2))
              (ring_pow f z2 2))
             (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
             (ring_mul f x2 (ring_pow f z1 2))))
            3) [19]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),3,15,14,13,12,11,10,9,8,7;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) MP_TAC (check ((o) (free_in (parse_term "(=):A->A->bool")) concl))))),3,15,14,13,12,11,10,9,8,7,6,5,18,17,19;
      ~(ring_mul f x1 (ring_pow f z2 2) =
        ring_mul f x2 (ring_pow f z1 2) /\
        ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
        ring_mul f y2 (ring_pow f z1 3))
      ==> ~(ring_mul f x1 (ring_pow f z2 2) =
            ring_mul f x2 (ring_pow f z1 2) /\
            ring_mul f y1 (ring_pow f z2 3) =
            ring_mul f y2 (ring_pow f z1 3))
      ==> (ring_mul f
           (ring_sub f
            (ring_sub f (ring_pow f (ring_add f z1 z2) 2)
            (ring_pow f z1 2))
           (ring_pow f z2 2))
           (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
           (ring_mul f x1 (ring_pow f z2 2))) =
           ring_0 f) =
          ring_mul f
          (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
          (ring_mul f x1 (ring_pow f z2 2)))
          (ring_mul f z1 z2) =
          ring_0 f /\
          ring_mul f
          (ring_sub f
           (ring_sub f
            (ring_pow f
             (ring_mul f (ring_of_num f 2)
             (ring_sub f
              (ring_mul f y2 (ring_mul f z1 (ring_pow f z1 2)))
             (ring_mul f y1 (ring_mul f z2 (ring_pow f z2 2)))))
            2)
           (ring_mul f
            (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
            (ring_mul f x1 (ring_pow f z2 2)))
           (ring_pow f
            (ring_mul f (ring_of_num f 2)
            (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
            (ring_mul f x1 (ring_pow f z2 2))))
           2)))
          (ring_mul f (ring_of_num f 2)
          (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
          (ring_pow f
           (ring_mul f (ring_of_num f 2)
           (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
           (ring_mul f x1 (ring_pow f z2 2))))
          2))))
          (ring_pow f
           (ring_mul f
            (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
            (ring_mul f x1 (ring_pow f z2 2)))
           (ring_mul f z1 z2))
          2) =
          ring_mul f
          (ring_add f
           (ring_sub f
            (ring_neg f
            (ring_pow f
             (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
             (ring_mul f x1 (ring_pow f z2 2)))
            3))
           (ring_mul f (ring_of_num f 2)
           (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
           (ring_pow f
            (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
            (ring_mul f x1 (ring_pow f z2 2)))
           2))))
          (ring_pow f
           (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
           (ring_mul f y1 (ring_pow f z2 3)))
          2))
          (ring_pow f
           (ring_mul f
            (ring_sub f
             (ring_sub f (ring_pow f (ring_add f z1 z2) 2)
             (ring_pow f z1 2))
            (ring_pow f z2 2))
           (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
           (ring_mul f x1 (ring_pow f z2 2))))
          2) /\
          ring_mul f
          (ring_sub f
           (ring_mul f
            (ring_mul f (ring_of_num f 2)
            (ring_sub f
             (ring_mul f y2 (ring_mul f z1 (ring_pow f z1 2)))
            (ring_mul f y1 (ring_mul f z2 (ring_pow f z2 2)))))
           (ring_sub f
            (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
            (ring_pow f
             (ring_mul f (ring_of_num f 2)
             (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
             (ring_mul f x1 (ring_pow f z2 2))))
            2))
           (ring_sub f
            (ring_sub f
             (ring_pow f
              (ring_mul f (ring_of_num f 2)
              (ring_sub f
               (ring_mul f y2 (ring_mul f z1 (ring_pow f z1 2)))
              (ring_mul f y1 (ring_mul f z2 (ring_pow f z2 2)))))
             2)
            (ring_mul f
             (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
             (ring_mul f x1 (ring_pow f z2 2)))
            (ring_pow f
             (ring_mul f (ring_of_num f 2)
             (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
             (ring_mul f x1 (ring_pow f z2 2))))
            2)))
           (ring_mul f (ring_of_num f 2)
           (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
           (ring_pow f
            (ring_mul f (ring_of_num f 2)
            (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
            (ring_mul f x1 (ring_pow f z2 2))))
           2))))))
          (ring_mul f (ring_of_num f 2)
          (ring_mul f (ring_mul f y1 (ring_mul f z2 (ring_pow f z2 2)))
          (ring_mul f
           (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
           (ring_mul f x1 (ring_pow f z2 2)))
          (ring_pow f
           (ring_mul f (ring_of_num f 2)
           (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
           (ring_mul f x1 (ring_pow f z2 2))))
          2)))))
          (ring_pow f
           (ring_mul f
            (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
            (ring_mul f x1 (ring_pow f z2 2)))
           (ring_mul f z1 z2))
          3) =
          ring_mul f
          (ring_add f
           (ring_mul f (ring_neg f (ring_mul f y1 (ring_pow f z2 3)))
           (ring_pow f
            (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
            (ring_mul f x1 (ring_pow f z2 2)))
           3))
          (ring_mul f
           (ring_sub f
            (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
            (ring_pow f
             (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
             (ring_mul f x1 (ring_pow f z2 2)))
            2))
           (ring_add f
            (ring_sub f
             (ring_neg f
             (ring_pow f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x1 (ring_pow f z2 2)))
             3))
            (ring_mul f (ring_of_num f 2)
            (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
            (ring_pow f
             (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
             (ring_mul f x1 (ring_pow f z2 2)))
            2))))
           (ring_pow f
            (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
            (ring_mul f y1 (ring_pow f z2 3)))
           2)))
          (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
          (ring_mul f y1 (ring_pow f z2 3)))))
          (ring_pow f
           (ring_mul f
            (ring_sub f
             (ring_sub f (ring_pow f (ring_add f z1 z2) 2)
             (ring_pow f z1 2))
            (ring_pow f z2 2))
           (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
           (ring_mul f x1 (ring_pow f z2 2))))
          3) [20]
      proof
        assume ~(ring_mul f x1 (ring_pow f z2 2) =
                 ring_mul f x2 (ring_pow f z1 2) /\
                 ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
                 ring_mul f y2 (ring_pow f z1 3)) [21];
        assume ~(ring_mul f x1 (ring_pow f z2 2) =
                 ring_mul f x2 (ring_pow f z1 2) /\
                 ring_mul f y1 (ring_pow f z2 3) =
                 ring_mul f y2 (ring_pow f z1 3)) [22];
        ~(z1 = ring_0 f)
        ==> ~(z2 = ring_0 f)
        ==> ~(ring_mul f x1 (ring_pow f z2 2) =
              ring_mul f x2 (ring_pow f z1 2) /\
              ring_mul f y1 (ring_pow f z2 3) =
              ring_mul f y2 (ring_pow f z1 3))
        ==> ~(ring_mul f x1 (ring_pow f z2 2) =
              ring_mul f x2 (ring_pow f z1 2) /\
              ring_mul f (ring_neg f y1) (ring_pow f z2 3) =
              ring_mul f y2 (ring_pow f z1 3))
        ==> (ring_mul f
             (ring_sub f
              (ring_sub f (ring_pow f (ring_add f z1 z2) 2)
              (ring_pow f z1 2))
             (ring_pow f z2 2))
             (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
             (ring_mul f x1 (ring_pow f z2 2))) =
             ring_0 f) =
            ring_mul f
            (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
            (ring_mul f x1 (ring_pow f z2 2)))
            (ring_mul f z1 z2) =
            ring_0 f /\
            ring_mul f
            (ring_sub f
             (ring_sub f
              (ring_pow f
               (ring_mul f (ring_of_num f 2)
               (ring_sub f
                (ring_mul f y2 (ring_mul f z1 (ring_pow f z1 2)))
               (ring_mul f y1 (ring_mul f z2 (ring_pow f z2 2)))))
              2)
             (ring_mul f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x1 (ring_pow f z2 2)))
             (ring_pow f
              (ring_mul f (ring_of_num f 2)
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x1 (ring_pow f z2 2))))
             2)))
            (ring_mul f (ring_of_num f 2)
            (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
            (ring_pow f
             (ring_mul f (ring_of_num f 2)
             (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
             (ring_mul f x1 (ring_pow f z2 2))))
            2))))
            (ring_pow f
             (ring_mul f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x1 (ring_pow f z2 2)))
             (ring_mul f z1 z2))
            2) =
            ring_mul f
            (ring_add f
             (ring_sub f
              (ring_neg f
              (ring_pow f
               (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
               (ring_mul f x1 (ring_pow f z2 2)))
              3))
             (ring_mul f (ring_of_num f 2)
             (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
             (ring_pow f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x1 (ring_pow f z2 2)))
             2))))
            (ring_pow f
             (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
             (ring_mul f y1 (ring_pow f z2 3)))
            2))
            (ring_pow f
             (ring_mul f
              (ring_sub f
               (ring_sub f (ring_pow f (ring_add f z1 z2) 2)
               (ring_pow f z1 2))
              (ring_pow f z2 2))
             (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
             (ring_mul f x1 (ring_pow f z2 2))))
            2) /\
            ring_mul f
            (ring_sub f
             (ring_mul f
              (ring_mul f (ring_of_num f 2)
              (ring_sub f
               (ring_mul f y2 (ring_mul f z1 (ring_pow f z1 2)))
              (ring_mul f y1 (ring_mul f z2 (ring_pow f z2 2)))))
             (ring_sub f
              (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
              (ring_pow f
               (ring_mul f (ring_of_num f 2)
               (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
               (ring_mul f x1 (ring_pow f z2 2))))
              2))
             (ring_sub f
              (ring_sub f
               (ring_pow f
                (ring_mul f (ring_of_num f 2)
                (ring_sub f
                 (ring_mul f y2 (ring_mul f z1 (ring_pow f z1 2)))
                (ring_mul f y1 (ring_mul f z2 (ring_pow f z2 2)))))
               2)
              (ring_mul f
               (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
               (ring_mul f x1 (ring_pow f z2 2)))
              (ring_pow f
               (ring_mul f (ring_of_num f 2)
               (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
               (ring_mul f x1 (ring_pow f z2 2))))
              2)))
             (ring_mul f (ring_of_num f 2)
             (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
             (ring_pow f
              (ring_mul f (ring_of_num f 2)
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x1 (ring_pow f z2 2))))
             2))))))
            (ring_mul f (ring_of_num f 2)
            (ring_mul f
             (ring_mul f y1 (ring_mul f z2 (ring_pow f z2 2)))
            (ring_mul f
             (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
             (ring_mul f x1 (ring_pow f z2 2)))
            (ring_pow f
             (ring_mul f (ring_of_num f 2)
             (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
             (ring_mul f x1 (ring_pow f z2 2))))
            2)))))
            (ring_pow f
             (ring_mul f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x1 (ring_pow f z2 2)))
             (ring_mul f z1 z2))
            3) =
            ring_mul f
            (ring_add f
             (ring_mul f (ring_neg f (ring_mul f y1 (ring_pow f z2 3)))
             (ring_pow f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x1 (ring_pow f z2 2)))
             3))
            (ring_mul f
             (ring_sub f
              (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
              (ring_pow f
               (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
               (ring_mul f x1 (ring_pow f z2 2)))
              2))
             (ring_add f
              (ring_sub f
               (ring_neg f
               (ring_pow f
                (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                (ring_mul f x1 (ring_pow f z2 2)))
               3))
              (ring_mul f (ring_of_num f 2)
              (ring_mul f (ring_mul f x1 (ring_pow f z2 2))
              (ring_pow f
               (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
               (ring_mul f x1 (ring_pow f z2 2)))
              2))))
             (ring_pow f
              (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
              (ring_mul f y1 (ring_pow f z2 3)))
             2)))
            (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
            (ring_mul f y1 (ring_pow f z2 3)))))
            (ring_pow f
             (ring_mul f
              (ring_sub f
               (ring_sub f (ring_pow f (ring_add f z1 z2) 2)
               (ring_pow f z1 2))
              (ring_pow f z2 2))
             (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
             (ring_mul f x1 (ring_pow f z2 2))))
            3) [23]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),3,15,14,13,12,11,10,9,8,7;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) MP_TAC (check ((o) (free_in (parse_term "(=):A->A->bool")) concl))))),3,15,14,13,12,11,10,9,8,7,6,5,22,21,23;
      ~(ring_mul f x1 (ring_pow f z2 2) =
        ring_mul f x2 (ring_pow f z1 2) /\
        ring_mul f y1 (ring_pow f z2 3) =
        ring_mul f y2 (ring_pow f z1 3))
      ==> jacobian_eq f
          (let z1z1 = ring_pow f z1 2 in
           let z2z2 = ring_pow f z2 2 in
           let u1 = ring_mul f x1 z2z2 in
           let u2 = ring_mul f x2 z1z1 in
           let t0 = ring_mul f z2 z2z2 in
           let s1 = ring_mul f y1 t0 in
           let t1 = ring_mul f z1 z1z1 in
           let s2 = ring_mul f y2 t1 in
           let h = ring_sub f u2 u1 in
           let t2 = ring_mul f (ring_of_num f 2) h in
           let i = ring_pow f t2 2 in
           let j = ring_mul f h i in
           let t3 = ring_sub f s2 s1 in
           let r = ring_mul f (ring_of_num f 2) t3 in
           let v = ring_mul f u1 i in
           let t4 = ring_pow f r 2 in
           let t5 = ring_mul f (ring_of_num f 2) v in
           let t6 = ring_sub f t4 j in
           let x3 = ring_sub f t6 t5 in
           let t7 = ring_sub f v x3 in
           let t8 = ring_mul f s1 j in
           let t9 = ring_mul f (ring_of_num f 2) t8 in
           let t10 = ring_mul f r t7 in
           let y3 = ring_sub f t10 t9 in
           let t11 = ring_add f z1 z2 in
           let t12 = ring_pow f t11 2 in
           let t13 = ring_sub f t12 z1z1 in
           let t14 = ring_sub f t13 z2z2 in
           let z3 = ring_mul f t14 h in x3,y3,z3)
          (if ring_mul f x1 (ring_pow f z2 2) =
              ring_mul f x2 (ring_pow f z1 2) /\
              ring_mul f y1 (ring_pow f z2 3) =
              ring_mul f y2 (ring_pow f z1 3)
           then let v =
                    ring_mul f (ring_of_num f 4)
                    (ring_mul f x1 (ring_pow f y1 2))
                and w =
                    ring_add f
                    (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                    (ring_mul f a (ring_pow f z1 4)) in
                let x3 =
                    ring_add f
                    (ring_mul f (ring_neg f (ring_of_num f 2)) v)
                    (ring_pow f w 2) in
                x3,
                ring_add f
                (ring_mul f (ring_neg f (ring_of_num f 8))
                (ring_pow f y1 4))
                (ring_mul f (ring_sub f v x3) w),
                ring_mul f (ring_of_num f 2) (ring_mul f y1 z1)
           else if jacobian_eq f (jacobian_neg (f,a,b) (x1,y1,z1))
                   (x2,y2,z2)
                then jacobian_0 (f,a,b)
                else let r = ring_mul f x1 (ring_pow f z2 2)
                     and s = ring_mul f x2 (ring_pow f z1 2)
                     and t = ring_mul f y1 (ring_pow f z2 3)
                     and u = ring_mul f y2 (ring_pow f z1 3) in
                     let v = ring_sub f s r
                     and w = ring_sub f u t in
                     let x3 =
                         ring_add f
                         (ring_sub f (ring_neg f (ring_pow f v 3))
                         (ring_mul f (ring_of_num f 2)
                         (ring_mul f r (ring_pow f v 2))))
                         (ring_pow f w 2) in
                     x3,
                     ring_add f
                     (ring_mul f (ring_neg f t) (ring_pow f v 3))
                     (ring_mul f
                      (ring_sub f (ring_mul f r (ring_pow f v 2)) x3)
                     w),
                     ring_mul f v (ring_mul f z1 z2)) [24] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT
  (then_ COND_CASES_TAC
     (ASM_REWRITE_TAC
        [jacobian_add;
        jacobian_eq;
        jacobian_neg;
        jacobian_0;
        LET_DEF;
        LET_END_DEF]))),3,15,14,13,12,11,10,9,8,7,6,5,16,20;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [jacobian_eq; ja_add_2007_bl; jacobian_add]),3,15,14,13,12,11,10,9,8,7,6,5,24;
    ~num_divides (ring_char f) 2 /\
    a IN ring_carrier f /\
    b IN ring_carrier f /\
    (x1 IN ring_carrier f /\ y1 IN ring_carrier f /\ z1 IN ring_carrier f) /\
    (x2 IN ring_carrier f /\ y2 IN ring_carrier f /\ z2 IN ring_carrier f) /\
    ~(z1 = ring_0 f) /\
    ~(z2 = ring_0 f) /\
    ~jacobian_eq f (x1,y1,z1) (x2,y2,z2)
    ==> jacobian_eq f (ja_add_2007_bl (f,a,b) (x1,y1,z1) (x2,y2,z2))
    (jacobian_add (f,a,b) (x1,y1,z1) (x2,y2,z2)) [25]
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT (DISCH_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC))),3,4;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [GSYM RING_CHAR_DIVIDES_PRIME; PRIME_2]),3,25;
  field f /\
  ~(ring_char f = 2) /\
  a IN ring_carrier f /\
  b IN ring_carrier f /\
  (x1 IN ring_carrier f /\
   y1 IN ring_carrier f /\
   z1 IN ring_carrier f) /\
  (x2 IN ring_carrier f /\
   y2 IN ring_carrier f /\
   z2 IN ring_carrier f) /\
  ~(z1 = ring_0 f) /\
  ~(z2 = ring_0 f) /\
  ~jacobian_eq f (x1,y1,z1) (x2,y2,z2)
  ==> jacobian_eq f (ja_add_2007_bl (f,a,b) (x1,y1,z1) (x2,y2,z2))
      (jacobian_add (f,a,b) (x1,y1,z1) (x2,y2,z2)) [26]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [jacobian_point]),26;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Mixed point addition in Jacobian coordinates. Here "mixed" means          *)
(* assuming z2 = 1, which holds if the second point was directly injected    *)
(* from the Weierstrass coordinates via (x,y) |-> (x,y,1). This never uses   *)
(* the value of "a" so there's no special optimized version for special "a". *)
(*                                                                           *)
(* Source: Bernstein-Lange [2007] "Faster addition and doubling..."          *)
(*                                                                           *)
(* Note the correctness is not proved in the case where the points are equal *)
(* or projectively equivalent, nor where the first is the group identity     *)
(* (i.e. the point at infinity, anything with z1 = 0 in projective coords).  *)
(* ------------------------------------------------------------------------- *)

(***
 *** http://hyperelliptic.org/EFD/g1p/auto-code/shortw/jacobian-3/addition/add-2007-bl.op3
 ***)

let ja_madd_2007_bl = new_definition
 `ja_madd_2007_bl (f:A ring,a:A,b:A) (x1,y1,z1) (x2,y2,z2) =
      let z1z1 = ring_pow f z1 2 in
      let u2 = ring_mul f x2 z1z1 in
      let t0 = ring_mul f z1 z1z1 in
      let s2 = ring_mul f y2 t0 in
      let h = ring_sub f u2 x1 in
      let hh = ring_pow f h 2 in
      let i = ring_mul f (ring_of_num f 4) hh in
      let j = ring_mul f h i in
      let t1 = ring_sub f s2 y1 in
      let r = ring_mul f (ring_of_num f 2) t1 in
      let v = ring_mul f x1 i in
      let t2 = ring_pow f r 2 in
      let t3 = ring_mul f (ring_of_num f 2) v in
      let t4 = ring_sub f t2 j in
      let x3 = ring_sub f t4 t3 in
      let t5 = ring_sub f v x3 in
      let t6 = ring_mul f y1 j in
      let t7 = ring_mul f (ring_of_num f 2) t6 in
      let t8 = ring_mul f r t5 in
      let y3 = ring_sub f t8 t7 in
      let t9 = ring_add f z1 h in
      let t10 = ring_pow f t9 2 in
      let t11 = ring_sub f t10 z1z1 in
      let z3 = ring_sub f t11 hh in
      (x3,y3,z3)`;;

let JA_MADD_2007_BL = Miz3_inline.prove
 (`!f a b x1 y1 z1 x2 y2 z2:A.
        field f /\ ~(ring_char f = 2) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        jacobian_point f (x1,y1,z1) /\ jacobian_point f (x2,y2,z2) /\
        z2 = ring_1 f /\
        ~(z1 = ring_0 f) /\ ~(jacobian_eq f (x1,y1,z1) (x2,y2,z2))
        ==> jacobian_eq f (ja_madd_2007_bl (f,a,b) (x1,y1,z1) (x2,y2,z2))
                          (jacobian_add (f,a,b) (x1,y1,z1) (x2,y2,z2))`,
  ("@binding:EC/formulary_jacobian.ml:329:4:JA_MADD_2007_BL:0", {miz|!(f :(A)ring) a b x1 y1 z1 x2 y2 z2.
    field (f :(A)ring) /\
    ~(ring_char (f :(A)ring) = 2) /\
    a IN ring_carrier (f :(A)ring) /\
    b IN ring_carrier (f :(A)ring) /\
    jacobian_point (f :(A)ring) (x1,y1,z1) /\
    jacobian_point (f :(A)ring) (x2,y2,z2) /\
    z2 = ring_1 (f :(A)ring) /\
    ~(z1 = ring_0 (f :(A)ring)) /\
    ~jacobian_eq (f :(A)ring) (x1,y1,z1) (x2,y2,z2)
    ==> jacobian_eq (f :(A)ring)
        (ja_madd_2007_bl ((f :(A)ring),a,b) (x1,y1,z1) (x2,y2,z2))
        (jacobian_add ((f :(A)ring),a,b) (x1,y1,z1) (x2,y2,z2)) [1]
proof
  let f be (A)ring;
  let a b x1 y1 z1 x2 y2 z2 be A;
  field f
  ==> ~(ring_char f = 2) /\
      a IN ring_carrier f /\
      b IN ring_carrier f /\
      (x1 IN ring_carrier f /\
       y1 IN ring_carrier f /\
       z1 IN ring_carrier f) /\
      (x2 IN ring_carrier f /\
       y2 IN ring_carrier f /\
       z2 IN ring_carrier f) /\
      z2 = ring_1 f /\
      ~(z1 = ring_0 f) /\
      ~jacobian_eq f (x1,y1,z1) (x2,y2,z2)
  ==> jacobian_eq f (ja_madd_2007_bl (f,a,b) (x1,y1,z1) (x2,y2,z2))
      (jacobian_add (f,a,b) (x1,y1,z1) (x2,y2,z2)) [2]
  proof
    assume field f [3];
    ~(z1 = ring_0 f)
    ==> z2 = ring_1 f
    ==> z2 IN ring_carrier f
    ==> y2 IN ring_carrier f
    ==> x2 IN ring_carrier f
    ==> z1 IN ring_carrier f
    ==> y1 IN ring_carrier f
    ==> x1 IN ring_carrier f
    ==> b IN ring_carrier f
    ==> a IN ring_carrier f
    ==> ~num_divides (ring_char f) 2
    ==> ~jacobian_eq f (x1,y1,z1) (x2,y2,z2)
    ==> jacobian_eq f (ja_madd_2007_bl (f,a,b) (x1,y1,z1) (x2,y2,ring_1 f))
    (jacobian_add (f,a,b) (x1,y1,z1) (x2,y2,ring_1 f)) [4]
    proof
      assume ~(z1 = ring_0 f) [5];
      assume z2 = ring_1 f [6];
      assume z2 IN ring_carrier f [7];
      assume y2 IN ring_carrier f [8];
      assume x2 IN ring_carrier f [9];
      assume z1 IN ring_carrier f [10];
      assume y1 IN ring_carrier f [11];
      assume x1 IN ring_carrier f [12];
      assume b IN ring_carrier f [13];
      assume a IN ring_carrier f [14];
      assume ~num_divides (ring_char f) 2 [15];
      ~(z1 = ring_0 f)
      ==> ring_1 f IN ring_carrier f
      ==> ~jacobian_eq f (x1,y1,z1) (x2,y2,ring_1 f)
      ==> jacobian_eq f
          (ja_madd_2007_bl (f,a,b) (x1,y1,z1) (x2,y2,ring_1 f))
          (jacobian_add (f,a,b) (x1,y1,z1) (x2,y2,ring_1 f)) [16]
      proof
        assume ~(z1 = ring_0 f) [17];
        assume ring_1 f IN ring_carrier f [18];
        ring_1 f = ring_0 f
        ==> ~(ring_sub f
              (ring_sub f
               (ring_pow f
                (ring_add f z1
                (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1))
               2)
              (ring_pow f z1 2))
              (ring_pow f
               (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
              2) =
              ring_0 f) /\
            ring_mul f
            (ring_sub f
             (ring_sub f
              (ring_pow f
               (ring_mul f (ring_of_num f 2)
               (ring_sub f
                (ring_mul f y2 (ring_mul f z1 (ring_pow f z1 2)))
               y1))
              2)
             (ring_mul f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
             (ring_mul f (ring_of_num f 4)
             (ring_pow f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
             2))))
            (ring_mul f (ring_of_num f 2)
            (ring_mul f x1
            (ring_mul f (ring_of_num f 4)
            (ring_pow f
             (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
            2)))))
            (ring_pow f z1 2) =
            ring_mul f x1
            (ring_pow f
             (ring_sub f
              (ring_sub f
               (ring_pow f
                (ring_add f z1
                (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1))
               2)
              (ring_pow f z1 2))
             (ring_pow f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
             2))
            2) /\
            ring_mul f
            (ring_sub f
             (ring_mul f
              (ring_mul f (ring_of_num f 2)
              (ring_sub f
               (ring_mul f y2 (ring_mul f z1 (ring_pow f z1 2)))
              y1))
             (ring_sub f
              (ring_mul f x1
              (ring_mul f (ring_of_num f 4)
              (ring_pow f
               (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
              2)))
             (ring_sub f
              (ring_sub f
               (ring_pow f
                (ring_mul f (ring_of_num f 2)
                (ring_sub f
                 (ring_mul f y2 (ring_mul f z1 (ring_pow f z1 2)))
                y1))
               2)
              (ring_mul f
               (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
              (ring_mul f (ring_of_num f 4)
              (ring_pow f
               (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
              2))))
             (ring_mul f (ring_of_num f 2)
             (ring_mul f x1
             (ring_mul f (ring_of_num f 4)
             (ring_pow f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
             2)))))))
            (ring_mul f (ring_of_num f 2)
            (ring_mul f y1
            (ring_mul f
             (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
            (ring_mul f (ring_of_num f 4)
            (ring_pow f
             (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
            2))))))
            (ring_pow f z1 3) =
            ring_mul f y1
            (ring_pow f
             (ring_sub f
              (ring_sub f
               (ring_pow f
                (ring_add f z1
                (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1))
               2)
              (ring_pow f z1 2))
             (ring_pow f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
             2))
            3) [19]
        proof
          assume ring_1 f = ring_0 f [20];
          ~(z1 = ring_0 f)
          ==> ring_1 f = ring_0 f
          ==> ~(ring_sub f
                (ring_sub f
                 (ring_pow f
                  (ring_add f z1
                  (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1))
                 2)
                (ring_pow f z1 2))
                (ring_pow f
                 (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
                2) =
                ring_0 f) /\
              ring_mul f
              (ring_sub f
               (ring_sub f
                (ring_pow f
                 (ring_mul f (ring_of_num f 2)
                 (ring_sub f
                  (ring_mul f y2 (ring_mul f z1 (ring_pow f z1 2)))
                 y1))
                2)
               (ring_mul f
                (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
               (ring_mul f (ring_of_num f 4)
               (ring_pow f
                (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
               2))))
              (ring_mul f (ring_of_num f 2)
              (ring_mul f x1
              (ring_mul f (ring_of_num f 4)
              (ring_pow f
               (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
              2)))))
              (ring_pow f z1 2) =
              ring_mul f x1
              (ring_pow f
               (ring_sub f
                (ring_sub f
                 (ring_pow f
                  (ring_add f z1
                  (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1))
                 2)
                (ring_pow f z1 2))
               (ring_pow f
                (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
               2))
              2) /\
              ring_mul f
              (ring_sub f
               (ring_mul f
                (ring_mul f (ring_of_num f 2)
                (ring_sub f
                 (ring_mul f y2 (ring_mul f z1 (ring_pow f z1 2)))
                y1))
               (ring_sub f
                (ring_mul f x1
                (ring_mul f (ring_of_num f 4)
                (ring_pow f
                 (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
                2)))
               (ring_sub f
                (ring_sub f
                 (ring_pow f
                  (ring_mul f (ring_of_num f 2)
                  (ring_sub f
                   (ring_mul f y2 (ring_mul f z1 (ring_pow f z1 2)))
                  y1))
                 2)
                (ring_mul f
                 (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
                (ring_mul f (ring_of_num f 4)
                (ring_pow f
                 (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
                2))))
               (ring_mul f (ring_of_num f 2)
               (ring_mul f x1
               (ring_mul f (ring_of_num f 4)
               (ring_pow f
                (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
               2)))))))
              (ring_mul f (ring_of_num f 2)
              (ring_mul f y1
              (ring_mul f
               (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
              (ring_mul f (ring_of_num f 4)
              (ring_pow f
               (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
              2))))))
              (ring_pow f z1 3) =
              ring_mul f y1
              (ring_pow f
               (ring_sub f
                (ring_sub f
                 (ring_pow f
                  (ring_add f z1
                  (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1))
                 2)
                (ring_pow f z1 2))
               (ring_pow f
                (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
               2))
              3) [21]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),3,15,14,13,12,11,10,9,8,18;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) MP_TAC (check ((o) (free_in (parse_term "(=):A->A->bool")) concl))))),3,15,14,13,12,11,10,9,8,18,17,20,21;
        ring_mul f x1 (ring_pow f (ring_1 f) 2) =
        ring_mul f x2 (ring_pow f z1 2) /\
        ring_mul f (ring_neg f y1) (ring_pow f (ring_1 f) 3) =
        ring_mul f y2 (ring_pow f z1 3)
        ==> ~(ring_mul f x1 (ring_pow f (ring_1 f) 2) =
              ring_mul f x2 (ring_pow f z1 2) /\
              ring_mul f y1 (ring_pow f (ring_1 f) 3) =
              ring_mul f y2 (ring_pow f z1 3))
        ==> ~(ring_1 f = ring_0 f)
        ==> ring_sub f
            (ring_sub f
             (ring_pow f
              (ring_add f z1
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1))
             2)
            (ring_pow f z1 2))
            (ring_pow f
             (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
            2) =
            ring_0 f /\
            ring_mul f
            (ring_sub f
             (ring_sub f
              (ring_pow f
               (ring_mul f (ring_of_num f 2)
               (ring_sub f
                (ring_mul f y2 (ring_mul f z1 (ring_pow f z1 2)))
               y1))
              2)
             (ring_mul f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
             (ring_mul f (ring_of_num f 4)
             (ring_pow f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
             2))))
            (ring_mul f (ring_of_num f 2)
            (ring_mul f x1
            (ring_mul f (ring_of_num f 4)
            (ring_pow f
             (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
            2)))))
            (ring_pow f (ring_0 f) 2) =
            ring_mul f (ring_1 f)
            (ring_pow f
             (ring_sub f
              (ring_sub f
               (ring_pow f
                (ring_add f z1
                (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1))
               2)
              (ring_pow f z1 2))
             (ring_pow f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
             2))
            2) /\
            ring_mul f
            (ring_sub f
             (ring_mul f
              (ring_mul f (ring_of_num f 2)
              (ring_sub f
               (ring_mul f y2 (ring_mul f z1 (ring_pow f z1 2)))
              y1))
             (ring_sub f
              (ring_mul f x1
              (ring_mul f (ring_of_num f 4)
              (ring_pow f
               (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
              2)))
             (ring_sub f
              (ring_sub f
               (ring_pow f
                (ring_mul f (ring_of_num f 2)
                (ring_sub f
                 (ring_mul f y2 (ring_mul f z1 (ring_pow f z1 2)))
                y1))
               2)
              (ring_mul f
               (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
              (ring_mul f (ring_of_num f 4)
              (ring_pow f
               (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
              2))))
             (ring_mul f (ring_of_num f 2)
             (ring_mul f x1
             (ring_mul f (ring_of_num f 4)
             (ring_pow f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
             2)))))))
            (ring_mul f (ring_of_num f 2)
            (ring_mul f y1
            (ring_mul f
             (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
            (ring_mul f (ring_of_num f 4)
            (ring_pow f
             (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
            2))))))
            (ring_pow f (ring_0 f) 3) =
            ring_mul f (ring_1 f)
            (ring_pow f
             (ring_sub f
              (ring_sub f
               (ring_pow f
                (ring_add f z1
                (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1))
               2)
              (ring_pow f z1 2))
             (ring_pow f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
             2))
            3) [22]
        proof
          assume ring_mul f x1 (ring_pow f (ring_1 f) 2) =
                 ring_mul f x2 (ring_pow f z1 2) /\
                 ring_mul f (ring_neg f y1) (ring_pow f (ring_1 f) 3) =
                 ring_mul f y2 (ring_pow f z1 3) [23];
          assume ~(ring_mul f x1 (ring_pow f (ring_1 f) 2) =
                   ring_mul f x2 (ring_pow f z1 2) /\
                   ring_mul f y1 (ring_pow f (ring_1 f) 3) =
                   ring_mul f y2 (ring_pow f z1 3)) [24];
          assume ~(ring_1 f = ring_0 f) [25];
          !z''' z'' z' z.
              z''' IN ring_carrier f
              ==> z'' IN ring_carrier f
              ==> z' IN ring_carrier f
              ==> z IN ring_carrier f
              ==> ~num_divides (ring_char f) 4 [26]
          proof
            let z''' z'' z' z be A;
            assume z''' IN ring_carrier f [27];
            assume z'' IN ring_carrier f [28];
            assume z' IN ring_carrier f [29];
            assume z IN ring_carrier f [30];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (NOT_RING_CHAR_DIVIDES_TAC),3,15,14,13,12,11,10,9,8,18,30,29,28,27;
          !z''' z'' z' z.
              z''' IN ring_carrier f
              ==> z'' IN ring_carrier f
              ==> z' IN ring_carrier f
              ==> z IN ring_carrier f
              ==> ~num_divides (ring_char f) 8 [31]
          proof
            let z''' z'' z' z be A;
            assume z''' IN ring_carrier f [32];
            assume z'' IN ring_carrier f [33];
            assume z' IN ring_carrier f [34];
            assume z IN ring_carrier f [35];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (NOT_RING_CHAR_DIVIDES_TAC),3,15,14,13,12,11,10,9,8,18,35,34,33,32;
          ~(z1 = ring_0 f)
          ==> ~(ring_1 f = ring_0 f)
          ==> ~(ring_mul f x1 (ring_pow f (ring_1 f) 2) =
                ring_mul f x2 (ring_pow f z1 2) /\
                ring_mul f y1 (ring_pow f (ring_1 f) 3) =
                ring_mul f y2 (ring_pow f z1 3))
          ==> ring_mul f x1 (ring_pow f (ring_1 f) 2) =
              ring_mul f x2 (ring_pow f z1 2) /\
              ring_mul f (ring_neg f y1) (ring_pow f (ring_1 f) 3) =
              ring_mul f y2 (ring_pow f z1 3)
          ==> ring_sub f
              (ring_sub f
               (ring_pow f
                (ring_add f z1
                (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1))
               2)
              (ring_pow f z1 2))
              (ring_pow f
               (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
              2) =
              ring_0 f /\
              ring_mul f
              (ring_sub f
               (ring_sub f
                (ring_pow f
                 (ring_mul f (ring_of_num f 2)
                 (ring_sub f
                  (ring_mul f y2 (ring_mul f z1 (ring_pow f z1 2)))
                 y1))
                2)
               (ring_mul f
                (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
               (ring_mul f (ring_of_num f 4)
               (ring_pow f
                (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
               2))))
              (ring_mul f (ring_of_num f 2)
              (ring_mul f x1
              (ring_mul f (ring_of_num f 4)
              (ring_pow f
               (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
              2)))))
              (ring_pow f (ring_0 f) 2) =
              ring_mul f (ring_1 f)
              (ring_pow f
               (ring_sub f
                (ring_sub f
                 (ring_pow f
                  (ring_add f z1
                  (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1))
                 2)
                (ring_pow f z1 2))
               (ring_pow f
                (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
               2))
              2) /\
              ring_mul f
              (ring_sub f
               (ring_mul f
                (ring_mul f (ring_of_num f 2)
                (ring_sub f
                 (ring_mul f y2 (ring_mul f z1 (ring_pow f z1 2)))
                y1))
               (ring_sub f
                (ring_mul f x1
                (ring_mul f (ring_of_num f 4)
                (ring_pow f
                 (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
                2)))
               (ring_sub f
                (ring_sub f
                 (ring_pow f
                  (ring_mul f (ring_of_num f 2)
                  (ring_sub f
                   (ring_mul f y2 (ring_mul f z1 (ring_pow f z1 2)))
                  y1))
                 2)
                (ring_mul f
                 (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
                (ring_mul f (ring_of_num f 4)
                (ring_pow f
                 (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
                2))))
               (ring_mul f (ring_of_num f 2)
               (ring_mul f x1
               (ring_mul f (ring_of_num f 4)
               (ring_pow f
                (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
               2)))))))
              (ring_mul f (ring_of_num f 2)
              (ring_mul f y1
              (ring_mul f
               (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
              (ring_mul f (ring_of_num f 4)
              (ring_pow f
               (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
              2))))))
              (ring_pow f (ring_0 f) 3) =
              ring_mul f (ring_1 f)
              (ring_pow f
               (ring_sub f
                (ring_sub f
                 (ring_pow f
                  (ring_add f z1
                  (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1))
                 2)
                (ring_pow f z1 2))
               (ring_pow f
                (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
               2))
              3) [36]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (FIELD_TAC),3,15,14,13,12,11,10,9,8,18,26,31;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) MP_TAC (check ((o) (free_in (parse_term "(=):A->A->bool")) concl))))),3,15,14,13,12,11,10,9,8,18,17,25,24,23,36;
        ~(ring_mul f x1 (ring_pow f (ring_1 f) 2) =
          ring_mul f x2 (ring_pow f z1 2) /\
          ring_mul f (ring_neg f y1) (ring_pow f (ring_1 f) 3) =
          ring_mul f y2 (ring_pow f z1 3))
        ==> ~(ring_mul f x1 (ring_pow f (ring_1 f) 2) =
              ring_mul f x2 (ring_pow f z1 2) /\
              ring_mul f y1 (ring_pow f (ring_1 f) 3) =
              ring_mul f y2 (ring_pow f z1 3))
        ==> ~(ring_1 f = ring_0 f)
        ==> (ring_sub f
             (ring_sub f
              (ring_pow f
               (ring_add f z1
               (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1))
              2)
             (ring_pow f z1 2))
             (ring_pow f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
             2) =
             ring_0 f) =
            ring_mul f
            (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
            (ring_mul f x1 (ring_pow f (ring_1 f) 2)))
            (ring_mul f z1 (ring_1 f)) =
            ring_0 f /\
            ring_mul f
            (ring_sub f
             (ring_sub f
              (ring_pow f
               (ring_mul f (ring_of_num f 2)
               (ring_sub f
                (ring_mul f y2 (ring_mul f z1 (ring_pow f z1 2)))
               y1))
              2)
             (ring_mul f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
             (ring_mul f (ring_of_num f 4)
             (ring_pow f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
             2))))
            (ring_mul f (ring_of_num f 2)
            (ring_mul f x1
            (ring_mul f (ring_of_num f 4)
            (ring_pow f
             (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
            2)))))
            (ring_pow f
             (ring_mul f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x1 (ring_pow f (ring_1 f) 2)))
             (ring_mul f z1 (ring_1 f)))
            2) =
            ring_mul f
            (ring_add f
             (ring_sub f
              (ring_neg f
              (ring_pow f
               (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
               (ring_mul f x1 (ring_pow f (ring_1 f) 2)))
              3))
             (ring_mul f (ring_of_num f 2)
             (ring_mul f (ring_mul f x1 (ring_pow f (ring_1 f) 2))
             (ring_pow f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x1 (ring_pow f (ring_1 f) 2)))
             2))))
            (ring_pow f
             (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
             (ring_mul f y1 (ring_pow f (ring_1 f) 3)))
            2))
            (ring_pow f
             (ring_sub f
              (ring_sub f
               (ring_pow f
                (ring_add f z1
                (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1))
               2)
              (ring_pow f z1 2))
             (ring_pow f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
             2))
            2) /\
            ring_mul f
            (ring_sub f
             (ring_mul f
              (ring_mul f (ring_of_num f 2)
              (ring_sub f
               (ring_mul f y2 (ring_mul f z1 (ring_pow f z1 2)))
              y1))
             (ring_sub f
              (ring_mul f x1
              (ring_mul f (ring_of_num f 4)
              (ring_pow f
               (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
              2)))
             (ring_sub f
              (ring_sub f
               (ring_pow f
                (ring_mul f (ring_of_num f 2)
                (ring_sub f
                 (ring_mul f y2 (ring_mul f z1 (ring_pow f z1 2)))
                y1))
               2)
              (ring_mul f
               (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
              (ring_mul f (ring_of_num f 4)
              (ring_pow f
               (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
              2))))
             (ring_mul f (ring_of_num f 2)
             (ring_mul f x1
             (ring_mul f (ring_of_num f 4)
             (ring_pow f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
             2)))))))
            (ring_mul f (ring_of_num f 2)
            (ring_mul f y1
            (ring_mul f
             (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
            (ring_mul f (ring_of_num f 4)
            (ring_pow f
             (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
            2))))))
            (ring_pow f
             (ring_mul f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x1 (ring_pow f (ring_1 f) 2)))
             (ring_mul f z1 (ring_1 f)))
            3) =
            ring_mul f
            (ring_add f
             (ring_mul f
              (ring_neg f (ring_mul f y1 (ring_pow f (ring_1 f) 3)))
             (ring_pow f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x1 (ring_pow f (ring_1 f) 2)))
             3))
            (ring_mul f
             (ring_sub f
              (ring_mul f (ring_mul f x1 (ring_pow f (ring_1 f) 2))
              (ring_pow f
               (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
               (ring_mul f x1 (ring_pow f (ring_1 f) 2)))
              2))
             (ring_add f
              (ring_sub f
               (ring_neg f
               (ring_pow f
                (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                (ring_mul f x1 (ring_pow f (ring_1 f) 2)))
               3))
              (ring_mul f (ring_of_num f 2)
              (ring_mul f (ring_mul f x1 (ring_pow f (ring_1 f) 2))
              (ring_pow f
               (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
               (ring_mul f x1 (ring_pow f (ring_1 f) 2)))
              2))))
             (ring_pow f
              (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
              (ring_mul f y1 (ring_pow f (ring_1 f) 3)))
             2)))
            (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
            (ring_mul f y1 (ring_pow f (ring_1 f) 3)))))
            (ring_pow f
             (ring_sub f
              (ring_sub f
               (ring_pow f
                (ring_add f z1
                (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1))
               2)
              (ring_pow f z1 2))
             (ring_pow f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
             2))
            3) [37]
        proof
          assume ~(ring_mul f x1 (ring_pow f (ring_1 f) 2) =
                   ring_mul f x2 (ring_pow f z1 2) /\
                   ring_mul f (ring_neg f y1) (ring_pow f (ring_1 f) 3) =
                   ring_mul f y2 (ring_pow f z1 3)) [38];
          assume ~(ring_mul f x1 (ring_pow f (ring_1 f) 2) =
                   ring_mul f x2 (ring_pow f z1 2) /\
                   ring_mul f y1 (ring_pow f (ring_1 f) 3) =
                   ring_mul f y2 (ring_pow f z1 3)) [39];
          assume ~(ring_1 f = ring_0 f) [40];
          ~(z1 = ring_0 f)
          ==> ~(ring_1 f = ring_0 f)
          ==> ~(ring_mul f x1 (ring_pow f (ring_1 f) 2) =
                ring_mul f x2 (ring_pow f z1 2) /\
                ring_mul f y1 (ring_pow f (ring_1 f) 3) =
                ring_mul f y2 (ring_pow f z1 3))
          ==> ~(ring_mul f x1 (ring_pow f (ring_1 f) 2) =
                ring_mul f x2 (ring_pow f z1 2) /\
                ring_mul f (ring_neg f y1) (ring_pow f (ring_1 f) 3) =
                ring_mul f y2 (ring_pow f z1 3))
          ==> (ring_sub f
               (ring_sub f
                (ring_pow f
                 (ring_add f z1
                 (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1))
                2)
               (ring_pow f z1 2))
               (ring_pow f
                (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
               2) =
               ring_0 f) =
              ring_mul f
              (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
              (ring_mul f x1 (ring_pow f (ring_1 f) 2)))
              (ring_mul f z1 (ring_1 f)) =
              ring_0 f /\
              ring_mul f
              (ring_sub f
               (ring_sub f
                (ring_pow f
                 (ring_mul f (ring_of_num f 2)
                 (ring_sub f
                  (ring_mul f y2 (ring_mul f z1 (ring_pow f z1 2)))
                 y1))
                2)
               (ring_mul f
                (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
               (ring_mul f (ring_of_num f 4)
               (ring_pow f
                (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
               2))))
              (ring_mul f (ring_of_num f 2)
              (ring_mul f x1
              (ring_mul f (ring_of_num f 4)
              (ring_pow f
               (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
              2)))))
              (ring_pow f
               (ring_mul f
                (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                (ring_mul f x1 (ring_pow f (ring_1 f) 2)))
               (ring_mul f z1 (ring_1 f)))
              2) =
              ring_mul f
              (ring_add f
               (ring_sub f
                (ring_neg f
                (ring_pow f
                 (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                 (ring_mul f x1 (ring_pow f (ring_1 f) 2)))
                3))
               (ring_mul f (ring_of_num f 2)
               (ring_mul f (ring_mul f x1 (ring_pow f (ring_1 f) 2))
               (ring_pow f
                (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                (ring_mul f x1 (ring_pow f (ring_1 f) 2)))
               2))))
              (ring_pow f
               (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
               (ring_mul f y1 (ring_pow f (ring_1 f) 3)))
              2))
              (ring_pow f
               (ring_sub f
                (ring_sub f
                 (ring_pow f
                  (ring_add f z1
                  (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1))
                 2)
                (ring_pow f z1 2))
               (ring_pow f
                (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
               2))
              2) /\
              ring_mul f
              (ring_sub f
               (ring_mul f
                (ring_mul f (ring_of_num f 2)
                (ring_sub f
                 (ring_mul f y2 (ring_mul f z1 (ring_pow f z1 2)))
                y1))
               (ring_sub f
                (ring_mul f x1
                (ring_mul f (ring_of_num f 4)
                (ring_pow f
                 (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
                2)))
               (ring_sub f
                (ring_sub f
                 (ring_pow f
                  (ring_mul f (ring_of_num f 2)
                  (ring_sub f
                   (ring_mul f y2 (ring_mul f z1 (ring_pow f z1 2)))
                  y1))
                 2)
                (ring_mul f
                 (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
                (ring_mul f (ring_of_num f 4)
                (ring_pow f
                 (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
                2))))
               (ring_mul f (ring_of_num f 2)
               (ring_mul f x1
               (ring_mul f (ring_of_num f 4)
               (ring_pow f
                (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
               2)))))))
              (ring_mul f (ring_of_num f 2)
              (ring_mul f y1
              (ring_mul f
               (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
              (ring_mul f (ring_of_num f 4)
              (ring_pow f
               (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
              2))))))
              (ring_pow f
               (ring_mul f
                (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                (ring_mul f x1 (ring_pow f (ring_1 f) 2)))
               (ring_mul f z1 (ring_1 f)))
              3) =
              ring_mul f
              (ring_add f
               (ring_mul f
                (ring_neg f (ring_mul f y1 (ring_pow f (ring_1 f) 3)))
               (ring_pow f
                (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                (ring_mul f x1 (ring_pow f (ring_1 f) 2)))
               3))
              (ring_mul f
               (ring_sub f
                (ring_mul f (ring_mul f x1 (ring_pow f (ring_1 f) 2))
                (ring_pow f
                 (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                 (ring_mul f x1 (ring_pow f (ring_1 f) 2)))
                2))
               (ring_add f
                (ring_sub f
                 (ring_neg f
                 (ring_pow f
                  (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                  (ring_mul f x1 (ring_pow f (ring_1 f) 2)))
                 3))
                (ring_mul f (ring_of_num f 2)
                (ring_mul f (ring_mul f x1 (ring_pow f (ring_1 f) 2))
                (ring_pow f
                 (ring_sub f (ring_mul f x2 (ring_pow f z1 2))
                 (ring_mul f x1 (ring_pow f (ring_1 f) 2)))
                2))))
               (ring_pow f
                (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
                (ring_mul f y1 (ring_pow f (ring_1 f) 3)))
               2)))
              (ring_sub f (ring_mul f y2 (ring_pow f z1 3))
              (ring_mul f y1 (ring_pow f (ring_1 f) 3)))))
              (ring_pow f
               (ring_sub f
                (ring_sub f
                 (ring_pow f
                  (ring_add f z1
                  (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1))
                 2)
                (ring_pow f z1 2))
               (ring_pow f
                (ring_sub f (ring_mul f x2 (ring_pow f z1 2)) x1)
               2))
              3) [41]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),3,15,14,13,12,11,10,9,8,18;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) MP_TAC (check ((o) (free_in (parse_term "(=):A->A->bool")) concl))))),3,15,14,13,12,11,10,9,8,18,17,40,39,38,41;
        ~(~(ring_1 f = ring_0 f) /\
          ring_mul f x1 (ring_pow f (ring_1 f) 2) =
          ring_mul f x2 (ring_pow f z1 2) /\
          ring_mul f y1 (ring_pow f (ring_1 f) 3) =
          ring_mul f y2 (ring_pow f z1 3))
        ==> jacobian_eq f
            (let z1z1 = ring_pow f z1 2 in
             let u2 = ring_mul f x2 z1z1 in
             let t0 = ring_mul f z1 z1z1 in
             let s2 = ring_mul f y2 t0 in
             let h = ring_sub f u2 x1 in
             let hh = ring_pow f h 2 in
             let i = ring_mul f (ring_of_num f 4) hh in
             let j = ring_mul f h i in
             let t1 = ring_sub f s2 y1 in
             let r = ring_mul f (ring_of_num f 2) t1 in
             let v = ring_mul f x1 i in
             let t2 = ring_pow f r 2 in
             let t3 = ring_mul f (ring_of_num f 2) v in
             let t4 = ring_sub f t2 j in
             let x3 = ring_sub f t4 t3 in
             let t5 = ring_sub f v x3 in
             let t6 = ring_mul f y1 j in
             let t7 = ring_mul f (ring_of_num f 2) t6 in
             let t8 = ring_mul f r t5 in
             let y3 = ring_sub f t8 t7 in
             let t9 = ring_add f z1 h in
             let t10 = ring_pow f t9 2 in
             let t11 = ring_sub f t10 z1z1 in
             let z3 = ring_sub f t11 hh in x3,y3,z3)
            (if ring_1 f = ring_0 f
             then x1,y1,z1
             else if ~(ring_1 f = ring_0 f) /\
                     ring_mul f x1 (ring_pow f (ring_1 f) 2) =
                     ring_mul f x2 (ring_pow f z1 2) /\
                     ring_mul f y1 (ring_pow f (ring_1 f) 3) =
                     ring_mul f y2 (ring_pow f z1 3)
                  then let v =
                           ring_mul f (ring_of_num f 4)
                           (ring_mul f x1 (ring_pow f y1 2))
                       and w =
                           ring_add f
                           (ring_mul f (ring_of_num f 3)
                           (ring_pow f x1 2))
                           (ring_mul f a (ring_pow f z1 4)) in
                       let x3 =
                           ring_add f
                           (ring_mul f (ring_neg f (ring_of_num f 2))
                           v)
                           (ring_pow f w 2) in
                       x3,
                       ring_add f
                       (ring_mul f (ring_neg f (ring_of_num f 8))
                       (ring_pow f y1 4))
                       (ring_mul f (ring_sub f v x3) w),
                       ring_mul f (ring_of_num f 2) (ring_mul f y1 z1)
                  else if jacobian_eq f
                          (jacobian_neg (f,a,b) (x1,y1,z1))
                          (x2,y2,ring_1 f)
                       then jacobian_0 (f,a,b)
                       else let r =
                                ring_mul f x1 (ring_pow f (ring_1 f) 2)
                            and s = ring_mul f x2 (ring_pow f z1 2)
                            and t =
                                ring_mul f y1 (ring_pow f (ring_1 f) 3)
                            and u = ring_mul f y2 (ring_pow f z1 3) in
                            let v = ring_sub f s r
                            and w = ring_sub f u t in
                            let x3 =
                                ring_add f
                                (ring_sub f
                                 (ring_neg f (ring_pow f v 3))
                                (ring_mul f (ring_of_num f 2)
                                (ring_mul f r (ring_pow f v 2))))
                                (ring_pow f w 2) in
                            x3,
                            ring_add f
                            (ring_mul f (ring_neg f t)
                            (ring_pow f v 3))
                            (ring_mul f
                             (ring_sub f
                              (ring_mul f r (ring_pow f v 2))
                             x3)
                            w),
                            ring_mul f v (ring_mul f z1 (ring_1 f))) [42] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT
  (then_ COND_CASES_TAC
     (ASM_REWRITE_TAC
        [jacobian_add;
        jacobian_eq;
        jacobian_neg;
        jacobian_0;
        LET_DEF;
        LET_END_DEF]))),3,15,14,13,12,11,10,9,8,18,17,19,22,37;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [jacobian_eq; ja_madd_2007_bl; jacobian_add]),3,15,14,13,12,11,10,9,8,18,17,42;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM SUBST_ALL_TAC)),3,15,14,13,12,11,10,9,8,7,6,5,16;
    ~num_divides (ring_char f) 2 /\
    a IN ring_carrier f /\
    b IN ring_carrier f /\
    (x1 IN ring_carrier f /\ y1 IN ring_carrier f /\ z1 IN ring_carrier f) /\
    (x2 IN ring_carrier f /\ y2 IN ring_carrier f /\ z2 IN ring_carrier f) /\
    z2 = ring_1 f /\
    ~(z1 = ring_0 f) /\
    ~jacobian_eq f (x1,y1,z1) (x2,y2,z2)
    ==> jacobian_eq f (ja_madd_2007_bl (f,a,b) (x1,y1,z1) (x2,y2,ring_1 f))
    (jacobian_add (f,a,b) (x1,y1,z1) (x2,y2,ring_1 f)) [43]
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT (DISCH_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC))),3,4;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [GSYM RING_CHAR_DIVIDES_PRIME; PRIME_2]),3,43;
  field f /\
  ~(ring_char f = 2) /\
  a IN ring_carrier f /\
  b IN ring_carrier f /\
  (x1 IN ring_carrier f /\
   y1 IN ring_carrier f /\
   z1 IN ring_carrier f) /\
  (x2 IN ring_carrier f /\
   y2 IN ring_carrier f /\
   z2 IN ring_carrier f) /\
  z2 = ring_1 f /\
  ~(z1 = ring_0 f) /\
  ~jacobian_eq f (x1,y1,z1) (x2,y2,z2)
  ==> jacobian_eq f (ja_madd_2007_bl (f,a,b) (x1,y1,z1) (x2,y2,z2))
      (jacobian_add (f,a,b) (x1,y1,z1) (x2,y2,z2)) [44]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [jacobian_point]),44;
|miz}));;

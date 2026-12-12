(* ========================================================================= *)
(* Specific formulas for evaluating projective coordinate point operations.  *)
(* ========================================================================= *)

needs "EC/projective.ml";;

(* ------------------------------------------------------------------------- *)
(* Point doubling in projective coordinates.                                 *)
(*                                                                           *)
(* Source: Bernstein-Lange [2007] "Faster addition and doubling..."          *)
(* ------------------------------------------------------------------------- *)

(***
 *** http://hyperelliptic.org/EFD/g1p/auto-code/shortw/projective/doubling/dbl-2007-bl.op3
 ***)

let pr_dbl_2007_bl = new_definition
 `pr_dbl_2007_bl (f:A ring,a:A,b:A) (x1,y1,z1) =
      let xx = ring_pow f x1 2 in
      let zz = ring_pow f z1 2 in
      let t0 = ring_mul f (ring_of_num f 3) xx in
      let t1 = ring_mul f a zz in
      let w = ring_add f t1 t0 in
      let t2 = ring_mul f y1 z1 in
      let s = ring_mul f (ring_of_num f 2) t2 in
      let ss = ring_pow f s 2 in
      let sss = ring_mul f s ss in
      let r = ring_mul f y1 s in
      let rr = ring_pow f r 2 in
      let t3 = ring_add f x1 r in
      let t4 = ring_pow f t3 2 in
      let t5 = ring_sub f t4 xx in
      let b = ring_sub f t5 rr in
      let t6 = ring_pow f w 2 in
      let t7 = ring_mul f (ring_of_num f 2) b in
      let h = ring_sub f t6 t7 in
      let x3 = ring_mul f h s in
      let t8 = ring_sub f b h in
      let t9 = ring_mul f (ring_of_num f 2) rr in
      let t10 = ring_mul f w t8 in
      let y3 = ring_sub f t10 t9 in
      let z3 = sss in
      (x3,y3,z3)`;;

let PR_DBL_2007_BL = Miz3_inline.prove
 (`!f a b x1 y1 z1:A.
        field f /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        projective_point f (x1,y1,z1)
        ==> projective_eq f (pr_dbl_2007_bl (f,a,b) (x1,y1,z1))
                          (projective_add (f,a,b) (x1,y1,z1) (x1,y1,z1))`,
  ("@binding:EC/formulary_projective.ml:45:4:PR_DBL_2007_BL:0", {miz|!(f:(A)ring) a b x1 y1 z1. (field f /\
a IN ring_carrier f /\
b IN ring_carrier f /\
projective_point f (x1,y1,z1)
==> projective_eq f (pr_dbl_2007_bl (f,a,b) (x1,y1,z1))
    (projective_add (f,a,b) (x1,y1,z1) (x1,y1,z1)))
proof
  let f be (A)ring;
  let a b x1 y1 z1 be A;
  field f /\
  a IN ring_carrier f /\
  b IN ring_carrier f /\
  x1 IN ring_carrier f /\
  y1 IN ring_carrier f /\
  z1 IN ring_carrier f
  ==> projective_eq f (pr_dbl_2007_bl (f,a,b) (x1,y1,z1))
      (projective_add (f,a,b) (x1,y1,z1) (x1,y1,z1)) [sufficient]
  proof
    assume field f /\
    a IN ring_carrier f /\
    b IN ring_carrier f /\
    x1 IN ring_carrier f /\
    y1 IN ring_carrier f /\
    z1 IN ring_carrier f [hyp];
    projective_eq f
    (let xx = ring_pow f x1 2 in
     let zz = ring_pow f z1 2 in
     let t0 = ring_mul f (ring_of_num f 3) xx in
     let t1 = ring_mul f a zz in
     let w = ring_add f t1 t0 in
     let t2 = ring_mul f y1 z1 in
     let s = ring_mul f (ring_of_num f 2) t2 in
     let ss = ring_pow f s 2 in
     let sss = ring_mul f s ss in
     let r = ring_mul f y1 s in
     let rr = ring_pow f r 2 in
     let t3 = ring_add f x1 r in
     let t4 = ring_pow f t3 2 in
     let t5 = ring_sub f t4 xx in
     let b = ring_sub f t5 rr in
     let t6 = ring_pow f w 2 in
     let t7 = ring_mul f (ring_of_num f 2) b in
     let h = ring_sub f t6 t7 in
     let x3 = ring_mul f h s in
     let t8 = ring_sub f b h in
     let t9 = ring_mul f (ring_of_num f 2) rr in
     let t10 = ring_mul f w t8 in
     let y3 = ring_sub f t10 t9 in let z3 = sss in x3,y3,z3)
    (if z1 = ring_0 f
     then x1,y1,z1
     else if z1 = ring_0 f
          then x1,y1,z1
          else let t =
                   ring_add f (ring_mul f a (ring_pow f z1 2))
                   (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
               and u = ring_mul f y1 z1 in
               let v = ring_mul f u (ring_mul f x1 y1) in
               let w =
                   ring_sub f (ring_pow f t 2)
                   (ring_mul f (ring_of_num f 8) v) in
               ring_mul f (ring_of_num f 2) (ring_mul f u w),
               ring_sub f
               (ring_mul f t
               (ring_sub f (ring_mul f (ring_of_num f 4) v) w))
               (ring_mul f (ring_of_num f 8)
               (ring_mul f (ring_pow f y1 2) (ring_pow f u 2))),
               ring_mul f (ring_of_num f 8) (ring_pow f u 3)) [sufficient2]
    proof
      cases;
      suppose z1 = ring_0 f [case_hyp];
        projective_eq f
        (let xx = ring_pow f x1 2 in
         let zz = ring_pow f (ring_0 f) 2 in
         let t0 = ring_mul f (ring_of_num f 3) xx in
         let t1 = ring_mul f a zz in
         let w = ring_add f t1 t0 in
         let t2 = ring_mul f y1 (ring_0 f) in
         let s = ring_mul f (ring_of_num f 2) t2 in
         let ss = ring_pow f s 2 in
         let sss = ring_mul f s ss in
         let r = ring_mul f y1 s in
         let rr = ring_pow f r 2 in
         let t3 = ring_add f x1 r in
         let t4 = ring_pow f t3 2 in
         let t5 = ring_sub f t4 xx in
         let b = ring_sub f t5 rr in
         let t6 = ring_pow f w 2 in
         let t7 = ring_mul f (ring_of_num f 2) b in
         let h = ring_sub f t6 t7 in
         let x3 = ring_mul f h s in
         let t8 = ring_sub f b h in
         let t9 = ring_mul f (ring_of_num f 2) rr in
         let t10 = ring_mul f w t8 in
         let y3 = ring_sub f t10 t9 in let z3 = sss in x3,y3,z3)
        (x1,y1,ring_0 f) [sufficient3] by (ASM_REWRITE_TAC [LET_DEF; LET_END_DEF; PAIR_EQ; projective_eq] THEN FIELD_TAC), hyp, case_hyp;
      qed by ASM_REWRITE_TAC [projective_add; projective_eq; projective_neg; projective_0], hyp, case_hyp, sufficient3;
      suppose ~(z1 = ring_0 f) [case_hyp2];
        projective_eq f
        (let xx = ring_pow f x1 2 in
         let zz = ring_pow f z1 2 in
         let t0 = ring_mul f (ring_of_num f 3) xx in
         let t1 = ring_mul f a zz in
         let w = ring_add f t1 t0 in
         let t2 = ring_mul f y1 z1 in
         let s = ring_mul f (ring_of_num f 2) t2 in
         let ss = ring_pow f s 2 in
         let sss = ring_mul f s ss in
         let r = ring_mul f y1 s in
         let rr = ring_pow f r 2 in
         let t3 = ring_add f x1 r in
         let t4 = ring_pow f t3 2 in
         let t5 = ring_sub f t4 xx in
         let b = ring_sub f t5 rr in
         let t6 = ring_pow f w 2 in
         let t7 = ring_mul f (ring_of_num f 2) b in
         let h = ring_sub f t6 t7 in
         let x3 = ring_mul f h s in
         let t8 = ring_sub f b h in
         let t9 = ring_mul f (ring_of_num f 2) rr in
         let t10 = ring_mul f w t8 in
         let y3 = ring_sub f t10 t9 in let z3 = sss in x3,y3,z3)
        (let t =
             ring_add f (ring_mul f a (ring_pow f z1 2))
             (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
         and u = ring_mul f y1 z1 in
         let v = ring_mul f u (ring_mul f x1 y1) in
         let w = ring_sub f (ring_pow f t 2) (ring_mul f (ring_of_num f 8) v) in
         ring_mul f (ring_of_num f 2) (ring_mul f u w),
         ring_sub f
         (ring_mul f t (ring_sub f (ring_mul f (ring_of_num f 4) v) w))
         (ring_mul f (ring_of_num f 8)
         (ring_mul f (ring_pow f y1 2) (ring_pow f u 2))),
         ring_mul f (ring_of_num f 8) (ring_pow f u 3)) [sufficient4] by (ASM_REWRITE_TAC [LET_DEF; LET_END_DEF; PAIR_EQ; projective_eq] THEN FIELD_TAC), hyp, case_hyp2;
      qed by ASM_REWRITE_TAC [projective_add; projective_eq; projective_neg; projective_0], hyp, case_hyp2, sufficient4;
    end;
  qed by REWRITE_TAC
    [pr_dbl_2007_bl;
    projective_add;
    projective_eq;
    projective_neg;
    projective_0], sufficient2;
qed by REWRITE_TAC [projective_point], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Point doubling in projective coordinates assuming a = -3.                 *)
(*                                                                           *)
(* Source: Bernstein-Lange [2007] "Faster addition and doubling..."          *)
(* ------------------------------------------------------------------------- *)

(***
 *** http://hyperelliptic.org/EFD/g1p/auto-code/shortw/projective-3/doubling/dbl-2007-bl-2.op3
 ***)

let p3_dbl_2007_bl_2 = new_definition
 `p3_dbl_2007_bl_2 (f:A ring,a:A,b:A) (x1,y1,z1) =
      let t0 = ring_sub f x1 z1 in
      let t1 = ring_add f x1 z1 in
      let t2 = ring_mul f t0 t1 in
      let w = ring_mul f (ring_of_num f 3) t2 in
      let t3 = ring_mul f y1 z1 in
      let s = ring_mul f (ring_of_num f 2) t3 in
      let ss = ring_pow f s 2 in
      let sss = ring_mul f s ss in
      let r = ring_mul f y1 s in
      let rr = ring_pow f r 2 in
      let t4 = ring_mul f x1 r in
      let b = ring_mul f (ring_of_num f 2) t4 in
      let t5 = ring_pow f w 2 in
      let t6 = ring_mul f (ring_of_num f 2) b in
      let h = ring_sub f t5 t6 in
      let x3 = ring_mul f h s in
      let t7 = ring_sub f b h in
      let t8 = ring_mul f (ring_of_num f 2) rr in
      let t9 = ring_mul f w t7 in
      let y3 = ring_sub f t9 t8 in
      let z3 = sss in
      (x3,y3,z3)`;;

let P3_DBL_2007_BL_2 = Miz3_inline.prove
 (`!f a b x1 y1 z1:A.
        field f /\
        a = ring_of_int f (-- &3) /\ b IN ring_carrier f /\
        projective_point f (x1,y1,z1)
        ==> projective_eq f (p3_dbl_2007_bl_2 (f,a,b) (x1,y1,z1))
                            (projective_add (f,a,b) (x1,y1,z1) (x1,y1,z1))`,
  ("@binding:EC/formulary_projective.ml:96:4:P3_DBL_2007_BL_2:0", {miz|!(f:(A)ring) a b x1 y1 z1. (field f /\
a = ring_of_int f (-- &3) /\
b IN ring_carrier f /\
projective_point f (x1,y1,z1)
==> projective_eq f (p3_dbl_2007_bl_2 (f,a,b) (x1,y1,z1))
    (projective_add (f,a,b) (x1,y1,z1) (x1,y1,z1)))
proof
  let f be (A)ring;
  let a b x1 y1 z1 be A;
  field f /\
  a = ring_of_int f (-- &3) /\
  b IN ring_carrier f /\
  x1 IN ring_carrier f /\
  y1 IN ring_carrier f /\
  z1 IN ring_carrier f
  ==> projective_eq f (p3_dbl_2007_bl_2 (f,a,b) (x1,y1,z1))
      (projective_add (f,a,b) (x1,y1,z1) (x1,y1,z1)) [sufficient]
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
    projective_eq f
    (let t0 = ring_sub f x1 z1 in
     let t1 = ring_add f x1 z1 in
     let t2 = ring_mul f t0 t1 in
     let w = ring_mul f (ring_of_num f 3) t2 in
     let t3 = ring_mul f y1 z1 in
     let s = ring_mul f (ring_of_num f 2) t3 in
     let ss = ring_pow f s 2 in
     let sss = ring_mul f s ss in
     let r = ring_mul f y1 s in
     let rr = ring_pow f r 2 in
     let t4 = ring_mul f x1 r in
     let b = ring_mul f (ring_of_num f 2) t4 in
     let t5 = ring_pow f w 2 in
     let t6 = ring_mul f (ring_of_num f 2) b in
     let h = ring_sub f t5 t6 in
     let x3 = ring_mul f h s in
     let t7 = ring_sub f b h in
     let t8 = ring_mul f (ring_of_num f 2) rr in
     let t9 = ring_mul f w t7 in
     let y3 = ring_sub f t9 t8 in let z3 = sss in x3,y3,z3)
    (if z1 = ring_0 f
     then x1,y1,z1
     else if z1 = ring_0 f
          then x1,y1,z1
          else let t =
                   ring_add f
                   (ring_mul f (ring_of_int f (-- &3)) (ring_pow f z1 2))
                   (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
               and u = ring_mul f y1 z1 in
               let v = ring_mul f u (ring_mul f x1 y1) in
               let w =
                   ring_sub f (ring_pow f t 2)
                   (ring_mul f (ring_of_num f 8) v) in
               ring_mul f (ring_of_num f 2) (ring_mul f u w),
               ring_sub f
               (ring_mul f t
               (ring_sub f (ring_mul f (ring_of_num f 4) v) w))
               (ring_mul f (ring_of_num f 8)
               (ring_mul f (ring_pow f y1 2) (ring_pow f u 2))),
               ring_mul f (ring_of_num f 8) (ring_pow f u 3)) [sufficient3]
    proof
      cases;
      suppose z1 = ring_0 f [case_hyp];
        projective_eq f
        (let t0 = ring_sub f x1 (ring_0 f) in
         let t1 = ring_add f x1 (ring_0 f) in
         let t2 = ring_mul f t0 t1 in
         let w = ring_mul f (ring_of_num f 3) t2 in
         let t3 = ring_mul f y1 (ring_0 f) in
         let s = ring_mul f (ring_of_num f 2) t3 in
         let ss = ring_pow f s 2 in
         let sss = ring_mul f s ss in
         let r = ring_mul f y1 s in
         let rr = ring_pow f r 2 in
         let t4 = ring_mul f x1 r in
         let b = ring_mul f (ring_of_num f 2) t4 in
         let t5 = ring_pow f w 2 in
         let t6 = ring_mul f (ring_of_num f 2) b in
         let h = ring_sub f t5 t6 in
         let x3 = ring_mul f h s in
         let t7 = ring_sub f b h in
         let t8 = ring_mul f (ring_of_num f 2) rr in
         let t9 = ring_mul f w t7 in
         let y3 = ring_sub f t9 t8 in let z3 = sss in x3,y3,z3)
        (x1,y1,ring_0 f) [sufficient4] by (ASM_REWRITE_TAC [LET_DEF; LET_END_DEF; PAIR_EQ; projective_eq] THEN FIELD_TAC), part, part3, part4, part5, part6, case_hyp;
      qed by ASM_REWRITE_TAC [projective_add; projective_eq; projective_neg; projective_0], part, part3, part4, part5, part6, case_hyp, sufficient4;
      suppose ~(z1 = ring_0 f) [case_hyp2];
        projective_eq f
        (let t0 = ring_sub f x1 z1 in
         let t1 = ring_add f x1 z1 in
         let t2 = ring_mul f t0 t1 in
         let w = ring_mul f (ring_of_num f 3) t2 in
         let t3 = ring_mul f y1 z1 in
         let s = ring_mul f (ring_of_num f 2) t3 in
         let ss = ring_pow f s 2 in
         let sss = ring_mul f s ss in
         let r = ring_mul f y1 s in
         let rr = ring_pow f r 2 in
         let t4 = ring_mul f x1 r in
         let b = ring_mul f (ring_of_num f 2) t4 in
         let t5 = ring_pow f w 2 in
         let t6 = ring_mul f (ring_of_num f 2) b in
         let h = ring_sub f t5 t6 in
         let x3 = ring_mul f h s in
         let t7 = ring_sub f b h in
         let t8 = ring_mul f (ring_of_num f 2) rr in
         let t9 = ring_mul f w t7 in
         let y3 = ring_sub f t9 t8 in let z3 = sss in x3,y3,z3)
        (let t =
             ring_add f (ring_mul f (ring_of_int f (-- &3)) (ring_pow f z1 2))
             (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
         and u = ring_mul f y1 z1 in
         let v = ring_mul f u (ring_mul f x1 y1) in
         let w = ring_sub f (ring_pow f t 2) (ring_mul f (ring_of_num f 8) v) in
         ring_mul f (ring_of_num f 2) (ring_mul f u w),
         ring_sub f
         (ring_mul f t (ring_sub f (ring_mul f (ring_of_num f 4) v) w))
         (ring_mul f (ring_of_num f 8)
         (ring_mul f (ring_pow f y1 2) (ring_pow f u 2))),
         ring_mul f (ring_of_num f 8) (ring_pow f u 3)) [sufficient5] by (ASM_REWRITE_TAC [LET_DEF; LET_END_DEF; PAIR_EQ; projective_eq] THEN FIELD_TAC), part, part3, part4, part5, part6, case_hyp2;
      qed by ASM_REWRITE_TAC [projective_add; projective_eq; projective_neg; projective_0], part, part3, part4, part5, part6, case_hyp2, sufficient5;
    end;
    projective_eq f
    (p3_dbl_2007_bl_2 (f,ring_of_int f (-- &3),b) (x1,y1,z1))
    (projective_add (f,ring_of_int f (-- &3),b) (x1,y1,z1) (x1,y1,z1)) [sufficient2] by REWRITE_TAC
      [p3_dbl_2007_bl_2;
      projective_add;
      projective_eq;
      projective_neg;
      projective_0], sufficient3;
  qed by FIRST_X_ASSUM SUBST_ALL_TAC, part, part2, part3, part4, part5, part6, sufficient2;
qed by REWRITE_TAC [projective_point], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Point doubling in projective coordinates assuming a = 0.                  *)
(*                                                                           *)
(* Source: Bernstein-Lange [2007] "Faster addition and doubling..." with     *)
(* trivial constant propagation from a = 0.                                  *)
(* ------------------------------------------------------------------------- *)

(***
 *** http://hyperelliptic.org/EFD/g1p/auto-code/shortw/projective/doubling/dbl-2007-bl.op3
 *** plus trivial constant propagation
 ***)

let p0_dbl_2007_bl = new_definition
 `p0_dbl_2007_bl (f:A ring,a:A,b:A) (x1,y1,z1) =
      let xx = ring_pow f x1 2 in
      let zz = ring_pow f z1 2 in
      let w = ring_mul f (ring_of_num f 3) xx in
      let t2 = ring_mul f y1 z1 in
      let s = ring_mul f (ring_of_num f 2) t2 in
      let ss = ring_pow f s 2 in
      let sss = ring_mul f s ss in
      let r = ring_mul f y1 s in
      let rr = ring_pow f r 2 in
      let t3 = ring_add f x1 r in
      let t4 = ring_pow f t3 2 in
      let t5 = ring_sub f t4 xx in
      let b = ring_sub f t5 rr in
      let t6 = ring_pow f w 2 in
      let t7 = ring_mul f (ring_of_num f 2) b in
      let h = ring_sub f t6 t7 in
      let x3 = ring_mul f h s in
      let t8 = ring_sub f b h in
      let t9 = ring_mul f (ring_of_num f 2) rr in
      let t10 = ring_mul f w t8 in
      let y3 = ring_sub f t10 t9 in
      let z3 = sss in
      (x3,y3,z3)`;;

let P0_DBL_2007_BL = Miz3_inline.prove
 (`!f a b x1 y1 z1:A.
        field f /\
        a = ring_0 f /\ b IN ring_carrier f /\
        projective_point f (x1,y1,z1)
        ==> projective_eq f (p0_dbl_2007_bl (f,a,b) (x1,y1,z1))
                            (projective_add (f,a,b) (x1,y1,z1) (x1,y1,z1))`,
  ("@binding:EC/formulary_projective.ml:151:4:P0_DBL_2007_BL:0", {miz|!(f:(A)ring) a b x1 y1 z1. (field f /\
a = ring_0 f /\
b IN ring_carrier f /\
projective_point f (x1,y1,z1)
==> projective_eq f (p0_dbl_2007_bl (f,a,b) (x1,y1,z1))
    (projective_add (f,a,b) (x1,y1,z1) (x1,y1,z1)))
proof
  let f be (A)ring;
  let a b x1 y1 z1 be A;
  field f /\
  a = ring_0 f /\
  b IN ring_carrier f /\
  x1 IN ring_carrier f /\
  y1 IN ring_carrier f /\
  z1 IN ring_carrier f
  ==> projective_eq f (p0_dbl_2007_bl (f,a,b) (x1,y1,z1))
      (projective_add (f,a,b) (x1,y1,z1) (x1,y1,z1)) [sufficient]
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
    projective_eq f
    (let xx = ring_pow f x1 2 in
     let zz = ring_pow f z1 2 in
     let w = ring_mul f (ring_of_num f 3) xx in
     let t2 = ring_mul f y1 z1 in
     let s = ring_mul f (ring_of_num f 2) t2 in
     let ss = ring_pow f s 2 in
     let sss = ring_mul f s ss in
     let r = ring_mul f y1 s in
     let rr = ring_pow f r 2 in
     let t3 = ring_add f x1 r in
     let t4 = ring_pow f t3 2 in
     let t5 = ring_sub f t4 xx in
     let b = ring_sub f t5 rr in
     let t6 = ring_pow f w 2 in
     let t7 = ring_mul f (ring_of_num f 2) b in
     let h = ring_sub f t6 t7 in
     let x3 = ring_mul f h s in
     let t8 = ring_sub f b h in
     let t9 = ring_mul f (ring_of_num f 2) rr in
     let t10 = ring_mul f w t8 in
     let y3 = ring_sub f t10 t9 in let z3 = sss in x3,y3,z3)
    (if z1 = ring_0 f
     then x1,y1,z1
     else if z1 = ring_0 f
          then x1,y1,z1
          else let t =
                   ring_add f (ring_mul f (ring_0 f) (ring_pow f z1 2))
                   (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
               and u = ring_mul f y1 z1 in
               let v = ring_mul f u (ring_mul f x1 y1) in
               let w =
                   ring_sub f (ring_pow f t 2)
                   (ring_mul f (ring_of_num f 8) v) in
               ring_mul f (ring_of_num f 2) (ring_mul f u w),
               ring_sub f
               (ring_mul f t
               (ring_sub f (ring_mul f (ring_of_num f 4) v) w))
               (ring_mul f (ring_of_num f 8)
               (ring_mul f (ring_pow f y1 2) (ring_pow f u 2))),
               ring_mul f (ring_of_num f 8) (ring_pow f u 3)) [sufficient3]
    proof
      cases;
      suppose z1 = ring_0 f [case_hyp];
        projective_eq f
        (let xx = ring_pow f x1 2 in
         let zz = ring_pow f (ring_0 f) 2 in
         let w = ring_mul f (ring_of_num f 3) xx in
         let t2 = ring_mul f y1 (ring_0 f) in
         let s = ring_mul f (ring_of_num f 2) t2 in
         let ss = ring_pow f s 2 in
         let sss = ring_mul f s ss in
         let r = ring_mul f y1 s in
         let rr = ring_pow f r 2 in
         let t3 = ring_add f x1 r in
         let t4 = ring_pow f t3 2 in
         let t5 = ring_sub f t4 xx in
         let b = ring_sub f t5 rr in
         let t6 = ring_pow f w 2 in
         let t7 = ring_mul f (ring_of_num f 2) b in
         let h = ring_sub f t6 t7 in
         let x3 = ring_mul f h s in
         let t8 = ring_sub f b h in
         let t9 = ring_mul f (ring_of_num f 2) rr in
         let t10 = ring_mul f w t8 in
         let y3 = ring_sub f t10 t9 in let z3 = sss in x3,y3,z3)
        (x1,y1,ring_0 f) [sufficient4] by (ASM_REWRITE_TAC [LET_DEF; LET_END_DEF; PAIR_EQ; projective_eq] THEN FIELD_TAC), part, part3, part4, part5, part6, case_hyp;
      qed by ASM_REWRITE_TAC [projective_add; projective_eq; projective_neg; projective_0], part, part3, part4, part5, part6, case_hyp, sufficient4;
      suppose ~(z1 = ring_0 f) [case_hyp2];
        projective_eq f
        (let xx = ring_pow f x1 2 in
         let zz = ring_pow f z1 2 in
         let w = ring_mul f (ring_of_num f 3) xx in
         let t2 = ring_mul f y1 z1 in
         let s = ring_mul f (ring_of_num f 2) t2 in
         let ss = ring_pow f s 2 in
         let sss = ring_mul f s ss in
         let r = ring_mul f y1 s in
         let rr = ring_pow f r 2 in
         let t3 = ring_add f x1 r in
         let t4 = ring_pow f t3 2 in
         let t5 = ring_sub f t4 xx in
         let b = ring_sub f t5 rr in
         let t6 = ring_pow f w 2 in
         let t7 = ring_mul f (ring_of_num f 2) b in
         let h = ring_sub f t6 t7 in
         let x3 = ring_mul f h s in
         let t8 = ring_sub f b h in
         let t9 = ring_mul f (ring_of_num f 2) rr in
         let t10 = ring_mul f w t8 in
         let y3 = ring_sub f t10 t9 in let z3 = sss in x3,y3,z3)
        (let t =
             ring_add f (ring_mul f (ring_0 f) (ring_pow f z1 2))
             (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
         and u = ring_mul f y1 z1 in
         let v = ring_mul f u (ring_mul f x1 y1) in
         let w = ring_sub f (ring_pow f t 2) (ring_mul f (ring_of_num f 8) v) in
         ring_mul f (ring_of_num f 2) (ring_mul f u w),
         ring_sub f
         (ring_mul f t (ring_sub f (ring_mul f (ring_of_num f 4) v) w))
         (ring_mul f (ring_of_num f 8)
         (ring_mul f (ring_pow f y1 2) (ring_pow f u 2))),
         ring_mul f (ring_of_num f 8) (ring_pow f u 3)) [sufficient5] by (ASM_REWRITE_TAC [LET_DEF; LET_END_DEF; PAIR_EQ; projective_eq] THEN FIELD_TAC), part, part3, part4, part5, part6, case_hyp2;
      qed by ASM_REWRITE_TAC [projective_add; projective_eq; projective_neg; projective_0], part, part3, part4, part5, part6, case_hyp2, sufficient5;
    end;
    projective_eq f (p0_dbl_2007_bl (f,ring_0 f,b) (x1,y1,z1))
    (projective_add (f,ring_0 f,b) (x1,y1,z1) (x1,y1,z1)) [sufficient2] by REWRITE_TAC
      [p0_dbl_2007_bl;
      projective_add;
      projective_eq;
      projective_neg;
      projective_0], sufficient3;
  qed by FIRST_X_ASSUM SUBST_ALL_TAC, part, part2, part3, part4, part5, part6, sufficient2;
qed by REWRITE_TAC [projective_point], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Pure point addition in projective coordinates. This sequence never uses   *)
(* the value of "a" so there's no special optimized version for special "a". *)
(*                                                                           *)
(* Source Cohen-Miyaji-Ono [1998] "Efficient elliptic curve exponentiation"  *)
(*                                                                           *)
(* Note the correctness is not proved in cases where the points are equal    *)
(* (or projectively equivalent), or either input is 0 (point at infinity).   *)
(* ------------------------------------------------------------------------- *)

(***
 *** http://hyperelliptic.org/EFD/g1p/auto-code/shortw/projective/addition/add-1998-cmo-2.op3
 ***)

let pr_add_1998_cmo_2 = new_definition
 `pr_add_1998_cmo_2 (f:A ring,a:A,b:A) (x1,y1,z1) (x2,y2,z2) =
      let y1z2 = ring_mul f y1 z2 in
      let x1z2 = ring_mul f x1 z2 in
      let z1z2 = ring_mul f z1 z2 in
      let t0 = ring_mul f y2 z1 in
      let u = ring_sub f t0 y1z2 in
      let uu = ring_pow f u 2 in
      let t1 = ring_mul f x2 z1 in
      let v = ring_sub f t1 x1z2 in
      let vv = ring_pow f v 2 in
      let vvv = ring_mul f v vv in
      let r = ring_mul f vv x1z2 in
      let t2 = ring_mul f (ring_of_num f 2) r in
      let t3 = ring_mul f uu z1z2 in
      let t4 = ring_sub f t3 vvv in
      let a = ring_sub f t4 t2 in
      let x3 = ring_mul f v a in
      let t5 = ring_sub f r a in
      let t6 = ring_mul f vvv y1z2 in
      let t7 = ring_mul f u t5 in
      let y3 = ring_sub f t7 t6 in
      let z3 = ring_mul f vvv z1z2 in
      (x3,y3,z3)`;;

let PR_ADD_1998_CMO_2 = Miz3_inline.prove
 (`!f a b x1 y1 z1 x2 y2 z2:A.
        field f /\ ~(ring_char f = 2) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        projective_point f (x1,y1,z1) /\ projective_point f (x2,y2,z2) /\
        ~(z1 = ring_0 f) /\ ~(z2 = ring_0 f) /\
        ~(projective_eq f (x1,y1,z1) (x2,y2,z2))
        ==> projective_eq f (pr_add_1998_cmo_2 (f,a,b) (x1,y1,z1) (x2,y2,z2))
                            (projective_add (f,a,b) (x1,y1,z1) (x2,y2,z2))`,
  ("@binding:EC/formulary_projective.ml:207:4:PR_ADD_1998_CMO_2:0", {miz|!(f :(A)ring) a b x1 y1 z1 x2 y2 z2.
    field (f :(A)ring) /\
    ~(ring_char (f :(A)ring) = 2) /\
    a IN ring_carrier (f :(A)ring) /\
    b IN ring_carrier (f :(A)ring) /\
    projective_point (f :(A)ring) (x1,y1,z1) /\
    projective_point (f :(A)ring) (x2,y2,z2) /\
    ~(z1 = ring_0 (f :(A)ring)) /\
    ~(z2 = ring_0 (f :(A)ring)) /\
    ~projective_eq (f :(A)ring) (x1,y1,z1) (x2,y2,z2)
    ==> projective_eq (f :(A)ring)
        (pr_add_1998_cmo_2 ((f :(A)ring),a,b) (x1,y1,z1) (x2,y2,z2))
        (projective_add ((f :(A)ring),a,b) (x1,y1,z1) (x2,y2,z2)) [1]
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
      ~projective_eq f (x1,y1,z1) (x2,y2,z2)
  ==> projective_eq f (pr_add_1998_cmo_2 (f,a,b) (x1,y1,z1) (x2,y2,z2))
      (projective_add (f,a,b) (x1,y1,z1) (x2,y2,z2)) [2]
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
    ==> ~projective_eq f (x1,y1,z1) (x2,y2,z2)
    ==> projective_eq f (pr_add_1998_cmo_2 (f,a,b) (x1,y1,z1) (x2,y2,z2))
    (projective_add (f,a,b) (x1,y1,z1) (x2,y2,z2)) [4]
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
      ring_mul f x1 z2 = ring_mul f x2 z1 /\
      ring_mul f (ring_neg f y1) z2 = ring_mul f y2 z1
      ==> ~(ring_mul f x1 z2 = ring_mul f x2 z1 /\
            ring_mul f y1 z2 = ring_mul f y2 z1)
      ==> ring_mul f
          (ring_mul f
           (ring_sub f (ring_mul f x2 z1) (ring_mul f x2 z1))
          (ring_pow f
           (ring_sub f (ring_mul f x2 z1) (ring_mul f x2 z1))
          2))
          (ring_mul f z1 z2) =
          ring_0 f /\
          ring_mul f
          (ring_mul f
           (ring_sub f (ring_mul f x2 z1) (ring_mul f x2 z1))
          (ring_sub f
           (ring_sub f
            (ring_mul f
             (ring_pow f
              (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
             2)
            (ring_mul f z1 z2))
           (ring_mul f
            (ring_sub f (ring_mul f x2 z1) (ring_mul f x2 z1))
           (ring_pow f
            (ring_sub f (ring_mul f x2 z1) (ring_mul f x2 z1))
           2)))
          (ring_mul f (ring_of_num f 2)
          (ring_mul f
           (ring_pow f
            (ring_sub f (ring_mul f x2 z1) (ring_mul f x2 z1))
           2)
          (ring_mul f x2 z1)))))
          (ring_0 f) =
          ring_mul f (ring_0 f)
          (ring_mul f
           (ring_mul f
            (ring_sub f (ring_mul f x2 z1) (ring_mul f x2 z1))
           (ring_pow f
            (ring_sub f (ring_mul f x2 z1) (ring_mul f x2 z1))
           2))
          (ring_mul f z1 z2)) /\
          ring_mul f
          (ring_sub f
           (ring_mul f
            (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
           (ring_sub f
            (ring_mul f
             (ring_pow f
              (ring_sub f (ring_mul f x2 z1) (ring_mul f x2 z1))
             2)
            (ring_mul f x2 z1))
           (ring_sub f
            (ring_sub f
             (ring_mul f
              (ring_pow f
               (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
              2)
             (ring_mul f z1 z2))
            (ring_mul f
             (ring_sub f (ring_mul f x2 z1) (ring_mul f x2 z1))
            (ring_pow f
             (ring_sub f (ring_mul f x2 z1) (ring_mul f x2 z1))
            2)))
           (ring_mul f (ring_of_num f 2)
           (ring_mul f
            (ring_pow f
             (ring_sub f (ring_mul f x2 z1) (ring_mul f x2 z1))
            2)
           (ring_mul f x2 z1))))))
          (ring_mul f
           (ring_mul f
            (ring_sub f (ring_mul f x2 z1) (ring_mul f x2 z1))
           (ring_pow f
            (ring_sub f (ring_mul f x2 z1) (ring_mul f x2 z1))
           2))
          (ring_mul f y1 z2)))
          (ring_0 f) =
          ring_mul f (ring_1 f)
          (ring_mul f
           (ring_mul f
            (ring_sub f (ring_mul f x2 z1) (ring_mul f x2 z1))
           (ring_pow f
            (ring_sub f (ring_mul f x2 z1) (ring_mul f x2 z1))
           2))
          (ring_mul f z1 z2)) [16]
      proof
        assume ring_mul f x1 z2 = ring_mul f x2 z1 /\
               ring_mul f (ring_neg f y1) z2 = ring_mul f y2 z1 [17];
        assume ~(ring_mul f x1 z2 = ring_mul f x2 z1 /\
                 ring_mul f y1 z2 = ring_mul f y2 z1) [18];
        ~(z1 = ring_0 f)
        ==> ~(z2 = ring_0 f)
        ==> ~(ring_mul f x1 z2 = ring_mul f x2 z1 /\
              ring_mul f y1 z2 = ring_mul f y2 z1)
        ==> ring_mul f x1 z2 = ring_mul f x2 z1 /\
            ring_mul f (ring_neg f y1) z2 = ring_mul f y2 z1
        ==> ring_mul f
            (ring_mul f
             (ring_sub f (ring_mul f x2 z1) (ring_mul f x2 z1))
            (ring_pow f
             (ring_sub f (ring_mul f x2 z1) (ring_mul f x2 z1))
            2))
            (ring_mul f z1 z2) =
            ring_0 f /\
            ring_mul f
            (ring_mul f
             (ring_sub f (ring_mul f x2 z1) (ring_mul f x2 z1))
            (ring_sub f
             (ring_sub f
              (ring_mul f
               (ring_pow f
                (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
               2)
              (ring_mul f z1 z2))
             (ring_mul f
              (ring_sub f (ring_mul f x2 z1) (ring_mul f x2 z1))
             (ring_pow f
              (ring_sub f (ring_mul f x2 z1) (ring_mul f x2 z1))
             2)))
            (ring_mul f (ring_of_num f 2)
            (ring_mul f
             (ring_pow f
              (ring_sub f (ring_mul f x2 z1) (ring_mul f x2 z1))
             2)
            (ring_mul f x2 z1)))))
            (ring_0 f) =
            ring_mul f (ring_0 f)
            (ring_mul f
             (ring_mul f
              (ring_sub f (ring_mul f x2 z1) (ring_mul f x2 z1))
             (ring_pow f
              (ring_sub f (ring_mul f x2 z1) (ring_mul f x2 z1))
             2))
            (ring_mul f z1 z2)) /\
            ring_mul f
            (ring_sub f
             (ring_mul f
              (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
             (ring_sub f
              (ring_mul f
               (ring_pow f
                (ring_sub f (ring_mul f x2 z1) (ring_mul f x2 z1))
               2)
              (ring_mul f x2 z1))
             (ring_sub f
              (ring_sub f
               (ring_mul f
                (ring_pow f
                 (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
                2)
               (ring_mul f z1 z2))
              (ring_mul f
               (ring_sub f (ring_mul f x2 z1) (ring_mul f x2 z1))
              (ring_pow f
               (ring_sub f (ring_mul f x2 z1) (ring_mul f x2 z1))
              2)))
             (ring_mul f (ring_of_num f 2)
             (ring_mul f
              (ring_pow f
               (ring_sub f (ring_mul f x2 z1) (ring_mul f x2 z1))
              2)
             (ring_mul f x2 z1))))))
            (ring_mul f
             (ring_mul f
              (ring_sub f (ring_mul f x2 z1) (ring_mul f x2 z1))
             (ring_pow f
              (ring_sub f (ring_mul f x2 z1) (ring_mul f x2 z1))
             2))
            (ring_mul f y1 z2)))
            (ring_0 f) =
            ring_mul f (ring_1 f)
            (ring_mul f
             (ring_mul f
              (ring_sub f (ring_mul f x2 z1) (ring_mul f x2 z1))
             (ring_pow f
              (ring_sub f (ring_mul f x2 z1) (ring_mul f x2 z1))
             2))
            (ring_mul f z1 z2)) [19]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),3,15,14,13,12,11,10,9,8,7;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) MP_TAC (check ((o) (free_in (parse_term "(=):A->A->bool")) concl))))),3,15,14,13,12,11,10,9,8,7,6,5,18,17,19;
      ~(ring_mul f x1 z2 = ring_mul f x2 z1 /\
        ring_mul f (ring_neg f y1) z2 = ring_mul f y2 z1)
      ==> ~(ring_mul f x1 z2 = ring_mul f x2 z1 /\
            ring_mul f y1 z2 = ring_mul f y2 z1)
      ==> (ring_mul f
           (ring_mul f
            (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
           (ring_pow f
            (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
           2))
           (ring_mul f z1 z2) =
           ring_0 f) =
          ring_mul f
          (ring_pow f
           (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
          3)
          (ring_mul f z1 z2) =
          ring_0 f /\
          ring_mul f
          (ring_mul f
           (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
          (ring_sub f
           (ring_sub f
            (ring_mul f
             (ring_pow f
              (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
             2)
            (ring_mul f z1 z2))
           (ring_mul f
            (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
           (ring_pow f
            (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
           2)))
          (ring_mul f (ring_of_num f 2)
          (ring_mul f
           (ring_pow f
            (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
           2)
          (ring_mul f x1 z2)))))
          (ring_mul f
           (ring_pow f
            (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
           3)
          (ring_mul f z1 z2)) =
          ring_mul f
          (ring_mul f
           (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
          (ring_sub f
           (ring_sub f
            (ring_mul f
             (ring_pow f
              (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
             2)
            (ring_mul f z1 z2))
           (ring_pow f
            (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
           3))
          (ring_mul f (ring_of_num f 2)
          (ring_mul f
           (ring_pow f
            (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
           2)
          (ring_mul f x1 z2)))))
          (ring_mul f
           (ring_mul f
            (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
           (ring_pow f
            (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
           2))
          (ring_mul f z1 z2)) /\
          ring_mul f
          (ring_sub f
           (ring_mul f
            (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
           (ring_sub f
            (ring_mul f
             (ring_pow f
              (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
             2)
            (ring_mul f x1 z2))
           (ring_sub f
            (ring_sub f
             (ring_mul f
              (ring_pow f
               (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
              2)
             (ring_mul f z1 z2))
            (ring_mul f
             (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
            (ring_pow f
             (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
            2)))
           (ring_mul f (ring_of_num f 2)
           (ring_mul f
            (ring_pow f
             (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
            2)
           (ring_mul f x1 z2))))))
          (ring_mul f
           (ring_mul f
            (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
           (ring_pow f
            (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
           2))
          (ring_mul f y1 z2)))
          (ring_mul f
           (ring_pow f
            (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
           3)
          (ring_mul f z1 z2)) =
          ring_mul f
          (ring_sub f
           (ring_mul f
            (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
           (ring_sub f
            (ring_mul f
             (ring_pow f
              (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
             2)
            (ring_mul f x1 z2))
           (ring_sub f
            (ring_sub f
             (ring_mul f
              (ring_pow f
               (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
              2)
             (ring_mul f z1 z2))
            (ring_pow f
             (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
            3))
           (ring_mul f (ring_of_num f 2)
           (ring_mul f
            (ring_pow f
             (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
            2)
           (ring_mul f x1 z2))))))
          (ring_mul f
           (ring_pow f
            (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
           3)
          (ring_mul f y1 z2)))
          (ring_mul f
           (ring_mul f
            (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
           (ring_pow f
            (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
           2))
          (ring_mul f z1 z2)) [20]
      proof
        assume ~(ring_mul f x1 z2 = ring_mul f x2 z1 /\
                 ring_mul f (ring_neg f y1) z2 = ring_mul f y2 z1) [21];
        assume ~(ring_mul f x1 z2 = ring_mul f x2 z1 /\
                 ring_mul f y1 z2 = ring_mul f y2 z1) [22];
        ~(z1 = ring_0 f)
        ==> ~(z2 = ring_0 f)
        ==> ~(ring_mul f x1 z2 = ring_mul f x2 z1 /\
              ring_mul f y1 z2 = ring_mul f y2 z1)
        ==> ~(ring_mul f x1 z2 = ring_mul f x2 z1 /\
              ring_mul f (ring_neg f y1) z2 = ring_mul f y2 z1)
        ==> (ring_mul f
             (ring_mul f
              (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
             (ring_pow f
              (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
             2))
             (ring_mul f z1 z2) =
             ring_0 f) =
            ring_mul f
            (ring_pow f
             (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
            3)
            (ring_mul f z1 z2) =
            ring_0 f /\
            ring_mul f
            (ring_mul f
             (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
            (ring_sub f
             (ring_sub f
              (ring_mul f
               (ring_pow f
                (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
               2)
              (ring_mul f z1 z2))
             (ring_mul f
              (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
             (ring_pow f
              (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
             2)))
            (ring_mul f (ring_of_num f 2)
            (ring_mul f
             (ring_pow f
              (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
             2)
            (ring_mul f x1 z2)))))
            (ring_mul f
             (ring_pow f
              (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
             3)
            (ring_mul f z1 z2)) =
            ring_mul f
            (ring_mul f
             (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
            (ring_sub f
             (ring_sub f
              (ring_mul f
               (ring_pow f
                (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
               2)
              (ring_mul f z1 z2))
             (ring_pow f
              (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
             3))
            (ring_mul f (ring_of_num f 2)
            (ring_mul f
             (ring_pow f
              (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
             2)
            (ring_mul f x1 z2)))))
            (ring_mul f
             (ring_mul f
              (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
             (ring_pow f
              (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
             2))
            (ring_mul f z1 z2)) /\
            ring_mul f
            (ring_sub f
             (ring_mul f
              (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
             (ring_sub f
              (ring_mul f
               (ring_pow f
                (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
               2)
              (ring_mul f x1 z2))
             (ring_sub f
              (ring_sub f
               (ring_mul f
                (ring_pow f
                 (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
                2)
               (ring_mul f z1 z2))
              (ring_mul f
               (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
              (ring_pow f
               (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
              2)))
             (ring_mul f (ring_of_num f 2)
             (ring_mul f
              (ring_pow f
               (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
              2)
             (ring_mul f x1 z2))))))
            (ring_mul f
             (ring_mul f
              (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
             (ring_pow f
              (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
             2))
            (ring_mul f y1 z2)))
            (ring_mul f
             (ring_pow f
              (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
             3)
            (ring_mul f z1 z2)) =
            ring_mul f
            (ring_sub f
             (ring_mul f
              (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
             (ring_sub f
              (ring_mul f
               (ring_pow f
                (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
               2)
              (ring_mul f x1 z2))
             (ring_sub f
              (ring_sub f
               (ring_mul f
                (ring_pow f
                 (ring_sub f (ring_mul f y2 z1) (ring_mul f y1 z2))
                2)
               (ring_mul f z1 z2))
              (ring_pow f
               (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
              3))
             (ring_mul f (ring_of_num f 2)
             (ring_mul f
              (ring_pow f
               (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
              2)
             (ring_mul f x1 z2))))))
            (ring_mul f
             (ring_pow f
              (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
             3)
            (ring_mul f y1 z2)))
            (ring_mul f
             (ring_mul f
              (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
             (ring_pow f
              (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 z2))
             2))
            (ring_mul f z1 z2)) [23]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),3,15,14,13,12,11,10,9,8,7;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) MP_TAC (check ((o) (free_in (parse_term "(=):A->A->bool")) concl))))),3,15,14,13,12,11,10,9,8,7,6,5,22,21,23;
      ~(ring_mul f x1 z2 = ring_mul f x2 z1 /\
        ring_mul f y1 z2 = ring_mul f y2 z1)
      ==> projective_eq f
          (let y1z2 = ring_mul f y1 z2 in
           let x1z2 = ring_mul f x1 z2 in
           let z1z2 = ring_mul f z1 z2 in
           let t0 = ring_mul f y2 z1 in
           let u = ring_sub f t0 y1z2 in
           let uu = ring_pow f u 2 in
           let t1 = ring_mul f x2 z1 in
           let v = ring_sub f t1 x1z2 in
           let vv = ring_pow f v 2 in
           let vvv = ring_mul f v vv in
           let r = ring_mul f vv x1z2 in
           let t2 = ring_mul f (ring_of_num f 2) r in
           let t3 = ring_mul f uu z1z2 in
           let t4 = ring_sub f t3 vvv in
           let a = ring_sub f t4 t2 in
           let x3 = ring_mul f v a in
           let t5 = ring_sub f r a in
           let t6 = ring_mul f vvv y1z2 in
           let t7 = ring_mul f u t5 in
           let y3 = ring_sub f t7 t6 in
           let z3 = ring_mul f vvv z1z2 in x3,y3,z3)
          (if ring_mul f x1 z2 = ring_mul f x2 z1 /\
              ring_mul f y1 z2 = ring_mul f y2 z1
           then let t =
                    ring_add f (ring_mul f a (ring_pow f z1 2))
                    (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                and u = ring_mul f y1 z1 in
                let v = ring_mul f u (ring_mul f x1 y1) in
                let w =
                    ring_sub f (ring_pow f t 2)
                    (ring_mul f (ring_of_num f 8) v) in
                ring_mul f (ring_of_num f 2) (ring_mul f u w),
                ring_sub f
                (ring_mul f t
                (ring_sub f (ring_mul f (ring_of_num f 4) v) w))
                (ring_mul f (ring_of_num f 8)
                (ring_mul f (ring_pow f y1 2) (ring_pow f u 2))),
                ring_mul f (ring_of_num f 8) (ring_pow f u 3)
           else if projective_eq f (projective_neg (f,a,b) (x1,y1,z1))
                   (x2,y2,z2)
                then projective_0 (f,a,b)
                else let u =
                         ring_sub f (ring_mul f y2 z1)
                         (ring_mul f y1 z2)
                     and v =
                         ring_sub f (ring_mul f x2 z1)
                         (ring_mul f x1 z2) in
                     let w =
                         ring_sub f
                         (ring_sub f
                          (ring_mul f (ring_pow f u 2)
                          (ring_mul f z1 z2))
                         (ring_pow f v 3))
                         (ring_mul f (ring_of_num f 2)
                         (ring_mul f (ring_pow f v 2)
                         (ring_mul f x1 z2))) in
                     ring_mul f v w,
                     ring_sub f
                     (ring_mul f u
                     (ring_sub f
                      (ring_mul f (ring_pow f v 2) (ring_mul f x1 z2))
                     w))
                     (ring_mul f (ring_pow f v 3) (ring_mul f y1 z2)),
                     ring_mul f (ring_pow f v 3) (ring_mul f z1 z2)) [24] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT
  (then_ COND_CASES_TAC
     (ASM_REWRITE_TAC
        [projective_add;
        projective_eq;
        projective_neg;
        projective_0;
        LET_DEF;
        LET_END_DEF]))),3,15,14,13,12,11,10,9,8,7,6,5,16,20;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [projective_eq; pr_add_1998_cmo_2; projective_add]),3,15,14,13,12,11,10,9,8,7,6,5,24;
    ~num_divides (ring_char f) 2 /\
    a IN ring_carrier f /\
    b IN ring_carrier f /\
    (x1 IN ring_carrier f /\ y1 IN ring_carrier f /\ z1 IN ring_carrier f) /\
    (x2 IN ring_carrier f /\ y2 IN ring_carrier f /\ z2 IN ring_carrier f) /\
    ~(z1 = ring_0 f) /\
    ~(z2 = ring_0 f) /\
    ~projective_eq f (x1,y1,z1) (x2,y2,z2)
    ==> projective_eq f (pr_add_1998_cmo_2 (f,a,b) (x1,y1,z1) (x2,y2,z2))
    (projective_add (f,a,b) (x1,y1,z1) (x2,y2,z2)) [25]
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
  ~projective_eq f (x1,y1,z1) (x2,y2,z2)
  ==> projective_eq f (pr_add_1998_cmo_2 (f,a,b) (x1,y1,z1) (x2,y2,z2))
      (projective_add (f,a,b) (x1,y1,z1) (x2,y2,z2)) [26]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [projective_point]),26;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Mixed point addition in projective coordinates. Here "mixed" means        *)
(* assuming z2 = 1, which holds if the second point was directly injected    *)
(* from the Weierstrass coordinates via (x,y) |-> (x,y,1). This never uses   *)
(* the value of "a" so there's no special optimized version for special "a". *)
(*                                                                           *)
(* Source Cohen-Miyaji-Ono [1998] "Efficient elliptic curve exponentiation"  *)
(*                                                                           *)
(* Note the correctness is not proved in the case where the points are equal *)
(* or projectively equivalent, nor where the first is the group identity     *)
(* (i.e. the point at infinity, anything with z1 = 0 in projective coords).  *)
(* ------------------------------------------------------------------------- *)

(***
 *** http://hyperelliptic.org/EFD/g1p/auto-code/shortw/projective/addition/madd-1998-cmo.op3
 ***)

let pr_madd_1998_cmo = new_definition
 `pr_madd_1998_cmo (f:A ring,a:A,b:A) (x1,y1,z1) (x2,y2,z2) =
      let t0 = ring_mul f y2 z1 in
      let u = ring_sub f t0 y1 in
      let uu = ring_pow f u 2 in
      let t1 = ring_mul f x2 z1 in
      let v = ring_sub f t1 x1 in
      let vv = ring_pow f v 2 in
      let vvv = ring_mul f v vv in
      let r = ring_mul f vv x1 in
      let t2 = ring_mul f (ring_of_num f 2) r in
      let t3 = ring_mul f uu z1 in
      let t4 = ring_sub f t3 vvv in
      let a = ring_sub f t4 t2 in
      let x3 = ring_mul f v a in
      let t5 = ring_sub f r a in
      let t6 = ring_mul f vvv y1 in
      let t7 = ring_mul f u t5 in
      let y3 = ring_sub f t7 t6 in
      let z3 = ring_mul f vvv z1 in
      (x3,y3,z3)`;;

let PR_MADD_1998_CMO = Miz3_inline.prove
 (`!f a b x1 y1 z1 x2 y2 z2:A.
        field f /\ ~(ring_char f = 2) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        projective_point f (x1,y1,z1) /\ projective_point f (x2,y2,z2) /\
        z2 = ring_1 f /\
        ~(z1 = ring_0 f) /\ ~(projective_eq f (x1,y1,z1) (x2,y2,z2))
        ==> projective_eq f (pr_madd_1998_cmo (f,a,b) (x1,y1,z1) (x2,y2,z2))
                            (projective_add (f,a,b) (x1,y1,z1) (x2,y2,z2))`,
  ("@binding:EC/formulary_projective.ml:267:4:PR_MADD_1998_CMO:0", {miz|!(f :(A)ring) a b x1 y1 z1 x2 y2 z2.
    field (f :(A)ring) /\
    ~(ring_char (f :(A)ring) = 2) /\
    a IN ring_carrier (f :(A)ring) /\
    b IN ring_carrier (f :(A)ring) /\
    projective_point (f :(A)ring) (x1,y1,z1) /\
    projective_point (f :(A)ring) (x2,y2,z2) /\
    z2 = ring_1 (f :(A)ring) /\
    ~(z1 = ring_0 (f :(A)ring)) /\
    ~projective_eq (f :(A)ring) (x1,y1,z1) (x2,y2,z2)
    ==> projective_eq (f :(A)ring)
        (pr_madd_1998_cmo ((f :(A)ring),a,b) (x1,y1,z1) (x2,y2,z2))
        (projective_add ((f :(A)ring),a,b) (x1,y1,z1) (x2,y2,z2)) [1]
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
      ~projective_eq f (x1,y1,z1) (x2,y2,z2)
  ==> projective_eq f (pr_madd_1998_cmo (f,a,b) (x1,y1,z1) (x2,y2,z2))
      (projective_add (f,a,b) (x1,y1,z1) (x2,y2,z2)) [2]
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
    ==> ~projective_eq f (x1,y1,z1) (x2,y2,z2)
    ==> projective_eq f (pr_madd_1998_cmo (f,a,b) (x1,y1,z1) (x2,y2,ring_1 f))
    (projective_add (f,a,b) (x1,y1,z1) (x2,y2,ring_1 f)) [4]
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
      ==> ~projective_eq f (x1,y1,z1) (x2,y2,ring_1 f)
      ==> projective_eq f
          (pr_madd_1998_cmo (f,a,b) (x1,y1,z1) (x2,y2,ring_1 f))
          (projective_add (f,a,b) (x1,y1,z1) (x2,y2,ring_1 f)) [16]
      proof
        assume ~(z1 = ring_0 f) [17];
        assume ring_1 f IN ring_carrier f [18];
        ring_1 f = ring_0 f
        ==> ~(ring_mul f
              (ring_mul f (ring_sub f (ring_mul f x2 z1) x1)
              (ring_pow f (ring_sub f (ring_mul f x2 z1) x1) 2))
              z1 =
              ring_0 f) /\
            ring_mul f
            (ring_mul f (ring_sub f (ring_mul f x2 z1) x1)
            (ring_sub f
             (ring_sub f
              (ring_mul f
               (ring_pow f (ring_sub f (ring_mul f y2 z1) y1) 2)
              z1)
             (ring_mul f (ring_sub f (ring_mul f x2 z1) x1)
             (ring_pow f (ring_sub f (ring_mul f x2 z1) x1) 2)))
            (ring_mul f (ring_of_num f 2)
            (ring_mul f
             (ring_pow f (ring_sub f (ring_mul f x2 z1) x1) 2)
            x1))))
            z1 =
            ring_mul f x1
            (ring_mul f
             (ring_mul f (ring_sub f (ring_mul f x2 z1) x1)
             (ring_pow f (ring_sub f (ring_mul f x2 z1) x1) 2))
            z1) /\
            ring_mul f
            (ring_sub f
             (ring_mul f (ring_sub f (ring_mul f y2 z1) y1)
             (ring_sub f
              (ring_mul f
               (ring_pow f (ring_sub f (ring_mul f x2 z1) x1) 2)
              x1)
             (ring_sub f
              (ring_sub f
               (ring_mul f
                (ring_pow f (ring_sub f (ring_mul f y2 z1) y1) 2)
               z1)
              (ring_mul f (ring_sub f (ring_mul f x2 z1) x1)
              (ring_pow f (ring_sub f (ring_mul f x2 z1) x1) 2)))
             (ring_mul f (ring_of_num f 2)
             (ring_mul f
              (ring_pow f (ring_sub f (ring_mul f x2 z1) x1) 2)
             x1)))))
            (ring_mul f
             (ring_mul f (ring_sub f (ring_mul f x2 z1) x1)
             (ring_pow f (ring_sub f (ring_mul f x2 z1) x1) 2))
            y1))
            z1 =
            ring_mul f y1
            (ring_mul f
             (ring_mul f (ring_sub f (ring_mul f x2 z1) x1)
             (ring_pow f (ring_sub f (ring_mul f x2 z1) x1) 2))
            z1) [19]
        proof
          assume ring_1 f = ring_0 f [20];
          ~(z1 = ring_0 f)
          ==> ring_1 f = ring_0 f
          ==> ~(ring_mul f
                (ring_mul f (ring_sub f (ring_mul f x2 z1) x1)
                (ring_pow f (ring_sub f (ring_mul f x2 z1) x1) 2))
                z1 =
                ring_0 f) /\
              ring_mul f
              (ring_mul f (ring_sub f (ring_mul f x2 z1) x1)
              (ring_sub f
               (ring_sub f
                (ring_mul f
                 (ring_pow f (ring_sub f (ring_mul f y2 z1) y1) 2)
                z1)
               (ring_mul f (ring_sub f (ring_mul f x2 z1) x1)
               (ring_pow f (ring_sub f (ring_mul f x2 z1) x1) 2)))
              (ring_mul f (ring_of_num f 2)
              (ring_mul f
               (ring_pow f (ring_sub f (ring_mul f x2 z1) x1) 2)
              x1))))
              z1 =
              ring_mul f x1
              (ring_mul f
               (ring_mul f (ring_sub f (ring_mul f x2 z1) x1)
               (ring_pow f (ring_sub f (ring_mul f x2 z1) x1) 2))
              z1) /\
              ring_mul f
              (ring_sub f
               (ring_mul f (ring_sub f (ring_mul f y2 z1) y1)
               (ring_sub f
                (ring_mul f
                 (ring_pow f (ring_sub f (ring_mul f x2 z1) x1) 2)
                x1)
               (ring_sub f
                (ring_sub f
                 (ring_mul f
                  (ring_pow f (ring_sub f (ring_mul f y2 z1) y1) 2)
                 z1)
                (ring_mul f (ring_sub f (ring_mul f x2 z1) x1)
                (ring_pow f (ring_sub f (ring_mul f x2 z1) x1) 2)))
               (ring_mul f (ring_of_num f 2)
               (ring_mul f
                (ring_pow f (ring_sub f (ring_mul f x2 z1) x1) 2)
               x1)))))
              (ring_mul f
               (ring_mul f (ring_sub f (ring_mul f x2 z1) x1)
               (ring_pow f (ring_sub f (ring_mul f x2 z1) x1) 2))
              y1))
              z1 =
              ring_mul f y1
              (ring_mul f
               (ring_mul f (ring_sub f (ring_mul f x2 z1) x1)
               (ring_pow f (ring_sub f (ring_mul f x2 z1) x1) 2))
              z1) [21]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),3,15,14,13,12,11,10,9,8,18;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) MP_TAC (check ((o) (free_in (parse_term "(=):A->A->bool")) concl))))),3,15,14,13,12,11,10,9,8,18,17,20,21;
        ring_mul f x1 (ring_1 f) = ring_mul f x2 z1 /\
        ring_mul f (ring_neg f y1) (ring_1 f) = ring_mul f y2 z1
        ==> ~(ring_mul f x1 (ring_1 f) = ring_mul f x2 z1 /\
              ring_mul f y1 (ring_1 f) = ring_mul f y2 z1)
        ==> ~(ring_1 f = ring_0 f)
        ==> ring_mul f
            (ring_mul f (ring_sub f (ring_mul f x2 z1) x1)
            (ring_pow f (ring_sub f (ring_mul f x2 z1) x1) 2))
            z1 =
            ring_0 f /\
            ring_mul f
            (ring_mul f (ring_sub f (ring_mul f x2 z1) x1)
            (ring_sub f
             (ring_sub f
              (ring_mul f
               (ring_pow f (ring_sub f (ring_mul f y2 z1) y1) 2)
              z1)
             (ring_mul f (ring_sub f (ring_mul f x2 z1) x1)
             (ring_pow f (ring_sub f (ring_mul f x2 z1) x1) 2)))
            (ring_mul f (ring_of_num f 2)
            (ring_mul f
             (ring_pow f (ring_sub f (ring_mul f x2 z1) x1) 2)
            x1))))
            (ring_0 f) =
            ring_mul f (ring_0 f)
            (ring_mul f
             (ring_mul f (ring_sub f (ring_mul f x2 z1) x1)
             (ring_pow f (ring_sub f (ring_mul f x2 z1) x1) 2))
            z1) /\
            ring_mul f
            (ring_sub f
             (ring_mul f (ring_sub f (ring_mul f y2 z1) y1)
             (ring_sub f
              (ring_mul f
               (ring_pow f (ring_sub f (ring_mul f x2 z1) x1) 2)
              x1)
             (ring_sub f
              (ring_sub f
               (ring_mul f
                (ring_pow f (ring_sub f (ring_mul f y2 z1) y1) 2)
               z1)
              (ring_mul f (ring_sub f (ring_mul f x2 z1) x1)
              (ring_pow f (ring_sub f (ring_mul f x2 z1) x1) 2)))
             (ring_mul f (ring_of_num f 2)
             (ring_mul f
              (ring_pow f (ring_sub f (ring_mul f x2 z1) x1) 2)
             x1)))))
            (ring_mul f
             (ring_mul f (ring_sub f (ring_mul f x2 z1) x1)
             (ring_pow f (ring_sub f (ring_mul f x2 z1) x1) 2))
            y1))
            (ring_0 f) =
            ring_mul f (ring_1 f)
            (ring_mul f
             (ring_mul f (ring_sub f (ring_mul f x2 z1) x1)
             (ring_pow f (ring_sub f (ring_mul f x2 z1) x1) 2))
            z1) [22]
        proof
          assume ring_mul f x1 (ring_1 f) = ring_mul f x2 z1 /\
                 ring_mul f (ring_neg f y1) (ring_1 f) =
                 ring_mul f y2 z1 [23];
          assume ~(ring_mul f x1 (ring_1 f) = ring_mul f x2 z1 /\
                   ring_mul f y1 (ring_1 f) = ring_mul f y2 z1) [24];
          assume ~(ring_1 f = ring_0 f) [25];
          ~(z1 = ring_0 f)
          ==> ~(ring_1 f = ring_0 f)
          ==> ~(ring_mul f x1 (ring_1 f) = ring_mul f x2 z1 /\
                ring_mul f y1 (ring_1 f) = ring_mul f y2 z1)
          ==> ring_mul f x1 (ring_1 f) = ring_mul f x2 z1 /\
              ring_mul f (ring_neg f y1) (ring_1 f) = ring_mul f y2 z1
          ==> ring_mul f
              (ring_mul f (ring_sub f (ring_mul f x2 z1) x1)
              (ring_pow f (ring_sub f (ring_mul f x2 z1) x1) 2))
              z1 =
              ring_0 f /\
              ring_mul f
              (ring_mul f (ring_sub f (ring_mul f x2 z1) x1)
              (ring_sub f
               (ring_sub f
                (ring_mul f
                 (ring_pow f (ring_sub f (ring_mul f y2 z1) y1) 2)
                z1)
               (ring_mul f (ring_sub f (ring_mul f x2 z1) x1)
               (ring_pow f (ring_sub f (ring_mul f x2 z1) x1) 2)))
              (ring_mul f (ring_of_num f 2)
              (ring_mul f
               (ring_pow f (ring_sub f (ring_mul f x2 z1) x1) 2)
              x1))))
              (ring_0 f) =
              ring_mul f (ring_0 f)
              (ring_mul f
               (ring_mul f (ring_sub f (ring_mul f x2 z1) x1)
               (ring_pow f (ring_sub f (ring_mul f x2 z1) x1) 2))
              z1) /\
              ring_mul f
              (ring_sub f
               (ring_mul f (ring_sub f (ring_mul f y2 z1) y1)
               (ring_sub f
                (ring_mul f
                 (ring_pow f (ring_sub f (ring_mul f x2 z1) x1) 2)
                x1)
               (ring_sub f
                (ring_sub f
                 (ring_mul f
                  (ring_pow f (ring_sub f (ring_mul f y2 z1) y1) 2)
                 z1)
                (ring_mul f (ring_sub f (ring_mul f x2 z1) x1)
                (ring_pow f (ring_sub f (ring_mul f x2 z1) x1) 2)))
               (ring_mul f (ring_of_num f 2)
               (ring_mul f
                (ring_pow f (ring_sub f (ring_mul f x2 z1) x1) 2)
               x1)))))
              (ring_mul f
               (ring_mul f (ring_sub f (ring_mul f x2 z1) x1)
               (ring_pow f (ring_sub f (ring_mul f x2 z1) x1) 2))
              y1))
              (ring_0 f) =
              ring_mul f (ring_1 f)
              (ring_mul f
               (ring_mul f (ring_sub f (ring_mul f x2 z1) x1)
               (ring_pow f (ring_sub f (ring_mul f x2 z1) x1) 2))
              z1) [26]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),3,15,14,13,12,11,10,9,8,18;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) MP_TAC (check ((o) (free_in (parse_term "(=):A->A->bool")) concl))))),3,15,14,13,12,11,10,9,8,18,17,25,24,23,26;
        ~(ring_mul f x1 (ring_1 f) = ring_mul f x2 z1 /\
          ring_mul f (ring_neg f y1) (ring_1 f) = ring_mul f y2 z1)
        ==> ~(ring_mul f x1 (ring_1 f) = ring_mul f x2 z1 /\
              ring_mul f y1 (ring_1 f) = ring_mul f y2 z1)
        ==> ~(ring_1 f = ring_0 f)
        ==> (ring_mul f
             (ring_mul f (ring_sub f (ring_mul f x2 z1) x1)
             (ring_pow f (ring_sub f (ring_mul f x2 z1) x1) 2))
             z1 =
             ring_0 f) =
            ring_mul f
            (ring_pow f
             (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 (ring_1 f)))
            3)
            (ring_mul f z1 (ring_1 f)) =
            ring_0 f /\
            ring_mul f
            (ring_mul f (ring_sub f (ring_mul f x2 z1) x1)
            (ring_sub f
             (ring_sub f
              (ring_mul f
               (ring_pow f (ring_sub f (ring_mul f y2 z1) y1) 2)
              z1)
             (ring_mul f (ring_sub f (ring_mul f x2 z1) x1)
             (ring_pow f (ring_sub f (ring_mul f x2 z1) x1) 2)))
            (ring_mul f (ring_of_num f 2)
            (ring_mul f
             (ring_pow f (ring_sub f (ring_mul f x2 z1) x1) 2)
            x1))))
            (ring_mul f
             (ring_pow f
              (ring_sub f (ring_mul f x2 z1)
              (ring_mul f x1 (ring_1 f)))
             3)
            (ring_mul f z1 (ring_1 f))) =
            ring_mul f
            (ring_mul f
             (ring_sub f (ring_mul f x2 z1) (ring_mul f x1 (ring_1 f)))
            (ring_sub f
             (ring_sub f
              (ring_mul f
               (ring_pow f
                (ring_sub f (ring_mul f y2 z1)
                (ring_mul f y1 (ring_1 f)))
               2)
              (ring_mul f z1 (ring_1 f)))
             (ring_pow f
              (ring_sub f (ring_mul f x2 z1)
              (ring_mul f x1 (ring_1 f)))
             3))
            (ring_mul f (ring_of_num f 2)
            (ring_mul f
             (ring_pow f
              (ring_sub f (ring_mul f x2 z1)
              (ring_mul f x1 (ring_1 f)))
             2)
            (ring_mul f x1 (ring_1 f))))))
            (ring_mul f
             (ring_mul f (ring_sub f (ring_mul f x2 z1) x1)
             (ring_pow f (ring_sub f (ring_mul f x2 z1) x1) 2))
            z1) /\
            ring_mul f
            (ring_sub f
             (ring_mul f (ring_sub f (ring_mul f y2 z1) y1)
             (ring_sub f
              (ring_mul f
               (ring_pow f (ring_sub f (ring_mul f x2 z1) x1) 2)
              x1)
             (ring_sub f
              (ring_sub f
               (ring_mul f
                (ring_pow f (ring_sub f (ring_mul f y2 z1) y1) 2)
               z1)
              (ring_mul f (ring_sub f (ring_mul f x2 z1) x1)
              (ring_pow f (ring_sub f (ring_mul f x2 z1) x1) 2)))
             (ring_mul f (ring_of_num f 2)
             (ring_mul f
              (ring_pow f (ring_sub f (ring_mul f x2 z1) x1) 2)
             x1)))))
            (ring_mul f
             (ring_mul f (ring_sub f (ring_mul f x2 z1) x1)
             (ring_pow f (ring_sub f (ring_mul f x2 z1) x1) 2))
            y1))
            (ring_mul f
             (ring_pow f
              (ring_sub f (ring_mul f x2 z1)
              (ring_mul f x1 (ring_1 f)))
             3)
            (ring_mul f z1 (ring_1 f))) =
            ring_mul f
            (ring_sub f
             (ring_mul f
              (ring_sub f (ring_mul f y2 z1)
              (ring_mul f y1 (ring_1 f)))
             (ring_sub f
              (ring_mul f
               (ring_pow f
                (ring_sub f (ring_mul f x2 z1)
                (ring_mul f x1 (ring_1 f)))
               2)
              (ring_mul f x1 (ring_1 f)))
             (ring_sub f
              (ring_sub f
               (ring_mul f
                (ring_pow f
                 (ring_sub f (ring_mul f y2 z1)
                 (ring_mul f y1 (ring_1 f)))
                2)
               (ring_mul f z1 (ring_1 f)))
              (ring_pow f
               (ring_sub f (ring_mul f x2 z1)
               (ring_mul f x1 (ring_1 f)))
              3))
             (ring_mul f (ring_of_num f 2)
             (ring_mul f
              (ring_pow f
               (ring_sub f (ring_mul f x2 z1)
               (ring_mul f x1 (ring_1 f)))
              2)
             (ring_mul f x1 (ring_1 f)))))))
            (ring_mul f
             (ring_pow f
              (ring_sub f (ring_mul f x2 z1)
              (ring_mul f x1 (ring_1 f)))
             3)
            (ring_mul f y1 (ring_1 f))))
            (ring_mul f
             (ring_mul f (ring_sub f (ring_mul f x2 z1) x1)
             (ring_pow f (ring_sub f (ring_mul f x2 z1) x1) 2))
            z1) [27]
        proof
          assume ~(ring_mul f x1 (ring_1 f) = ring_mul f x2 z1 /\
                   ring_mul f (ring_neg f y1) (ring_1 f) =
                   ring_mul f y2 z1) [28];
          assume ~(ring_mul f x1 (ring_1 f) = ring_mul f x2 z1 /\
                   ring_mul f y1 (ring_1 f) = ring_mul f y2 z1) [29];
          assume ~(ring_1 f = ring_0 f) [30];
          ~(z1 = ring_0 f)
          ==> ~(ring_1 f = ring_0 f)
          ==> ~(ring_mul f x1 (ring_1 f) = ring_mul f x2 z1 /\
                ring_mul f y1 (ring_1 f) = ring_mul f y2 z1)
          ==> ~(ring_mul f x1 (ring_1 f) = ring_mul f x2 z1 /\
                ring_mul f (ring_neg f y1) (ring_1 f) =
                ring_mul f y2 z1)
          ==> (ring_mul f
               (ring_mul f (ring_sub f (ring_mul f x2 z1) x1)
               (ring_pow f (ring_sub f (ring_mul f x2 z1) x1) 2))
               z1 =
               ring_0 f) =
              ring_mul f
              (ring_pow f
               (ring_sub f (ring_mul f x2 z1)
               (ring_mul f x1 (ring_1 f)))
              3)
              (ring_mul f z1 (ring_1 f)) =
              ring_0 f /\
              ring_mul f
              (ring_mul f (ring_sub f (ring_mul f x2 z1) x1)
              (ring_sub f
               (ring_sub f
                (ring_mul f
                 (ring_pow f (ring_sub f (ring_mul f y2 z1) y1) 2)
                z1)
               (ring_mul f (ring_sub f (ring_mul f x2 z1) x1)
               (ring_pow f (ring_sub f (ring_mul f x2 z1) x1) 2)))
              (ring_mul f (ring_of_num f 2)
              (ring_mul f
               (ring_pow f (ring_sub f (ring_mul f x2 z1) x1) 2)
              x1))))
              (ring_mul f
               (ring_pow f
                (ring_sub f (ring_mul f x2 z1)
                (ring_mul f x1 (ring_1 f)))
               3)
              (ring_mul f z1 (ring_1 f))) =
              ring_mul f
              (ring_mul f
               (ring_sub f (ring_mul f x2 z1)
               (ring_mul f x1 (ring_1 f)))
              (ring_sub f
               (ring_sub f
                (ring_mul f
                 (ring_pow f
                  (ring_sub f (ring_mul f y2 z1)
                  (ring_mul f y1 (ring_1 f)))
                 2)
                (ring_mul f z1 (ring_1 f)))
               (ring_pow f
                (ring_sub f (ring_mul f x2 z1)
                (ring_mul f x1 (ring_1 f)))
               3))
              (ring_mul f (ring_of_num f 2)
              (ring_mul f
               (ring_pow f
                (ring_sub f (ring_mul f x2 z1)
                (ring_mul f x1 (ring_1 f)))
               2)
              (ring_mul f x1 (ring_1 f))))))
              (ring_mul f
               (ring_mul f (ring_sub f (ring_mul f x2 z1) x1)
               (ring_pow f (ring_sub f (ring_mul f x2 z1) x1) 2))
              z1) /\
              ring_mul f
              (ring_sub f
               (ring_mul f (ring_sub f (ring_mul f y2 z1) y1)
               (ring_sub f
                (ring_mul f
                 (ring_pow f (ring_sub f (ring_mul f x2 z1) x1) 2)
                x1)
               (ring_sub f
                (ring_sub f
                 (ring_mul f
                  (ring_pow f (ring_sub f (ring_mul f y2 z1) y1) 2)
                 z1)
                (ring_mul f (ring_sub f (ring_mul f x2 z1) x1)
                (ring_pow f (ring_sub f (ring_mul f x2 z1) x1) 2)))
               (ring_mul f (ring_of_num f 2)
               (ring_mul f
                (ring_pow f (ring_sub f (ring_mul f x2 z1) x1) 2)
               x1)))))
              (ring_mul f
               (ring_mul f (ring_sub f (ring_mul f x2 z1) x1)
               (ring_pow f (ring_sub f (ring_mul f x2 z1) x1) 2))
              y1))
              (ring_mul f
               (ring_pow f
                (ring_sub f (ring_mul f x2 z1)
                (ring_mul f x1 (ring_1 f)))
               3)
              (ring_mul f z1 (ring_1 f))) =
              ring_mul f
              (ring_sub f
               (ring_mul f
                (ring_sub f (ring_mul f y2 z1)
                (ring_mul f y1 (ring_1 f)))
               (ring_sub f
                (ring_mul f
                 (ring_pow f
                  (ring_sub f (ring_mul f x2 z1)
                  (ring_mul f x1 (ring_1 f)))
                 2)
                (ring_mul f x1 (ring_1 f)))
               (ring_sub f
                (ring_sub f
                 (ring_mul f
                  (ring_pow f
                   (ring_sub f (ring_mul f y2 z1)
                   (ring_mul f y1 (ring_1 f)))
                  2)
                 (ring_mul f z1 (ring_1 f)))
                (ring_pow f
                 (ring_sub f (ring_mul f x2 z1)
                 (ring_mul f x1 (ring_1 f)))
                3))
               (ring_mul f (ring_of_num f 2)
               (ring_mul f
                (ring_pow f
                 (ring_sub f (ring_mul f x2 z1)
                 (ring_mul f x1 (ring_1 f)))
                2)
               (ring_mul f x1 (ring_1 f)))))))
              (ring_mul f
               (ring_pow f
                (ring_sub f (ring_mul f x2 z1)
                (ring_mul f x1 (ring_1 f)))
               3)
              (ring_mul f y1 (ring_1 f))))
              (ring_mul f
               (ring_mul f (ring_sub f (ring_mul f x2 z1) x1)
               (ring_pow f (ring_sub f (ring_mul f x2 z1) x1) 2))
              z1) [31]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIELD_TAC),3,15,14,13,12,11,10,9,8,18;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) MP_TAC (check ((o) (free_in (parse_term "(=):A->A->bool")) concl))))),3,15,14,13,12,11,10,9,8,18,17,30,29,28,31;
        ~(~(ring_1 f = ring_0 f) /\
          ring_mul f x1 (ring_1 f) = ring_mul f x2 z1 /\
          ring_mul f y1 (ring_1 f) = ring_mul f y2 z1)
        ==> projective_eq f
            (let t0 = ring_mul f y2 z1 in
             let u = ring_sub f t0 y1 in
             let uu = ring_pow f u 2 in
             let t1 = ring_mul f x2 z1 in
             let v = ring_sub f t1 x1 in
             let vv = ring_pow f v 2 in
             let vvv = ring_mul f v vv in
             let r = ring_mul f vv x1 in
             let t2 = ring_mul f (ring_of_num f 2) r in
             let t3 = ring_mul f uu z1 in
             let t4 = ring_sub f t3 vvv in
             let a = ring_sub f t4 t2 in
             let x3 = ring_mul f v a in
             let t5 = ring_sub f r a in
             let t6 = ring_mul f vvv y1 in
             let t7 = ring_mul f u t5 in
             let y3 = ring_sub f t7 t6 in
             let z3 = ring_mul f vvv z1 in x3,y3,z3)
            (if ring_1 f = ring_0 f
             then x1,y1,z1
             else if ~(ring_1 f = ring_0 f) /\
                     ring_mul f x1 (ring_1 f) = ring_mul f x2 z1 /\
                     ring_mul f y1 (ring_1 f) = ring_mul f y2 z1
                  then let t =
                           ring_add f (ring_mul f a (ring_pow f z1 2))
                           (ring_mul f (ring_of_num f 3)
                           (ring_pow f x1 2))
                       and u = ring_mul f y1 z1 in
                       let v = ring_mul f u (ring_mul f x1 y1) in
                       let w =
                           ring_sub f (ring_pow f t 2)
                           (ring_mul f (ring_of_num f 8) v) in
                       ring_mul f (ring_of_num f 2) (ring_mul f u w),
                       ring_sub f
                       (ring_mul f t
                       (ring_sub f (ring_mul f (ring_of_num f 4) v) w))
                       (ring_mul f (ring_of_num f 8)
                       (ring_mul f (ring_pow f y1 2) (ring_pow f u 2))),
                       ring_mul f (ring_of_num f 8) (ring_pow f u 3)
                  else if projective_eq f
                          (projective_neg (f,a,b) (x1,y1,z1))
                          (x2,y2,ring_1 f)
                       then projective_0 (f,a,b)
                       else let u =
                                ring_sub f (ring_mul f y2 z1)
                                (ring_mul f y1 (ring_1 f))
                            and v =
                                ring_sub f (ring_mul f x2 z1)
                                (ring_mul f x1 (ring_1 f)) in
                            let w =
                                ring_sub f
                                (ring_sub f
                                 (ring_mul f (ring_pow f u 2)
                                 (ring_mul f z1 (ring_1 f)))
                                (ring_pow f v 3))
                                (ring_mul f (ring_of_num f 2)
                                (ring_mul f (ring_pow f v 2)
                                (ring_mul f x1 (ring_1 f)))) in
                            ring_mul f v w,
                            ring_sub f
                            (ring_mul f u
                            (ring_sub f
                             (ring_mul f (ring_pow f v 2)
                             (ring_mul f x1 (ring_1 f)))
                            w))
                            (ring_mul f (ring_pow f v 3)
                            (ring_mul f y1 (ring_1 f))),
                            ring_mul f (ring_pow f v 3)
                            (ring_mul f z1 (ring_1 f))) [32] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT
  (then_ COND_CASES_TAC
     (ASM_REWRITE_TAC
        [projective_add;
        projective_eq;
        projective_neg;
        projective_0;
        LET_DEF;
        LET_END_DEF]))),3,15,14,13,12,11,10,9,8,18,17,19,22,27;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [projective_eq; pr_madd_1998_cmo; projective_add]),3,15,14,13,12,11,10,9,8,18,17,32;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM SUBST_ALL_TAC)),3,15,14,13,12,11,10,9,8,7,6,5,16;
    ~num_divides (ring_char f) 2 /\
    a IN ring_carrier f /\
    b IN ring_carrier f /\
    (x1 IN ring_carrier f /\ y1 IN ring_carrier f /\ z1 IN ring_carrier f) /\
    (x2 IN ring_carrier f /\ y2 IN ring_carrier f /\ z2 IN ring_carrier f) /\
    z2 = ring_1 f /\
    ~(z1 = ring_0 f) /\
    ~projective_eq f (x1,y1,z1) (x2,y2,z2)
    ==> projective_eq f (pr_madd_1998_cmo (f,a,b) (x1,y1,z1) (x2,y2,ring_1 f))
    (projective_add (f,a,b) (x1,y1,z1) (x2,y2,ring_1 f)) [33]
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT (DISCH_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC))),3,4;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [GSYM RING_CHAR_DIVIDES_PRIME; PRIME_2]),3,33;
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
  ~projective_eq f (x1,y1,z1) (x2,y2,z2)
  ==> projective_eq f (pr_madd_1998_cmo (f,a,b) (x1,y1,z1) (x2,y2,z2))
      (projective_add (f,a,b) (x1,y1,z1) (x2,y2,z2)) [34]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [projective_point]),34;
|miz}));;

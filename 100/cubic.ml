(* ========================================================================= *)
(* Cubic formula.                                                            *)
(* ========================================================================= *)

needs "Complex/complex_transc.ml";;

prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Define cube roots (it doesn't matter which one we choose here)            *)
(* ------------------------------------------------------------------------- *)

let ccbrt = new_definition
 `ccbrt(z) = if z = Cx(&0) then Cx(&0) else cexp(clog(z) / Cx(&3))`;;

let CCBRT = Miz3_inline.prove
 (`!z. ccbrt(z) pow 3 = z`,
  ("@binding:100/cubic.ml:16:4:CCBRT:0", {miz|forall z. ccbrt z pow 3 = z
proof
  let z be complex;
  (if z = Cx (&0) then Cx (&0) else cexp (clog z / Cx (&3))) pow 3 = z [sufficient]
  proof
    cases;
    suppose z = Cx (&0) [case_hyp];
      Cx (&0) pow 3 = z [reduced] by (ASM_REWRITE_TAC [] THEN CONV_TAC COMPLEX_RING), case_hyp;
    qed by REWRITE_TAC, case_hyp, reduced;
    suppose ~(z = Cx (&0)) [case_hyp2];
      cexp (clog z / Cx (&3) + clog z / Cx (&3) + clog z / Cx (&3)) = z [sufficient2] by (REWRITE_TAC
        [COMPLEX_FIELD `z / Cx(&3) + z / Cx(&3) + z / Cx(&3) = z`] THEN ASM_SIMP_TAC [CEXP_CLOG]), case_hyp2;
      cexp (clog z / Cx (&3)) pow 3 = z [reduced2] by REWRITE_TAC
        [COMPLEX_FIELD `z pow 3 = z * z * z:complex`; GSYM CEXP_ADD], sufficient2;
    qed by REWRITE_TAC, case_hyp2, reduced2;
  end;
qed by REWRITE_TAC [ccbrt], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The reduction to a simpler form.                                          *)
(* ------------------------------------------------------------------------- *)

let CUBIC_REDUCTION = COMPLEX_FIELD
  `~(a = Cx(&0)) /\
   x = y - b / (Cx(&3) * a) /\
   p = (Cx(&3) * a * c - b pow 2) / (Cx(&9) * a pow 2) /\
   q = (Cx(&9) * a * b * c - Cx(&2) * b pow 3 - Cx(&27) * a pow 2 * d) /
       (Cx(&54) * a pow 3)
   ==> (a * x pow 3 + b * x pow 2 + c * x + d = Cx(&0) <=>
        y pow 3 + Cx(&3) * p * y - Cx(&2) * q = Cx(&0))`;;

(* ------------------------------------------------------------------------- *)
(* The solutions of the special form.                                        *)
(* ------------------------------------------------------------------------- *)

let CUBIC_BASIC = COMPLEX_FIELD
 `!i t s.
    s pow 2 = q pow 2 + p pow 3 /\
    (s1 pow 3 = if p = Cx(&0) then Cx(&2) * q else q + s) /\
    s2 = --s1 * (Cx(&1) + i * t) / Cx(&2) /\
    s3 = --s1 * (Cx(&1) - i * t) / Cx(&2) /\
    i pow 2 + Cx(&1) = Cx(&0) /\
    t pow 2 = Cx(&3)
    ==> if p = Cx(&0) then
          (y pow 3 + Cx(&3) * p * y - Cx(&2) * q = Cx(&0) <=>
           y = s1 \/ y = s2 \/ y = s3)
        else
          ~(s1 = Cx(&0)) /\
          (y pow 3 + Cx(&3) * p * y - Cx(&2) * q = Cx(&0) <=>
               (y = s1 - p / s1 \/ y = s2 - p / s2 \/ y = s3 - p / s3))`;;

(* ------------------------------------------------------------------------- *)
(* Explicit formula for the roots (doesn't matter which square/cube roots).  *)
(* ------------------------------------------------------------------------- *)

let CUBIC = Miz3_inline.prove
 (`~(a = Cx(&0))
   ==> let p = (Cx(&3) * a * c - b pow 2) / (Cx(&9) * a pow 2)
       and q = (Cx(&9) * a * b * c - Cx(&2) * b pow 3 - Cx(&27) * a pow 2 * d) /
               (Cx(&54) * a pow 3) in
       let s = csqrt(q pow 2 + p pow 3) in
       let s1 = if p = Cx(&0) then ccbrt(Cx(&2) * q) else ccbrt(q + s) in
       let s2 = --s1 * (Cx(&1) + ii * csqrt(Cx(&3))) / Cx(&2)
       and s3 = --s1 * (Cx(&1) - ii * csqrt(Cx(&3))) / Cx(&2) in
       if p = Cx(&0) then
         a * x pow 3 + b * x pow 2 + c * x + d = Cx(&0) <=>
            x = s1 - b / (Cx(&3) * a) \/
            x = s2 - b / (Cx(&3) * a) \/
            x = s3 - b / (Cx(&3) * a)
       else
         ~(s1 = Cx(&0)) /\
         (a * x pow 3 + b * x pow 2 + c * x + d = Cx(&0) <=>
             x = s1 - p / s1 - b / (Cx(&3) * a) \/
             x = s2 - p / s2 - b / (Cx(&3) * a) \/
             x = s3 - p / s3 - b / (Cx(&3) * a))`,
  ("@binding:100/cubic.ml:61:4:CUBIC:0", {miz|parameter x c b d a be complex;
~(a = Cx (&0))
==> (let p = (Cx (&3) * a * c - b pow 2) / (Cx (&9) * a pow 2)
     and q =
         (Cx (&9) * a * b * c -
          Cx (&2) * b pow 3 -
          Cx (&27) * a pow 2 * d) /
         (Cx (&54) * a pow 3) in
     let s = csqrt (q pow 2 + p pow 3) in
     let s1 =
         (if p = Cx (&0) then ccbrt (Cx (&2) * q) else ccbrt (q + s)) in
     let s2 = --s1 * (Cx (&1) + ii * csqrt (Cx (&3))) / Cx (&2)
     and s3 = --s1 * (Cx (&1) - ii * csqrt (Cx (&3))) / Cx (&2) in
     if p = Cx (&0)
     then a * x pow 3 + b * x pow 2 + c * x + d = Cx (&0) <=>
          x = s1 - b / (Cx (&3) * a) \/
          x = s2 - b / (Cx (&3) * a) \/
          x = s3 - b / (Cx (&3) * a)
     else ~(s1 = Cx (&0)) /\
          (a * x pow 3 + b * x pow 2 + c * x + d = Cx (&0) <=>
           x = s1 - p / s1 - b / (Cx (&3) * a) \/
           x = s2 - p / s2 - b / (Cx (&3) * a) \/
           x = s3 - p / s3 - b / (Cx (&3) * a)))
proof
  assume ~(a = Cx (&0)) [hyp];
  now [sufficient]
    let s q s1 s2 p s3 be complex;
    assume (Cx (&3) * a * c - b pow 2) / (Cx (&9) * a pow 2) = p [hyp2];
    assume (Cx (&9) * a * b * c - Cx (&2) * b pow 3 - Cx (&27) * a pow 2 * d) /
    (Cx (&54) * a pow 3) =
    q [hyp3];
    assume csqrt (q pow 2 + p pow 3) = s [hyp4];
    assume (if p = Cx (&0) then ccbrt (Cx (&2) * q) else ccbrt (q + s)) = s1 [hyp5];
    assume --s1 * (Cx (&1) + ii * csqrt (Cx (&3))) / Cx (&2) = s2 [hyp6];
    assume --s1 * (Cx (&1) - ii * csqrt (Cx (&3))) / Cx (&2) = s3 [hyp7];
    thus if p = Cx (&0)
     then a * x pow 3 + b * x pow 2 + c * x + d = Cx (&0) <=>
         x = s1 - b / (Cx (&3) * a) \/
         x = s2 - b / (Cx (&3) * a) \/
         x = s3 - b / (Cx (&3) * a)
     else ~(s1 = Cx (&0)) /\
         (a * x pow 3 + b * x pow 2 + c * x + d = Cx (&0) <=>
          x = s1 - p / s1 - b / (Cx (&3) * a) \/
          x = s2 - p / s2 - b / (Cx (&3) * a) \/
          x = s3 - p / s3 - b / (Cx (&3) * a))
    proof
      set y = x + b / (Cx (&3) * a) [definition];
      x + b / (Cx (&3) * a) = y [fold] by SYM, definition;
      a * x pow 3 + b * x pow 2 + c * x + d = Cx (&0) <=>
      y pow 3 + Cx (&3) * p * y - Cx (&2) * q = Cx (&0) [first]
      proof
        x = y - b / (Cx (&3) * a) [sufficient3] by (EXPAND_TAC "y" THEN CONV_TAC COMPLEX_RING), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold;
        ~(a = Cx (&0)) /\
        x = y - b / (Cx (&3) * a) /\
        p = (Cx (&3) * a * c - b pow 2) / (Cx (&9) * a pow 2) /\
        q =
        (Cx (&9) * a * b * c - Cx (&2) * b pow 3 - Cx (&27) * a pow 2 * d) /
        (Cx (&54) * a pow 3) [sufficient2] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, sufficient3;
      qed by MATCH_MP_TAC CUBIC_REDUCTION, sufficient2;
      if p = Cx (&0)
       then y pow 3 + Cx (&3) * p * y - Cx (&2) * q = Cx (&0) <=>
           x = s1 - b / (Cx (&3) * a) \/
           x = s2 - b / (Cx (&3) * a) \/
           x = s3 - b / (Cx (&3) * a)
       else ~(s1 = Cx (&0)) /\
           (y pow 3 + Cx (&3) * p * y - Cx (&2) * q = Cx (&0) <=>
            x = s1 - p / s1 - b / (Cx (&3) * a) \/
            x = s2 - p / s2 - b / (Cx (&3) * a) \/
            x = s3 - p / s3 - b / (Cx (&3) * a)) [second]
      proof
        s pow 2 = q pow 2 + p pow 3 [branch] by ASM_MESON_TAC [CSQRT], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold;
        s1 pow 3 = (if p = Cx (&0) then Cx (&2) * q else q + s) [branch2] by ASM_MESON_TAC [CCBRT], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold;
        ii pow 2 + Cx (&1) = Cx (&0) [branch3] by (MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold;
        csqrt (Cx (&3)) pow 2 = Cx (&3) [branch4] by ASM_MESON_TAC [CSQRT], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold;
        s pow 2 = q pow 2 + p pow 3 /\
        s1 pow 3 = (if p = Cx (&0) then Cx (&2) * q else q + s) /\
        ii pow 2 + Cx (&1) = Cx (&0) /\
        csqrt (Cx (&3)) pow 2 = Cx (&3) [sufficient8] by REPEAT CONJ_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, branch, branch2, branch3, branch4;
        csqrt (q pow 2 + p pow 3) pow 2 = q pow 2 + p pow 3 /\
        s1 pow 3 =
        (if p = Cx (&0) then Cx (&2) * q else q + csqrt (q pow 2 + p pow 3)) /\
        s2 = --s1 * (Cx (&1) + ii * csqrt (Cx (&3))) / Cx (&2) /\
        s3 = --s1 * (Cx (&1) - ii * csqrt (Cx (&3))) / Cx (&2) /\
        ii pow 2 + Cx (&1) = Cx (&0) /\
        csqrt (Cx (&3)) pow 2 = Cx (&3) [sufficient7] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, sufficient8;
        exists i t s.
            s pow 2 = q pow 2 + p pow 3 /\
            s1 pow 3 = (if p = Cx (&0) then Cx (&2) * q else q + s) /\
            s2 = --s1 * (Cx (&1) + i * t) / Cx (&2) /\
            s3 = --s1 * (Cx (&1) - i * t) / Cx (&2) /\
            i pow 2 + Cx (&1) = Cx (&0) /\
            t pow 2 = Cx (&3) [sufficient6] by MAP_EVERY EXISTS_TAC
          [`ii`;
          `csqrt(Cx(&3))`;
          `csqrt (q pow 2 + p pow 3)`], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, sufficient7;
        if p = Cx (&0)
         then y pow 3 + Cx (&3) * p * y - Cx (&2) * q = Cx (&0) <=>
             y = s1 \/ y = s2 \/ y = s3
         else ~(s1 = Cx (&0)) /\
             (y pow 3 + Cx (&3) * p * y - Cx (&2) * q = Cx (&0) <=>
              y = s1 - p / s1 \/ y = s2 - p / s2 \/ y = s3 - p / s3) [sufficient5] by MATCH_MP_TAC CUBIC_BASIC, sufficient6;
        if p = Cx (&0)
         then y pow 3 + Cx (&3) * p * y - Cx (&2) * q = Cx (&0) <=>
             x + b / (Cx (&3) * a) = s1 \/
             x + b / (Cx (&3) * a) = s2 \/
             x + b / (Cx (&3) * a) = s3
         else ~(s1 = Cx (&0)) /\
             (y pow 3 + Cx (&3) * p * y - Cx (&2) * q = Cx (&0) <=>
              x + b / (Cx (&3) * a) = s1 - p / s1 \/
              x + b / (Cx (&3) * a) = s2 - p / s2 \/
              x + b / (Cx (&3) * a) = s3 - p / s3) [sufficient4] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, sufficient5;
      qed by ONCE_REWRITE_TAC
        [COMPLEX_RING `x = a - b <=> x + b = (a:complex)`], sufficient4;
    qed by SUBGOAL_THEN
      `a * x pow 3 + b * x pow 2 + c * x + d = Cx(&0) <=>
        y pow 3 + Cx(&3) * p * y - Cx(&2) * q = Cx(&0)`
      SUBST1_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, fold, first, second;
  end;
qed by REPEAT LET_TAC, hyp, sufficient;
|miz}));;

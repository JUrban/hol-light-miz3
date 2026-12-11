needs "Library/analysis.ml";;
needs "Library/transc.ml";;

let cheb = define
 `(!x. cheb 0 x = &1) /\
  (!x. cheb 1 x = x) /\
  (!n x. cheb (n + 2) x = &2 * x * cheb (n + 1) x - cheb n x)`;;

let CHEB_INDUCT = Miz3_inline.prove_block
 (`!P. P 0 /\ P 1 /\ (!n. P n /\ P(n + 1) ==> P(n + 2)) ==> !n. P n`,
  ("@binding:Tutorial/Real_analysis.ml:9:4:CHEB_INDUCT:0", {miz|proof
  let P be num->bool;
  assume P 0 /\ P 1 /\ (forall n. P n /\ P (n + 1) ==> P (n + 2)) [hyp];
  P 0 /\ P (0 + 1) [base] by ASM_SIMP_TAC [ADD1; GSYM ADD_ASSOC; ARITH], hyp;
  now [step]
    let n be num;
    assume P n /\ P (n + 1) [hyp2];
    thus P (SUC n) /\ P (SUC n + 1) by (ASM_SIMP_TAC [ADD1; GSYM ADD_ASSOC] THEN ASM_SIMP_TAC [ARITH]), hyp, hyp2;
  end;
  forall n. P n /\ P (n + 1) [sufficient] by INDUCT_TAC, base, step;
qed by SUBGOAL_THEN `!n. P n /\ P(n + 1)` (fun th -> MESON_TAC [th]), hyp, sufficient;
|miz}));;

let CHEB_COS = Miz3_inline.prove_block
 (`!n x. cheb n (cos x) = cos(&n * x)`,
  ("@binding:Tutorial/Real_analysis.ml:16:4:CHEB_COS:0", {miz|proof
  forall n.
      (forall x. cheb n (cos x) = cos (&n * x)) /\
      (forall x. cheb (n + 1) (cos x) = cos (&(n + 1) * x))
      ==> (forall x.
               &2 * cos x * cheb (n + 1) (cos x) - cheb n (cos x) =
               cos (&(n + 2) * x)) [sufficient2]
  proof
    let n be num;
    assume (forall x. cheb n (cos x) = cos (&n * x)) /\
    (forall x. cheb (n + 1) (cos x) = cos (&(n + 1) * x)) [hyp];
    let x be real;
    &2 * cos x * (cos (&n * x) * cos x - sin (&n * x) * sin x) -
    cos (&n * x) =
    cos (&n * x) * (cos x pow 2 - sin x pow 2) -
    sin (&n * x) * &2 * sin x * cos x [sufficient4] by (MP_TAC (SPEC `x:real` SIN_CIRCLE) THEN CONV_TAC REAL_RING), hyp;
    &2 * cos x * cos (&n * x + x) - cos (&n * x) = cos (&n * x + &2 * x) [sufficient3] by REWRITE_TAC [COS_ADD; COS_DOUBLE; SIN_DOUBLE], sufficient4;
  qed by ASM_REWRITE_TAC [GSYM REAL_OF_NUM_ADD; REAL_MUL_LID; REAL_ADD_RDISTRIB], hyp, sufficient3;
  (forall x. cheb 0 (cos x) = cos (&0 * x)) /\
  (forall x. cheb 1 (cos x) = cos (&1 * x)) /\
  (forall n.
       (forall x. cheb n (cos x) = cos (&n * x)) /\
       (forall x. cheb (n + 1) (cos x) = cos (&(n + 1) * x))
       ==> (forall x. cheb (n + 2) (cos x) = cos (&(n + 2) * x))) [sufficient] by REWRITE_TAC [cheb; REAL_MUL_LZERO; REAL_MUL_LID; COS_0], sufficient2;
qed by MATCH_MP_TAC CHEB_INDUCT, sufficient;
|miz}));;

let CHEB_RIPPLE = Miz3_inline.prove
 (`!x. abs(x) <= &1 ==> abs(cheb n x) <= &1`,
  ("@binding:Tutorial/Real_analysis.ml:25:4:CHEB_RIPPLE:0", {miz|parameter n be num;
forall x. abs x <= &1 ==> abs (cheb n x) <= &1 by (REWRITE_TAC [GSYM REAL_BOUNDS_LE] THEN MESON_TAC [CHEB_COS; ACS_COS; COS_BOUNDS]);
|miz}));;

let NUM_ADD2_CONV =
  let add_tm = `(+):num->num->num`
  and two_tm = `2` in
  fun tm ->
    let m = mk_numeral(dest_numeral tm -/ num 2) in
    let tm' = mk_comb(mk_comb(add_tm,m),two_tm) in
    SYM(NUM_ADD_CONV tm');;

let CHEB_CONV =
  let [pth0;pth1;pth2] = CONJUNCTS cheb in
  let rec conv tm =
   (GEN_REWRITE_CONV I [pth0; pth1] ORELSEC
    (LAND_CONV NUM_ADD2_CONV THENC
     GEN_REWRITE_CONV I [pth2] THENC
     COMB2_CONV
      (funpow 3 RAND_CONV ((LAND_CONV NUM_ADD_CONV) THENC conv))
      conv THENC
     REAL_POLY_CONV)) tm in
  conv;;

(Miz3_inline.theorem "@binding:Tutorial/Real_analysis.ml:50:0:__miz3_expression_50_0:0" {miz|parameter x be real;
cheb 8 x =
&128 * x pow 8 +
-- &256 * x pow 6 +
&160 * x pow 4 +
-- &32 * x pow 2 +
&1 by CHEB_CONV `cheb 8 x`;
|miz});;

let CHEB_2N1 = Miz3_inline.prove_block
 (`!n x. ((x - &1) * (cheb (2 * n + 1) x - &1) =
          (cheb (n + 1) x - cheb n x) pow 2) /\
         (&2 * (x pow 2 - &1) * (cheb (2 * n + 2) x - &1) =
          (cheb (n + 2) x - cheb n x) pow 2)`,
  ("@binding:Tutorial/Real_analysis.ml:52:4:CHEB_2N1:0", {miz|proof
  forall x n.
      (x - &1) * (cheb (2 * n + 1) x - &1) =
      (cheb (n + 1) x - cheb n x) pow 2 /\
      &2 * (x pow 2 - &1) * (cheb (2 * n + 2) x - &1) =
      (cheb (n + 2) x - cheb n x) pow 2 [sufficient]
  proof
    let x be real;
    ((x - &1) * (x - &1) = (x - &1) pow 2 /\
     &2 * (x pow 2 - &1) * (&2 * x * x - &1 - &1) =
     (&2 * x * x - &1 - &1) pow 2) /\
    ((x - &1) * ((&4 * x pow 3 + -- &3 * x) - &1) =
     ((&2 * x pow 2 + -- &1) - x) pow 2 /\
     &2 *
     (x pow 2 - &1) *
     (&2 * x * (&4 * x pow 3 + -- &3 * x) - (&2 * x pow 2 + -- &1) - &1) =
     (&2 * x * (&2 * x pow 2 + -- &1) - x - x) pow 2) /\
    (forall n.
         ((x - &1) * (cheb (2 * n + 1) x - &1) =
          (cheb (n + 1) x - cheb n x) pow 2 /\
          &2 *
          (x pow 2 - &1) *
          (&2 * x * cheb (2 * n + 1) x - cheb (2 * n) x - &1) =
          (&2 * x * cheb (n + 1) x - cheb n x - cheb n x) pow 2) /\
         (x - &1) *
         (&2 * x * (&2 * x * cheb (2 * n + 1) x - cheb (2 * n) x) -
          cheb (2 * n + 1) x -
          &1) =
         (&2 * x * cheb (n + 1) x - cheb n x - cheb (n + 1) x) pow 2 /\
         &2 *
         (x pow 2 - &1) *
         (&2 *
          x *
          (&2 * x * (&2 * x * cheb (2 * n + 1) x - cheb (2 * n) x) -
           cheb (2 * n + 1) x) -
          (&2 * x * cheb (2 * n + 1) x - cheb (2 * n) x) -
          &1) =
         (&2 * x * (&2 * x * cheb (n + 1) x - cheb n x) -
          cheb (n + 1) x -
          cheb (n + 1) x) pow
         2
         ==> (x - &1) *
             (&2 *
              x *
              (&2 *
               x *
               (&2 * x * (&2 * x * cheb (2 * n + 1) x - cheb (2 * n) x) -
                cheb (2 * n + 1) x) -
               (&2 * x * cheb (2 * n + 1) x - cheb (2 * n) x)) -
              (&2 * x * (&2 * x * cheb (2 * n + 1) x - cheb (2 * n) x) -
               cheb (2 * n + 1) x) -
              &1) =
             (&2 * x * (&2 * x * cheb (n + 1) x - cheb n x) -
              cheb (n + 1) x -
              (&2 * x * cheb (n + 1) x - cheb n x)) pow
             2 /\
             &2 *
             (x pow 2 - &1) *
             (&2 *
              x *
              (&2 *
               x *
               (&2 *
                x *
                (&2 * x * (&2 * x * cheb (2 * n + 1) x - cheb (2 * n) x) -
                 cheb (2 * n + 1) x) -
                (&2 * x * cheb (2 * n + 1) x - cheb (2 * n) x)) -
               (&2 * x * (&2 * x * cheb (2 * n + 1) x - cheb (2 * n) x) -
                cheb (2 * n + 1) x)) -
              (&2 *
               x *
               (&2 * x * (&2 * x * cheb (2 * n + 1) x - cheb (2 * n) x) -
                cheb (2 * n + 1) x) -
               (&2 * x * cheb (2 * n + 1) x - cheb (2 * n) x)) -
              &1) =
             (&2 *
              x *
              (&2 * x * (&2 * x * cheb (n + 1) x - cheb n x) -
               cheb (n + 1) x) -
              (&2 * x * cheb (n + 1) x - cheb n x) -
              (&2 * x * cheb (n + 1) x - cheb n x)) pow
             2) [sufficient4] by CONV_TAC REAL_RING;
    ((x - &1) * (x - &1) = (x - &1) pow 2 /\
     &2 * (x pow 2 - &1) * (&2 * x * x - &1 - &1) =
     (&2 * x * x - &1 - &1) pow 2) /\
    ((x - &1) * ((&4 * x pow 3 + -- &3 * x) - &1) =
     ((&2 * x pow 2 + -- &1) - x) pow 2 /\
     &2 *
     (x pow 2 - &1) *
     (&2 * x * (&4 * x pow 3 + -- &3 * x) - (&2 * x pow 2 + -- &1) - &1) =
     (&2 * x * (&2 * x pow 2 + -- &1) - x - x) pow 2) /\
    (forall n.
         ((x - &1) * (cheb (2 * n + 1) x - &1) =
          (cheb (n + 1) x - cheb n x) pow 2 /\
          &2 *
          (x pow 2 - &1) *
          (&2 * x * cheb (2 * n + 1) x - cheb (2 * n) x - &1) =
          (&2 * x * cheb (n + 1) x - cheb n x - cheb n x) pow 2) /\
         (x - &1) * (cheb (2 * (n + 1) + 1) x - &1) =
         (cheb ((n + 1) + 1) x - cheb (n + 1) x) pow 2 /\
         &2 *
         (x pow 2 - &1) *
         (&2 * x * cheb (2 * (n + 1) + 1) x - cheb (2 * (n + 1)) x - &1) =
         (&2 * x * cheb ((n + 1) + 1) x - cheb (n + 1) x - cheb (n + 1) x) pow
         2
         ==> (x - &1) * (cheb (2 * (n + 2) + 1) x - &1) =
             (cheb ((n + 2) + 1) x - (&2 * x * cheb (n + 1) x - cheb n x)) pow
             2 /\
             &2 *
             (x pow 2 - &1) *
             (&2 * x * cheb (2 * (n + 2) + 1) x -
              cheb (2 * (n + 2)) x -
              &1) =
             (&2 * x * cheb ((n + 2) + 1) x -
              (&2 * x * cheb (n + 1) x - cheb n x) -
              (&2 * x * cheb (n + 1) x - cheb n x)) pow
             2) [sufficient3] by REPEAT
      (CHANGED_TAC
         (then_ (REWRITE_TAC [GSYM ADD_ASSOC; LEFT_ADD_DISTRIB; ARITH])
            (REWRITE_TAC
               [ARITH_RULE `n + 5 = (n + 3) + 2`;
               ARITH_RULE `n + 4 = (n + 2) + 2`;
               ARITH_RULE `n + 3 = (n + 1) + 2`;
               cheb]))), sufficient4;
    ((x - &1) * (cheb (2 * 0 + 1) x - &1) =
     (cheb (0 + 1) x - cheb 0 x) pow 2 /\
     &2 * (x pow 2 - &1) * (cheb (2 * 0 + 2) x - &1) =
     (cheb (0 + 2) x - cheb 0 x) pow 2) /\
    ((x - &1) * (cheb (2 * 1 + 1) x - &1) =
     (cheb (1 + 1) x - cheb 1 x) pow 2 /\
     &2 * (x pow 2 - &1) * (cheb (2 * 1 + 2) x - &1) =
     (cheb (1 + 2) x - cheb 1 x) pow 2) /\
    (forall n.
         ((x - &1) * (cheb (2 * n + 1) x - &1) =
          (cheb (n + 1) x - cheb n x) pow 2 /\
          &2 * (x pow 2 - &1) * (cheb (2 * n + 2) x - &1) =
          (cheb (n + 2) x - cheb n x) pow 2) /\
         (x - &1) * (cheb (2 * (n + 1) + 1) x - &1) =
         (cheb ((n + 1) + 1) x - cheb (n + 1) x) pow 2 /\
         &2 * (x pow 2 - &1) * (cheb (2 * (n + 1) + 2) x - &1) =
         (cheb ((n + 1) + 2) x - cheb (n + 1) x) pow 2
         ==> (x - &1) * (cheb (2 * (n + 2) + 1) x - &1) =
             (cheb ((n + 2) + 1) x - cheb (n + 2) x) pow 2 /\
             &2 * (x pow 2 - &1) * (cheb (2 * (n + 2) + 2) x - &1) =
             (cheb ((n + 2) + 2) x - cheb (n + 2) x) pow 2) [sufficient2] by REWRITE_TAC
      [ARITH;
      cheb;
      CHEB_CONV `cheb 2 x`;
      CHEB_CONV `cheb 3 x`], sufficient3;
  qed by MATCH_MP_TAC CHEB_INDUCT, sufficient2;
qed by ONCE_REWRITE_TAC [SWAP_FORALL_THM], sufficient;
|miz}));;

let IVT_LEMMA1 = Miz3_inline.prove_block
 (`!f. (!x. f contl x)
       ==> !x y. f(x) <= &0 /\ &0 <= f(y) ==> ?x. f(x) = &0`,
  ("@binding:Tutorial/Real_analysis.ml:69:4:IVT_LEMMA1:0", {miz|by ASM_MESON_TAC [IVT; IVT2; REAL_LE_TOTAL];
|miz}));;

let IVT_LEMMA2 = Miz3_inline.prove_block
 (`!f. (!x. f contl x) /\ (?x. f(x) <= x) /\ (?y. y <= f(y)) ==> ?x. f(x) = x`,
  ("@binding:Tutorial/Real_analysis.ml:74:4:IVT_LEMMA2:0", {miz|proof
  now [sufficient]
    let y x be real;
    let f be real->real;
    assume forall x. f contl x [hyp];
    assume f x <= x [hyp2];
    assume y <= f y [hyp3];
    thus exists x. f x = x
    proof
      (forall x y.
           f x - x <= &0 /\ &0 <= f y - y ==> (exists x. f x - x = &0))
      ==> (exists x. f x = x) [sufficient3] by (SIMP_TAC [REAL_LE_SUB_LADD; REAL_LE_SUB_RADD; REAL_SUB_0; REAL_ADD_LID] THEN ASM_MESON_TAC []), hyp, hyp2, hyp3;
      ((forall x. (\x. f x - x) contl x)
       ==> (forall x y.
                (\x. f x - x) x <= &0 /\ &0 <= (\x. f x - x) y
                ==> (exists x. (\x. f x - x) x = &0)))
      ==> (exists x. f x = x) [sufficient2] by ASM_SIMP_TAC [CONT_SUB; CONT_X], hyp, hyp2, hyp3, sufficient3;
    qed by MP_TAC (SPEC `\x. f x - x` IVT_LEMMA1), hyp, hyp2, hyp3, sufficient2;
  end;
qed by REPEAT STRIP_TAC, sufficient;
|miz}));;

let SARKOVSKII_TRIVIAL = Miz3_inline.prove_block
 (`!f:real->real. (!x. f contl x) /\ (?x. f(f(f(x))) = x) ==> ?x. f(x) = x`,
  ("@binding:Tutorial/Real_analysis.ml:81:4:SARKOVSKII_TRIVIAL:0", {miz|proof
  now [sufficient]
    let x be real;
    let f be real->real;
    assume forall x. f contl x [hyp];
    assume f (f (f x)) = x [hyp2];
    thus exists x. f x = x
    proof
      (exists x. f x <= x) /\ (exists y. y <= f y) [sufficient3]
      proof
        thus exists x. f x <= x
        proof
          f (f (f x)) = x
          ==> f x <= x \/ f (f x) <= f x \/ f (f (f x)) <= f (f x) [sufficient7] by REAL_ARITH_TAC, hyp;
          f x <= x \/ f (f x) <= f x \/ f (f (f x)) <= f (f x) [sufficient6] by MATCH_MP_TAC, sufficient7, hyp2;
        qed by MATCH_MP_TAC
          (MESON [] `P x \/ P (f x) \/ P (f(f x)) ==> ?x:real. P x`), sufficient6;
        thus exists y. y <= f y
        proof
          f (f (f x)) = x
          ==> x <= f x \/ f x <= f (f x) \/ f (f x) <= f (f (f x)) [sufficient5] by REAL_ARITH_TAC, hyp;
          x <= f x \/ f x <= f (f x) \/ f (f x) <= f (f (f x)) [sufficient4] by MATCH_MP_TAC, sufficient5, hyp2;
        qed by MATCH_MP_TAC
          (MESON [] `P x \/ P (f x) \/ P (f(f x)) ==> ?x:real. P x`), sufficient4;
      end;
      (forall x. f contl x) /\ (exists x. f x <= x) /\ (exists y. y <= f y) [sufficient2] by ASM_REWRITE_TAC [], hyp, hyp2, sufficient3;
    qed by MATCH_MP_TAC IVT_LEMMA2, sufficient2;
  end;
qed by REPEAT STRIP_TAC, sufficient;
|miz}));;

(* ========================================================================= *)
(* Zolotarev-Frobenius characterization of the Jacobi symbol (a/n) for odd   *)
(* n as the sign of the permutation "multiplication by a modulo n".          *)
(* ========================================================================= *)

needs "Library/jacobi.ml";;
needs "Library/permutations.ml";;

(* ------------------------------------------------------------------------- *)
(* The Zolotarev permutation and its most basic properties.                  *)
(* ------------------------------------------------------------------------- *)

let zolotarev = new_definition
 `zolotarev(a,n) = \m. if m < n then (a * m) MOD n else m`;;

let PERMUTES_ZOLOTAREV = Miz3_inline.prove
 (`!a n. coprime(a,n) ==> (zolotarev(a,n)) permutes {m | m < n}`,
  ("@binding:Examples/zolotarev.ml:16:4:PERMUTES_ZOLOTAREV:0", {miz|forall a n. coprime (a,n) ==> zolotarev (a,n) permutes {m | m < n}
proof
  forall a n.
      coprime (a,n)
      ==> (forall x. ~(x IN {m | m < n}) ==> zolotarev (a,n) x = x) /\
          (forall x.
               x IN {m | m < n} ==> zolotarev (a,n) x IN {m | m < n}) /\
          (forall x y.
               x IN {m | m < n} /\
               y IN {m | m < n} /\
               zolotarev (a,n) x = zolotarev (a,n) y
               ==> x = y) [sufficient]
  proof
    forall a n.
        coprime (a,n)
        ==> (forall x. ~(x IN {m | m < n}) ==> zolotarev (a,n) x = x) /\
            (forall m. m < n ==> zolotarev (a,n) m IN {m | m < n}) /\
            (forall m.
                 m < n
                 ==> (forall m'.
                          m' < n
                          ==> zolotarev (a,n) m = zolotarev (a,n) m'
                          ==> m = m')) [sufficient2]
    proof
      forall a n.
          coprime (a,n)
          ==> (forall m. m < n ==> 0 < n) /\
              (forall m.
                   m < n
                   ==> (forall m'.
                            m' < n ==> (a * m == a * m') (mod n) ==> m = m')) [sufficient3]
      proof
        now [first]
          let m a n be num;
          assume coprime (a,n) [hyp];
          assume m < n [hyp2];
          thus 0 < n by ASM_ARITH_TAC, hyp, hyp2;
        end;
        now [second]
          let a n m m' be num;
          assume coprime (a,n) [hyp3];
          assume m < n [hyp4];
          assume m' < n [hyp5];
          assume (a * m == a * m') (mod n) [hyp6];
          thus m = m'
          proof
            (m == m') (mod n) [sufficient6] by ASM_MESON_TAC
              [NUMBER_RULE
                 `coprime(a:num,n) /\ (a * x == a * y) (mod n) ==> (x == y) (mod n)`], hyp3, hyp4, hyp5, hyp6;
            m < n /\ m' < n /\ (m == m') (mod n) [sufficient5] by ASM_REWRITE_TAC [], hyp3, hyp4, hyp5, hyp6, sufficient6;
            exists n. m < n /\ m' < n /\ (m == m') (mod n) [sufficient4] by EXISTS_TAC `n:num`, hyp3, hyp4, hyp5, hyp6, sufficient5;
          qed by MATCH_MP_TAC CONG_IMP_EQ, sufficient4;
        end;
      qed by REPEAT STRIP_TAC, first, second;
    qed by SIMP_TAC [zolotarev; IN_ELIM_THM; MOD_LT_EQ_LT; GSYM CONG], sufficient3;
  qed by REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC], sufficient2;
qed by SIMP_TAC [PERMUTES_FINITE_INJECTIVE; FINITE_NUMSEG_LT], sufficient;
|miz}));;

let PERMUTES_ZOLOTAREV_ALT = Miz3_inline.prove
 (`!a n. coprime(a,n) ==> (zolotarev(a,n)) permutes {m | 0 < m /\ m < n}`,
  ("@binding:Examples/zolotarev.ml:26:4:PERMUTES_ZOLOTAREV_ALT:0", {miz|forall a n.
    coprime (a,n) ==> zolotarev (a,n) permutes {m | 0 < m /\ m < n}
proof
  let a n be num;
  assume coprime (a,n) [hyp];
  exists s.
      zolotarev (a,n) permutes s /\
      (forall x.
           x IN s DIFF {m | 0 < m /\ m < n} ==> zolotarev (a,n) x = x) [sufficient]
  proof
    take {m | m < n};
    forall x.
        x IN {m | m < n} DIFF {m | 0 < m /\ m < n}
        ==> zolotarev (a,n) x = x [sufficient2]
    proof
      now [sufficient3]
        let m be num;
        thus m IN {m | m < n} DIFF {m | 0 < m /\ m < n} ==> zolotarev (a,n) m = m
        proof
          m < n ==> m = 0 ==> zolotarev (a,n) 0 = 0 [sufficient5] by (REWRITE_TAC [zolotarev] THEN ARITH_TAC), hyp;
          m < n /\ ~(0 < m /\ m < n) ==> zolotarev (a,n) m = m [sufficient4] by SIMP_TAC [IMP_CONJ; ARITH_RULE `~(0 < m) <=> m = 0`], hyp, sufficient5;
        qed by REWRITE_TAC [IN_DIFF; IN_ELIM_THM], sufficient4;
      end;
    qed by X_GEN_TAC `m:num`, hyp, sufficient3;
  qed by ASM_SIMP_TAC [PERMUTES_ZOLOTAREV], hyp, sufficient2;
qed by MATCH_MP_TAC PERMUTES_SUPERSET, sufficient;
|miz}));;

let PERMUTATION_ZOLOTAREV = Miz3_inline.prove
 (`!a n. coprime(a,n) ==> permutation (zolotarev(a,n))`,
  ("@binding:Examples/zolotarev.ml:34:4:PERMUTATION_ZOLOTAREV:0", {miz|forall a n. coprime (a,n) ==> permutation (zolotarev (a,n))
proof
  let a n be num;
  assume coprime (a,n) [hyp];
  exists s. FINITE s /\ zolotarev (a,n) permutes s [sufficient]
  proof
    take {m | m < n};
  qed by ASM_SIMP_TAC [PERMUTES_ZOLOTAREV; FINITE_NUMSEG_LT], hyp;
qed by REWRITE_TAC [PERMUTATION_PERMUTES], sufficient;
|miz}));;

let ZOLATAREV_MOD = Miz3_inline.prove
 (`!a n. zolotarev(a MOD n,n) = zolotarev(a,n)`,
  ("@binding:Examples/zolotarev.ml:40:4:ZOLATAREV_MOD:0", {miz|forall a n. zolotarev (a MOD n,n) = zolotarev (a,n) by (REWRITE_TAC [FUN_EQ_THM; zolotarev] THEN MESON_TAC [MOD_MULT_MOD2; MOD_MOD_REFL]);
|miz}));;

let ZOLOTAREV_CONG = Miz3_inline.prove
 (`!a b n. (a == b) (mod n) ==> zolotarev(a,n) = zolotarev(b,n)`,
  ("@binding:Examples/zolotarev.ml:45:4:ZOLOTAREV_CONG:0", {miz|forall a b n. (a == b) (mod n) ==> zolotarev (a,n) = zolotarev (b,n) by MESON_TAC [CONG; ZOLATAREV_MOD];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A variant of the Zolotarev permutation, just permuting the units.         *)
(* This is an independently interesting building-block, because for any      *)
(* modulus >= 3 with a primitive root, the sign of this modified version     *)
(* exactly characterizes quadratic residuosity.                              *)
(* ------------------------------------------------------------------------- *)

let zolotarevu = new_definition
 `zolotarevu(a,n) = \m. if coprime(m,n) /\ m < n then (a * m) MOD n else m`;;

let PERMUTES_ZOLOTAREVU = Miz3_inline.prove
 (`!a n. coprime(a,n)
         ==> (zolotarevu(a,n)) permutes {m | coprime(m,n) /\ m < n}`,
  ("@binding:Examples/zolotarev.ml:59:4:PERMUTES_ZOLOTAREVU:0", {miz|!a n. (coprime (a,n)
==> zolotarevu (a,n) permutes {m | coprime (m,n) /\ m < n})
proof
  forall a n.
      coprime (a,n)
      ==> zolotarevu (a,n) permutes
          {m | m IN {y | y < n} /\ coprime (m,n)} [sufficient]
  proof
    forall a n.
        coprime (a,n)
        ==> (forall x.
                 ~(x IN {m | m IN {y | y < n} /\ coprime (m,n)})
                 ==> zolotarevu (a,n) x = x) /\
            (forall x.
                 x IN {m | m IN {y | y < n} /\ coprime (m,n)}
                 ==> zolotarevu (a,n) x IN
                     {m | m IN {y | y < n} /\ coprime (m,n)}) /\
            (forall x y.
                 x IN {m | m IN {y | y < n} /\ coprime (m,n)} /\
                 y IN {m | m IN {y | y < n} /\ coprime (m,n)} /\
                 zolotarevu (a,n) x = zolotarevu (a,n) y
                 ==> x = y) [sufficient2]
    proof
      forall a n.
          coprime (a,n)
          ==> (forall x.
                   ~(x IN {m | m IN {y | y < n} /\ coprime (m,n)})
                   ==> zolotarevu (a,n) x = x) /\
              (forall y.
                   y < n
                   ==> coprime (y,n)
                   ==> zolotarevu (a,n) y IN
                       {m | m IN {y | y < n} /\ coprime (m,n)}) /\
              (forall y.
                   y < n
                   ==> coprime (y,n)
                   ==> (forall y'.
                            y' < n
                            ==> coprime (y',n)
                            ==> zolotarevu (a,n) y = zolotarevu (a,n) y'
                            ==> y = y')) [sufficient3]
      proof
        forall a n.
            coprime (a,n)
            ==> (forall x.
                     ~(x < n /\ coprime (x,n))
                     ==> (if coprime (x,n) /\ x < n then (a * x) MOD n else x) =
                         x) /\
                (forall y.
                     y < n
                     ==> coprime (y,n)
                     ==> 0 < n /\ coprime ((a * y) MOD n,n)) /\
                (forall y.
                     y < n
                     ==> coprime (y,n)
                     ==> (forall y'.
                              y' < n
                              ==> coprime (y',n)
                              ==> (a * y == a * y') (mod n)
                              ==> y = y')) [sufficient4]
        proof
          forall a n.
              coprime (a,n)
              ==> (forall x.
                       ~(x < n /\ coprime (x,n))
                       ==> (if coprime (x,n) /\ x < n then (a * x) MOD n else x) =
                           x) /\
                  (forall y. y < n ==> coprime (y,n) ==> 0 < n) /\
                  (forall y.
                       y < n
                       ==> coprime (y,n)
                       ==> (forall y'.
                                y' < n
                                ==> coprime (y',n)
                                ==> (a * y == a * y') (mod n)
                                ==> y = y')) [sufficient5]
          proof
            now [branch]
              let a n x be num;
              assume coprime (a,n) [hyp];
              assume ~(x < n /\ coprime (x,n)) [hyp2];
              thus (if coprime (x,n) /\ x < n then (a * x) MOD n else x) = x by ASM_MESON_TAC [], hyp, hyp2;
            end;
            now [branch2]
              let y a n be num;
              assume coprime (a,n) [hyp3];
              assume y < n [hyp4];
              assume coprime (y,n) [hyp5];
              thus 0 < n by ASM_ARITH_TAC, hyp3, hyp4, hyp5;
            end;
            now [branch3]
              let a n y y' be num;
              assume coprime (a,n) [hyp6];
              assume y < n [hyp7];
              assume coprime (y,n) [hyp8];
              assume y' < n [hyp9];
              assume coprime (y',n) [hyp10];
              assume (a * y == a * y') (mod n) [hyp11];
              thus y = y'
              proof
                (y == y') (mod n) [sufficient8] by ASM_MESON_TAC
                  [NUMBER_RULE
                     `coprime(a:num,n) /\ (a * x == a * y) (mod n) ==> (x == y) (mod n)`], hyp6, hyp7, hyp8, hyp9, hyp10, hyp11;
                y < n /\ y' < n /\ (y == y') (mod n) [sufficient7] by ASM_REWRITE_TAC [], hyp6, hyp7, hyp8, hyp9, hyp10, hyp11, sufficient8;
                exists n. y < n /\ y' < n /\ (y == y') (mod n) [sufficient6] by EXISTS_TAC `n:num`, hyp6, hyp7, hyp8, hyp9, hyp10, hyp11, sufficient7;
              qed by MATCH_MP_TAC CONG_IMP_EQ, sufficient6;
            end;
          qed by REPEAT STRIP_TAC, branch, branch2, branch3;
        qed by SIMP_TAC [COPRIME_LMOD; COPRIME_LMUL], sufficient5;
      qed by SIMP_TAC [zolotarevu; IN_ELIM_THM; MOD_LT_EQ_LT; GSYM CONG], sufficient4;
    qed by REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC], sufficient3;
  qed by SIMP_TAC [PERMUTES_FINITE_INJECTIVE; FINITE_RESTRICT; FINITE_NUMSEG_LT], sufficient2;
qed by ONCE_REWRITE_TAC
  [SET_RULE `{x | P x /\ Q x} = {x | x IN {y | Q y} /\ P x}`], sufficient;
|miz}));;

let PERMUTATION_ZOLOTAREVU = Miz3_inline.prove
 (`!a n. coprime(a,n) ==> permutation (zolotarevu(a,n))`,
  ("@binding:Examples/zolotarev.ml:73:4:PERMUTATION_ZOLOTAREVU:0", {miz|forall a n. coprime (a,n) ==> permutation (zolotarevu (a,n))
proof
  let a n be num;
  assume coprime (a,n) [hyp];
  exists s. FINITE s /\ zolotarevu (a,n) permutes s [sufficient]
  proof
    take {m | m IN {m | m < n} /\ coprime (m,n)};
    zolotarevu (a,n) permutes {m | m IN {m | m < n} /\ coprime (m,n)} [sufficient2] by (ONCE_REWRITE_TAC [CONJ_SYM] THEN ASM_SIMP_TAC [PERMUTES_ZOLOTAREVU; IN_ELIM_THM]), hyp;
  qed by SIMP_TAC [FINITE_NUMSEG_LT; FINITE_RESTRICT], hyp, sufficient2;
qed by REWRITE_TAC [PERMUTATION_PERMUTES], sufficient;
|miz}));;

let ZOLATAREVU_MOD = Miz3_inline.prove
 (`!a n. zolotarevu(a MOD n,n) = zolotarevu(a,n)`,
  ("@binding:Examples/zolotarev.ml:81:4:ZOLATAREVU_MOD:0", {miz|forall a n. zolotarevu (a MOD n,n) = zolotarevu (a,n) by (REWRITE_TAC [FUN_EQ_THM; zolotarevu] THEN MESON_TAC [MOD_MULT_MOD2; MOD_MOD_REFL]);
|miz}));;

let ZOLOTAREVU_PRIMITIVE = Miz3_inline.prove
 (`!a n. 3 <= n /\ coprime(a,n) /\ (?g. order n g = phi n)
         ==> (evenperm(zolotarevu(a,n)) <=> ?x. (x EXP 2 == a) (mod n))`,
  ("@binding:Examples/zolotarev.ml:86:4:ZOLOTAREVU_PRIMITIVE:0", {miz|!(a:num) (n:num).
    3 <= (n:num) /\
    (num_coprime:num#num->bool) ((a:num),(n:num)) /\
    (?(g:num).
         (order:num->num->num) (n:num) (g:num) = (phi:num->num) (n:num))
    ==> (evenperm:(num->num)->bool)
        ((zolotarevu:num#num->num->num) ((a:num),(n:num))) =
        (?(x:num).
             ((x:num) EXP 2 == (a:num))
             ((num_mod:num->num->num->bool) (n:num))) [1]
proof
  let a n be num;
  (n:num) = 0
  ==> 3 <= (n:num) /\
      (num_coprime:num#num->bool) ((a:num),(n:num)) /\
      (?(g:num).
           (order:num->num->num) (n:num) (g:num) =
           (phi:num->num) (n:num))
  ==> (evenperm:(num->num)->bool)
      ((zolotarevu:num#num->num->num) ((a:num),(n:num))) =
      (?(x:num).
           ((x:num) EXP 2 == (a:num))
           ((num_mod:num->num->num->bool) (n:num))) [2]
  proof
    assume (n:num) = 0 [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ARITH]),3;
  ~((n:num) = 0)
  ==> 3 <= (n:num) /\
      (num_coprime:num#num->bool) ((a:num),(n:num)) /\
      (?(g:num).
           (order:num->num->num) (n:num) (g:num) =
           (phi:num->num) (n:num))
  ==> (evenperm:(num->num)->bool)
      ((zolotarevu:num#num->num->num) ((a:num),(n:num))) =
      (?(x:num).
           ((x:num) EXP 2 == (a:num))
           ((num_mod:num->num->num->bool) (n:num))) [4]
  proof
    assume ~((n:num) = 0) [5];
    !(g:num).
        (order:num->num->num) (n:num) (g:num) = (phi:num->num) (n:num)
        ==> (num_coprime:num#num->bool) ((a:num),(n:num))
        ==> 3 <= (n:num)
        ==> (evenperm:(num->num)->bool)
            ((zolotarevu:num#num->num->num) ((a:num),(n:num))) =
            (?(x:num).
                 ((x:num) EXP 2 == (a:num))
                 ((num_mod:num->num->num->bool) (n:num))) [6]
    proof
      let g be num;
      assume (order:num->num->num) (n:num) (g:num) =
             (phi:num->num) (n:num) [7];
      assume (num_coprime:num#num->bool) ((a:num),(n:num)) [8];
      assume 3 <= (n:num) [9];
      !(k:num).
          (a:num) MOD (n:num) = (g:num) EXP (k:num) MOD (n:num)
          ==> (evenperm:(num->num)->bool)
              ((zolotarevu:num#num->num->num) ((a:num),(n:num))) =
              (?(x:num).
                   (x:num) EXP 2 MOD (n:num) = (a:num) MOD (n:num)) [10]
      proof
        let k be num;
        (num_coprime:num#num->bool) ((n:num),(g:num))
        ==> (evenperm:(num->num)->bool)
            ((zolotarevu:num#num->num->num)
            ((g:num) EXP (k:num),(n:num))) =
            (?(x:num).
                 ((x:num) EXP 2 == (g:num) EXP (k:num))
                 ((num_mod:num->num->num->bool) (n:num))) [11]
        proof
          assume (num_coprime:num#num->bool) ((n:num),(g:num)) [12];
          !(x:num) (y:num).
              (x:num) < (phi:num->num) (n:num)
              ==> (y:num) < (phi:num->num) (n:num)
              ==> ((x:num) == (y:num))
                  ((num_mod:num->num->num->bool)
                  ((phi:num->num) (n:num)))
              ==> (x:num) = (y:num) [13]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (MESON_TAC [CONG_IMP_EQ]),5,9,8,7,12;
          !(x:num) (y:num).
              (x:num) < (phi:num->num) (n:num)
              ==> (y:num) < (phi:num->num) (n:num)
              ==> ((g:num) EXP (x:num) == (g:num) EXP (y:num))
                  ((num_mod:num->num->num->bool) (n:num))
              ==> (x:num) = (y:num) [14]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [ORDER_DIVIDES_EXPDIFF]),5,9,8,7,12,13;
          !(x:num) (y:num).
              (x:num) < (phi:num->num) (n:num)
              ==> (y:num) < (phi:num->num) (n:num)
              ==> (g:num) EXP (x:num) MOD (n:num) =
                  (g:num) EXP (y:num) MOD (n:num)
              ==> (x:num) = (y:num) [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM CONG]),5,9,8,7,12,14;
          !(x:num).
              (x:num) < (phi:num->num) (n:num)
              ==> ~((phi:num->num) (n:num) = 0) [16]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ARITH_TAC),5,9,8,7,12;
          !(x:num) (y:num).
              (x:num) < (phi:num->num) (n:num)
              ==> (y:num) < (phi:num->num) (n:num)
              ==> ((x:num) + (k:num)) MOD (phi:num->num) (n:num) =
                  ((y:num) + (k:num)) MOD (phi:num->num) (n:num)
              ==> (x:num) = (y:num) [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM CONG; CONG_ADD_RCANCEL_EQ]),5,9,8,7,12,13;
          !(x:num).
              (x:num) < (phi:num->num) (n:num)
              ==> ((k:num) + (x:num) == (x:num) + (k:num))
                  ((num_mod:num->num->num->bool)
                  ((phi:num->num) (n:num))) [18]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [CONG; ADD_SYM]),5,9,8,7,12;
          !(x:num).
              (x:num) < (phi:num->num) (n:num)
              ==> ((g:num) EXP ((k:num) + (x:num)) ==
                   (g:num) EXP
                   (((x:num) + (k:num)) MOD (phi:num->num) (n:num)))
                  ((num_mod:num->num->num->bool) (n:num)) [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [ORDER_DIVIDES_EXPDIFF; CONG_RMOD; CONG_REFL]),5,9,8,7,12,18;
          !(x:num).
              (x:num) < (phi:num->num) (n:num)
              ==> ((g:num) EXP (k:num) * (g:num) EXP (x:num)) MOD
                  (n:num) =
                  (g:num) EXP
                  (((x:num) + (k:num)) MOD (phi:num->num) (n:num)) MOD
                  (n:num) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM EXP_ADD; GSYM CONG]),5,9,8,7,12,19;
          !(x:num).
              (x:num) < (phi:num->num) (n:num)
              ==> ((g:num) EXP (k:num) MOD (n:num) *
                   (g:num) EXP (x:num) MOD (n:num)) MOD
                  (n:num) =
                  (g:num) EXP
                  (((x:num) + (k:num)) MOD (phi:num->num) (n:num)) MOD
                  (n:num) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [MOD_MULT_MOD2]),5,9,8,7,12,20;
          !(x:num).
              (x:num) < (phi:num->num) (n:num)
              ==> ((g:num) EXP (k:num) MOD (n:num) *
                   (g:num) EXP (x:num) MOD (n:num) MOD (n:num)) MOD
                  (n:num) =
                  (g:num) EXP
                  (((x:num) + (k:num)) MOD (phi:num->num) (n:num)) MOD
                  (n:num) [22]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [MOD_MOD_REFL]),5,9,8,7,12,21;
          !(x:num).
              (x:num) < (phi:num->num) (n:num)
              ==> ((g:num) EXP (k:num) *
                   (g:num) EXP (x:num) MOD (n:num)) MOD
                  (n:num) =
                  (g:num) EXP
                  (((x:num) + (k:num)) MOD (phi:num->num) (n:num)) MOD
                  (n:num) [23]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM MOD_MULT_MOD2]),5,9,8,7,12,22;
          !(x:num).
              (x:num) < (phi:num->num) (n:num)
              ==> (if (num_coprime:num#num->bool)
                      ((n:num),(g:num) EXP (x:num) MOD (n:num))
                   then ((g:num) EXP (k:num) *
                         (g:num) EXP (x:num) MOD (n:num)) MOD
                        (n:num)
                   else (g:num) EXP (x:num) MOD (n:num)) =
                  (g:num) EXP
                  (((x:num) + (k:num)) MOD (phi:num->num) (n:num)) MOD
                  (n:num) [24]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [COPRIME_RMOD; COPRIME_REXP]),5,9,8,7,12,23;
          !(x:num).
              (x:num) < (phi:num->num) (n:num)
              ==> (if (num_coprime:num#num->bool)
                      ((g:num) EXP (x:num) MOD (n:num),(n:num))
                   then ((g:num) EXP (k:num) *
                         (g:num) EXP (x:num) MOD (n:num)) MOD
                        (n:num)
                   else (g:num) EXP (x:num) MOD (n:num)) =
                  (g:num) EXP
                  (((x:num) + (k:num)) MOD (phi:num->num) (n:num)) MOD
                  (n:num) [25]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [COPRIME_SYM]),5,9,8,7,12,24;
          !(y:num).
              ~((y:num) IN
                {(a:num) | (num_coprime:num#num->bool)
                           ((a:num),(n:num)) /\
                           (a:num) < (n:num)})
              ==> (if (num_coprime:num#num->bool) ((y:num),(n:num)) /\
                      (y:num) < (n:num)
                   then ((g:num) EXP (k:num) * (y:num)) MOD (n:num)
                   else (y:num)) =
                  (y:num) [26]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (SET_TAC []),5,9,8,7,12;
          !(y:num).
              ~((y:num) IN
                (IMAGE:(num->num)->(num->bool)->num->bool)
                (\(i:num). (g:num) EXP (i:num) MOD (n:num))
                {(i:num) | (i:num) < (phi:num->num) (n:num)})
              ==> (if (num_coprime:num#num->bool) ((y:num),(n:num)) /\
                      (y:num) < (n:num)
                   then ((g:num) EXP (k:num) * (y:num)) MOD (n:num)
                   else (y:num)) =
                  (y:num) [27]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [PRIMITIVE_ROOT_IMAGE]),5,9,8,7,12,26;
          (!(x:num) (y:num).
               (x:num) < (phi:num->num) (n:num)
               ==> (y:num) < (phi:num->num) (n:num)
               ==> (g:num) EXP (x:num) MOD (n:num) =
                   (g:num) EXP (y:num) MOD (n:num)
               ==> (x:num) = (y:num)) /\
          ((!(x:num).
                (x:num) < (phi:num->num) (n:num)
                ==> ~((phi:num->num) (n:num) = 0)) /\
           (!(x:num) (y:num).
                (x:num) < (phi:num->num) (n:num)
                ==> (y:num) < (phi:num->num) (n:num)
                ==> ((x:num) + (k:num)) MOD (phi:num->num) (n:num) =
                    ((y:num) + (k:num)) MOD (phi:num->num) (n:num)
                ==> (x:num) = (y:num))) /\
          (!(x:num).
               (x:num) < (phi:num->num) (n:num)
               ==> (if (num_coprime:num#num->bool)
                       ((g:num) EXP (x:num) MOD (n:num),(n:num))
                    then ((g:num) EXP (k:num) *
                          (g:num) EXP (x:num) MOD (n:num)) MOD
                         (n:num)
                    else (g:num) EXP (x:num) MOD (n:num)) =
                   (g:num) EXP
                   (((x:num) + (k:num)) MOD (phi:num->num) (n:num)) MOD
                   (n:num)) /\
          (!(y:num).
               ~((y:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (\(i:num). (g:num) EXP (i:num) MOD (n:num))
                 {(i:num) | (i:num) < (phi:num->num) (n:num)})
               ==> (if (num_coprime:num#num->bool) ((y:num),(n:num)) /\
                       (y:num) < (n:num)
                    then ((g:num) EXP (k:num) * (y:num)) MOD (n:num)
                    else (y:num)) =
                   (y:num)) [28]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 5 (REPEAT CONJ_TAC),5,9,8,7,12,15,16,17,25,27;
          (!(x:num) (y:num).
               (x:num) < (phi:num->num) (n:num)
               ==> (y:num) < (phi:num->num) (n:num)
               ==> (g:num) EXP (x:num) MOD (n:num) =
                   (g:num) EXP (y:num) MOD (n:num)
               ==> (x:num) = (y:num)) /\
          ((!(x:num).
                ~((x:num) < (phi:num->num) (n:num))
                ==> (if (x:num) < (phi:num->num) (n:num)
                     then ((x:num) + (k:num)) MOD
                          (phi:num->num) (n:num)
                     else (x:num)) =
                    (x:num)) /\
           (!(x:num).
                (x:num) < (phi:num->num) (n:num)
                ==> (if (x:num) < (phi:num->num) (n:num)
                     then ((x:num) + (k:num)) MOD
                          (phi:num->num) (n:num)
                     else (x:num)) <
                    (phi:num->num) (n:num)) /\
           (!(x:num) (y:num).
                (x:num) < (phi:num->num) (n:num)
                ==> (y:num) < (phi:num->num) (n:num)
                ==> (if (x:num) < (phi:num->num) (n:num)
                     then ((x:num) + (k:num)) MOD
                          (phi:num->num) (n:num)
                     else (x:num)) =
                    (if (y:num) < (phi:num->num) (n:num)
                     then ((y:num) + (k:num)) MOD
                          (phi:num->num) (n:num)
                     else (y:num))
                ==> (x:num) = (y:num))) /\
          (!(x:num).
               (x:num) < (phi:num->num) (n:num)
               ==> (zolotarevu:num#num->num->num)
                   ((g:num) EXP (k:num),(n:num))
                   ((g:num) EXP (x:num) MOD (n:num)) =
                   (g:num) EXP
                   (if (x:num) < (phi:num->num) (n:num)
                    then ((x:num) + (k:num)) MOD (phi:num->num) (n:num)
                    else (x:num)) MOD
                   (n:num)) /\
          (!(y:num).
               ~((y:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (\(i:num). (g:num) EXP (i:num) MOD (n:num))
                 {(i:num) | (i:num) < (phi:num->num) (n:num)})
               ==> (zolotarevu:num#num->num->num)
                   ((g:num) EXP (k:num),(n:num))
                   (y:num) =
                   (y:num)) [29]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [zolotarevu; MOD_LT_EQ]),5,9,8,7,12,28;
          (!(x:num) (y:num).
               (x:num) IN {(i:num) | (i:num) < (phi:num->num) (n:num)} /\
               (y:num) IN {(i:num) | (i:num) < (phi:num->num) (n:num)} /\
               (g:num) EXP (x:num) MOD (n:num) =
               (g:num) EXP (y:num) MOD (n:num)
               ==> (x:num) = (y:num)) /\
          ((!(x:num).
                ~((x:num) IN
                  {(i:num) | (i:num) < (phi:num->num) (n:num)})
                ==> (if (x:num) < (phi:num->num) (n:num)
                     then ((x:num) + (k:num)) MOD
                          (phi:num->num) (n:num)
                     else (x:num)) =
                    (x:num)) /\
           (!(x:num).
                (x:num) IN {(i:num) | (i:num) < (phi:num->num) (n:num)}
                ==> (if (x:num) < (phi:num->num) (n:num)
                     then ((x:num) + (k:num)) MOD
                          (phi:num->num) (n:num)
                     else (x:num)) IN
                    {(i:num) | (i:num) < (phi:num->num) (n:num)}) /\
           (!(x:num) (y:num).
                (x:num) IN {(i:num) | (i:num) < (phi:num->num) (n:num)} /\
                (y:num) IN {(i:num) | (i:num) < (phi:num->num) (n:num)} /\
                (if (x:num) < (phi:num->num) (n:num)
                 then ((x:num) + (k:num)) MOD (phi:num->num) (n:num)
                 else (x:num)) =
                (if (y:num) < (phi:num->num) (n:num)
                 then ((y:num) + (k:num)) MOD (phi:num->num) (n:num)
                 else (y:num))
                ==> (x:num) = (y:num))) /\
          (!(x:num).
               (x:num) IN {(i:num) | (i:num) < (phi:num->num) (n:num)}
               ==> (zolotarevu:num#num->num->num)
                   ((g:num) EXP (k:num),(n:num))
                   ((g:num) EXP (x:num) MOD (n:num)) =
                   (g:num) EXP
                   (if (x:num) < (phi:num->num) (n:num)
                    then ((x:num) + (k:num)) MOD (phi:num->num) (n:num)
                    else (x:num)) MOD
                   (n:num)) /\
          (!(y:num).
               ~((y:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (\(i:num). (g:num) EXP (i:num) MOD (n:num))
                 {(i:num) | (i:num) < (phi:num->num) (n:num)})
               ==> (zolotarevu:num#num->num->num)
                   ((g:num) EXP (k:num),(n:num))
                   (y:num) =
                   (y:num)) [30]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM; IMP_CONJ]),5,9,8,7,12,29;
          (FINITE:(num->bool)->bool)
          {(i:num) | (i:num) < (phi:num->num) (n:num)} /\
          (!(x:num) (y:num).
               (x:num) IN {(i:num) | (i:num) < (phi:num->num) (n:num)} /\
               (y:num) IN {(i:num) | (i:num) < (phi:num->num) (n:num)} /\
               (\(i:num). (g:num) EXP (i:num) MOD (n:num)) (x:num) =
               (\(i:num). (g:num) EXP (i:num) MOD (n:num)) (y:num)
               ==> (x:num) = (y:num)) /\
          (\(i:num).
               if (i:num) < (phi:num->num) (n:num)
               then ((i:num) + (k:num)) MOD (phi:num->num) (n:num)
               else (i:num)) permutes
          {(i:num) | (i:num) < (phi:num->num) (n:num)} /\
          (!(x:num).
               (x:num) IN {(i:num) | (i:num) < (phi:num->num) (n:num)}
               ==> (zolotarevu:num#num->num->num)
                   ((g:num) EXP (k:num),(n:num))
                   ((\(i:num). (g:num) EXP (i:num) MOD (n:num))
                   (x:num)) =
                   (\(i:num). (g:num) EXP (i:num) MOD (n:num))
                   ((\(i:num).
                         if (i:num) < (phi:num->num) (n:num)
                         then ((i:num) + (k:num)) MOD
                              (phi:num->num) (n:num)
                         else (i:num))
                   (x:num))) /\
          (!(y:num).
               ~((y:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (\(i:num). (g:num) EXP (i:num) MOD (n:num))
                 {(i:num) | (i:num) < (phi:num->num) (n:num)})
               ==> (zolotarevu:num#num->num->num)
                   ((g:num) EXP (k:num),(n:num))
                   (y:num) =
                   (y:num)) [31]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SIMP_TAC [FINITE_NUMSEG_LT; PERMUTES_FINITE_INJECTIVE])),5,9,8,7,12,30;
          ?(f:num->num) (s:num->bool).
              (FINITE:(num->bool)->bool) (s:num->bool) /\
              (!(x:num) (y:num).
                   (x:num) IN (s:num->bool) /\
                   (y:num) IN (s:num->bool) /\
                   (f:num->num) (x:num) = (f:num->num) (y:num)
                   ==> (x:num) = (y:num)) /\
              (\(i:num).
                   if (i:num) < (phi:num->num) (n:num)
                   then ((i:num) + (k:num)) MOD (phi:num->num) (n:num)
                   else (i:num)) permutes
              (s:num->bool) /\
              (!(x:num).
                   (x:num) IN (s:num->bool)
                   ==> (zolotarevu:num#num->num->num)
                       ((g:num) EXP (k:num),(n:num))
                       ((f:num->num) (x:num)) =
                       (f:num->num)
                       ((\(i:num).
                             if (i:num) < (phi:num->num) (n:num)
                             then ((i:num) + (k:num)) MOD
                                  (phi:num->num) (n:num)
                             else (i:num))
                       (x:num))) /\
              (!(y:num).
                   ~((y:num) IN
                     (IMAGE:(num->num)->(num->bool)->num->bool)
                     (f:num->num)
                     (s:num->bool))
                   ==> (zolotarevu:num#num->num->num)
                       ((g:num) EXP (k:num),(n:num))
                       (y:num) =
                       (y:num)) [32]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "\\i. (g EXP i) MOD n"; parse_term "{i | i < phi n}"])),5,9,8,7,12,31;
          (evenperm:(num->num)->bool)
          ((zolotarevu:num#num->num->num)
          ((g:num) EXP (k:num),(n:num))) =
          (evenperm:(num->num)->bool)
          (\(i:num).
               if (i:num) < (phi:num->num) (n:num)
               then ((i:num) + (k:num)) MOD (phi:num->num) (n:num)
               else (i:num)) [33]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EVENPERM_TRANSFER),5,9,8,7,12,32;
          ((phi:num->num) (n:num) = 0 \/
           (ODD:num->bool) ((phi:num->num) (n:num)) \/
           (EVEN:num->bool) (k:num)) =
          (EVEN:num->bool) (k:num) [34]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC [GSYM NOT_EVEN; EVEN_PHI; PHI_EQ_0]),5,9,8,7,12;
          (evenperm:(num->num)->bool)
          (\(i:num).
               if (i:num) < (phi:num->num) (n:num)
               then ((i:num) + (k:num)) MOD (phi:num->num) (n:num)
               else (i:num)) =
          (EVEN:num->bool) (k:num) [35]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [EVENPERM_CYCLIC_N]),5,9,8,7,12,34;
          (evenperm:(num->num)->bool)
          ((zolotarevu:num#num->num->num)
          ((g:num) EXP (k:num),(n:num))) =
          (evenperm:(num->num)->bool)
          (\(i:num).
               if (i:num) < (phi:num->num) (n:num)
               then ((i:num) + (k:num)) MOD (phi:num->num) (n:num)
               else (i:num)) /\
          (evenperm:(num->num)->bool)
          (\(i:num).
               if (i:num) < (phi:num->num) (n:num)
               then ((i:num) + (k:num)) MOD (phi:num->num) (n:num)
               else (i:num)) =
          (EVEN:num->bool) (k:num) [36]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),5,9,8,7,12,33,35;
          (evenperm:(num->num)->bool)
          ((zolotarevu:num#num->num->num)
          ((g:num) EXP (k:num),(n:num))) =
          (EVEN:num->bool) (k:num) [37]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (TRANS_TAC EQ_TRANS
  (parse_term "evenperm(\\i. if i < phi n then (i + k) MOD phi n else i)")),5,9,8,7,12,36;
          (evenperm:(num->num)->bool)
          ((zolotarevu:num#num->num->num)
          ((g:num) EXP (k:num),(n:num))) =
          (?(x:num).
               ((x:num) EXP 2 == (g:num) EXP (k:num))
               ((num_mod:num->num->num->bool) (n:num))) [38]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [QUADRATIC_RESIDUE_MODULO_PRIMITIVE_POWER]),5,9,8,7,12,37;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ALL_TAC),5,9,8,7,12,38;
        ~(num_coprime:num#num->bool) ((n:num),(g:num))
        ==> (evenperm:(num->num)->bool)
            ((zolotarevu:num#num->num->num)
            ((g:num) EXP (k:num),(n:num))) =
            (?(x:num).
                 ((x:num) EXP 2 == (g:num) EXP (k:num))
                 ((num_mod:num->num->num->bool) (n:num))) [39]
        proof
          assume ~(num_coprime:num#num->bool) ((n:num),(g:num)) [40];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [ORDER_EQ_0; COPRIME_SYM; PHI_EQ_0]),5,9,8,7,40;
        (evenperm:(num->num)->bool)
        ((zolotarevu:num#num->num->num) ((g:num) EXP (k:num),(n:num))) =
        (?(x:num).
             ((x:num) EXP 2 == (g:num) EXP (k:num))
             ((num_mod:num->num->num->bool) (n:num))) [41]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "coprime(n:num,g)")),5,9,8,7,11,39;
        (evenperm:(num->num)->bool)
        ((zolotarevu:num#num->num->num)
        ((g:num) EXP (k:num) MOD (n:num),(n:num))) =
        (?(x:num).
             (x:num) EXP 2 MOD (n:num) =
             (g:num) EXP (k:num) MOD (n:num)) [42]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [GSYM CONG; ZOLATAREVU_MOD]),5,9,8,7,41;
        (a:num) MOD (n:num) = (g:num) EXP (k:num) MOD (n:num)
        ==> (evenperm:(num->num)->bool)
            ((zolotarevu:num#num->num->num)
            ((a:num) MOD (n:num),(n:num))) =
            (?(x:num). (x:num) EXP 2 MOD (n:num) = (a:num) MOD (n:num)) [43]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),5,9,8,7,42;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM ZOLATAREVU_MOD]),5,9,8,7,43;
      !(m:num).
          (a:num) MOD (n:num) = (g:num) EXP (m:num) MOD (n:num)
          ==> (evenperm:(num->num)->bool)
              ((zolotarevu:num#num->num->num) ((a:num),(n:num))) =
              (?(x:num).
                   (x:num) EXP 2 MOD (n:num) = (a:num) MOD (n:num)) [44]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "k:num")),5,9,8,7,10;
      ((order:num->num->num) (n:num) (g:num) = (phi:num->num) (n:num) /\
       (num_coprime:num#num->bool) ((a:num),(n:num))
       ==> (?(m:num).
                ((a:num) == (g:num) EXP (m:num))
                ((num_mod:num->num->num->bool) (n:num))))
      ==> (evenperm:(num->num)->bool)
          ((zolotarevu:num#num->num->num) ((a:num),(n:num))) =
          (?(x:num).
               ((x:num) EXP 2 == (a:num))
               ((num_mod:num->num->num->bool) (n:num))) [45]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [CONG; LEFT_IMP_EXISTS_THM]),5,9,8,7,44;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC
  (SPECL [parse_term "n:num"; parse_term "g:num"; parse_term "a:num"]
     PRIMITIVE_ROOT_SURJECTIVE_ALT)),5,9,8,7,45;
    3 <= (n:num) /\
    (num_coprime:num#num->bool) ((a:num),(n:num)) /\
    (?(g:num).
         (order:num->num->num) (n:num) (g:num) = (phi:num->num) (n:num))
    ==> (evenperm:(num->num)->bool)
        ((zolotarevu:num#num->num->num) ((a:num),(n:num))) =
        (?(x:num).
             ((x:num) EXP 2 == (a:num))
             ((num_mod:num->num->num->bool) (n:num))) [46]
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),5,6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [ARITH]),5,46;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),2,4;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence characterize zolotarev for odd prime powers p^k by induction,       *)
(* splitting the case of p^{k+1} into the units (covered by zolotarevu)      *)
(* and the non-units, which are just the p^k cases multiplied by p.          *)
(* ------------------------------------------------------------------------- *)

let ZOLATAREV_EQ_ZOLATAREVU = Miz3_inline.prove
 (`!a p. prime p ==> zolotarev(a,p) = zolotarevu(a,p)`,
  ("@binding:Examples/zolotarev.ml:130:4:ZOLATAREV_EQ_ZOLATAREVU:0", {miz|forall a p. prime p ==> zolotarev (a,p) = zolotarevu (a,p)
proof
  let a p be num;
  assume prime p [hyp];
  forall x.
      (if x < p then (a * x) MOD p else x) =
      (if coprime (x,p) /\ x < p then (a * x) MOD p else x) [sufficient]
  proof
    now [sufficient2]
      let n be num;
      thus (if n < p then (a * n) MOD p else n) =
      (if coprime (n,p) /\ n < p then (a * n) MOD p else n)
      proof
        cases;
        suppose n < p [case_hyp];
          (a * n) MOD p = (if coprime (n,p) then (a * n) MOD p else n) [sufficient3]
          proof
            (a * n) MOD p = (if coprime (p,n) then (a * n) MOD p else n) [sufficient4]
            proof
              (a * n) MOD p = (if ~(p divides n) then (a * n) MOD p else n) [sufficient5]
              proof
                (a * n) MOD p = (if p divides n then n else (a * n) MOD p) [sufficient6]
                proof
                  cases;
                  suppose p divides n [case_hyp2];
                    (a * n) MOD p = n [reduced]
                    proof
                      1 <= p /\ p <= n \/ n = 0 [fact] by MATCH_MP DIVIDES_LE_STRONG, case_hyp2;
                      1 <= p /\ p <= n \/ n = 0 ==> (a * n) MOD p = n [sufficient7]
                      proof
                        now [first]
                          assume 1 <= p [hyp2];
                          assume p <= n [hyp3];
                          thus (a * n) MOD p = n by ASM_ARITH_TAC, hyp, case_hyp, hyp2, hyp3;
                        end;
                        now [second]
                          assume n = 0 [hyp4];
                          thus (a * n) MOD p = n by ASM_REWRITE_TAC [MULT_CLAUSES; MOD_0], hyp4;
                        end;
                      qed by STRIP_TAC, hyp, case_hyp, first, second;
                    qed by MATCH_MP_TAC, sufficient7, fact;
                  qed by REWRITE_TAC, case_hyp2, reduced;
                  suppose ~(p divides n) [case_hyp3];
                  qed by REWRITE_TAC, case_hyp3;
                end;
              qed by REWRITE_TAC [COND_SWAP], sufficient6;
            qed by ASM_SIMP_TAC [PRIME_COPRIME_EQ], hyp, case_hyp, sufficient5;
          qed by ONCE_REWRITE_TAC [COPRIME_SYM], sufficient4;
        qed by ASM_REWRITE_TAC [], hyp, case_hyp, sufficient3;
        suppose ~(n < p) [case_hyp4];
        qed by ASM_REWRITE_TAC [], case_hyp4;
      end;
    end;
  qed by X_GEN_TAC `n:num`, hyp, sufficient2;
qed by REWRITE_TAC [zolotarev; zolotarevu; FUN_EQ_THM], sufficient;
|miz}));;

let ZOLOTAREV_1 = Miz3_inline.prove
 (`!a. zolotarev(a,1) = I`,
  ("@binding:Examples/zolotarev.ml:140:4:ZOLOTAREV_1:0", {miz|forall a. zolotarev (a,1) = I
proof
  forall a x. zolotarev (a,1) x = x [sufficient]
  proof
    let a x be num;
    (if x = 0 then 0 else x) = x [sufficient2] by MESON_TAC [];
  qed by SIMP_TAC
    [zolotarev; ARITH_RULE `m < 1 <=> m = 0`; MULT_CLAUSES; MOD_0], sufficient2;
qed by REWRITE_TAC [FUN_EQ_THM; I_DEF], sufficient;
|miz}));;

let JACOBI_EQ_ZOLOTAREV_PRIMEPOW = Miz3_inline.prove
 (`!a p k.
        prime p /\ ODD p /\ coprime(a,p)
        ==> real_of_int(jacobi(a,p EXP k)) = sign(zolotarev(a,p EXP k))`,
  ("@binding:Examples/zolotarev.ml:146:4:JACOBI_EQ_ZOLOTAREV_PRIMEPOW:0", {miz|!(a:num) (p:num) (k:num).
    (prime:num->bool) (p:num) /\
    (ODD:num->bool) (p:num) /\
    (num_coprime:num#num->bool) ((a:num),(p:num))
    ==> (real_of_int:int->real)
        ((jacobi:num#num->int) ((a:num),(p:num) EXP (k:num))) =
        (sign:(num->num)->real)
        ((zolotarev:num#num->num->num) ((a:num),(p:num) EXP (k:num))) [1]
proof
  !(a:num) (p:num).
      (prime:num->bool) (p:num) /\
      (ODD:num->bool) (p:num) /\
      (num_coprime:num#num->bool) ((a:num),(p:num))
      ==> (!(k:num).
               (real_of_int:int->real)
               ((jacobi:num#num->int) ((a:num),(p:num) EXP (k:num))) =
               (sign:(num->num)->real)
               ((zolotarev:num#num->num->num)
               ((a:num),(p:num) EXP (k:num)))) [2]
  proof
    let a p be num;
    (p:num) = 0
    ==> (prime:num->bool) (p:num) /\
        (ODD:num->bool) (p:num) /\
        (num_coprime:num#num->bool) ((a:num),(p:num))
    ==> (!(k:num).
             (real_of_int:int->real)
             ((jacobi:num#num->int) ((a:num),(p:num) EXP (k:num))) =
             (sign:(num->num)->real)
             ((zolotarev:num#num->num->num)
             ((a:num),(p:num) EXP (k:num)))) [3]
    proof
      assume (p:num) = 0 [4];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [PRIME_0]),4;
    ~((p:num) = 0)
    ==> (prime:num->bool) (p:num) /\
        (ODD:num->bool) (p:num) /\
        (num_coprime:num#num->bool) ((a:num),(p:num))
    ==> (!(k:num).
             (real_of_int:int->real)
             ((jacobi:num#num->int) ((a:num),(p:num) EXP (k:num))) =
             (sign:(num->num)->real)
             ((zolotarev:num#num->num->num)
             ((a:num),(p:num) EXP (k:num)))) [5]
    proof
      assume ~((p:num) = 0) [6];
      (num_coprime:num#num->bool) ((a:num),(p:num))
      ==> (ODD:num->bool) (p:num)
      ==> (prime:num->bool) (p:num)
      ==> (!(k:num).
               (real_of_int:int->real)
               ((jacobi:num#num->int) ((a:num),(p:num) EXP (k:num))) =
               (sign:(num->num)->real)
               ((zolotarev:num#num->num->num)
               ((a:num),(p:num) EXP (k:num)))) [7]
      proof
        assume (num_coprime:num#num->bool) ((a:num),(p:num)) [8];
        assume (ODD:num->bool) (p:num) [9];
        assume (prime:num->bool) (p:num) [10];
        !(k:num).
            (sign:(num->num)->real)
            ((zolotarev:num#num->num->num)
            ((a:num),(p:num) EXP (k:num))) =
            (real_pow:real->num->real)
            ((real_of_int:int->real)
            ((jacobi:num#num->int) ((a:num),(p:num))))
            (k:num)
            ==> (sign:(num->num)->real)
                ((zolotarev:num#num->num->num)
                ((a:num),(p:num) * (p:num) EXP (k:num))) =
                (real_mul:real->real->real)
                ((real_of_int:int->real)
                ((jacobi:num#num->int) ((a:num),(p:num))))
                ((real_pow:real->num->real)
                 ((real_of_int:int->real)
                 ((jacobi:num#num->int) ((a:num),(p:num))))
                (k:num)) [11]
        proof
          let k be num;
          !(i:num).
              (if (i:num) < (p:num) EXP (SUC:num->num) (k:num)
               then ((a:num) * (i:num)) MOD
                    (p:num) EXP (SUC:num->num) (k:num)
               else (i:num)) =
              (if (num_coprime:num#num->bool)
                  ((if (num_divides:num->num->bool) (p:num) (i:num)
                    then if (i:num) <
                            (p:num) EXP (SUC:num->num) (k:num)
                         then ((a:num) * (i:num)) MOD
                              (p:num) EXP (SUC:num->num) (k:num)
                         else (i:num)
                    else (i:num)),
                   (p:num) EXP (SUC:num->num) (k:num)) /\
                  (if (num_divides:num->num->bool) (p:num) (i:num)
                   then if (i:num) < (p:num) EXP (SUC:num->num) (k:num)
                        then ((a:num) * (i:num)) MOD
                             (p:num) EXP (SUC:num->num) (k:num)
                        else (i:num)
                   else (i:num)) <
                  (p:num) EXP (SUC:num->num) (k:num)
               then ((a:num) *
                     (if (num_divides:num->num->bool) (p:num) (i:num)
                      then if (i:num) <
                              (p:num) EXP (SUC:num->num) (k:num)
                           then ((a:num) * (i:num)) MOD
                                (p:num) EXP (SUC:num->num) (k:num)
                           else (i:num)
                      else (i:num))) MOD
                    (p:num) EXP (SUC:num->num) (k:num)
               else if (num_divides:num->num->bool) (p:num) (i:num)
                    then if (i:num) <
                            (p:num) EXP (SUC:num->num) (k:num)
                         then ((a:num) * (i:num)) MOD
                              (p:num) EXP (SUC:num->num) (k:num)
                         else (i:num)
                    else (i:num)) [12]
          proof
            let i be num;
            (num_divides:num->num->bool) (p:num) (i:num)
            ==> (if (i:num) < (p:num) EXP (SUC:num->num) (k:num)
                 then ((a:num) * (i:num)) MOD
                      (p:num) EXP (SUC:num->num) (k:num)
                 else (i:num)) =
                (if (num_coprime:num#num->bool)
                    ((if (num_divides:num->num->bool) (p:num) (i:num)
                      then if (i:num) <
                              (p:num) EXP (SUC:num->num) (k:num)
                           then ((a:num) * (i:num)) MOD
                                (p:num) EXP (SUC:num->num) (k:num)
                           else (i:num)
                      else (i:num)),
                     (p:num) EXP (SUC:num->num) (k:num)) /\
                    (if (num_divides:num->num->bool) (p:num) (i:num)
                     then if (i:num) <
                             (p:num) EXP (SUC:num->num) (k:num)
                          then ((a:num) * (i:num)) MOD
                               (p:num) EXP (SUC:num->num) (k:num)
                          else (i:num)
                     else (i:num)) <
                    (p:num) EXP (SUC:num->num) (k:num)
                 then ((a:num) *
                       (if (num_divides:num->num->bool) (p:num) (i:num)
                        then if (i:num) <
                                (p:num) EXP (SUC:num->num) (k:num)
                             then ((a:num) * (i:num)) MOD
                                  (p:num) EXP (SUC:num->num) (k:num)
                             else (i:num)
                        else (i:num))) MOD
                      (p:num) EXP (SUC:num->num) (k:num)
                 else if (num_divides:num->num->bool) (p:num) (i:num)
                      then if (i:num) <
                              (p:num) EXP (SUC:num->num) (k:num)
                           then ((a:num) * (i:num)) MOD
                                (p:num) EXP (SUC:num->num) (k:num)
                           else (i:num)
                      else (i:num)) [13]
            proof
              assume (num_divides:num->num->bool) (p:num) (i:num) [14];
              (i:num) < (p:num) EXP (SUC:num->num) (k:num)
              ==> (if (i:num) < (p:num) EXP (SUC:num->num) (k:num)
                   then ((a:num) * (i:num)) MOD
                        (p:num) EXP (SUC:num->num) (k:num)
                   else (i:num)) =
                  (if (num_coprime:num#num->bool)
                      ((if (num_divides:num->num->bool) (p:num) (i:num)
                        then if (i:num) <
                                (p:num) EXP (SUC:num->num) (k:num)
                             then ((a:num) * (i:num)) MOD
                                  (p:num) EXP (SUC:num->num) (k:num)
                             else (i:num)
                        else (i:num)),
                       (p:num) EXP (SUC:num->num) (k:num)) /\
                      (if (num_divides:num->num->bool) (p:num) (i:num)
                       then if (i:num) <
                               (p:num) EXP (SUC:num->num) (k:num)
                            then ((a:num) * (i:num)) MOD
                                 (p:num) EXP (SUC:num->num) (k:num)
                            else (i:num)
                       else (i:num)) <
                      (p:num) EXP (SUC:num->num) (k:num)
                   then ((a:num) *
                         (if (num_divides:num->num->bool) (p:num)
                             (i:num)
                          then if (i:num) <
                                  (p:num) EXP (SUC:num->num) (k:num)
                               then ((a:num) * (i:num)) MOD
                                    (p:num) EXP (SUC:num->num) (k:num)
                               else (i:num)
                          else (i:num))) MOD
                        (p:num) EXP (SUC:num->num) (k:num)
                   else if (num_divides:num->num->bool) (p:num) (i:num)
                        then if (i:num) <
                                (p:num) EXP (SUC:num->num) (k:num)
                             then ((a:num) * (i:num)) MOD
                                  (p:num) EXP (SUC:num->num) (k:num)
                             else (i:num)
                        else (i:num)) [15]
              proof
                assume (i:num) < (p:num) EXP (SUC:num->num) (k:num) [16];
                ((a:num) * (i:num)) MOD
                (p:num) EXP (SUC:num->num) (k:num) =
                (if (num_coprime:num#num->bool) ((i:num),(p:num))
                 then ((a:num) *
                       ((a:num) * (i:num)) MOD
                       (p:num) EXP (SUC:num->num) (k:num)) MOD
                      (p:num) EXP (SUC:num->num) (k:num)
                 else ((a:num) * (i:num)) MOD
                      (p:num) EXP (SUC:num->num) (k:num)) [17]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [ONCE_REWRITE_RULE [COPRIME_SYM] PRIME_COPRIME_EQ]),6,10,9,8,14,16;
                ((a:num) * (i:num)) MOD
                (p:num) EXP (SUC:num->num) (k:num) =
                (if (num_coprime:num#num->bool)
                    ((a:num) * (i:num),
                     (p:num) EXP (SUC:num->num) (k:num))
                 then ((a:num) *
                       ((a:num) * (i:num)) MOD
                       (p:num) EXP (SUC:num->num) (k:num)) MOD
                      (p:num) EXP (SUC:num->num) (k:num)
                 else ((a:num) * (i:num)) MOD
                      (p:num) EXP (SUC:num->num) (k:num)) [18]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [COPRIME_REXP; NOT_SUC; COPRIME_LMUL]),6,10,9,8,14,16,17;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [COPRIME_LMOD; MOD_LT_EQ; EXP_EQ_0]),6,10,9,8,14,16,18;
              ~((i:num) < (p:num) EXP (SUC:num->num) (k:num))
              ==> (if (i:num) < (p:num) EXP (SUC:num->num) (k:num)
                   then ((a:num) * (i:num)) MOD
                        (p:num) EXP (SUC:num->num) (k:num)
                   else (i:num)) =
                  (if (num_coprime:num#num->bool)
                      ((if (num_divides:num->num->bool) (p:num) (i:num)
                        then if (i:num) <
                                (p:num) EXP (SUC:num->num) (k:num)
                             then ((a:num) * (i:num)) MOD
                                  (p:num) EXP (SUC:num->num) (k:num)
                             else (i:num)
                        else (i:num)),
                       (p:num) EXP (SUC:num->num) (k:num)) /\
                      (if (num_divides:num->num->bool) (p:num) (i:num)
                       then if (i:num) <
                               (p:num) EXP (SUC:num->num) (k:num)
                            then ((a:num) * (i:num)) MOD
                                 (p:num) EXP (SUC:num->num) (k:num)
                            else (i:num)
                       else (i:num)) <
                      (p:num) EXP (SUC:num->num) (k:num)
                   then ((a:num) *
                         (if (num_divides:num->num->bool) (p:num)
                             (i:num)
                          then if (i:num) <
                                  (p:num) EXP (SUC:num->num) (k:num)
                               then ((a:num) * (i:num)) MOD
                                    (p:num) EXP (SUC:num->num) (k:num)
                               else (i:num)
                          else (i:num))) MOD
                        (p:num) EXP (SUC:num->num) (k:num)
                   else if (num_divides:num->num->bool) (p:num) (i:num)
                        then if (i:num) <
                                (p:num) EXP (SUC:num->num) (k:num)
                             then ((a:num) * (i:num)) MOD
                                  (p:num) EXP (SUC:num->num) (k:num)
                             else (i:num)
                        else (i:num)) [19]
              proof
                assume ~((i:num) < (p:num) EXP (SUC:num->num) (k:num)) [20];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [COPRIME_LMOD; MOD_LT_EQ; EXP_EQ_0]),6,10,9,8,14,20;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "i < p EXP (SUC k)")),6,10,9,8,14,15,19;
            ~(num_divides:num->num->bool) (p:num) (i:num)
            ==> (if (i:num) < (p:num) EXP (SUC:num->num) (k:num)
                 then ((a:num) * (i:num)) MOD
                      (p:num) EXP (SUC:num->num) (k:num)
                 else (i:num)) =
                (if (num_coprime:num#num->bool)
                    ((if (num_divides:num->num->bool) (p:num) (i:num)
                      then if (i:num) <
                              (p:num) EXP (SUC:num->num) (k:num)
                           then ((a:num) * (i:num)) MOD
                                (p:num) EXP (SUC:num->num) (k:num)
                           else (i:num)
                      else (i:num)),
                     (p:num) EXP (SUC:num->num) (k:num)) /\
                    (if (num_divides:num->num->bool) (p:num) (i:num)
                     then if (i:num) <
                             (p:num) EXP (SUC:num->num) (k:num)
                          then ((a:num) * (i:num)) MOD
                               (p:num) EXP (SUC:num->num) (k:num)
                          else (i:num)
                     else (i:num)) <
                    (p:num) EXP (SUC:num->num) (k:num)
                 then ((a:num) *
                       (if (num_divides:num->num->bool) (p:num) (i:num)
                        then if (i:num) <
                                (p:num) EXP (SUC:num->num) (k:num)
                             then ((a:num) * (i:num)) MOD
                                  (p:num) EXP (SUC:num->num) (k:num)
                             else (i:num)
                        else (i:num))) MOD
                      (p:num) EXP (SUC:num->num) (k:num)
                 else if (num_divides:num->num->bool) (p:num) (i:num)
                      then if (i:num) <
                              (p:num) EXP (SUC:num->num) (k:num)
                           then ((a:num) * (i:num)) MOD
                                (p:num) EXP (SUC:num->num) (k:num)
                           else (i:num)
                      else (i:num)) [21]
            proof
              assume ~(num_divides:num->num->bool) (p:num) (i:num) [22];
              (i:num) < (p:num) EXP (SUC:num->num) (k:num)
              ==> (if (i:num) < (p:num) EXP (SUC:num->num) (k:num)
                   then ((a:num) * (i:num)) MOD
                        (p:num) EXP (SUC:num->num) (k:num)
                   else (i:num)) =
                  (if (num_coprime:num#num->bool)
                      ((if (num_divides:num->num->bool) (p:num) (i:num)
                        then if (i:num) <
                                (p:num) EXP (SUC:num->num) (k:num)
                             then ((a:num) * (i:num)) MOD
                                  (p:num) EXP (SUC:num->num) (k:num)
                             else (i:num)
                        else (i:num)),
                       (p:num) EXP (SUC:num->num) (k:num)) /\
                      (if (num_divides:num->num->bool) (p:num) (i:num)
                       then if (i:num) <
                               (p:num) EXP (SUC:num->num) (k:num)
                            then ((a:num) * (i:num)) MOD
                                 (p:num) EXP (SUC:num->num) (k:num)
                            else (i:num)
                       else (i:num)) <
                      (p:num) EXP (SUC:num->num) (k:num)
                   then ((a:num) *
                         (if (num_divides:num->num->bool) (p:num)
                             (i:num)
                          then if (i:num) <
                                  (p:num) EXP (SUC:num->num) (k:num)
                               then ((a:num) * (i:num)) MOD
                                    (p:num) EXP (SUC:num->num) (k:num)
                               else (i:num)
                          else (i:num))) MOD
                        (p:num) EXP (SUC:num->num) (k:num)
                   else if (num_divides:num->num->bool) (p:num) (i:num)
                        then if (i:num) <
                                (p:num) EXP (SUC:num->num) (k:num)
                             then ((a:num) * (i:num)) MOD
                                  (p:num) EXP (SUC:num->num) (k:num)
                             else (i:num)
                        else (i:num)) [23]
              proof
                assume (i:num) < (p:num) EXP (SUC:num->num) (k:num) [24];
                ((a:num) * (i:num)) MOD
                (p:num) EXP (SUC:num->num) (k:num) =
                (if (num_coprime:num#num->bool) ((i:num),(p:num))
                 then ((a:num) * (i:num)) MOD
                      (p:num) EXP (SUC:num->num) (k:num)
                 else (i:num)) [25]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [ONCE_REWRITE_RULE [COPRIME_SYM] PRIME_COPRIME_EQ]),6,10,9,8,22,24;
                ((a:num) * (i:num)) MOD
                (p:num) EXP (SUC:num->num) (k:num) =
                (if (num_coprime:num#num->bool)
                    ((i:num),(p:num) EXP (SUC:num->num) (k:num))
                 then ((a:num) * (i:num)) MOD
                      (p:num) EXP (SUC:num->num) (k:num)
                 else (i:num)) [26]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [COPRIME_REXP; NOT_SUC; COPRIME_LMUL]),6,10,9,8,22,24,25;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [COPRIME_LMOD; MOD_LT_EQ; EXP_EQ_0]),6,10,9,8,22,24,26;
              ~((i:num) < (p:num) EXP (SUC:num->num) (k:num))
              ==> (if (i:num) < (p:num) EXP (SUC:num->num) (k:num)
                   then ((a:num) * (i:num)) MOD
                        (p:num) EXP (SUC:num->num) (k:num)
                   else (i:num)) =
                  (if (num_coprime:num#num->bool)
                      ((if (num_divides:num->num->bool) (p:num) (i:num)
                        then if (i:num) <
                                (p:num) EXP (SUC:num->num) (k:num)
                             then ((a:num) * (i:num)) MOD
                                  (p:num) EXP (SUC:num->num) (k:num)
                             else (i:num)
                        else (i:num)),
                       (p:num) EXP (SUC:num->num) (k:num)) /\
                      (if (num_divides:num->num->bool) (p:num) (i:num)
                       then if (i:num) <
                               (p:num) EXP (SUC:num->num) (k:num)
                            then ((a:num) * (i:num)) MOD
                                 (p:num) EXP (SUC:num->num) (k:num)
                            else (i:num)
                       else (i:num)) <
                      (p:num) EXP (SUC:num->num) (k:num)
                   then ((a:num) *
                         (if (num_divides:num->num->bool) (p:num)
                             (i:num)
                          then if (i:num) <
                                  (p:num) EXP (SUC:num->num) (k:num)
                               then ((a:num) * (i:num)) MOD
                                    (p:num) EXP (SUC:num->num) (k:num)
                               else (i:num)
                          else (i:num))) MOD
                        (p:num) EXP (SUC:num->num) (k:num)
                   else if (num_divides:num->num->bool) (p:num) (i:num)
                        then if (i:num) <
                                (p:num) EXP (SUC:num->num) (k:num)
                             then ((a:num) * (i:num)) MOD
                                  (p:num) EXP (SUC:num->num) (k:num)
                             else (i:num)
                        else (i:num)) [27]
              proof
                assume ~((i:num) < (p:num) EXP (SUC:num->num) (k:num)) [28];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [COPRIME_LMOD; MOD_LT_EQ; EXP_EQ_0]),6,10,9,8,22,28;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "i < p EXP (SUC k)")),6,10,9,8,22,23,27;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(p:num) divides i")),6,10,9,8,13,21;
          !(x:num).
              (if (x:num) < (p:num) EXP (SUC:num->num) (k:num)
               then ((a:num) * (x:num)) MOD
                    (p:num) EXP (SUC:num->num) (k:num)
               else (x:num)) =
              (if (num_coprime:num#num->bool)
                  ((if (num_divides:num->num->bool) (p:num) (x:num)
                    then if (x:num) <
                            (p:num) EXP (SUC:num->num) (k:num)
                         then ((a:num) * (x:num)) MOD
                              (p:num) EXP (SUC:num->num) (k:num)
                         else (x:num)
                    else (x:num)),
                   (p:num) EXP (SUC:num->num) (k:num)) /\
                  (if (num_divides:num->num->bool) (p:num) (x:num)
                   then if (x:num) < (p:num) EXP (SUC:num->num) (k:num)
                        then ((a:num) * (x:num)) MOD
                             (p:num) EXP (SUC:num->num) (k:num)
                        else (x:num)
                   else (x:num)) <
                  (p:num) EXP (SUC:num->num) (k:num)
               then ((a:num) *
                     (if (num_divides:num->num->bool) (p:num) (x:num)
                      then if (x:num) <
                              (p:num) EXP (SUC:num->num) (k:num)
                           then ((a:num) * (x:num)) MOD
                                (p:num) EXP (SUC:num->num) (k:num)
                           else (x:num)
                      else (x:num))) MOD
                    (p:num) EXP (SUC:num->num) (k:num)
               else if (num_divides:num->num->bool) (p:num) (x:num)
                    then if (x:num) <
                            (p:num) EXP (SUC:num->num) (k:num)
                         then ((a:num) * (x:num)) MOD
                              (p:num) EXP (SUC:num->num) (k:num)
                         else (x:num)
                    else (x:num)) [29]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "i:num")),6,10,9,8,12;
          (zolotarev:num#num->num->num)
          ((a:num),(p:num) EXP (SUC:num->num) (k:num)) =
          (zolotarevu:num#num->num->num)
          ((a:num),(p:num) EXP (SUC:num->num) (k:num)) o
          (\(i:num).
               if (num_divides:num->num->bool) (p:num) (i:num)
               then (zolotarev:num#num->num->num)
                    ((a:num),(p:num) EXP (SUC:num->num) (k:num))
                    (i:num)
               else (i:num)) [30]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM; o_THM; zolotarev; zolotarevu]),6,10,9,8,29;
          !(m:num).
              (num_divides:num->num->bool) (p:num)
              ((zolotarev:num#num->num->num)
               ((a:num),(p:num) EXP (SUC:num->num) (k:num))
              (m:num)) =
              (num_divides:num->num->bool) (p:num) (m:num) [31]
          proof
            let m be num;
            (m:num) < (p:num) EXP (SUC:num->num) (k:num)
            ==> (num_divides:num->num->bool) (p:num)
                (((a:num) * (m:num)) MOD
                 (p:num) EXP (SUC:num->num) (k:num)) =
                (num_divides:num->num->bool) (p:num) (m:num) [32]
            proof
              assume (m:num) < (p:num) EXP (SUC:num->num) (k:num) [33];
              (num_coprime:num#num->bool)
              (((a:num) * (m:num)) MOD
               (p:num) EXP (SUC:num->num) (k:num),
               (p:num)) =
              (num_coprime:num#num->bool) ((m:num),(p:num)) [34]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [COPRIME_REXP; COPRIME_LMOD; NOT_SUC; COPRIME_LMUL]),6,10,9,8,33;
              ~(num_divides:num->num->bool) (p:num)
               (((a:num) * (m:num)) MOD
                (p:num) EXP (SUC:num->num) (k:num)) =
              ~(num_divides:num->num->bool) (p:num) (m:num) [35]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [ONCE_REWRITE_RULE [COPRIME_SYM] (GSYM PRIME_COPRIME_EQ)]),6,10,9,8,33,34;
              (num_divides:num->num->bool) (p:num)
              (((a:num) * (m:num)) MOD
               (p:num) EXP (SUC:num->num) (k:num)) =
              (num_divides:num->num->bool) (p:num) (m:num) [36]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC I [TAUT (parse_term "(p <=> q) <=> (~p <=> ~q)")]),6,10,9,8,33,35;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,10,9,8,33,36;
            ~((m:num) < (p:num) EXP (SUC:num->num) (k:num))
            ==> (num_divides:num->num->bool) (p:num) (m:num) =
                (num_divides:num->num->bool) (p:num) (m:num) [37]
            proof
              assume ~((m:num) < (p:num) EXP (SUC:num->num) (k:num)) [38];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,10,9,8,38;
            (num_divides:num->num->bool) (p:num)
            (if (m:num) < (p:num) EXP (SUC:num->num) (k:num)
             then ((a:num) * (m:num)) MOD
                  (p:num) EXP (SUC:num->num) (k:num)
             else (m:num)) =
            (num_divides:num->num->bool) (p:num) (m:num) [39]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (COND_CASES_TAC),6,10,9,8,32,37;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [zolotarev]),6,10,9,8,39;
          !(x:num).
              (num_divides:num->num->bool) (p:num)
              ((zolotarev:num#num->num->num)
               ((a:num),(p:num) EXP (SUC:num->num) (k:num))
              (x:num)) =
              (num_divides:num->num->bool) (p:num) (x:num) [40]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "m:num")),6,10,9,8,31;
          (permutation:(num->num)->bool)
          (\(i:num).
               (zolotarev:num#num->num->num)
               ((a:num),(p:num) EXP (SUC:num->num) (k:num))
               (i:num)) /\
          (!(x:num).
               (num_divides:num->num->bool) (p:num)
               ((\(i:num).
                     (zolotarev:num#num->num->num)
                     ((a:num),(p:num) EXP (SUC:num->num) (k:num))
                     (i:num))
               (x:num)) =
               (num_divides:num->num->bool) (p:num) (x:num)) [41]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [ETA_AX; PERMUTATION_ZOLOTAREV; COPRIME_REXP])),6,10,9,8,40;
          (permutation:(num->num)->bool)
          (\(i:num).
               if (num_divides:num->num->bool) (p:num) (i:num)
               then (zolotarev:num#num->num->num)
                    ((a:num),(p:num) EXP (SUC:num->num) (k:num))
                    (i:num)
               else (i:num)) [42]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC PERMUTATION_RESTRICT),6,10,9,8,41;
          (num_coprime:num#num->bool) ((p:num),(a:num)) [43]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [COPRIME_SYM]),6,10,9,8;
          3 <= (p:num) EXP 1 [44]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [ODD_PRIME; EXP_1]),6,10,9,8;
          if (p:num) = 0 then (T:bool) else (T:bool) [45]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [COND_ID]),6,10,9,8;
          if (p:num) = 0 then ~(1 = 0) else (T:bool) [46]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (CONV_TAC NUM_REDUCE_CONV),6,10,9,8,45;
          (p:num) EXP 1 <= (p:num) EXP (SUC:num->num) (k:num) [47]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [LE_EXP; NOT_SUC; ARITH_RULE (parse_term "1 <= SUC k")]),6,10,9,8,46;
          3 <= (p:num) EXP 1 /\
          (p:num) EXP 1 <= (p:num) EXP (SUC:num->num) (k:num) [48]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),6,10,9,8,44,47;
          3 <= (p:num) EXP (SUC:num->num) (k:num) [49]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (TRANS_TAC LE_TRANS (parse_term "p EXP 1")),6,10,9,8,48;
          (p:num) EXP (SUC:num->num) (k:num) = 0 \/
          (p:num) EXP (SUC:num->num) (k:num) = 2 \/
          (p:num) EXP (SUC:num->num) (k:num) = 4 \/
          (?(p':num) (k':num).
               (prime:num->bool) (p':num) /\
               3 <= (p':num) /\
               ((p:num) EXP (SUC:num->num) (k:num) =
                (p':num) EXP (k':num) \/
                (p:num) EXP (SUC:num->num) (k:num) =
                2 * (p':num) EXP (k':num))) [50]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [ODD_PRIME]),6,10,9,8;
          ?(g:num).
              (order:num->num->num)
              ((p:num) EXP (SUC:num->num) (k:num))
              (g:num) =
              (phi:num->num) ((p:num) EXP (SUC:num->num) (k:num)) [51]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [PRIMITIVE_ROOT_EXISTS]),6,10,9,8,50;
          3 <= (p:num) EXP (SUC:num->num) (k:num) /\
          (?(g:num).
               (order:num->num->num)
               ((p:num) EXP (SUC:num->num) (k:num))
               (g:num) =
               (phi:num->num) ((p:num) EXP (SUC:num->num) (k:num))) [52]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),6,10,9,8,49,51;
          3 <= (p:num) EXP (SUC:num->num) (k:num) /\
          (num_coprime:num#num->bool)
          ((a:num),(p:num) EXP (SUC:num->num) (k:num)) /\
          (?(g:num).
               (order:num->num->num)
               ((p:num) EXP (SUC:num->num) (k:num))
               (g:num) =
               (phi:num->num) ((p:num) EXP (SUC:num->num) (k:num))) [53]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [COPRIME_REXP]),6,10,9,8,52;
          (evenperm:(num->num)->bool)
          ((zolotarevu:num#num->num->num)
          ((a:num),(p:num) EXP (SUC:num->num) (k:num))) =
          (?(x:num).
               ((x:num) EXP 2 == (a:num))
               ((num_mod:num->num->num->bool)
               ((p:num) EXP (SUC:num->num) (k:num)))) [54]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC ZOLOTAREVU_PRIMITIVE),6,10,9,8,53;
          (?(x:num).
               ((x:num) EXP 2 == (a:num))
               ((num_mod:num->num->num->bool)
               ((p:num) EXP (SUC:num->num) (k:num)))) =
          (?(x:num).
               ((x:num) EXP 2 == (a:num))
               ((num_mod:num->num->num->bool) (p:num)))
          ==> (evenperm:(num->num)->bool)
              ((zolotarevu:num#num->num->num)
              ((a:num),(p:num) EXP (SUC:num->num) (k:num))) =
              (?(x:num).
                   ((x:num) EXP 2 == (a:num))
                   ((num_mod:num->num->num->bool) (p:num))) [55]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),6,10,9,8,54;
          ((num_coprime:num#num->bool) ((p:num),(a:num))
           ==> (?(x:num).
                    ((x:num) EXP 2 == (a:num))
                    ((num_mod:num->num->num->bool)
                    ((p:num) EXP (SUC:num->num) (k:num)))) =
               (?(x:num).
                    ((x:num) EXP 2 == (a:num))
                    ((num_mod:num->num->num->bool) (p:num))))
          ==> (evenperm:(num->num)->bool)
              ((zolotarevu:num#num->num->num)
              ((a:num),(p:num) EXP (SUC:num->num) (k:num))) =
              (?(x:num).
                   ((x:num) EXP 2 == (a:num))
                   ((num_mod:num->num->num->bool) (p:num))) [56]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ANTS_TAC),6,10,9,8,43,55;
          ((ODD:num->bool) (p:num) /\
           (num_coprime:num#num->bool) ((p:num),(a:num))
           ==> (?(x:num).
                    ((x:num) EXP 2 == (a:num))
                    ((num_mod:num->num->num->bool)
                    ((p:num) EXP (SUC:num->num) (k:num)))) =
               ((SUC:num->num) (k:num) = 0 \/
                (?(x:num).
                     ((x:num) EXP 2 == (a:num))
                     ((num_mod:num->num->num->bool) (p:num)))))
          ==> (evenperm:(num->num)->bool)
              ((zolotarevu:num#num->num->num)
              ((a:num),(p:num) EXP (SUC:num->num) (k:num))) =
              (?(x:num).
                   ((x:num) EXP 2 == (a:num))
                   ((num_mod:num->num->num->bool) (p:num))) [57]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [NOT_SUC]),6,10,9,8,56;
          (evenperm:(num->num)->bool)
          ((zolotarevu:num#num->num->num)
          ((a:num),(p:num) EXP (SUC:num->num) (k:num))) =
          (?(x:num).
               ((x:num) EXP 2 == (a:num))
               ((num_mod:num->num->num->bool) (p:num))) [58] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC
  (ISPECL [parse_term "p:num"; parse_term "a:num"; parse_term "SUC k"]
     QUADRATIC_RESIDUE_MODULO_ODD_POWER)),6,10,9,8,57;
          (COND:bool->real->real->real)
          ((evenperm:(num->num)->bool)
          ((zolotarevu:num#num->num->num)
          ((a:num),(p:num) EXP (SUC:num->num) (k:num)))) =
          (COND:bool->real->real->real)
          (?(x:num).
               ((x:num) EXP 2 == (a:num))
               ((num_mod:num->num->num->bool) (p:num))) [59]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (AP_TERM_TAC),6,10,9,8,58;
          (COND:bool->real->real->real)
          ((evenperm:(num->num)->bool)
          ((zolotarevu:num#num->num->num)
          ((a:num),(p:num) EXP (SUC:num->num) (k:num))))
          ((real_of_num:num->real)1) =
          (COND:bool->real->real->real)
          (?(x:num).
               ((x:num) EXP 2 == (a:num))
               ((num_mod:num->num->num->bool) (p:num)))
          ((real_of_num:num->real)1) [60]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (AP_THM_TAC),6,10,9,8,59;
          (if (evenperm:(num->num)->bool)
              ((zolotarevu:num#num->num->num)
              ((a:num),(p:num) EXP (SUC:num->num) (k:num)))
           then (real_of_num:num->real)1
           else (real_neg:real->real) ((real_of_num:num->real)1)) =
          (if ?(x:num).
                  ((x:num) EXP 2 == (a:num))
                  ((num_mod:num->num->num->bool) (p:num))
           then (real_of_num:num->real)1
           else (real_neg:real->real) ((real_of_num:num->real)1)) [61]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (AP_THM_TAC),6,10,9,8,60;
          (sign:(num->num)->real)
          ((zolotarevu:num#num->num->num)
          ((a:num),(p:num) EXP (SUC:num->num) (k:num))) =
          (if ?(x:num).
                  ((x:num) EXP 2 == (a:num))
                  ((num_mod:num->num->num->bool) (p:num))
           then (real_of_int:int->real) ((int_of_num:num->int)1)
           else (real_of_int:int->real)
                ((int_neg:int->int) ((int_of_num:num->int)1))) [62]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [sign; int_neg_th; int_of_num_th]),6,10,9,8,61;
          (sign:(num->num)->real)
          ((zolotarevu:num#num->num->num)
          ((a:num),(p:num) EXP (SUC:num->num) (k:num))) =
          (real_of_int:int->real)
          (if ?(x:num).
                  ((x:num) EXP 2 == (a:num))
                  ((num_mod:num->num->num->bool) (p:num))
           then (int_of_num:num->int)1
           else (int_neg:int->int) ((int_of_num:num->int)1)) [63]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [COND_RAND]),6,10,9,8,62;
          (sign:(num->num)->real)
          ((zolotarevu:num#num->num->num)
          ((a:num),(p:num) EXP (SUC:num->num) (k:num))) =
          (real_of_int:int->real)
          (if ~(num_divides:num->num->bool) (p:num) (a:num)
           then if ?(x:num).
                       ((x:num) EXP 2 == (a:num))
                       ((num_mod:num->num->num->bool) (p:num))
                then (int_of_num:num->int)1
                else (int_neg:int->int) ((int_of_num:num->int)1)
           else (int_of_num:num->int)0) [64]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [ONCE_REWRITE_RULE [COPRIME_SYM] (GSYM PRIME_COPRIME_EQ)]),6,10,9,8,63;
          (sign:(num->num)->real)
          ((zolotarevu:num#num->num->num)
          ((a:num),(p:num) EXP (SUC:num->num) (k:num))) =
          (real_of_int:int->real)
          (if (num_divides:num->num->bool) (p:num) (a:num)
           then (int_of_num:num->int)0
           else if ?(x:num).
                       ((x:num) EXP 2 == (a:num))
                       ((num_mod:num->num->num->bool) (p:num))
                then (int_of_num:num->int)1
                else (int_neg:int->int) ((int_of_num:num->int)1)) [65]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM COND_SWAP]),6,10,9,8,64;
          (sign:(num->num)->real)
          ((zolotarevu:num#num->num->num)
          ((a:num),(p:num) EXP (SUC:num->num) (k:num))) =
          (real_of_int:int->real)
          ((jacobi:num#num->int) ((a:num),(p:num))) [66]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [JACOBI_PRIME]),6,10,9,8,65;
          !(i:num).
              (i:num) < (p:num) EXP (k:num)
              ==> (if (p:num) * (i:num) <
                      (p:num) EXP (SUC:num->num) (k:num)
                   then ((a:num) * (p:num) * (i:num)) MOD
                        (p:num) EXP (SUC:num->num) (k:num)
                   else (p:num) * (i:num)) =
                  (p:num) * ((a:num) * (i:num)) MOD (p:num) EXP (k:num) [67]
          proof
            let i be num;
            (i:num) < (p:num) EXP (k:num)
            ==> (if (p:num) * (i:num) <
                    (p:num) EXP (SUC:num->num) (k:num)
                 then ((a:num) * (p:num) * (i:num)) MOD
                      (p:num) EXP (SUC:num->num) (k:num)
                 else (p:num) * (i:num)) =
                (p:num) * ((a:num) * (i:num)) MOD (p:num) EXP (k:num) [68]
            proof
              assume (i:num) < (p:num) EXP (k:num) [69];
              ((a:num) * (p:num) * (i:num)) MOD
              ((p:num) * (p:num) EXP (k:num)) =
              (p:num) * ((a:num) * (i:num)) MOD (p:num) EXP (k:num) [70]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (MESON_TAC [MOD_MULT2; MULT_AC]),6,10,9,8,69;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LT_MULT_LCANCEL; EXP]),6,10,9,8,69,70;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_TAC),6,10,9,8,68;
          !(x:num).
              (x:num) < (p:num) EXP (k:num)
              ==> (if (p:num) * (x:num) <
                      (p:num) EXP (SUC:num->num) (k:num)
                   then ((a:num) * (p:num) * (x:num)) MOD
                        (p:num) EXP (SUC:num->num) (k:num)
                   else (p:num) * (x:num)) =
                  (p:num) * ((a:num) * (x:num)) MOD (p:num) EXP (k:num) [71]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "i:num")),6,10,9,8,67;
          !(j:num).
              ~((j:num) IN
                (IMAGE:(num->num)->(num->bool)->num->bool)
                (\(x:num). (p:num) * (x:num))
                {(i:num) | (i:num) < (p:num) EXP (k:num)})
              ==> (if (num_divides:num->num->bool) (p:num) (j:num)
                   then if (j:num) < (p:num) EXP (SUC:num->num) (k:num)
                        then ((a:num) * (j:num)) MOD
                             (p:num) EXP (SUC:num->num) (k:num)
                        else (j:num)
                   else (j:num)) =
                  (j:num) [72]
          proof
            let j be num;
            (j:num) < (p:num) EXP (SUC:num->num) (k:num)
            ==> (num_divides:num->num->bool) (p:num) (j:num)
            ==> ~((j:num) IN
                  (IMAGE:(num->num)->(num->bool)->num->bool)
                  (\(x:num). (p:num) * (x:num))
                  {(i:num) | (i:num) < (p:num) EXP (k:num)})
            ==> ((a:num) * (j:num)) MOD
                (p:num) EXP (SUC:num->num) (k:num) =
                (j:num) [73]
            proof
              assume (j:num) < (p:num) EXP (SUC:num->num) (k:num) [74];
              assume (num_divides:num->num->bool) (p:num) (j:num) [75];
              !(x:num).
                  (j:num) = (p:num) * (x:num)
                  ==> (j:num) = (p:num) * (x:num) /\
                      (x:num) < (p:num) EXP (k:num) [76]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [LT_MULT_LCANCEL; EXP]),6,10,9,8,74;
              (?(x:num). (j:num) = (p:num) * (x:num))
              ==> (?(x:num).
                       (j:num) = (p:num) * (x:num) /\
                       (x:num) < (p:num) EXP (k:num)) [77]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),6,10,9,8,74,76;
              (?(x:num). (j:num) = (p:num) * (x:num))
              ==> (j:num) IN
                  (IMAGE:(num->num)->(num->bool)->num->bool)
                  (\(x:num). (p:num) * (x:num))
                  {(i:num) | (i:num) < (p:num) EXP (k:num)} [78]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM; IN_IMAGE]),6,10,9,8,74,77;
              (j:num) IN
              (IMAGE:(num->num)->(num->bool)->num->bool)
              (\(x:num). (p:num) * (x:num))
              {(i:num) | (i:num) < (p:num) EXP (k:num)} [79]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [divides]))),6,10,9,8,75,74,78;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "p ==> ~p ==> q"))),6,10,9,8,75,74,79;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),6,10,9,8,73;
          !(y:num).
              ~((y:num) IN
                (IMAGE:(num->num)->(num->bool)->num->bool)
                (\(x:num). (p:num) * (x:num))
                {(i:num) | (i:num) < (p:num) EXP (k:num)})
              ==> (if (num_divides:num->num->bool) (p:num) (y:num)
                   then if (y:num) < (p:num) EXP (SUC:num->num) (k:num)
                        then ((a:num) * (y:num)) MOD
                             (p:num) EXP (SUC:num->num) (k:num)
                        else (y:num)
                   else (y:num)) =
                  (y:num) [80]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "j:num")),6,10,9,8,72;
          (!(x:num).
               (x:num) < (p:num) EXP (k:num)
               ==> (if (p:num) * (x:num) <
                       (p:num) EXP (SUC:num->num) (k:num)
                    then ((a:num) * (p:num) * (x:num)) MOD
                         (p:num) EXP (SUC:num->num) (k:num)
                    else (p:num) * (x:num)) =
                   (p:num) *
                   ((a:num) * (x:num)) MOD (p:num) EXP (k:num)) /\
          (!(y:num).
               ~((y:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (\(x:num). (p:num) * (x:num))
                 {(i:num) | (i:num) < (p:num) EXP (k:num)})
               ==> (if (num_divides:num->num->bool) (p:num) (y:num)
                    then if (y:num) <
                            (p:num) EXP (SUC:num->num) (k:num)
                         then ((a:num) * (y:num)) MOD
                              (p:num) EXP (SUC:num->num) (k:num)
                         else (y:num)
                    else (y:num)) =
                   (y:num)) [81]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),6,10,9,8,71,80;
          (!(x:num).
               (x:num) IN {(i:num) | (i:num) < (p:num) EXP (k:num)}
               ==> (if (num_divides:num->num->bool) (p:num)
                       ((p:num) * (x:num))
                    then (zolotarev:num#num->num->num)
                         ((a:num),(p:num) EXP (SUC:num->num) (k:num))
                         ((p:num) * (x:num))
                    else (p:num) * (x:num)) =
                   (p:num) *
                   (zolotarev:num#num->num->num)
                   ((a:num),(p:num) EXP (k:num))
                   (x:num)) /\
          (!(y:num).
               ~((y:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (\(x:num). (p:num) * (x:num))
                 {(i:num) | (i:num) < (p:num) EXP (k:num)})
               ==> (if (num_divides:num->num->bool) (p:num) (y:num)
                    then (zolotarev:num#num->num->num)
                         ((a:num),(p:num) EXP (SUC:num->num) (k:num))
                         (y:num)
                    else (y:num)) =
                   (y:num)) [82]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC [DIVIDES_RMUL; DIVIDES_REFL; zolotarev; IN_ELIM_THM]),6,10,9,8,81;
          (!(x:num) (y:num).
               (x:num) IN {(i:num) | (i:num) < (p:num) EXP (k:num)} /\
               (y:num) IN {(i:num) | (i:num) < (p:num) EXP (k:num)} /\
               (p:num) * (x:num) = (p:num) * (y:num)
               ==> (x:num) = (y:num)) /\
          (!(x:num).
               (x:num) IN {(i:num) | (i:num) < (p:num) EXP (k:num)}
               ==> (if (num_divides:num->num->bool) (p:num)
                       ((p:num) * (x:num))
                    then (zolotarev:num#num->num->num)
                         ((a:num),(p:num) EXP (SUC:num->num) (k:num))
                         ((p:num) * (x:num))
                    else (p:num) * (x:num)) =
                   (p:num) *
                   (zolotarev:num#num->num->num)
                   ((a:num),(p:num) EXP (k:num))
                   (x:num)) /\
          (!(y:num).
               ~((y:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (\(x:num). (p:num) * (x:num))
                 {(i:num) | (i:num) < (p:num) EXP (k:num)})
               ==> (if (num_divides:num->num->bool) (p:num) (y:num)
                    then (zolotarev:num#num->num->num)
                         ((a:num),(p:num) EXP (SUC:num->num) (k:num))
                         (y:num)
                    else (y:num)) =
                   (y:num)) [83]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [EQ_MULT_LCANCEL]),6,10,9,8,82;
          (FINITE:(num->bool)->bool)
          {(i:num) | (i:num) < (p:num) EXP (k:num)} /\
          (!(x:num) (y:num).
               (x:num) IN {(i:num) | (i:num) < (p:num) EXP (k:num)} /\
               (y:num) IN {(i:num) | (i:num) < (p:num) EXP (k:num)} /\
               (\(x:num). (p:num) * (x:num)) (x:num) =
               (\(x:num). (p:num) * (x:num)) (y:num)
               ==> (x:num) = (y:num)) /\
          (zolotarev:num#num->num->num) ((a:num),(p:num) EXP (k:num)) permutes
          {(i:num) | (i:num) < (p:num) EXP (k:num)} /\
          (!(x:num).
               (x:num) IN {(i:num) | (i:num) < (p:num) EXP (k:num)}
               ==> (\(i:num).
                        if (num_divides:num->num->bool) (p:num) (i:num)
                        then (zolotarev:num#num->num->num)
                             ((a:num),
                              (p:num) EXP (SUC:num->num) (k:num))
                             (i:num)
                        else (i:num))
                   ((\(x:num). (p:num) * (x:num)) (x:num)) =
                   (\(x:num). (p:num) * (x:num))
                   ((zolotarev:num#num->num->num)
                    ((a:num),(p:num) EXP (k:num))
                   (x:num))) /\
          (!(y:num).
               ~((y:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (\(x:num). (p:num) * (x:num))
                 {(i:num) | (i:num) < (p:num) EXP (k:num)})
               ==> (\(i:num).
                        if (num_divides:num->num->bool) (p:num) (i:num)
                        then (zolotarev:num#num->num->num)
                             ((a:num),
                              (p:num) EXP (SUC:num->num) (k:num))
                             (i:num)
                        else (i:num))
                   (y:num) =
                   (y:num)) [84]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [FINITE_NUMSEG_LT; PERMUTES_ZOLOTAREV; COPRIME_REXP])),6,10,9,8,83;
          ?(s:num->bool).
              (FINITE:(num->bool)->bool) (s:num->bool) /\
              (!(x:num) (y:num).
                   (x:num) IN (s:num->bool) /\
                   (y:num) IN (s:num->bool) /\
                   (\(x:num). (p:num) * (x:num)) (x:num) =
                   (\(x:num). (p:num) * (x:num)) (y:num)
                   ==> (x:num) = (y:num)) /\
              (zolotarev:num#num->num->num)
              ((a:num),(p:num) EXP (k:num)) permutes
              (s:num->bool) /\
              (!(x:num).
                   (x:num) IN (s:num->bool)
                   ==> (\(i:num).
                            if (num_divides:num->num->bool) (p:num)
                               (i:num)
                            then (zolotarev:num#num->num->num)
                                 ((a:num),
                                  (p:num) EXP (SUC:num->num) (k:num))
                                 (i:num)
                            else (i:num))
                       ((\(x:num). (p:num) * (x:num)) (x:num)) =
                       (\(x:num). (p:num) * (x:num))
                       ((zolotarev:num#num->num->num)
                        ((a:num),(p:num) EXP (k:num))
                       (x:num))) /\
              (!(y:num).
                   ~((y:num) IN
                     (IMAGE:(num->num)->(num->bool)->num->bool)
                     (\(x:num). (p:num) * (x:num))
                     (s:num->bool))
                   ==> (\(i:num).
                            if (num_divides:num->num->bool) (p:num)
                               (i:num)
                            then (zolotarev:num#num->num->num)
                                 ((a:num),
                                  (p:num) EXP (SUC:num->num) (k:num))
                                 (i:num)
                            else (i:num))
                       (y:num) =
                       (y:num)) [85]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "{i | i < p EXP k}"))),6,10,9,8,84;
          ?(f:num->num) (s:num->bool).
              (FINITE:(num->bool)->bool) (s:num->bool) /\
              (!(x:num) (y:num).
                   (x:num) IN (s:num->bool) /\
                   (y:num) IN (s:num->bool) /\
                   (f:num->num) (x:num) = (f:num->num) (y:num)
                   ==> (x:num) = (y:num)) /\
              (zolotarev:num#num->num->num)
              ((a:num),(p:num) EXP (k:num)) permutes
              (s:num->bool) /\
              (!(x:num).
                   (x:num) IN (s:num->bool)
                   ==> (\(i:num).
                            if (num_divides:num->num->bool) (p:num)
                               (i:num)
                            then (zolotarev:num#num->num->num)
                                 ((a:num),
                                  (p:num) EXP (SUC:num->num) (k:num))
                                 (i:num)
                            else (i:num))
                       ((f:num->num) (x:num)) =
                       (f:num->num)
                       ((zolotarev:num#num->num->num)
                        ((a:num),(p:num) EXP (k:num))
                       (x:num))) /\
              (!(y:num).
                   ~((y:num) IN
                     (IMAGE:(num->num)->(num->bool)->num->bool)
                     (f:num->num)
                     (s:num->bool))
                   ==> (\(i:num).
                            if (num_divides:num->num->bool) (p:num)
                               (i:num)
                            then (zolotarev:num#num->num->num)
                                 ((a:num),
                                  (p:num) EXP (SUC:num->num) (k:num))
                                 (i:num)
                            else (i:num))
                       (y:num) =
                       (y:num)) [86]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\x:num. p * x"))),6,10,9,8,85;
          (sign:(num->num)->real)
          (\(i:num).
               if (num_divides:num->num->bool) (p:num) (i:num)
               then (zolotarev:num#num->num->num)
                    ((a:num),(p:num) EXP (SUC:num->num) (k:num))
                    (i:num)
               else (i:num)) =
          (sign:(num->num)->real)
          ((zolotarev:num#num->num->num) ((a:num),(p:num) EXP (k:num))) [87]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC SIGN_TRANSFER),6,10,9,8,86;
          (real_mul:real->real->real)
          ((sign:(num->num)->real)
          ((zolotarevu:num#num->num->num)
          ((a:num),(p:num) EXP (SUC:num->num) (k:num))))
          ((sign:(num->num)->real)
          (\(i:num).
               if (num_divides:num->num->bool) (p:num) (i:num)
               then (zolotarev:num#num->num->num)
                    ((a:num),(p:num) EXP (SUC:num->num) (k:num))
                    (i:num)
               else (i:num))) =
          (real_mul:real->real->real)
          ((real_of_int:int->real)
          ((jacobi:num#num->int) ((a:num),(p:num))))
          ((sign:(num->num)->real)
          ((zolotarev:num#num->num->num) ((a:num),(p:num) EXP (k:num)))) [88]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (BINOP_TAC),6,10,9,8,66,87;
          (sign:(num->num)->real)
          ((zolotarevu:num#num->num->num)
           ((a:num),(p:num) EXP (SUC:num->num) (k:num)) o
           (\(i:num).
                if (num_divides:num->num->bool) (p:num) (i:num)
                then (zolotarev:num#num->num->num)
                     ((a:num),(p:num) EXP (SUC:num->num) (k:num))
                     (i:num)
                else (i:num))) =
          (real_mul:real->real->real)
          ((sign:(num->num)->real)
          ((zolotarevu:num#num->num->num)
          ((a:num),(p:num) EXP (SUC:num->num) (k:num))))
          ((sign:(num->num)->real)
          (\(i:num).
               if (num_divides:num->num->bool) (p:num) (i:num)
               then (zolotarev:num#num->num->num)
                    ((a:num),(p:num) EXP (SUC:num->num) (k:num))
                    (i:num)
               else (i:num)))
          ==> (sign:(num->num)->real)
              ((zolotarevu:num#num->num->num)
               ((a:num),(p:num) EXP (SUC:num->num) (k:num)) o
               (\(i:num).
                    if (num_divides:num->num->bool) (p:num) (i:num)
                    then (zolotarev:num#num->num->num)
                         ((a:num),(p:num) EXP (SUC:num->num) (k:num))
                         (i:num)
                    else (i:num))) =
              (real_mul:real->real->real)
              ((real_of_int:int->real)
              ((jacobi:num#num->int) ((a:num),(p:num))))
              ((sign:(num->num)->real)
              ((zolotarev:num#num->num->num)
              ((a:num),(p:num) EXP (k:num)))) [89]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),6,10,9,8,88;
          ((permutation:(num->num)->bool)
           (\(i:num).
                if (num_divides:num->num->bool) (p:num) (i:num)
                then (zolotarev:num#num->num->num)
                     ((a:num),(p:num) EXP (SUC:num->num) (k:num))
                     (i:num)
                else (i:num))
           ==> (sign:(num->num)->real)
               ((zolotarevu:num#num->num->num)
                ((a:num),(p:num) EXP (SUC:num->num) (k:num)) o
                (\(i:num).
                     if (num_divides:num->num->bool) (p:num) (i:num)
                     then (zolotarev:num#num->num->num)
                          ((a:num),(p:num) EXP (SUC:num->num) (k:num))
                          (i:num)
                     else (i:num))) =
               (real_mul:real->real->real)
               ((sign:(num->num)->real)
               ((zolotarevu:num#num->num->num)
               ((a:num),(p:num) EXP (SUC:num->num) (k:num))))
               ((sign:(num->num)->real)
               (\(i:num).
                    if (num_divides:num->num->bool) (p:num) (i:num)
                    then (zolotarev:num#num->num->num)
                         ((a:num),(p:num) EXP (SUC:num->num) (k:num))
                         (i:num)
                    else (i:num))))
          ==> (sign:(num->num)->real)
              ((zolotarevu:num#num->num->num)
               ((a:num),(p:num) EXP (SUC:num->num) (k:num)) o
               (\(i:num).
                    if (num_divides:num->num->bool) (p:num) (i:num)
                    then (zolotarev:num#num->num->num)
                         ((a:num),(p:num) EXP (SUC:num->num) (k:num))
                         (i:num)
                    else (i:num))) =
              (real_mul:real->real->real)
              ((real_of_int:int->real)
              ((jacobi:num#num->int) ((a:num),(p:num))))
              ((sign:(num->num)->real)
              ((zolotarev:num#num->num->num)
              ((a:num),(p:num) EXP (k:num)))) [90]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ANTS_TAC),6,10,9,8,42,89;
          ((permutation:(num->num)->bool)
           ((zolotarevu:num#num->num->num)
           ((a:num),(p:num) EXP (SUC:num->num) (k:num))) /\
           (permutation:(num->num)->bool)
           (\(i:num).
                if (num_divides:num->num->bool) (p:num) (i:num)
                then (zolotarev:num#num->num->num)
                     ((a:num),(p:num) EXP (SUC:num->num) (k:num))
                     (i:num)
                else (i:num))
           ==> (sign:(num->num)->real)
               ((zolotarevu:num#num->num->num)
                ((a:num),(p:num) EXP (SUC:num->num) (k:num)) o
                (\(i:num).
                     if (num_divides:num->num->bool) (p:num) (i:num)
                     then (zolotarev:num#num->num->num)
                          ((a:num),(p:num) EXP (SUC:num->num) (k:num))
                          (i:num)
                     else (i:num))) =
               (real_mul:real->real->real)
               ((sign:(num->num)->real)
               ((zolotarevu:num#num->num->num)
               ((a:num),(p:num) EXP (SUC:num->num) (k:num))))
               ((sign:(num->num)->real)
               (\(i:num).
                    if (num_divides:num->num->bool) (p:num) (i:num)
                    then (zolotarev:num#num->num->num)
                         ((a:num),(p:num) EXP (SUC:num->num) (k:num))
                         (i:num)
                    else (i:num))))
          ==> (sign:(num->num)->real)
              ((zolotarevu:num#num->num->num)
               ((a:num),(p:num) EXP (SUC:num->num) (k:num)) o
               (\(i:num).
                    if (num_divides:num->num->bool) (p:num) (i:num)
                    then (zolotarev:num#num->num->num)
                         ((a:num),(p:num) EXP (SUC:num->num) (k:num))
                         (i:num)
                    else (i:num))) =
              (real_mul:real->real->real)
              ((real_of_int:int->real)
              ((jacobi:num#num->int) ((a:num),(p:num))))
              ((sign:(num->num)->real)
              ((zolotarev:num#num->num->num)
              ((a:num),(p:num) EXP (k:num)))) [91]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [PERMUTATION_ZOLOTAREVU; COPRIME_REXP]),6,10,9,8,90;
          (sign:(num->num)->real)
          ((zolotarevu:num#num->num->num)
           ((a:num),(p:num) EXP (SUC:num->num) (k:num)) o
           (\(i:num).
                if (num_divides:num->num->bool) (p:num) (i:num)
                then (zolotarev:num#num->num->num)
                     ((a:num),(p:num) EXP (SUC:num->num) (k:num))
                     (i:num)
                else (i:num))) =
          (real_mul:real->real->real)
          ((real_of_int:int->real)
          ((jacobi:num#num->int) ((a:num),(p:num))))
          ((sign:(num->num)->real)
          ((zolotarev:num#num->num->num) ((a:num),(p:num) EXP (k:num)))) [92] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (W
  ((o) ((o) ((o) MP_TAC (PART_MATCH ((o) lhand rand) SIGN_COMPOSE)) lhand)
     snd)),6,10,9,8,91;
          (sign:(num->num)->real)
          ((zolotarev:num#num->num->num)
          ((a:num),(p:num) EXP (SUC:num->num) (k:num))) =
          (real_mul:real->real->real)
          ((real_of_int:int->real)
          ((jacobi:num#num->int) ((a:num),(p:num))))
          ((sign:(num->num)->real)
          ((zolotarev:num#num->num->num) ((a:num),(p:num) EXP (k:num)))) [93] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "zolotarev (a,p EXP SUC k) =\n    zolotarevu(a,p EXP SUC k) o\n    (\\i. if p divides i then zolotarev(a,p EXP SUC k) i else i)")
  SUBST1_TAC),6,10,9,8,30,92;
          (sign:(num->num)->real)
          ((zolotarev:num#num->num->num)
          ((a:num),(p:num) * (p:num) EXP (k:num))) =
          (real_mul:real->real->real)
          ((real_of_int:int->real)
          ((jacobi:num#num->int) ((a:num),(p:num))))
          ((sign:(num->num)->real)
          ((zolotarev:num#num->num->num) ((a:num),(p:num) EXP (k:num)))) [94]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [GSYM (CONJUNCT2 EXP)]),6,10,9,8,93;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),6,10,9,8,94;
        (sign:(num->num)->real)
        ((zolotarev:num#num->num->num) ((a:num),(p:num) EXP 0)) =
        (real_pow:real->num->real)
        ((real_of_int:int->real)
        ((jacobi:num#num->int) ((a:num),(p:num))))
        0 /\
        (!(k:num).
             (sign:(num->num)->real)
             ((zolotarev:num#num->num->num)
             ((a:num),(p:num) EXP (k:num))) =
             (real_pow:real->num->real)
             ((real_of_int:int->real)
             ((jacobi:num#num->int) ((a:num),(p:num))))
             (k:num)
             ==> (sign:(num->num)->real)
                 ((zolotarev:num#num->num->num)
                 ((a:num),(p:num) EXP (SUC:num->num) (k:num))) =
                 (real_pow:real->num->real)
                 ((real_of_int:int->real)
                 ((jacobi:num#num->int) ((a:num),(p:num))))
                 ((SUC:num->num) (k:num))) [95]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [EXP; ZOLOTAREV_1; real_pow; SIGN_I]),6,10,9,8,11;
        !(k:num).
            (sign:(num->num)->real)
            ((zolotarev:num#num->num->num)
            ((a:num),(p:num) EXP (k:num))) =
            (real_pow:real->num->real)
            ((real_of_int:int->real)
            ((jacobi:num#num->int) ((a:num),(p:num))))
            (k:num) [96]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC num_INDUCTION),6,10,9,8,95;
        !(k:num).
            (sign:(num->num)->real)
            ((zolotarev:num#num->num->num)
            ((a:num),(p:num) EXP (k:num))) =
            (real_of_int:int->real)
            ((jacobi:num#num->int) ((a:num),(p:num) EXP (k:num))) [97]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [JACOBI_REXP; int_pow_th]),6,10,9,8,96;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [EQ_SYM_EQ]),6,10,9,8,97;
      (prime:num->bool) (p:num) /\
      (ODD:num->bool) (p:num) /\
      (num_coprime:num#num->bool) ((a:num),(p:num))
      ==> (!(k:num).
               (real_of_int:int->real)
               ((jacobi:num#num->int) ((a:num),(p:num) EXP (k:num))) =
               (sign:(num->num)->real)
               ((zolotarev:num#num->num->num)
               ((a:num),(p:num) EXP (k:num)))) [98]
        by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),6,7;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [PRIME_0]),6,98;
  qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "p = 0")),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Now extend to all odd moduli via the Chinese Remainder Theorem.           *)
(* ------------------------------------------------------------------------- *)

let JACOBI_EQ_ZOLOTAREV = Miz3_inline.prove
 (`!a n. ODD n /\ coprime(a,n)
         ==> real_of_int(jacobi(a,n)) = sign(zolotarev(a,n))`,
  ("@binding:Examples/zolotarev.ml:220:4:JACOBI_EQ_ZOLOTAREV:0", {miz|!(a:num) (n:num).
    (ODD:num->bool) (n:num) /\
    (num_coprime:num#num->bool) ((a:num),(n:num))
    ==> (real_of_int:int->real)
        ((jacobi:num#num->int) ((a:num),(n:num))) =
        (sign:(num->num)->real)
        ((zolotarev:num#num->num->num) ((a:num),(n:num))) [1]
proof
  let a be num;
  !(m:num) (n:num).
      1 < (m:num) /\
      1 < (n:num) /\
      (num_coprime:num#num->bool) ((m:num),(n:num)) /\
      ((ODD:num->bool) (m:num) /\
       (num_coprime:num#num->bool) ((a:num),(m:num))
       ==> (real_of_int:int->real)
           ((jacobi:num#num->int) ((a:num),(m:num))) =
           (sign:(num->num)->real)
           ((zolotarev:num#num->num->num) ((a:num),(m:num)))) /\
      ((ODD:num->bool) (n:num) /\
       (num_coprime:num#num->bool) ((a:num),(n:num))
       ==> (real_of_int:int->real)
           ((jacobi:num#num->int) ((a:num),(n:num))) =
           (sign:(num->num)->real)
           ((zolotarev:num#num->num->num) ((a:num),(n:num))))
      ==> (ODD:num->bool) ((m:num) * (n:num)) /\
          (num_coprime:num#num->bool) ((a:num),(m:num) * (n:num))
      ==> (real_of_int:int->real)
          ((jacobi:num#num->int) ((a:num),(m:num) * (n:num))) =
          (sign:(num->num)->real)
          ((zolotarev:num#num->num->num) ((a:num),(m:num) * (n:num))) [2]
  proof
    let m n be num;
    (m:num) = 0
    ==> 1 < (m:num) /\
        1 < (n:num) /\
        (num_coprime:num#num->bool) ((m:num),(n:num)) /\
        ((ODD:num->bool) (m:num) /\
         (num_coprime:num#num->bool) ((a:num),(m:num))
         ==> (real_of_int:int->real)
             ((jacobi:num#num->int) ((a:num),(m:num))) =
             (sign:(num->num)->real)
             ((zolotarev:num#num->num->num) ((a:num),(m:num)))) /\
        ((ODD:num->bool) (n:num) /\
         (num_coprime:num#num->bool) ((a:num),(n:num))
         ==> (real_of_int:int->real)
             ((jacobi:num#num->int) ((a:num),(n:num))) =
             (sign:(num->num)->real)
             ((zolotarev:num#num->num->num) ((a:num),(n:num))))
    ==> (ODD:num->bool) ((m:num) * (n:num)) /\
        (num_coprime:num#num->bool) ((a:num),(m:num) * (n:num))
    ==> (real_of_int:int->real)
        ((jacobi:num#num->int) ((a:num),(m:num) * (n:num))) =
        (sign:(num->num)->real)
        ((zolotarev:num#num->num->num) ((a:num),(m:num) * (n:num))) [3]
    proof
      assume (m:num) = 0 [4];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ARITH]),4;
    ~((m:num) = 0)
    ==> 1 < (m:num) /\
        1 < (n:num) /\
        (num_coprime:num#num->bool) ((m:num),(n:num)) /\
        ((ODD:num->bool) (m:num) /\
         (num_coprime:num#num->bool) ((a:num),(m:num))
         ==> (real_of_int:int->real)
             ((jacobi:num#num->int) ((a:num),(m:num))) =
             (sign:(num->num)->real)
             ((zolotarev:num#num->num->num) ((a:num),(m:num)))) /\
        ((ODD:num->bool) (n:num) /\
         (num_coprime:num#num->bool) ((a:num),(n:num))
         ==> (real_of_int:int->real)
             ((jacobi:num#num->int) ((a:num),(n:num))) =
             (sign:(num->num)->real)
             ((zolotarev:num#num->num->num) ((a:num),(n:num))))
    ==> (ODD:num->bool) ((m:num) * (n:num)) /\
        (num_coprime:num#num->bool) ((a:num),(m:num) * (n:num))
    ==> (real_of_int:int->real)
        ((jacobi:num#num->int) ((a:num),(m:num) * (n:num))) =
        (sign:(num->num)->real)
        ((zolotarev:num#num->num->num) ((a:num),(m:num) * (n:num))) [5]
    proof
      assume ~((m:num) = 0) [6];
      (n:num) = 0
      ==> 1 < (m:num) /\
          1 < (n:num) /\
          (num_coprime:num#num->bool) ((m:num),(n:num)) /\
          ((ODD:num->bool) (m:num) /\
           (num_coprime:num#num->bool) ((a:num),(m:num))
           ==> (real_of_int:int->real)
               ((jacobi:num#num->int) ((a:num),(m:num))) =
               (sign:(num->num)->real)
               ((zolotarev:num#num->num->num) ((a:num),(m:num)))) /\
          ((ODD:num->bool) (n:num) /\
           (num_coprime:num#num->bool) ((a:num),(n:num))
           ==> (real_of_int:int->real)
               ((jacobi:num#num->int) ((a:num),(n:num))) =
               (sign:(num->num)->real)
               ((zolotarev:num#num->num->num) ((a:num),(n:num))))
      ==> (ODD:num->bool) ((m:num) * (n:num)) /\
          (num_coprime:num#num->bool) ((a:num),(m:num) * (n:num))
      ==> (real_of_int:int->real)
          ((jacobi:num#num->int) ((a:num),(m:num) * (n:num))) =
          (sign:(num->num)->real)
          ((zolotarev:num#num->num->num) ((a:num),(m:num) * (n:num))) [7]
      proof
        assume (n:num) = 0 [8];
      qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [ARITH]),6,8;
      ~((n:num) = 0)
      ==> 1 < (m:num) /\
          1 < (n:num) /\
          (num_coprime:num#num->bool) ((m:num),(n:num)) /\
          ((ODD:num->bool) (m:num) /\
           (num_coprime:num#num->bool) ((a:num),(m:num))
           ==> (real_of_int:int->real)
               ((jacobi:num#num->int) ((a:num),(m:num))) =
               (sign:(num->num)->real)
               ((zolotarev:num#num->num->num) ((a:num),(m:num)))) /\
          ((ODD:num->bool) (n:num) /\
           (num_coprime:num#num->bool) ((a:num),(n:num))
           ==> (real_of_int:int->real)
               ((jacobi:num#num->int) ((a:num),(n:num))) =
               (sign:(num->num)->real)
               ((zolotarev:num#num->num->num) ((a:num),(n:num))))
      ==> (ODD:num->bool) ((m:num) * (n:num)) /\
          (num_coprime:num#num->bool) ((a:num),(m:num) * (n:num))
      ==> (real_of_int:int->real)
          ((jacobi:num#num->int) ((a:num),(m:num) * (n:num))) =
          (sign:(num->num)->real)
          ((zolotarev:num#num->num->num) ((a:num),(m:num) * (n:num))) [9]
      proof
        assume ~((n:num) = 0) [10];
        (num_coprime:num#num->bool) ((a:num),(n:num))
        ==> (num_coprime:num#num->bool) ((a:num),(m:num))
        ==> (ODD:num->bool) (n:num)
        ==> (ODD:num->bool) (m:num)
        ==> 1 < (m:num) /\
            1 < (n:num) /\
            (num_coprime:num#num->bool) ((m:num),(n:num)) /\
            ((ODD:num->bool) (m:num) /\
             (num_coprime:num#num->bool) ((a:num),(m:num))
             ==> (real_of_int:int->real)
                 ((jacobi:num#num->int) ((a:num),(m:num))) =
                 (sign:(num->num)->real)
                 ((zolotarev:num#num->num->num) ((a:num),(m:num)))) /\
            ((ODD:num->bool) (n:num) /\
             (num_coprime:num#num->bool) ((a:num),(n:num))
             ==> (real_of_int:int->real)
                 ((jacobi:num#num->int) ((a:num),(n:num))) =
                 (sign:(num->num)->real)
                 ((zolotarev:num#num->num->num) ((a:num),(n:num))))
        ==> (real_of_int:int->real)
            ((jacobi:num#num->int) ((a:num),(m:num) * (n:num))) =
            (sign:(num->num)->real)
            ((zolotarev:num#num->num->num) ((a:num),(m:num) * (n:num))) [11]
        proof
          assume (num_coprime:num#num->bool) ((a:num),(n:num)) [12];
          assume (num_coprime:num#num->bool) ((a:num),(m:num)) [13];
          assume (ODD:num->bool) (n:num) [14];
          assume (ODD:num->bool) (m:num) [15];
          (real_of_int:int->real)
          ((jacobi:num#num->int) ((a:num),(n:num))) =
          (sign:(num->num)->real)
          ((zolotarev:num#num->num->num) ((a:num),(n:num)))
          ==> (real_of_int:int->real)
              ((jacobi:num#num->int) ((a:num),(m:num))) =
              (sign:(num->num)->real)
              ((zolotarev:num#num->num->num) ((a:num),(m:num)))
          ==> (num_coprime:num#num->bool) ((m:num),(n:num))
          ==> 1 < (n:num)
          ==> 1 < (m:num)
          ==> (real_of_int:int->real)
              ((jacobi:num#num->int) ((a:num),(m:num) * (n:num))) =
              (sign:(num->num)->real)
              ((zolotarev:num#num->num->num)
              ((a:num),(m:num) * (n:num))) [16]
          proof
            assume (real_of_int:int->real)
                   ((jacobi:num#num->int) ((a:num),(n:num))) =
                   (sign:(num->num)->real)
                   ((zolotarev:num#num->num->num) ((a:num),(n:num))) [17];
            assume (real_of_int:int->real)
                   ((jacobi:num#num->int) ((a:num),(m:num))) =
                   (sign:(num->num)->real)
                   ((zolotarev:num#num->num->num) ((a:num),(m:num))) [18];
            assume (num_coprime:num#num->bool) ((m:num),(n:num)) [19];
            assume 1 < (n:num) [20];
            assume 1 < (m:num) [21];
            (evenperm:(num->num)->bool)
            ((zolotarev:num#num->num->num) ((a:num),(m:num)))
            ==> (real_of_num:num->real)1 =
                (real_pow:real->num->real) ((real_of_num:num->real)1)
                ((CARD:(num->bool)->num) {(j:num) | (j:num) < (n:num)}) [22]
            proof
              assume (evenperm:(num->num)->bool)
                     ((zolotarev:num#num->num->num) ((a:num),(m:num))) [23];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [REAL_POW_ONE; REAL_POW_NEG]),6,10,15,14,13,12,21,20,19,23;
            ~(evenperm:(num->num)->bool)
             ((zolotarev:num#num->num->num) ((a:num),(m:num)))
            ==> (real_neg:real->real) ((real_of_num:num->real)1) =
                (real_pow:real->num->real)
                ((real_neg:real->real) ((real_of_num:num->real)1))
                ((CARD:(num->bool)->num) {(j:num) | (j:num) < (n:num)}) [24]
            proof
              assume ~(evenperm:(num->num)->bool)
                      ((zolotarev:num#num->num->num) ((a:num),(m:num))) [25];
              (real_neg:real->real) ((real_of_num:num->real)1) =
              (if (EVEN:num->bool)
                  ((CARD:(num->bool)->num)
                  {(j:num) | (j:num) < (n:num)})
               then (real_of_num:num->real)1
               else (real_neg:real->real) ((real_of_num:num->real)1)) [26]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [CARD_NUMSEG_LT; GSYM NOT_ODD]),6,10,15,14,13,12,21,20,19,25;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_POW_ONE; REAL_POW_NEG]),6,10,15,14,13,12,21,20,19,25,26;
            (if (evenperm:(num->num)->bool)
                ((zolotarev:num#num->num->num) ((a:num),(m:num)))
             then (real_of_num:num->real)1
             else (real_neg:real->real) ((real_of_num:num->real)1)) =
            (real_pow:real->num->real)
            (if (evenperm:(num->num)->bool)
                ((zolotarev:num#num->num->num) ((a:num),(m:num)))
             then (real_of_num:num->real)1
             else (real_neg:real->real) ((real_of_num:num->real)1))
            ((CARD:(num->bool)->num) {(j:num) | (j:num) < (n:num)}) [27]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),6,10,15,14,13,12,21,20,19,22,24;
            (sign:(num->num)->real)
            ((zolotarev:num#num->num->num) ((a:num),(m:num))) =
            (real_pow:real->num->real)
            ((sign:(num->num)->real)
            ((zolotarev:num#num->num->num) ((a:num),(m:num))))
            ((CARD:(num->bool)->num) {(j:num) | (j:num) < (n:num)}) [28]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [sign]),6,10,15,14,13,12,21,20,19,27;
            (evenperm:(num->num)->bool)
            ((zolotarev:num#num->num->num) ((a:num),(n:num)))
            ==> (real_of_num:num->real)1 =
                (real_pow:real->num->real) ((real_of_num:num->real)1)
                ((CARD:(num->bool)->num) {(i:num) | (i:num) < (m:num)}) [29]
            proof
              assume (evenperm:(num->num)->bool)
                     ((zolotarev:num#num->num->num) ((a:num),(n:num))) [30];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [REAL_POW_ONE; REAL_POW_NEG]),6,10,15,14,13,12,21,20,19,30;
            ~(evenperm:(num->num)->bool)
             ((zolotarev:num#num->num->num) ((a:num),(n:num)))
            ==> (real_neg:real->real) ((real_of_num:num->real)1) =
                (real_pow:real->num->real)
                ((real_neg:real->real) ((real_of_num:num->real)1))
                ((CARD:(num->bool)->num) {(i:num) | (i:num) < (m:num)}) [31]
            proof
              assume ~(evenperm:(num->num)->bool)
                      ((zolotarev:num#num->num->num) ((a:num),(n:num))) [32];
              (real_neg:real->real) ((real_of_num:num->real)1) =
              (if (EVEN:num->bool)
                  ((CARD:(num->bool)->num)
                  {(i:num) | (i:num) < (m:num)})
               then (real_of_num:num->real)1
               else (real_neg:real->real) ((real_of_num:num->real)1)) [33]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [CARD_NUMSEG_LT; GSYM NOT_ODD]),6,10,15,14,13,12,21,20,19,32;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_POW_ONE; REAL_POW_NEG]),6,10,15,14,13,12,21,20,19,32,33;
            (if (evenperm:(num->num)->bool)
                ((zolotarev:num#num->num->num) ((a:num),(n:num)))
             then (real_of_num:num->real)1
             else (real_neg:real->real) ((real_of_num:num->real)1)) =
            (real_pow:real->num->real)
            (if (evenperm:(num->num)->bool)
                ((zolotarev:num#num->num->num) ((a:num),(n:num)))
             then (real_of_num:num->real)1
             else (real_neg:real->real) ((real_of_num:num->real)1))
            ((CARD:(num->bool)->num) {(i:num) | (i:num) < (m:num)}) [34]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),6,10,15,14,13,12,21,20,19,29,31;
            (sign:(num->num)->real)
            ((zolotarev:num#num->num->num) ((a:num),(n:num))) =
            (real_pow:real->num->real)
            ((sign:(num->num)->real)
            ((zolotarev:num#num->num->num) ((a:num),(n:num))))
            ((CARD:(num->bool)->num) {(i:num) | (i:num) < (m:num)}) [35]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [sign]),6,10,15,14,13,12,21,20,19,34;
            (real_mul:real->real->real)
            ((sign:(num->num)->real)
            ((zolotarev:num#num->num->num) ((a:num),(m:num))))
            ((sign:(num->num)->real)
            ((zolotarev:num#num->num->num) ((a:num),(n:num)))) =
            (real_mul:real->real->real)
            ((real_pow:real->num->real)
             ((sign:(num->num)->real)
             ((zolotarev:num#num->num->num) ((a:num),(m:num))))
            ((CARD:(num->bool)->num) {(j:num) | (j:num) < (n:num)}))
            ((real_pow:real->num->real)
             ((sign:(num->num)->real)
             ((zolotarev:num#num->num->num) ((a:num),(n:num))))
            ((CARD:(num->bool)->num) {(i:num) | (i:num) < (m:num)})) [36]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (BINOP_TAC),6,10,15,14,13,12,21,20,19,28,35;
            (real_mul:real->real->real)
            ((sign:(num->num)->real)
            ((zolotarev:num#num->num->num) ((a:num),(m:num))))
            ((sign:(num->num)->real)
            ((zolotarev:num#num->num->num) ((a:num),(n:num)))) =
            (sign:(num#num->num#num)->real)
            (\((i:num),(j:num)).
                 if (i:num) IN {(i:num) | (i:num) < (m:num)} /\
                    (j:num) IN {(j:num) | (j:num) < (n:num)}
                 then (zolotarev:num#num->num->num) ((a:num),(m:num))
                      (i:num),
                      (zolotarev:num#num->num->num) ((a:num),(n:num))
                      (j:num)
                 else (i:num),(j:num)) [37]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [SIGN_CARTESIAN_PRODUCT; PERMUTES_ZOLOTAREV; FINITE_NUMSEG_LT; ETA_AX]),6,10,15,14,13,12,21,20,19,36;
            !(i:num) (j:num).
                (i:num) < (m:num) * (n:num) /\
                (j:num) < (m:num) * (n:num) /\
                (i:num) MOD (m:num) = (j:num) MOD (m:num) /\
                (i:num) MOD (n:num) = (j:num) MOD (n:num)
                ==> (i:num) = (j:num) [38]
            proof
              let i j be num;
              ((i:num) == (j:num))
              ((num_mod:num->num->num->bool) (n:num))
              ==> ((i:num) == (j:num))
                  ((num_mod:num->num->num->bool) (m:num))
              ==> (j:num) < (m:num) * (n:num)
              ==> (i:num) < (m:num) * (n:num)
              ==> (i:num) = (j:num) [39]
              proof
                assume ((i:num) == (j:num))
                       ((num_mod:num->num->num->bool) (n:num)) [40];
                assume ((i:num) == (j:num))
                       ((num_mod:num->num->num->bool) (m:num)) [41];
                assume (j:num) < (m:num) * (n:num) [42];
                assume (i:num) < (m:num) * (n:num) [43];
                (i:num) < (m:num) * (n:num) /\
                (j:num) < (m:num) * (n:num) /\
                ((i:num) == (j:num))
                ((num_mod:num->num->num->bool) ((m:num) * (n:num))) [44]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [CONG_CHINESE]),6,10,15,14,13,12,21,20,19,43,42,41,40;
                ?(n:num).
                    (i:num) < (n:num) /\
                    (j:num) < (n:num) /\
                    ((i:num) == (j:num))
                    ((num_mod:num->num->num->bool) (n:num)) [45]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "m * n:num")),6,10,15,14,13,12,21,20,19,43,42,41,40,44;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CONG_IMP_EQ),6,10,15,14,13,12,21,20,19,43,42,41,40,45;
              (i:num) < (m:num) * (n:num) /\
              (j:num) < (m:num) * (n:num) /\
              ((i:num) == (j:num))
              ((num_mod:num->num->num->bool) (m:num)) /\
              ((i:num) == (j:num))
              ((num_mod:num->num->num->bool) (n:num))
              ==> (i:num) = (j:num) [46]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,10,15,14,13,12,21,20,19,39;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [PAIR_EQ; GSYM CONG]),6,10,15,14,13,12,21,20,19,46;
            !(x:num) (y:num).
                (x:num) < (m:num) * (n:num) /\
                (y:num) < (m:num) * (n:num) /\
                (x:num) MOD (m:num) = (y:num) MOD (m:num) /\
                (x:num) MOD (n:num) = (y:num) MOD (n:num)
                ==> (x:num) = (y:num) [47]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "i:num"; parse_term "j:num"]),6,10,15,14,13,12,21,20,19,38;
            !(i:num).
                (i:num) < (m:num) * (n:num)
                ==> (zolotarev:num#num->num->num) ((a:num),(m:num))
                    ((i:num) MOD (m:num)) =
                    (zolotarev:num#num->num->num)
                    ((a:num),(m:num) * (n:num))
                    (i:num) MOD
                    (m:num) /\
                    (zolotarev:num#num->num->num) ((a:num),(n:num))
                    ((i:num) MOD (n:num)) =
                    (zolotarev:num#num->num->num)
                    ((a:num),(m:num) * (n:num))
                    (i:num) MOD
                    (n:num) [48]
            proof
              let i be num;
              (i:num) < (m:num) * (n:num)
              ==> (zolotarev:num#num->num->num) ((a:num),(m:num))
                  ((i:num) MOD (m:num)) =
                  (zolotarev:num#num->num->num)
                  ((a:num),(m:num) * (n:num))
                  (i:num) MOD
                  (m:num) /\
                  (zolotarev:num#num->num->num) ((a:num),(n:num))
                  ((i:num) MOD (n:num)) =
                  (zolotarev:num#num->num->num)
                  ((a:num),(m:num) * (n:num))
                  (i:num) MOD
                  (n:num) [49]
              proof
                assume (i:num) < (m:num) * (n:num) [50];
                ((a:num) * (i:num) MOD (m:num)) MOD (m:num) =
                ((a:num) * (i:num)) MOD (m:num) /\
                ((a:num) * (i:num) MOD (n:num)) MOD (n:num) =
                ((a:num) * (i:num)) MOD (n:num) [51]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC [MOD_MULT_MOD2; MOD_MOD_REFL]),6,10,15,14,13,12,21,20,19,50;
                ((a:num) * (i:num) MOD (m:num)) MOD (m:num) =
                ((a:num) * (i:num)) MOD ((m:num) * (n:num)) MOD (m:num) /\
                ((a:num) * (i:num) MOD (n:num)) MOD (n:num) =
                ((a:num) * (i:num)) MOD ((m:num) * (n:num)) MOD (n:num) [52]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [MOD_MOD; ONCE_REWRITE_RULE [MULT_SYM] MOD_MOD]),6,10,15,14,13,12,21,20,19,50,51;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [zolotarev; MOD_LT_EQ; PAIR_EQ]),6,10,15,14,13,12,21,20,19,50,52;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),6,10,15,14,13,12,21,20,19,49;
            !(x:num).
                (x:num) < (m:num) * (n:num)
                ==> (zolotarev:num#num->num->num) ((a:num),(m:num))
                    ((x:num) MOD (m:num)) =
                    (zolotarev:num#num->num->num)
                    ((a:num),(m:num) * (n:num))
                    (x:num) MOD
                    (m:num) /\
                    (zolotarev:num#num->num->num) ((a:num),(n:num))
                    ((x:num) MOD (n:num)) =
                    (zolotarev:num#num->num->num)
                    ((a:num),(m:num) * (n:num))
                    (x:num) MOD
                    (n:num) [53]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "i:num")),6,10,15,14,13,12,21,20,19,48;
            !(i:num) (j:num).
                ~((i:num),(j:num) IN
                  (IMAGE:(num->num#num)->(num->bool)->num#num->bool)
                  (\(i:num). (i:num) MOD (m:num),(i:num) MOD (n:num))
                  {(i:num) | (i:num) < (m:num) * (n:num)})
                ==> (if (i:num) < (m:num) /\ (j:num) < (n:num)
                     then (zolotarev:num#num->num->num)
                          ((a:num),(m:num))
                          (i:num),
                          (zolotarev:num#num->num->num)
                          ((a:num),(n:num))
                          (j:num)
                     else (i:num),(j:num)) =
                    (i:num),(j:num) [54]
            proof
              let i j be num;
              (i:num) < (m:num) /\ (j:num) < (n:num)
              ==> ~((i:num),(j:num) IN
                    (IMAGE:(num->num#num)->(num->bool)->num#num->bool)
                    (\(i:num). (i:num) MOD (m:num),(i:num) MOD (n:num))
                    {(i:num) | (i:num) < (m:num) * (n:num)})
              ==> (if (i:num) < (m:num) /\ (j:num) < (n:num)
                   then (zolotarev:num#num->num->num) ((a:num),(m:num))
                        (i:num),
                        (zolotarev:num#num->num->num) ((a:num),(n:num))
                        (j:num)
                   else (i:num),(j:num)) =
                  (i:num),(j:num) [55]
              proof
                assume (i:num) < (m:num) /\ (j:num) < (n:num) [56];
                (?(x:num).
                     (x:num) < (m:num) * (n:num) /\
                     (x:num) MOD (m:num) = (i:num) /\
                     (x:num) MOD (n:num) = (j:num))
                ==> (?(x:num).
                         ((i:num) = (x:num) MOD (m:num) /\
                          (j:num) = (x:num) MOD (n:num)) /\
                         (x:num) < (m:num) * (n:num)) [57]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),6,10,15,14,13,12,21,20,19,56;
                (?(x:num).
                     (x:num) < (m:num) * (n:num) /\
                     ((x:num) == (i:num))
                     ((num_mod:num->num->num->bool) (m:num)) /\
                     ((x:num) == (j:num))
                     ((num_mod:num->num->num->bool) (n:num)))
                ==> (?(x:num).
                         ((i:num) = (x:num) MOD (m:num) /\
                          (j:num) = (x:num) MOD (n:num)) /\
                         (x:num) < (m:num) * (n:num)) [58]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [CONG; MOD_LT]),6,10,15,14,13,12,21,20,19,56,57;
                (?(x:num).
                     (x:num) < (m:num) * (n:num) /\
                     ((x:num) == (i:num))
                     ((num_mod:num->num->num->bool) (m:num)) /\
                     ((x:num) == (j:num))
                     ((num_mod:num->num->num->bool) (n:num)))
                ==> (i:num),(j:num) IN
                    (IMAGE:(num->num#num)->(num->bool)->num#num->bool)
                    (\(i:num). (i:num) MOD (m:num),(i:num) MOD (n:num))
                    {(i:num) | (i:num) < (m:num) * (n:num)} [59]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_IMAGE; PAIR_EQ; IN_ELIM_THM]),6,10,15,14,13,12,21,20,19,56,58;
                (?(x:num).
                     (x:num) < (m:num) * (n:num) /\
                     ((x:num) == (i:num))
                     ((num_mod:num->num->num->bool) (m:num)) /\
                     ((x:num) == (j:num))
                     ((num_mod:num->num->num->bool) (n:num))) /\
                (!(x:num) (y:num).
                     ((x:num) < (m:num) * (n:num) /\
                      ((x:num) == (i:num))
                      ((num_mod:num->num->num->bool) (m:num)) /\
                      ((x:num) == (j:num))
                      ((num_mod:num->num->num->bool) (n:num))) /\
                     (y:num) < (m:num) * (n:num) /\
                     ((y:num) == (i:num))
                     ((num_mod:num->num->num->bool) (m:num)) /\
                     ((y:num) == (j:num))
                     ((num_mod:num->num->num->bool) (n:num))
                     ==> (x:num) = (y:num))
                ==> (i:num),(j:num) IN
                    (IMAGE:(num->num#num)->(num->bool)->num#num->bool)
                    (\(i:num). (i:num) MOD (m:num),(i:num) MOD (n:num))
                    {(i:num) | (i:num) < (m:num) * (n:num)} [60]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC CONJUNCT1)),6,10,15,14,13,12,21,20,19,56,59;
                ((num_coprime:num#num->bool) ((m:num),(n:num)) /\
                 ~((m:num) = 0) /\
                 ~((n:num) = 0)
                 ==> (?!(x:num).
                          (x:num) < (m:num) * (n:num) /\
                          ((x:num) == (i:num))
                          ((num_mod:num->num->num->bool) (m:num)) /\
                          ((x:num) == (j:num))
                          ((num_mod:num->num->num->bool) (n:num))))
                ==> (i:num),(j:num) IN
                    (IMAGE:(num->num#num)->(num->bool)->num#num->bool)
                    (\(i:num). (i:num) MOD (m:num),(i:num) MOD (n:num))
                    {(i:num) | (i:num) < (m:num) * (n:num)} [61]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [EXISTS_UNIQUE_DEF]),6,10,15,14,13,12,21,20,19,56,60;
                (i:num),(j:num) IN
                (IMAGE:(num->num#num)->(num->bool)->num#num->bool)
                (\(i:num). (i:num) MOD (m:num),(i:num) MOD (n:num))
                {(i:num) | (i:num) < (m:num) * (n:num)} [62]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "m:num";
     parse_term "n:num";
     parse_term "i:num";
     parse_term "j:num"] CHINESE_REMAINDER_UNIQUE)),6,10,15,14,13,12,21,20,19,56,61;
                ~((i:num),(j:num) IN
                  (IMAGE:(num->num#num)->(num->bool)->num#num->bool)
                  (\(i:num). (i:num) MOD (m:num),(i:num) MOD (n:num))
                  {(i:num) | (i:num) < (m:num) * (n:num)})
                ==> ((a:num) * (i:num)) MOD (m:num) = (i:num) /\
                    ((a:num) * (j:num)) MOD (n:num) = (j:num) [63]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "p ==> ~p ==> q"))),6,10,15,14,13,12,21,20,19,56,62;
                ~((i:num),(j:num) IN
                  (IMAGE:(num->num#num)->(num->bool)->num#num->bool)
                  (\(i:num). (i:num) MOD (m:num),(i:num) MOD (n:num))
                  {(i:num) | (i:num) < (m:num) * (n:num)})
                ==> (zolotarev:num#num->num->num) ((a:num),(m:num))
                    (i:num),
                    (zolotarev:num#num->num->num) ((a:num),(n:num))
                    (j:num) =
                    (i:num),(j:num) [64]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [zolotarev; MOD_LT_EQ; PAIR_EQ]),6,10,15,14,13,12,21,20,19,56,63;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,10,15,14,13,12,21,20,19,56,64;
              ~((i:num) < (m:num) /\ (j:num) < (n:num))
              ==> ~((i:num),(j:num) IN
                    (IMAGE:(num->num#num)->(num->bool)->num#num->bool)
                    (\(i:num). (i:num) MOD (m:num),(i:num) MOD (n:num))
                    {(i:num) | (i:num) < (m:num) * (n:num)})
              ==> (if (i:num) < (m:num) /\ (j:num) < (n:num)
                   then (zolotarev:num#num->num->num) ((a:num),(m:num))
                        (i:num),
                        (zolotarev:num#num->num->num) ((a:num),(n:num))
                        (j:num)
                   else (i:num),(j:num)) =
                  (i:num),(j:num) [65]
              proof
                assume ~((i:num) < (m:num) /\ (j:num) < (n:num)) [66];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,10,15,14,13,12,21,20,19,66;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "i:num < m /\\ j:num < n")),6,10,15,14,13,12,21,20,19,55,65;
            !(p1:num) (p2:num).
                ~((p1:num),(p2:num) IN
                  (IMAGE:(num->num#num)->(num->bool)->num#num->bool)
                  (\(i:num). (i:num) MOD (m:num),(i:num) MOD (n:num))
                  {(i:num) | (i:num) < (m:num) * (n:num)})
                ==> (if (p1:num) < (m:num) /\ (p2:num) < (n:num)
                     then (zolotarev:num#num->num->num)
                          ((a:num),(m:num))
                          (p1:num),
                          (zolotarev:num#num->num->num)
                          ((a:num),(n:num))
                          (p2:num)
                     else (p1:num),(p2:num)) =
                    (p1:num),(p2:num) [67]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "i:num"; parse_term "j:num"]),6,10,15,14,13,12,21,20,19,54;
            !(y:num#num).
                ~((y:num#num) IN
                  (IMAGE:(num->num#num)->(num->bool)->num#num->bool)
                  (\(i:num). (i:num) MOD (m:num),(i:num) MOD (n:num))
                  {(i:num) | (i:num) < (m:num) * (n:num)})
                ==> (\((i:num),(j:num)).
                         if (i:num) < (m:num) /\ (j:num) < (n:num)
                         then (zolotarev:num#num->num->num)
                              ((a:num),(m:num))
                              (i:num),
                              (zolotarev:num#num->num->num)
                              ((a:num),(n:num))
                              (j:num)
                         else (i:num),(j:num))
                    (y:num#num) =
                    (y:num#num) [68]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_PAIR_THM]),6,10,15,14,13,12,21,20,19,67;
            (!(x:num) (y:num).
                 (x:num) < (m:num) * (n:num) /\
                 (y:num) < (m:num) * (n:num) /\
                 (x:num) MOD (m:num) = (y:num) MOD (m:num) /\
                 (x:num) MOD (n:num) = (y:num) MOD (n:num)
                 ==> (x:num) = (y:num)) /\
            (!(x:num).
                 (x:num) < (m:num) * (n:num)
                 ==> (zolotarev:num#num->num->num) ((a:num),(m:num))
                     ((x:num) MOD (m:num)) =
                     (zolotarev:num#num->num->num)
                     ((a:num),(m:num) * (n:num))
                     (x:num) MOD
                     (m:num) /\
                     (zolotarev:num#num->num->num) ((a:num),(n:num))
                     ((x:num) MOD (n:num)) =
                     (zolotarev:num#num->num->num)
                     ((a:num),(m:num) * (n:num))
                     (x:num) MOD
                     (n:num)) /\
            (!(y:num#num).
                 ~((y:num#num) IN
                   (IMAGE:(num->num#num)->(num->bool)->num#num->bool)
                   (\(i:num). (i:num) MOD (m:num),(i:num) MOD (n:num))
                   {(i:num) | (i:num) < (m:num) * (n:num)})
                 ==> (\((i:num),(j:num)).
                          if (i:num) < (m:num) /\ (j:num) < (n:num)
                          then (zolotarev:num#num->num->num)
                               ((a:num),(m:num))
                               (i:num),
                               (zolotarev:num#num->num->num)
                               ((a:num),(n:num))
                               (j:num)
                          else (i:num),(j:num))
                     (y:num#num) =
                     (y:num#num)) [69]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),6,10,15,14,13,12,21,20,19,47,53,68;
            (!(x:num) (y:num).
                 (x:num) IN {(i:num) | (i:num) < (m:num) * (n:num)} /\
                 (y:num) IN {(i:num) | (i:num) < (m:num) * (n:num)} /\
                 (x:num) MOD (m:num),(x:num) MOD (n:num) =
                 (y:num) MOD (m:num),(y:num) MOD (n:num)
                 ==> (x:num) = (y:num)) /\
            (!(x:num).
                 (x:num) IN {(i:num) | (i:num) < (m:num) * (n:num)}
                 ==> (if (x:num) MOD (m:num) IN
                         {(i:num) | (i:num) < (m:num)} /\
                         (x:num) MOD (n:num) IN
                         {(j:num) | (j:num) < (n:num)}
                      then (zolotarev:num#num->num->num)
                           ((a:num),(m:num))
                           ((x:num) MOD (m:num)),
                           (zolotarev:num#num->num->num)
                           ((a:num),(n:num))
                           ((x:num) MOD (n:num))
                      else (x:num) MOD (m:num),(x:num) MOD (n:num)) =
                     (zolotarev:num#num->num->num)
                     ((a:num),(m:num) * (n:num))
                     (x:num) MOD
                     (m:num),
                     (zolotarev:num#num->num->num)
                     ((a:num),(m:num) * (n:num))
                     (x:num) MOD
                     (n:num)) /\
            (!(y:num#num).
                 ~((y:num#num) IN
                   (IMAGE:(num->num#num)->(num->bool)->num#num->bool)
                   (\(i:num). (i:num) MOD (m:num),(i:num) MOD (n:num))
                   {(i:num) | (i:num) < (m:num) * (n:num)})
                 ==> (\((i:num),(j:num)).
                          if (i:num) IN {(i:num) | (i:num) < (m:num)} /\
                             (j:num) IN {(j:num) | (j:num) < (n:num)}
                          then (zolotarev:num#num->num->num)
                               ((a:num),(m:num))
                               (i:num),
                               (zolotarev:num#num->num->num)
                               ((a:num),(n:num))
                               (j:num)
                          else (i:num),(j:num))
                     (y:num#num) =
                     (y:num#num)) [70]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [o_THM; MOD_LT_EQ; IN_ELIM_THM; PAIR_EQ]),6,10,15,14,13,12,21,20,19,69;
            (FINITE:(num->bool)->bool)
            {(i:num) | (i:num) < (m:num) * (n:num)} /\
            (!(x:num) (y:num).
                 (x:num) IN {(i:num) | (i:num) < (m:num) * (n:num)} /\
                 (y:num) IN {(i:num) | (i:num) < (m:num) * (n:num)} /\
                 (\(i:num). (i:num) MOD (m:num),(i:num) MOD (n:num))
                 (x:num) =
                 (\(i:num). (i:num) MOD (m:num),(i:num) MOD (n:num))
                 (y:num)
                 ==> (x:num) = (y:num)) /\
            (zolotarev:num#num->num->num) ((a:num),(m:num) * (n:num)) permutes
            {(i:num) | (i:num) < (m:num) * (n:num)} /\
            (!(x:num).
                 (x:num) IN {(i:num) | (i:num) < (m:num) * (n:num)}
                 ==> (\((i:num),(j:num)).
                          if (i:num) IN {(i:num) | (i:num) < (m:num)} /\
                             (j:num) IN {(j:num) | (j:num) < (n:num)}
                          then (zolotarev:num#num->num->num)
                               ((a:num),(m:num))
                               (i:num),
                               (zolotarev:num#num->num->num)
                               ((a:num),(n:num))
                               (j:num)
                          else (i:num),(j:num))
                     ((\(i:num).
                           (i:num) MOD (m:num),(i:num) MOD (n:num))
                     (x:num)) =
                     (\(i:num).
                          (i:num) MOD (m:num),(i:num) MOD (n:num))
                     ((zolotarev:num#num->num->num)
                      ((a:num),(m:num) * (n:num))
                     (x:num))) /\
            (!(y:num#num).
                 ~((y:num#num) IN
                   (IMAGE:(num->num#num)->(num->bool)->num#num->bool)
                   (\(i:num). (i:num) MOD (m:num),(i:num) MOD (n:num))
                   {(i:num) | (i:num) < (m:num) * (n:num)})
                 ==> (\((i:num),(j:num)).
                          if (i:num) IN {(i:num) | (i:num) < (m:num)} /\
                             (j:num) IN {(j:num) | (j:num) < (n:num)}
                          then (zolotarev:num#num->num->num)
                               ((a:num),(m:num))
                               (i:num),
                               (zolotarev:num#num->num->num)
                               ((a:num),(n:num))
                               (j:num)
                          else (i:num),(j:num))
                     (y:num#num) =
                     (y:num#num)) [71]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [FINITE_NUMSEG_LT; PERMUTES_ZOLOTAREV; COPRIME_RMUL])),6,10,15,14,13,12,21,20,19,70;
            ?(s:num->bool).
                (FINITE:(num->bool)->bool) (s:num->bool) /\
                (!(x:num) (y:num).
                     (x:num) IN (s:num->bool) /\
                     (y:num) IN (s:num->bool) /\
                     (\(i:num).
                          (i:num) MOD (m:num),(i:num) MOD (n:num))
                     (x:num) =
                     (\(i:num).
                          (i:num) MOD (m:num),(i:num) MOD (n:num))
                     (y:num)
                     ==> (x:num) = (y:num)) /\
                (zolotarev:num#num->num->num)
                ((a:num),(m:num) * (n:num)) permutes
                (s:num->bool) /\
                (!(x:num).
                     (x:num) IN (s:num->bool)
                     ==> (\((i:num),(j:num)).
                              if (i:num) IN
                                 {(i:num) | (i:num) < (m:num)} /\
                                 (j:num) IN
                                 {(j:num) | (j:num) < (n:num)}
                              then (zolotarev:num#num->num->num)
                                   ((a:num),(m:num))
                                   (i:num),
                                   (zolotarev:num#num->num->num)
                                   ((a:num),(n:num))
                                   (j:num)
                              else (i:num),(j:num))
                         ((\(i:num).
                               (i:num) MOD (m:num),(i:num) MOD (n:num))
                         (x:num)) =
                         (\(i:num).
                              (i:num) MOD (m:num),(i:num) MOD (n:num))
                         ((zolotarev:num#num->num->num)
                          ((a:num),(m:num) * (n:num))
                         (x:num))) /\
                (!(y:num#num).
                     ~((y:num#num) IN
                       (IMAGE:(num->num#num)->(num->bool)->num#num->bool)
                       (\(i:num).
                            (i:num) MOD (m:num),(i:num) MOD (n:num))
                       (s:num->bool))
                     ==> (\((i:num),(j:num)).
                              if (i:num) IN
                                 {(i:num) | (i:num) < (m:num)} /\
                                 (j:num) IN
                                 {(j:num) | (j:num) < (n:num)}
                              then (zolotarev:num#num->num->num)
                                   ((a:num),(m:num))
                                   (i:num),
                                   (zolotarev:num#num->num->num)
                                   ((a:num),(n:num))
                                   (j:num)
                              else (i:num),(j:num))
                         (y:num#num) =
                         (y:num#num)) [72]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "{i:num | i < m * n}"))),6,10,15,14,13,12,21,20,19,71;
            ?(f:num->num#num) (s:num->bool).
                (FINITE:(num->bool)->bool) (s:num->bool) /\
                (!(x:num) (y:num).
                     (x:num) IN (s:num->bool) /\
                     (y:num) IN (s:num->bool) /\
                     (f:num->num#num) (x:num) =
                     (f:num->num#num) (y:num)
                     ==> (x:num) = (y:num)) /\
                (zolotarev:num#num->num->num)
                ((a:num),(m:num) * (n:num)) permutes
                (s:num->bool) /\
                (!(x:num).
                     (x:num) IN (s:num->bool)
                     ==> (\((i:num),(j:num)).
                              if (i:num) IN
                                 {(i:num) | (i:num) < (m:num)} /\
                                 (j:num) IN
                                 {(j:num) | (j:num) < (n:num)}
                              then (zolotarev:num#num->num->num)
                                   ((a:num),(m:num))
                                   (i:num),
                                   (zolotarev:num#num->num->num)
                                   ((a:num),(n:num))
                                   (j:num)
                              else (i:num),(j:num))
                         ((f:num->num#num) (x:num)) =
                         (f:num->num#num)
                         ((zolotarev:num#num->num->num)
                          ((a:num),(m:num) * (n:num))
                         (x:num))) /\
                (!(y:num#num).
                     ~((y:num#num) IN
                       (IMAGE:(num->num#num)->(num->bool)->num#num->bool)
                       (f:num->num#num)
                       (s:num->bool))
                     ==> (\((i:num),(j:num)).
                              if (i:num) IN
                                 {(i:num) | (i:num) < (m:num)} /\
                                 (j:num) IN
                                 {(j:num) | (j:num) < (n:num)}
                              then (zolotarev:num#num->num->num)
                                   ((a:num),(m:num))
                                   (i:num),
                                   (zolotarev:num#num->num->num)
                                   ((a:num),(n:num))
                                   (j:num)
                              else (i:num),(j:num))
                         (y:num#num) =
                         (y:num#num)) [73]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\i. i MOD m,i MOD n")),6,10,15,14,13,12,21,20,19,72;
            (sign:(num#num->num#num)->real)
            (\((i:num),(j:num)).
                 if (i:num) IN {(i:num) | (i:num) < (m:num)} /\
                    (j:num) IN {(j:num) | (j:num) < (n:num)}
                 then (zolotarev:num#num->num->num) ((a:num),(m:num))
                      (i:num),
                      (zolotarev:num#num->num->num) ((a:num),(n:num))
                      (j:num)
                 else (i:num),(j:num)) =
            (sign:(num->num)->real)
            ((zolotarev:num#num->num->num) ((a:num),(m:num) * (n:num))) [74]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIGN_TRANSFER),6,10,15,14,13,12,21,20,19,73;
            (real_mul:real->real->real)
            ((sign:(num->num)->real)
            ((zolotarev:num#num->num->num) ((a:num),(m:num))))
            ((sign:(num->num)->real)
            ((zolotarev:num#num->num->num) ((a:num),(n:num)))) =
            (sign:(num#num->num#num)->real)
            (\((i:num),(j:num)).
                 if (i:num) IN {(i:num) | (i:num) < (m:num)} /\
                    (j:num) IN {(j:num) | (j:num) < (n:num)}
                 then (zolotarev:num#num->num->num) ((a:num),(m:num))
                      (i:num),
                      (zolotarev:num#num->num->num) ((a:num),(n:num))
                      (j:num)
                 else (i:num),(j:num)) /\
            (sign:(num#num->num#num)->real)
            (\((i:num),(j:num)).
                 if (i:num) IN {(i:num) | (i:num) < (m:num)} /\
                    (j:num) IN {(j:num) | (j:num) < (n:num)}
                 then (zolotarev:num#num->num->num) ((a:num),(m:num))
                      (i:num),
                      (zolotarev:num#num->num->num) ((a:num),(n:num))
                      (j:num)
                 else (i:num),(j:num)) =
            (sign:(num->num)->real)
            ((zolotarev:num#num->num->num) ((a:num),(m:num) * (n:num))) [75]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,10,15,14,13,12,21,20,19,37,74;
            (real_mul:real->real->real)
            ((sign:(num->num)->real)
            ((zolotarev:num#num->num->num) ((a:num),(m:num))))
            ((sign:(num->num)->real)
            ((zolotarev:num#num->num->num) ((a:num),(n:num)))) =
            (sign:(num->num)->real)
            ((zolotarev:num#num->num->num) ((a:num),(m:num) * (n:num))) [76]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC EQ_TRANS
  (parse_term
     "sign(\\(i,j). if i IN {i | i < m} /\\ j IN {j | j < n}\n                 then zolotarev(a,m) i,zolotarev(a,n) j else i,j)")),6,10,15,14,13,12,21,20,19,75;
            (real_mul:real->real->real)
            ((real_of_int:int->real)
            ((jacobi:num#num->int) ((a:num),(m:num))))
            ((real_of_int:int->real)
            ((jacobi:num#num->int) ((a:num),(n:num)))) =
            (sign:(num->num)->real)
            ((zolotarev:num#num->num->num) ((a:num),(m:num) * (n:num))) [77]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM SUBST1_TAC)),6,10,15,14,13,12,21,20,19,18,17,76;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [JACOBI_RMUL; int_mul_th]),6,10,15,14,13,12,21,20,19,18,17,77;
          1 < (m:num) /\
          1 < (n:num) /\
          (num_coprime:num#num->bool) ((m:num),(n:num)) /\
          (real_of_int:int->real)
          ((jacobi:num#num->int) ((a:num),(m:num))) =
          (sign:(num->num)->real)
          ((zolotarev:num#num->num->num) ((a:num),(m:num))) /\
          (real_of_int:int->real)
          ((jacobi:num#num->int) ((a:num),(n:num))) =
          (sign:(num->num)->real)
          ((zolotarev:num#num->num->num) ((a:num),(n:num)))
          ==> (real_of_int:int->real)
              ((jacobi:num#num->int) ((a:num),(m:num) * (n:num))) =
              (sign:(num->num)->real)
              ((zolotarev:num#num->num->num)
              ((a:num),(m:num) * (n:num))) [78]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,10,15,14,13,12,16;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,10,15,14,13,12,78;
        1 < (m:num) /\
        1 < (n:num) /\
        (num_coprime:num#num->bool) ((m:num),(n:num)) /\
        ((ODD:num->bool) (m:num) /\
         (num_coprime:num#num->bool) ((a:num),(m:num))
         ==> (real_of_int:int->real)
             ((jacobi:num#num->int) ((a:num),(m:num))) =
             (sign:(num->num)->real)
             ((zolotarev:num#num->num->num) ((a:num),(m:num)))) /\
        ((ODD:num->bool) (n:num) /\
         (num_coprime:num#num->bool) ((a:num),(n:num))
         ==> (real_of_int:int->real)
             ((jacobi:num#num->int) ((a:num),(n:num))) =
             (sign:(num->num)->real)
             ((zolotarev:num#num->num->num) ((a:num),(n:num))))
        ==> ((ODD:num->bool) (m:num) /\ (ODD:num->bool) (n:num)) /\
            (num_coprime:num#num->bool) ((a:num),(m:num)) /\
            (num_coprime:num#num->bool) ((a:num),(n:num))
        ==> (real_of_int:int->real)
            ((jacobi:num#num->int) ((a:num),(m:num) * (n:num))) =
            (sign:(num->num)->real)
            ((zolotarev:num#num->num->num) ((a:num),(m:num) * (n:num))) [79]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (fun th -> then_ STRIP_TAC (MP_TAC th))),6,10,11;
        1 < (m:num) /\
        1 < (n:num) /\
        (num_coprime:num#num->bool) ((m:num),(n:num)) /\
        ((ODD:num->bool) (m:num) /\
         (num_coprime:num#num->bool) ((a:num),(m:num))
         ==> (real_of_int:int->real)
             ((jacobi:num#num->int) ((a:num),(m:num))) =
             (sign:(num->num)->real)
             ((zolotarev:num#num->num->num) ((a:num),(m:num)))) /\
        ((ODD:num->bool) (n:num) /\
         (num_coprime:num#num->bool) ((a:num),(n:num))
         ==> (real_of_int:int->real)
             ((jacobi:num#num->int) ((a:num),(n:num))) =
             (sign:(num->num)->real)
             ((zolotarev:num#num->num->num) ((a:num),(n:num))))
        ==> (ODD:num->bool) ((m:num) * (n:num)) /\
            (num_coprime:num#num->bool) ((a:num),(m:num) * (n:num))
        ==> (real_of_int:int->real)
            ((jacobi:num#num->int) ((a:num),(m:num) * (n:num))) =
            (sign:(num->num)->real)
            ((zolotarev:num#num->num->num) ((a:num),(m:num) * (n:num))) [80]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ODD_MULT; COPRIME_RMUL]),6,10,79;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [ARITH]),6,10,80;
      1 < (m:num) /\
      1 < (n:num) /\
      (num_coprime:num#num->bool) ((m:num),(n:num)) /\
      ((ODD:num->bool) (m:num) /\
       (num_coprime:num#num->bool) ((a:num),(m:num))
       ==> (real_of_int:int->real)
           ((jacobi:num#num->int) ((a:num),(m:num))) =
           (sign:(num->num)->real)
           ((zolotarev:num#num->num->num) ((a:num),(m:num)))) /\
      ((ODD:num->bool) (n:num) /\
       (num_coprime:num#num->bool) ((a:num),(n:num))
       ==> (real_of_int:int->real)
           ((jacobi:num#num->int) ((a:num),(n:num))) =
           (sign:(num->num)->real)
           ((zolotarev:num#num->num->num) ((a:num),(n:num))))
      ==> (ODD:num->bool) ((m:num) * (n:num)) /\
          (num_coprime:num#num->bool) ((a:num),(m:num) * (n:num))
      ==> (real_of_int:int->real)
          ((jacobi:num#num->int) ((a:num),(m:num) * (n:num))) =
          (sign:(num->num)->real)
          ((zolotarev:num#num->num->num) ((a:num),(m:num) * (n:num))) [81]
        by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "n = 0")),6,7,9;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [ARITH]),6,81;
  qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "m = 0")),3,5;
  !(a':num) (b:num).
      1 < (a':num) /\
      1 < (b:num) /\
      (num_coprime:num#num->bool) ((a':num),(b:num)) /\
      ((ODD:num->bool) (a':num) /\
       (num_coprime:num#num->bool) ((a:num),(a':num))
       ==> (real_of_int:int->real)
           ((jacobi:num#num->int) ((a:num),(a':num))) =
           (sign:(num->num)->real)
           ((zolotarev:num#num->num->num) ((a:num),(a':num)))) /\
      ((ODD:num->bool) (b:num) /\
       (num_coprime:num#num->bool) ((a:num),(b:num))
       ==> (real_of_int:int->real)
           ((jacobi:num#num->int) ((a:num),(b:num))) =
           (sign:(num->num)->real)
           ((zolotarev:num#num->num->num) ((a:num),(b:num))))
      ==> (ODD:num->bool) ((a':num) * (b:num)) /\
          (num_coprime:num#num->bool) ((a:num),(a':num) * (b:num))
      ==> (real_of_int:int->real)
          ((jacobi:num#num->int) ((a:num),(a':num) * (b:num))) =
          (sign:(num->num)->real)
          ((zolotarev:num#num->num->num) ((a:num),(a':num) * (b:num))) [82]
    by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "m:num"; parse_term "n:num"]),2;
  !(p:num) (k:num).
      (prime:num->bool) (p:num)
      ==> (ODD:num->bool) ((p:num) EXP (k:num)) /\
          (num_coprime:num#num->bool) ((a:num),(p:num) EXP (k:num))
      ==> (real_of_int:int->real)
          ((jacobi:num#num->int) ((a:num),(p:num) EXP (k:num))) =
          (sign:(num->num)->real)
          ((zolotarev:num#num->num->num) ((a:num),(p:num) EXP (k:num))) [83]
  proof
    let p k be num;
    (k:num) = 0
    ==> (prime:num->bool) (p:num)
    ==> (ODD:num->bool) ((p:num) EXP (k:num)) /\
        (num_coprime:num#num->bool) ((a:num),(p:num) EXP (k:num))
    ==> (real_of_int:int->real)
        ((jacobi:num#num->int) ((a:num),(p:num) EXP (k:num))) =
        (sign:(num->num)->real)
        ((zolotarev:num#num->num->num) ((a:num),(p:num) EXP (k:num))) [84]
    proof
      assume (k:num) = 0 [85];
      (prime:num->bool) (p:num)
      ==> (real_of_int:int->real)
          ((jacobi:num#num->int) ((a:num),(p:num) EXP 0)) =
          (sign:(num->num)->real)
          ((zolotarev:num#num->num->num) ((a:num),(p:num) EXP 0)) [86]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [JACOBI_1; ZOLOTAREV_1; EXP; int_of_num_th; SIGN_I]),85;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [ODD_EXP; COPRIME_REXP]),85,86;
    ~((k:num) = 0)
    ==> (prime:num->bool) (p:num)
    ==> (ODD:num->bool) ((p:num) EXP (k:num)) /\
        (num_coprime:num#num->bool) ((a:num),(p:num) EXP (k:num))
    ==> (real_of_int:int->real)
        ((jacobi:num#num->int) ((a:num),(p:num) EXP (k:num))) =
        (sign:(num->num)->real)
        ((zolotarev:num#num->num->num) ((a:num),(p:num) EXP (k:num))) [87]
    proof
      assume ~((k:num) = 0) [88];
      (prime:num->bool) (p:num)
      ==> (ODD:num->bool) (p:num) /\
          (num_coprime:num#num->bool) ((a:num),(p:num))
      ==> (real_of_int:int->real)
          ((jacobi:num#num->int) ((a:num),(p:num) EXP (k:num))) =
          (sign:(num->num)->real)
          ((zolotarev:num#num->num->num) ((a:num),(p:num) EXP (k:num))) [89]
        by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [JACOBI_EQ_ZOLOTAREV_PRIMEPOW]),88;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [ODD_EXP; COPRIME_REXP]),88,89;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "k = 0")),84,87;
  (!(a':num) (b:num).
       1 < (a':num) /\
       1 < (b:num) /\
       (num_coprime:num#num->bool) ((a':num),(b:num)) /\
       ((ODD:num->bool) (a':num) /\
        (num_coprime:num#num->bool) ((a:num),(a':num))
        ==> (real_of_int:int->real)
            ((jacobi:num#num->int) ((a:num),(a':num))) =
            (sign:(num->num)->real)
            ((zolotarev:num#num->num->num) ((a:num),(a':num)))) /\
       ((ODD:num->bool) (b:num) /\
        (num_coprime:num#num->bool) ((a:num),(b:num))
        ==> (real_of_int:int->real)
            ((jacobi:num#num->int) ((a:num),(b:num))) =
            (sign:(num->num)->real)
            ((zolotarev:num#num->num->num) ((a:num),(b:num))))
       ==> (ODD:num->bool) ((a':num) * (b:num)) /\
           (num_coprime:num#num->bool) ((a:num),(a':num) * (b:num))
       ==> (real_of_int:int->real)
           ((jacobi:num#num->int) ((a:num),(a':num) * (b:num))) =
           (sign:(num->num)->real)
           ((zolotarev:num#num->num->num) ((a:num),(a':num) * (b:num)))) /\
  (!(p:num) (k:num).
       (prime:num->bool) (p:num)
       ==> (ODD:num->bool) ((p:num) EXP (k:num)) /\
           (num_coprime:num#num->bool) ((a:num),(p:num) EXP (k:num))
       ==> (real_of_int:int->real)
           ((jacobi:num#num->int) ((a:num),(p:num) EXP (k:num))) =
           (sign:(num->num)->real)
           ((zolotarev:num#num->num->num)
           ((a:num),(p:num) EXP (k:num)))) [90]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),82,83;
  ((ODD:num->bool) 0 /\ (num_coprime:num#num->bool) ((a:num),0)
   ==> (real_of_int:int->real) ((jacobi:num#num->int) ((a:num),0)) =
       (sign:(num->num)->real)
       ((zolotarev:num#num->num->num) ((a:num),0))) /\
  (!(a':num) (b:num).
       1 < (a':num) /\
       1 < (b:num) /\
       (num_coprime:num#num->bool) ((a':num),(b:num)) /\
       ((ODD:num->bool) (a':num) /\
        (num_coprime:num#num->bool) ((a:num),(a':num))
        ==> (real_of_int:int->real)
            ((jacobi:num#num->int) ((a:num),(a':num))) =
            (sign:(num->num)->real)
            ((zolotarev:num#num->num->num) ((a:num),(a':num)))) /\
       ((ODD:num->bool) (b:num) /\
        (num_coprime:num#num->bool) ((a:num),(b:num))
        ==> (real_of_int:int->real)
            ((jacobi:num#num->int) ((a:num),(b:num))) =
            (sign:(num->num)->real)
            ((zolotarev:num#num->num->num) ((a:num),(b:num))))
       ==> (ODD:num->bool) ((a':num) * (b:num)) /\
           (num_coprime:num#num->bool) ((a:num),(a':num) * (b:num))
       ==> (real_of_int:int->real)
           ((jacobi:num#num->int) ((a:num),(a':num) * (b:num))) =
           (sign:(num->num)->real)
           ((zolotarev:num#num->num->num) ((a:num),(a':num) * (b:num)))) /\
  (!(p:num) (k:num).
       (prime:num->bool) (p:num)
       ==> (ODD:num->bool) ((p:num) EXP (k:num)) /\
           (num_coprime:num#num->bool) ((a:num),(p:num) EXP (k:num))
       ==> (real_of_int:int->real)
           ((jacobi:num#num->int) ((a:num),(p:num) EXP (k:num))) =
           (sign:(num->num)->real)
           ((zolotarev:num#num->num->num)
           ((a:num),(p:num) EXP (k:num)))) [91]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ARITH]),90;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC INDUCT_COPRIME_ALT),91;
|miz}));;

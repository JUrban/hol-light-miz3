
labels_flag:= true;;

let dirac_delta = new_definition `dirac_delta (i:num) =
     (\j. if (i=j) then (&.1) else (&.0))`;;

let min_num = new_definition
  `min_num (X:num->bool) = @m. (m IN X) /\ (!n. (n IN X) ==> (m <= n))`;;

let min_least = prove_by_refinement (
  `!(X:num->bool) c. (X c) ==> (X (min_num X) /\ (min_num X <=| c))`,
  (* {{{ proof *)

  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:10:4:min_least:0", {miz|forall X c. X c ==> X (min_num X) /\ min_num X <= c
proof
  (((!) :((num->bool)->bool)->bool)
   (\(X :num->bool).
    (((!) :(num->bool)->bool)
     (\(c :num).
      ((((==>) :bool->bool->bool) ((X :num->bool) (c :num)))
       ((((/\) :bool->bool->bool)
         ((X :num->bool)
          (((@) :(num->bool)->num)
           (\(m :num).
            ((((/\) :bool->bool->bool) ((X :num->bool) (m :num)))
             (((!) :(num->bool)->bool)
              (\(n :num).
               ((((==>) :bool->bool->bool) ((X :num->bool) (n :num)))
                ((((<=) :num->num->bool) (m :num)) (n :num))))))))))
        ((((<=) :num->num->bool)
          (((@) :(num->bool)->num)
           (\(m :num).
            ((((/\) :bool->bool->bool) ((X :num->bool) (m :num)))
             (((!) :(num->bool)->bool)
              (\(n :num).
               ((((==>) :bool->bool->bool) ((X :num->bool) (n :num)))
                ((((<=) :num->num->bool) (m :num)) (n :num)))))))))
         (c :num)))))))) [sufficient]
  proof
    let X be num->bool;
    let c be num;
    assume X c [hyp];
    exists n. X n /\ (forall m. m < n ==> ~X m) [first]
    proof
      exists n. X n [sufficient2] by ASM_MESON_TAC [], hyp;
    qed by REWRITE_TAC [GSYM (ISPEC `X:num->bool` num_WOP)], sufficient2;
    (exists n. X n /\ (forall m. m < n ==> ~X m))
    ==> X (@m. X m /\ (forall n. X n ==> m <= n)) /\
        (@m. X m /\ (forall n. X n ==> m <= n)) <= c [second]
    proof
      assume exists n. X n /\ (forall m. m < n ==> ~X m) [given];
      consider n such that X n /\ (forall m. m < n ==> ~X m) [given_fact] by MESON_TAC, given;
      X n /\ (forall n'. X n' ==> n <= n')
      ==> X (@m. X m /\ (forall n. X n ==> m <= n)) /\
          (forall n. X n ==> (@m. X m /\ (forall n. X n ==> m <= n)) <= n) [fact] by MATCH_ACCEPT_TAC (select_thm `\m. (X:num->bool) m /\ (!n. X n ==> m <=| n)`
           `n:num`);
      set r = @m. X m /\ (forall n. X n ==> m <= n);
      (@m. X m /\ (forall n. X n ==> m <= n)) = r [fold] by REFL_TAC;
      X r /\ r <= c [result] by ASM_MESON_TAC [ARITH_RULE `~(n' < n) ==> (n <=| n') `], hyp, given_fact, fact, fold;
    qed by result;
  qed by SUBGOAL_THEN `?n. (X:num->bool) n /\ (!m. m <| n ==> ~X m)`
    MP_TAC, hyp, first, second;
qed by REWRITE_TAC [min_num; IN], sufficient;
|miz}))]);;

  (* }}} *)

let max_real = new_definition(`max_real x y =
        if (y <. x) then x else y`);;

let min_real = new_definition(`min_real x y =
        if (x <. y) then x else y`);;

let deriv = new_definition(`deriv f x = @d. (f diffl d)(x)`);;
let deriv2 = new_definition(`deriv2 f = (deriv (deriv f))`);;

let square_le = prove_by_refinement(
  `!x y. (&.0 <=. x) /\ (&.0 <=. y) /\ (x*.x <=. y*.y) ==> (x <=. y)`,
  (* {{{ proof *)

  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:38:4:square_le:0", {miz|forall x y. &0 <= x /\ &0 <= y /\ x * x <= y * y ==> x <= y
proof
  let x y be real;
  assume &0 <= x /\ &0 <= y /\ x * x <= y * y [hyp];
  &0 <= (y + x) * (y - x) ==> &0 <= y - x [sufficient3]
  proof
    assume &0 <= (y + x) * (y - x) [hyp2];
    now [first]
      assume &0 < y + x [hyp3];
      thus &0 <= y - x
      proof
        &0 < y + x /\ (y + x) * &0 <= (y + x) * (y - x) [sufficient4] by ASM_REWRITE_TAC [REAL_ARITH `x * (&.0) = (&.0)`], hyp2, hyp3;
      qed by MATCH_MP_TAC (SPEC `(y+x):real` REAL_LE_LCANCEL_IMP), sufficient4;
    end;
    now [second]
      assume y + x <= &0 [hyp4];
      thus &0 <= y - x
      proof
        now [sufficient5]
          assume x = &0 /\ y = &0 [hyp5];
          thus &0 <= y - x by ASM_REWRITE_TAC [REAL_ARITH `&.0 <=. (&.0 -. (&.0))`], hyp5;
        end;
      qed by CLEAN_ASSUME_TAC
        (REAL_ARITH
           `(&.0 <= y) /\ (&.0 <=. x) /\ (y+x <= (&.0)) ==> ((x= &.0) /\ (y= &.0))`), hyp, hyp2, hyp4, sufficient5;
    end;
  qed by DISJ_CASES_TAC (REAL_ARITH `&.0 < (y+x) \/ (y+x <=. (&.0))`), hyp, hyp2, first, second;
  &0 <= y * y - x * x ==> &0 <= y - x [sufficient2] by REWRITE_TAC [GSYM REAL_DIFFSQ], sufficient3;
  x * x <= y * y ==> x <= y [sufficient] by ONCE_REWRITE_TAC [REAL_ARITH `(a <=. b) <=> (&.0 <= (b - a))`], sufficient2;
qed by MATCH_MP_TAC, sufficient, hyp;
|miz}))]);;

  (* }}} *)

let max_num_sequence = prove_by_refinement(
  `!(t:num->num). (?n. !m. (n <=| m) ==> (t m = 0)) ==>
      (?M. !i. (t i <=| M))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:57:4:max_num_sequence:0", {miz|!(t:num->num). ((exists n. forall m. n <= m ==> t m = 0)
==> (exists M. forall i. t i <= M))
proof
  let t be num->num;
  forall n.
      (forall m. n <= m ==> t m = 0) ==> (exists M. forall i. t i <= M) [sufficient]
  proof
    let n be num;
    forall t.
        (forall m. 0 <= m ==> t m = 0) ==> (exists M. forall i. t i <= M) [base]
    proof
      let t be num->num;
      (forall m. t m = 0) ==> (exists M. forall i. t i <= M) [sufficient4]
      proof
        assume forall m. t m = 0 [hyp];
        take 0;
      qed by ASM_MESON_TAC [ARITH_RULE `(a=0) ==> (a <=|0)`], hyp;
    qed by REWRITE_TAC [ARITH_RULE `0<=|m`], sufficient4;
    now [step]
      let n be num;
      assume forall t.
          (forall m. n <= m ==> t m = 0) ==> (exists M. forall i. t i <= M) [hyp2];
      thus forall t.
          (forall m. SUC n <= m ==> t m = 0)
          ==> (exists M. forall i. t i <= M)
      proof
        let t be num->num;
        assume forall m. SUC n <= m ==> t m = 0 [hyp3];
        set b = \m. if m = n then 0 else t m [definition];
        (\m. if m = n then 0 else t m) = b [fold] by SYM, definition;
        now [sufficient5]
          assume (forall m. n <= m ==> b m = 0) ==> (exists M. forall i. b i <= M) [hyp4];
          thus exists M. forall i. t i <= M
          proof
            b n = 0 /\ (forall m. ~(m = n) ==> b m = t m) [first]
            proof
              (if n = n then 0 else t n) = 0 /\
              (forall m. ~(m = n) ==> (if m = n then 0 else t m) = t m) [sufficient6]
              proof
                thus (if n = n then 0 else t n) = 0
                proof
                  cases;
                  suppose n = n [case_hyp3];
                    0 = 0 [reduced3] by REWRITE_TAC [];
                  qed by REWRITE_TAC, case_hyp3, reduced3;
                  suppose ~(n = n) [case_hyp4];
                    t n = 0 [reduced4] by ASM_MESON_TAC [], hyp2, hyp3, fold, hyp4, case_hyp4;
                  qed by REWRITE_TAC, case_hyp4, reduced4;
                end;
                thus forall m. ~(m = n) ==> (if m = n then 0 else t m) = t m
                proof
                  let m be num;
                  cases;
                  suppose m = n [case_hyp];
                    ~true ==> 0 = t m [reduced] by REWRITE_TAC [];
                  qed by REWRITE_TAC, case_hyp, reduced;
                  suppose ~(m = n) [case_hyp2];
                    ~false ==> t m = t m [reduced2] by REWRITE_TAC [];
                  qed by REWRITE_TAC, case_hyp2, reduced2;
                end;
              end;
            qed by EXPAND_TAC "b", hyp2, hyp3, fold, hyp4, sufficient6;
            b n = 0 /\ (forall m. ~(m = n) ==> b m = t m)
            ==> (exists M. forall i. t i <= M) [second]
            proof
              assume b n = 0 /\ (forall m. ~(m = n) ==> b m = t m) [hyp5];
              forall m. n <= m ==> b m = 0 [first2]
              proof
                let m be num;
                cases;
                suppose m = n [case_hyp5];
                qed by ASM_REWRITE_TAC [], hyp2, hyp3, fold, hyp4, hyp5, case_hyp5;
                suppose ~(m = n) [case_hyp6];
                  n <= m /\ ~(m = n) ==> SUC n <= m [first3] by ARITH_TAC, hyp2, hyp3, fold, hyp4, hyp5, case_hyp6;
                  (n <= m /\ ~(m = n) ==> SUC n <= m) ==> n <= m ==> b m = 0 [second2]
                  proof
                    (n <= m ==> SUC n <= m) ==> n <= m ==> b m = 0 [sufficient8]
                    proof
                      assume n <= m ==> SUC n <= m [hyp6];
                      assume n <= m [hyp7];
                    qed by ASM_MESON_TAC [], hyp2, hyp3, fold, hyp4, hyp5, case_hyp6, hyp6, hyp7;
                  qed by ASM_REWRITE_TAC [], hyp2, hyp3, fold, hyp4, hyp5, case_hyp6, sufficient8;
                qed by SUBGOAL_TAC `(n <=| m) /\ (~(m = n)) ==> (SUC n <=| m)`, hyp2, hyp3, fold, hyp4, hyp5, case_hyp6, first3, second2;
              end;
              (forall m. n <= m ==> b m = 0)
              ==> ((forall m. n <= m ==> b m = 0) ==> (exists M. forall i. b i <= M))
              ==> (exists M. forall i. t i <= M) [second3]
              proof
                (exists M. forall i. b i <= M) ==> (exists M. forall i. t i <= M) [sufficient9]
                proof
                  assume exists M. forall i. b i <= M [given];
                  consider M such that forall i. b i <= M [given_fact] by MESON_TAC, given;
                  take M + t n;
                  let i be num;
                  cases;
                  suppose i = n [case_hyp7];
                    t n <= M + t n [sufficient10] by ARITH_TAC, hyp2, hyp3, fold, hyp4, hyp5, given_fact, case_hyp7;
                  qed by ASM_REWRITE_TAC [], hyp2, hyp3, fold, hyp4, hyp5, given_fact, case_hyp7, sufficient10;
                  suppose ~(i = n) [case_hyp8];
                    t i <= M [sufficient11] by ASM_MESON_TAC [], hyp2, hyp3, fold, hyp4, hyp5, given_fact, case_hyp8;
                  qed by MATCH_MP_TAC (ARITH_RULE `x <=| M ==> (x <=| M+ u)`), sufficient11;
                end;
              qed by DISCH_THEN (fun t -> REWRITE_TAC [t]), hyp2, hyp3, fold, hyp4, hyp5, sufficient9;
              ((forall m. n <= m ==> b m = 0) ==> (exists M. forall i. b i <= M))
              ==> (exists M. forall i. t i <= M) [sufficient7] by SUBGOAL_TAC `!m. (n<=|m) ==> (b m =0)`, hyp2, hyp3, fold, hyp4, hyp5, first2, second3;
            qed by FIRST_ASSUM (fun t -> MP_TAC (SPEC `b:num->num` t)), hyp2, hyp3, fold, hyp4, hyp5, sufficient7;
          qed by SUBGOAL_TAC
            `((b:num->num) (n) = 0) /\ (!m. ~(m=n) ==> (b m = t m))`, hyp2, hyp3, fold, hyp4, first, second;
        end;
      qed by FIRST_ASSUM (fun t -> ASSUME_TAC (SPEC `b:num->num` t)), hyp2, hyp3, fold, sufficient5;
    end;
    (((!) :(num->bool)->bool)
     (\(n :num).
      (((!) :((num->num)->bool)->bool)
       (\(t :num->num).
        ((((==>) :bool->bool->bool)
          (((!) :(num->bool)->bool)
           (\(m :num).
            ((((==>) :bool->bool->bool)
              ((((<=) :num->num->bool) (n :num)) (m :num)))
             ((((=) :num->num->bool) ((t :num->num) (m :num)))
              ((NUMERAL :num->num) (_0 :num)))))))
         (((?) :(num->bool)->bool)
          (\(M :num).
           (((!) :(num->bool)->bool)
            (\(i :num).
             ((((<=) :num->num->bool) ((t :num->num) (i :num))) (M :num))))))))))) [sufficient3] by INDUCT_TAC, base, step;
    forall t.
        (forall m. n <= m ==> t m = 0) ==> (exists M. forall i. t i <= M) [sufficient2] by SPEC_TAC (`n:num`, `n:num`), sufficient3;
  qed by SPEC_TAC (`t:num->num`, `t:num->num`), sufficient2;
qed by REWRITE_TAC [GSYM LEFT_FORALL_IMP_THM], sufficient;
|miz}))]);;
  (* }}} *)

let REAL_INV_LT = prove_by_refinement(
  `!x y z. (&.0 <. x) ==> ((inv(x)*y < z) <=> (y <. x*z))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:109:4:REAL_INV_LT:0", {miz|forall x y z. &0 < x ==> (inv x * y < z <=> y < x * z)
proof
  let x y z be real;
  assume &0 < x [hyp];
  y < z * x <=> y < x * z [sufficient3] by REAL_ARITH_TAC, hyp;
  y / x < z <=> y < x * z [sufficient2] by ASM_SIMP_TAC [REAL_LT_LDIV_EQ], hyp, sufficient3;
  y * inv x < z <=> y < x * z [sufficient] by REWRITE_TAC [GSYM real_div], sufficient2;
qed by REWRITE_TAC [REAL_ARITH `inv x * y = y* inv x`], sufficient;
|miz}))]);;
  (* }}} *)

let REAL_MUL_NN = prove_by_refinement(
  `!x y. (&.0 <= x*y) <=>
    ((&.0 <= x /\ (&.0 <=. y)) \/ ((x <= &.0) /\ (y <= &.0) ))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:122:4:REAL_MUL_NN:0", {miz|!(x:real) (y:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_mul:real->real->real) (x:real) (y:real)) =
    ((real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
     (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real) \/
     (real_le:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
     (real_le:real->real->bool) (y:real) ((real_of_num:num->real)0)) [1]
proof
  let x y be real;
  !(x:real) (y:real).
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
      ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_mul:real->real->real) (x:real) (y:real)) =
          ((real_le:real->real->bool) ((real_of_num:num->real)0)
           (x:real) /\
           (real_le:real->real->bool) ((real_of_num:num->real)0)
           (y:real) \/
           (real_le:real->real->bool) (x:real)
           ((real_of_num:num->real)0) /\
           (real_le:real->real->bool) (y:real)
           ((real_of_num:num->real)0)) [2]
  proof
    let x y be real;
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (x:real) [3];
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_mul:real->real->real) (x:real) (y:real))
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real) [4]
      by MIZ3_HOL_CONTEXT ["Z-0"] (ASM_MESON_TAC [REAL_PROP_NN_LCANCEL]),3;
    (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real)
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_mul:real->real->real) (x:real) (y:real)) [5]
      by MIZ3_HOL_CONTEXT ["Z-0"] (ASM_MESON_TAC [REAL_LE_MUL; REAL_LT_IMP_LE]),3;
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_mul:real->real->real) (x:real) (y:real)) =
    (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real) [6]
      by MIZ3_HOL_BRANCHES ["Z-0"] 2 (EQ_TAC),3,4,5;
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_mul:real->real->real) (x:real) (y:real)) =
    ((real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
     (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real) \/
     (real_le:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
     (real_le:real->real->bool) (y:real) ((real_of_num:num->real)0)) [7] by MIZ3_HOL_BRANCHES ["Z-0"] 1 (ASM_SIMP_TAC
  [REAL_ARITH (parse_term "((&.0 <. x) ==> (&.0 <=. x))");
  REAL_ARITH (parse_term "(&.0 <. x) ==> ~(x <=. &.0)")]),3,6;
  qed by MIZ3_HOL_BRANCHES ["Z-0"] 1 (!EVERY_STEP_TAC),3,7;
  (!(x:real) (y:real).
       (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
       ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
           ((real_mul:real->real->real) (x:real) (y:real)) =
           ((real_le:real->real->bool) ((real_of_num:num->real)0)
            (x:real) /\
            (real_le:real->real->bool) ((real_of_num:num->real)0)
            (y:real) \/
            (real_le:real->real->bool) (x:real)
            ((real_of_num:num->real)0) /\
            (real_le:real->real->bool) (y:real)
            ((real_of_num:num->real)0)))
  ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) (x:real) (y:real)) =
      ((real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
       (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real) \/
       (real_le:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
       (real_le:real->real->bool) (y:real) ((real_of_num:num->real)0)) [8]
  proof
    assume !(x:real) (y:real).
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (x:real)
               ==> (real_le:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((real_mul:real->real->real) (x:real) (y:real)) =
                   ((real_le:real->real->bool)
                    ((real_of_num:num->real)0)
                    (x:real) /\
                    (real_le:real->real->bool)
                    ((real_of_num:num->real)0)
                    (y:real) \/
                    (real_le:real->real->bool) (x:real)
                    ((real_of_num:num->real)0) /\
                    (real_le:real->real->bool) (y:real)
                    ((real_of_num:num->real)0)) [9];
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_mul:real->real->real) (x:real) (y:real)) =
        ((real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
         (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real) \/
         (real_le:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
         (real_le:real->real->bool) (y:real) ((real_of_num:num->real)0)) [10]
    proof
      assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (x:real) [11];
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) (x:real) (y:real)) =
      ((real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
       (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real) \/
       (real_le:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
       (real_le:real->real->bool) (y:real) ((real_of_num:num->real)0)) [12]
        by MIZ3_HOL_CONTEXT ["Z-0"; "Z-1"] (ASM_MESON_TAC []),9,11;
    qed by MIZ3_HOL_BRANCHES ["Z-0"; ""] 1 (!EVERY_STEP_TAC),9,11,12;
    (x:real) = (real_of_num:num->real)0 \/
    (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0)
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_mul:real->real->real) (x:real) (y:real)) =
        ((real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
         (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real) \/
         (real_le:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
         (real_le:real->real->bool) (y:real) ((real_of_num:num->real)0)) [13]
    proof
      assume (x:real) = (real_of_num:num->real)0 \/
             (real_lt:real->real->bool) (x:real)
             ((real_of_num:num->real)0) [14];
      (x:real) = (real_of_num:num->real)0
      ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_mul:real->real->real) (x:real) (y:real)) =
          ((real_le:real->real->bool) ((real_of_num:num->real)0)
           (x:real) /\
           (real_le:real->real->bool) ((real_of_num:num->real)0)
           (y:real) \/
           (real_le:real->real->bool) (x:real)
           ((real_of_num:num->real)0) /\
           (real_le:real->real->bool) (y:real)
           ((real_of_num:num->real)0)) [15]
      proof
        assume (x:real) = (real_of_num:num->real)0 [16];
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_mul:real->real->real) ((real_of_num:num->real)0)
        (y:real)) =
        ((real_le:real->real->bool) ((real_of_num:num->real)0)
         ((real_of_num:num->real)0) /\
         (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real) \/
         (real_le:real->real->bool) ((real_of_num:num->real)0)
         ((real_of_num:num->real)0) /\
         (real_le:real->real->bool) (y:real) ((real_of_num:num->real)0)) [17]
          by MIZ3_HOL_CONTEXT ["Z-0"; "Z-1"] (REAL_ARITH_TAC),9,16;
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_mul:real->real->real) (x:real) (y:real)) =
        ((real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
         (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real) \/
         (real_le:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
         (real_le:real->real->bool) (y:real) ((real_of_num:num->real)0)) [18]
          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (ASM_REWRITE_TAC []),9,16,17;
      qed by MIZ3_HOL_BRANCHES ["Z-0"; ""] 1 (!EVERY_STEP_TAC),9,16,18;
      (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0)
      ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_mul:real->real->real) (x:real) (y:real)) =
          ((real_le:real->real->bool) ((real_of_num:num->real)0)
           (x:real) /\
           (real_le:real->real->bool) ((real_of_num:num->real)0)
           (y:real) \/
           (real_le:real->real->bool) (x:real)
           ((real_of_num:num->real)0) /\
           (real_le:real->real->bool) (y:real)
           ((real_of_num:num->real)0)) [19]
      proof
        assume (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0) [20];
        ((real_lt:real->real->bool) ((real_of_num:num->real)0)
         ((real_neg:real->real) (x:real))
         ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
             ((real_mul:real->real->real)
              ((real_neg:real->real) (x:real))
             ((real_neg:real->real) (y:real))) =
             ((real_le:real->real->bool) ((real_of_num:num->real)0)
              ((real_neg:real->real) (x:real)) /\
              (real_le:real->real->bool) ((real_of_num:num->real)0)
              ((real_neg:real->real) (y:real)) \/
              (real_le:real->real->bool)
              ((real_neg:real->real) (x:real))
              ((real_of_num:num->real)0) /\
              (real_le:real->real->bool)
              ((real_neg:real->real) (y:real))
              ((real_of_num:num->real)0)))
        ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
            ((real_mul:real->real->real) (x:real) (y:real)) =
            (real_le:real->real->bool) (y:real)
            ((real_of_num:num->real)0) [21]
        proof
          assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 ((real_neg:real->real) (x:real))
                 ==> (real_le:real->real->bool)
                     ((real_of_num:num->real)0)
                     ((real_mul:real->real->real)
                      ((real_neg:real->real) (x:real))
                     ((real_neg:real->real) (y:real))) =
                     ((real_le:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((real_neg:real->real) (x:real)) /\
                      (real_le:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((real_neg:real->real) (y:real)) \/
                      (real_le:real->real->bool)
                      ((real_neg:real->real) (x:real))
                      ((real_of_num:num->real)0) /\
                      (real_le:real->real->bool)
                      ((real_neg:real->real) (y:real))
                      ((real_of_num:num->real)0)) [22];
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_mul:real->real->real) (x:real) (y:real)) =
          ((real_le:real->real->bool) (x:real)
           ((real_of_num:num->real)0) /\
           (real_le:real->real->bool) (y:real)
           ((real_of_num:num->real)0) \/
           (real_le:real->real->bool) ((real_of_num:num->real)0)
           (x:real) /\
           (real_le:real->real->bool) ((real_of_num:num->real)0)
           (y:real))
          ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
              ((real_mul:real->real->real) (x:real) (y:real)) =
              (real_le:real->real->bool) (y:real)
              ((real_of_num:num->real)0) [23] by MIZ3_HOL_CONTEXT ["Z-1"] (ASM_SIMP_TAC
  [REAL_ARITH (parse_term "((x <. &.0) ==> ~(&.0 <=. x))");
  REAL_ARITH (parse_term "(x <. &.0) ==> (x <=. &.0)")]),20;
          ((real_lt:real->real->bool) (x:real)
           ((real_of_num:num->real)0)
           ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
               ((real_mul:real->real->real) (x:real) (y:real)) =
               ((real_le:real->real->bool) (x:real)
                ((real_of_num:num->real)0) /\
                (real_le:real->real->bool) (y:real)
                ((real_of_num:num->real)0) \/
                (real_le:real->real->bool) ((real_of_num:num->real)0)
                (x:real) /\
                (real_le:real->real->bool) ((real_of_num:num->real)0)
                (y:real)))
          ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
              ((real_mul:real->real->real) (x:real) (y:real)) =
              (real_le:real->real->bool) (y:real)
              ((real_of_num:num->real)0) [24]
            by MIZ3_HOL_BRANCHES ["Z-1"] 1 (ASM_REWRITE_TAC []),20,23;
          ((real_lt:real->real->bool) ((real_of_num:num->real)0)
           ((real_neg:real->real) (x:real))
           ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
               ((real_mul:real->real->real)
                ((real_neg:real->real) (x:real))
               ((real_neg:real->real) (y:real))) =
               ((real_le:real->real->bool) ((real_of_num:num->real)0)
                ((real_neg:real->real) (x:real)) /\
                (real_le:real->real->bool) ((real_of_num:num->real)0)
                ((real_neg:real->real) (y:real)) \/
                (real_le:real->real->bool)
                ((real_neg:real->real) (x:real))
                ((real_of_num:num->real)0) /\
                (real_le:real->real->bool)
                ((real_neg:real->real) (y:real))
                ((real_of_num:num->real)0)))
          ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
              ((real_mul:real->real->real) (x:real) (y:real)) =
              (real_le:real->real->bool) (y:real)
              ((real_of_num:num->real)0) [25]
            by MIZ3_HOL_BRANCHES ["Z-1"] 1 (REDUCE_TAC),20,24;
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_mul:real->real->real) (x:real) (y:real)) =
          (real_le:real->real->bool) (y:real)
          ((real_of_num:num->real)0) [26]
            by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (UND 0),20,22,25;
        qed
          by MIZ3_HOL_BRANCHES ["Z-1"; ""] 1 (!EVERY_STEP_TAC),20,22,26;
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_mul:real->real->real) (x:real) (y:real)) =
        (real_le:real->real->bool) (y:real) ((real_of_num:num->real)0) [27]
          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (USE 0 (SPECL [parse_term "--. (x:real)"; parse_term "--. (y:real)"])),9,20,21;
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_mul:real->real->real) (x:real) (y:real)) =
        ((real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
         (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real) \/
         (real_le:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
         (real_le:real->real->bool) (y:real) ((real_of_num:num->real)0)) [28] by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (ASM_SIMP_TAC
  [REAL_ARITH (parse_term "((x <. &.0) ==> ~(&.0 <=. x))");
  REAL_ARITH (parse_term "(x <. &.0) ==> (x <=. &.0)")]),9,20,27;
      qed by MIZ3_HOL_BRANCHES ["Z-0"; ""] 1 (!EVERY_STEP_TAC),9,20,28;
      (x:real) = (real_of_num:num->real)0 \/
      (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0)
      ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_mul:real->real->real) (x:real) (y:real)) =
          ((real_le:real->real->bool) ((real_of_num:num->real)0)
           (x:real) /\
           (real_le:real->real->bool) ((real_of_num:num->real)0)
           (y:real) \/
           (real_le:real->real->bool) (x:real)
           ((real_of_num:num->real)0) /\
           (real_le:real->real->bool) (y:real)
           ((real_of_num:num->real)0)) [29]
        by MIZ3_HOL_BRANCHES ["Z-0"] 2 (DISCH_THEN DISJ_CASES_TAC),9,15,19;
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) (x:real) (y:real)) =
      ((real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
       (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real) \/
       (real_le:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
       (real_le:real->real->bool) (y:real) ((real_of_num:num->real)0)) [30]
        by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (UND 1),9,14,29;
    qed by MIZ3_HOL_BRANCHES ["Z-0"; ""] 1 (!EVERY_STEP_TAC),9,14,30;
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_mul:real->real->real) (x:real) (y:real)) =
    ((real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
     (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real) \/
     (real_le:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
     (real_le:real->real->bool) (y:real) ((real_of_num:num->real)0)) [31]
      by MIZ3_HOL_BRANCHES ["Z-0"] 2 (DISJ_CASES_TAC
  (REAL_ARITH (parse_term "(&.0 < x) \\/ (x = &.0) \\/ (x < &.0)"))),9,10,13;
  qed by MIZ3_HOL_BRANCHES [""] 1 (!EVERY_STEP_TAC),9,31;
  (real_le:real->real->bool) ((real_of_num:num->real)0)
  ((real_mul:real->real->real) (x:real) (y:real)) =
  ((real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
   (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real) \/
   (real_le:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
   (real_le:real->real->bool) (y:real) ((real_of_num:num->real)0)) [32]
    by MIZ3_HOL_BRANCHES [] 2 (SUBGOAL_TAC
  (parse_term
     "! x y. ((&.0 < x) ==> ((&.0 <= x*y) <=> ((&.0 <= x /\\ (&.0 <=. y)) \\/ ((x <= &.0) /\\ (y <= &.0) ))))")),2,8;
qed by MIZ3_HOL_BRANCHES [] 1 (!EVERY_STEP_TAC),32;
|miz}))]);;
  (* }}} *)

let ABS_SQUARE = prove_by_refinement(
  `!t u. abs(t) <. u ==> t*t <. u*u`,
  (* {{{ proof *)

  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:149:4:ABS_SQUARE:0", {miz|!(t:real) (u:real).
    (real_lt:real->real->bool) ((real_abs:real->real) (t:real))
    (u:real)
    ==> (real_lt:real->real->bool)
        ((real_mul:real->real->real) (t:real) (t:real))
        ((real_mul:real->real->real) (u:real) (u:real)) [1]
proof
  let t u be real;
  (!(x:real).
       (real_le:real->real->bool) ((real_of_num:num->real)0)
       ((real_abs:real->real) (x:real)))
  ==> (real_lt:real->real->bool) ((real_abs:real->real) (t:real))
      (u:real)
  ==> (real_lt:real->real->bool)
      ((real_mul:real->real->real) ((real_abs:real->real) (t:real))
      ((real_abs:real->real) (t:real)))
      ((real_mul:real->real->real) (u:real) (u:real)) [2]
  proof
    assume !(x:real).
               (real_le:real->real->bool) ((real_of_num:num->real)0)
               ((real_abs:real->real) (x:real)) [3];
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_abs:real->real) (t:real))
    ==> (real_lt:real->real->bool) ((real_abs:real->real) (t:real))
        (u:real)
    ==> (real_lt:real->real->bool)
        ((real_mul:real->real->real) ((real_abs:real->real) (t:real))
        ((real_abs:real->real) (t:real)))
        ((real_mul:real->real->real) (u:real) (u:real)) [4]
    proof
      assume (real_le:real->real->bool) ((real_of_num:num->real)0)
             ((real_abs:real->real) (t:real)) [5];
      !(b:real).
          (real_abs:real->real) (t:real) = (b:real)
          ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
              (b:real)
          ==> (real_lt:real->real->bool) (b:real) (u:real)
          ==> (real_lt:real->real->bool)
              ((real_mul:real->real->real) (b:real) (b:real))
              ((real_mul:real->real->real) (u:real) (u:real)) [6]
      proof
        let b be real;
        assume (real_abs:real->real) (t:real) = (b:real) [7];
        assume (real_le:real->real->bool) ((real_of_num:num->real)0)
               (b:real) [8];
        (real_lt:real->real->bool) (b:real) (u:real)
        ==> (real_lt:real->real->bool)
            ((real_mul:real->real->real) (b:real) (b:real))
            ((real_mul:real->real->real) (u:real) (u:real)) [9]
        proof
          assume (real_lt:real->real->bool) (b:real) (u:real) [10];
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          (b:real) /\
          (real_lt:real->real->bool) (b:real) (u:real) /\
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          (b:real) /\
          (real_lt:real->real->bool) (b:real) (u:real) [11]
            by MIZ3_HOL_CONTEXT ["Z-0"; "Z-1"] (ASM_REWRITE_TAC []),8,10;
          (real_lt:real->real->bool)
          ((real_mul:real->real->real) (b:real) (b:real))
          ((real_mul:real->real->real) (u:real) (u:real)) [12]
            by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (MATCH_MP_TAC REAL_PROP_LT_LRMUL),8,10,11;
        qed
          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (!EVERY_STEP_TAC),8,10,12;
      qed by MIZ3_HOL_BRANCHES ["Z-0"; ""] 1 (!EVERY_STEP_TAC),8,7,9;
      (real_lt:real->real->bool) ((real_abs:real->real) (t:real))
      (u:real)
      ==> (real_lt:real->real->bool)
          ((real_mul:real->real->real) ((real_abs:real->real) (t:real))
          ((real_abs:real->real) (t:real)))
          ((real_mul:real->real->real) (u:real) (u:real)) [13]
        by MIZ3_HOL_BRANCHES ["Z-0"] 1 (ABBREV_TAC (parse_term "(b:real) = (abs t)")),5,6;
    qed by MIZ3_HOL_BRANCHES [""] 1 (!EVERY_STEP_TAC),5,13;
    (real_lt:real->real->bool) ((real_abs:real->real) (t:real))
    (u:real)
    ==> (real_lt:real->real->bool)
        ((real_mul:real->real->real) ((real_abs:real->real) (t:real))
        ((real_abs:real->real) (t:real)))
        ((real_mul:real->real->real) (u:real) (u:real)) [14]
      by MIZ3_HOL_BRANCHES ["Z-0"] 1 (USE 0 (SPEC (parse_term "t:real"))),3,4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (!EVERY_STEP_TAC),3,14;
  (real_lt:real->real->bool) ((real_abs:real->real) (t:real)) (u:real)
  ==> (real_lt:real->real->bool)
      ((real_mul:real->real->real) ((real_abs:real->real) (t:real))
      ((real_abs:real->real) (t:real)))
      ((real_mul:real->real->real) (u:real) (u:real)) [15]
    by MIZ3_HOL_BRANCHES [] 1 (ASSUME_TAC REAL_ABS_POS),2;
  (real_lt:real->real->bool) ((real_abs:real->real) (t:real)) (u:real)
  ==> (real_lt:real->real->bool)
      ((real_mul:real->real->real) (t:real) (t:real))
      ((real_mul:real->real->real) (u:real) (u:real)) [16]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC
  (SUBS_CONV
     [SPEC (parse_term "t:real") (REWRITE_RULE [POW_2] (GSYM REAL_POW2_ABS))])),15;
qed by MIZ3_HOL_BRANCHES [] 1 (!EVERY_STEP_TAC),16;
|miz}))]);;

  (* }}} *)

let ABS_SQUARE_LE = prove_by_refinement(
  `!t u. abs(t) <=. u ==> t*t <=. u*u`,
  (* {{{ proof *)

  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:167:4:ABS_SQUARE_LE:0", {miz|!(t:real) (u:real).
    (real_le:real->real->bool) ((real_abs:real->real) (t:real))
    (u:real)
    ==> (real_le:real->real->bool)
        ((real_mul:real->real->real) (t:real) (t:real))
        ((real_mul:real->real->real) (u:real) (u:real)) [1]
proof
  let t u be real;
  (!(x:real).
       (real_le:real->real->bool) ((real_of_num:num->real)0)
       ((real_abs:real->real) (x:real)))
  ==> (real_le:real->real->bool) ((real_abs:real->real) (t:real))
      (u:real)
  ==> (real_le:real->real->bool)
      ((real_mul:real->real->real) ((real_abs:real->real) (t:real))
      ((real_abs:real->real) (t:real)))
      ((real_mul:real->real->real) (u:real) (u:real)) [2]
  proof
    assume !(x:real).
               (real_le:real->real->bool) ((real_of_num:num->real)0)
               ((real_abs:real->real) (x:real)) [3];
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_abs:real->real) (t:real))
    ==> (real_le:real->real->bool) ((real_abs:real->real) (t:real))
        (u:real)
    ==> (real_le:real->real->bool)
        ((real_mul:real->real->real) ((real_abs:real->real) (t:real))
        ((real_abs:real->real) (t:real)))
        ((real_mul:real->real->real) (u:real) (u:real)) [4]
    proof
      assume (real_le:real->real->bool) ((real_of_num:num->real)0)
             ((real_abs:real->real) (t:real)) [5];
      !(b:real).
          (real_abs:real->real) (t:real) = (b:real)
          ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
              (b:real)
          ==> (real_le:real->real->bool) (b:real) (u:real)
          ==> (real_le:real->real->bool)
              ((real_mul:real->real->real) (b:real) (b:real))
              ((real_mul:real->real->real) (u:real) (u:real)) [6]
      proof
        let b be real;
        assume (real_abs:real->real) (t:real) = (b:real) [7];
        assume (real_le:real->real->bool) ((real_of_num:num->real)0)
               (b:real) [8];
        (real_le:real->real->bool) (b:real) (u:real)
        ==> (real_le:real->real->bool)
            ((real_mul:real->real->real) (b:real) (b:real))
            ((real_mul:real->real->real) (u:real) (u:real)) [9]
        proof
          assume (real_le:real->real->bool) (b:real) (u:real) [10];
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          (b:real) /\
          (real_le:real->real->bool) (b:real) (u:real) /\
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          (b:real) /\
          (real_le:real->real->bool) (b:real) (u:real) [11]
            by MIZ3_HOL_CONTEXT ["Z-0"; "Z-1"] (ASM_REWRITE_TAC []),8,10;
          (real_le:real->real->bool)
          ((real_mul:real->real->real) (b:real) (b:real))
          ((real_mul:real->real->real) (u:real) (u:real)) [12]
            by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (MATCH_MP_TAC REAL_PROP_LE_LRMUL),8,10,11;
        qed
          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (!EVERY_STEP_TAC),8,10,12;
      qed by MIZ3_HOL_BRANCHES ["Z-0"; ""] 1 (!EVERY_STEP_TAC),8,7,9;
      (real_le:real->real->bool) ((real_abs:real->real) (t:real))
      (u:real)
      ==> (real_le:real->real->bool)
          ((real_mul:real->real->real) ((real_abs:real->real) (t:real))
          ((real_abs:real->real) (t:real)))
          ((real_mul:real->real->real) (u:real) (u:real)) [13]
        by MIZ3_HOL_BRANCHES ["Z-0"] 1 (ABBREV_TAC (parse_term "(b:real) = (abs t)")),5,6;
    qed by MIZ3_HOL_BRANCHES [""] 1 (!EVERY_STEP_TAC),5,13;
    (real_le:real->real->bool) ((real_abs:real->real) (t:real))
    (u:real)
    ==> (real_le:real->real->bool)
        ((real_mul:real->real->real) ((real_abs:real->real) (t:real))
        ((real_abs:real->real) (t:real)))
        ((real_mul:real->real->real) (u:real) (u:real)) [14]
      by MIZ3_HOL_BRANCHES ["Z-0"] 1 (USE 0 (SPEC (parse_term "t:real"))),3,4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (!EVERY_STEP_TAC),3,14;
  (real_le:real->real->bool) ((real_abs:real->real) (t:real)) (u:real)
  ==> (real_le:real->real->bool)
      ((real_mul:real->real->real) ((real_abs:real->real) (t:real))
      ((real_abs:real->real) (t:real)))
      ((real_mul:real->real->real) (u:real) (u:real)) [15]
    by MIZ3_HOL_BRANCHES [] 1 (ASSUME_TAC REAL_ABS_POS),2;
  (real_le:real->real->bool) ((real_abs:real->real) (t:real)) (u:real)
  ==> (real_le:real->real->bool)
      ((real_mul:real->real->real) (t:real) (t:real))
      ((real_mul:real->real->real) (u:real) (u:real)) [16]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC
  (SUBS_CONV
     [SPEC (parse_term "t:real") (REWRITE_RULE [POW_2] (GSYM REAL_POW2_ABS))])),15;
qed by MIZ3_HOL_BRANCHES [] 1 (!EVERY_STEP_TAC),16;
|miz}))]);;

  (* }}} *)

let twopow_eps = prove_by_refinement(
  `!R e. ?n. (&.0 <. R)/\ (&.0 <. e) ==> R*(twopow(--: (&:n))) <. e`,
  (* {{{ proof *)

  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:185:4:twopow_eps:0", {miz|!(R:real) (e:real).
    ?(n:num).
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (R:real) /\
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
        ==> (real_lt:real->real->bool)
            ((real_mul:real->real->real) (R:real)
            ((twopow:int->real)
            ((int_neg:int->int) ((int_of_num:num->int)(n:num)))))
            (e:real) [1]
proof
  let R e be real;
  (!(n:num).
       (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)))
  ==> (?(n:num).
           (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (R:real) /\
           (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (e:real)
           ==> (real_lt:real->real->bool)
               ((real_mul:real->real->real) (R:real)
               ((real_inv:real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))))
               (e:real)) [2]
  proof
    assume !(n:num).
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num)) [3];
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (R:real)
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
    ==> (?(n:num).
             (real_lt:real->real->bool)
             ((real_div:real->real->real) (R:real) (e:real))
             ((real_pow:real->num->real) ((real_of_num:num->real)2)
             (n:num))) [4]
    proof
      assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (R:real) [5];
      assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (e:real) [6];
      (?(n:num).
           (real_le:real->real->bool)
           ((real_div:real->real->real) (R:real) (e:real))
           ((real_of_num:num->real)(n:num)))
      ==> (?(n:num).
               (real_lt:real->real->bool)
               ((real_div:real->real->real) (R:real) (e:real))
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))) [7]
      proof
        assume ?(n:num).
                 (real_le:real->real->bool)
                 ((real_div:real->real->real) (R:real) (e:real))
                 ((real_of_num:num->real)(n:num)) [8];
        !(n:num).
            (real_le:real->real->bool)
            ((real_div:real->real->real) (R:real) (e:real))
            ((real_of_num:num->real)(n:num))
            ==> (?(n:num).
                     (real_lt:real->real->bool)
                     ((real_div:real->real->real) (R:real) (e:real))
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)2)
                     (n:num))) [9]
        proof
          let n be num;
          assume (real_le:real->real->bool)
                 ((real_div:real->real->real) (R:real) (e:real))
                 ((real_of_num:num->real)(n:num)) [10];
          (real_le:real->real->bool)
          ((real_div:real->real->real) (R:real) (e:real))
          ((real_of_num:num->real)(n:num))
          ==> (real_lt:real->real->bool)
              ((real_div:real->real->real) (R:real) (e:real))
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              (n:num)) [11]
            by MIZ3_HOL_CONTEXT ["Z-0"; "Z-2"; "Z-1"] (MESON_TAC [POW_2_LT; REAL_LET_TRANS]),3,6,5;
          (real_lt:real->real->bool)
          ((real_div:real->real->real) (R:real) (e:real))
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (n:num)) [12]
            by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-1"; "Z-3"] 1 (UND 3),3,6,5,10,11;
          ?(n:num).
              (real_lt:real->real->bool)
              ((real_div:real->real->real) (R:real) (e:real))
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              (n:num)) [13]
            by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-1"; "Z-3"] 1 (EXISTS_TAC (parse_term "n:num")),3,6,5,10,12;
        qed
          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-1"; ""] 1 (!EVERY_STEP_TAC),3,6,5,10,13;
        ?(n:num).
            (real_lt:real->real->bool)
            ((real_div:real->real->real) (R:real) (e:real))
            ((real_pow:real->num->real) ((real_of_num:num->real)2)
            (n:num)) [14]
          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-1"; "Z-3"] 1 (CHO 3),3,6,5,8,9;
      qed
        by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-1"; ""] 1 (!EVERY_STEP_TAC),3,6,5,8,14;
      ?(n:num).
          (real_lt:real->real->bool)
          ((real_div:real->real->real) (R:real) (e:real))
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (n:num)) [15]
        by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-1"] 1 (ASSUME_TAC (SPEC (parse_term "R/e") REAL_ARCH_SIMPLE)),3,6,5,7;
    qed
      by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-1"] 1 (!EVERY_STEP_TAC),3,6,5,15;
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (R:real) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
    ==> (?(n:num).
             (real_lt:real->real->bool)
             ((real_div:real->real->real) (R:real) (e:real))
             ((real_pow:real->num->real) ((real_of_num:num->real)2)
             (n:num))) [16]
      by MIZ3_HOL_BRANCHES ["Z-0"] 1 (DISCH_ALL_TAC),3,4;
    ?(n:num).
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (R:real) /\
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
        ==> (real_lt:real->real->bool)
            ((real_div:real->real->real) (R:real) (e:real))
            ((real_pow:real->num->real) ((real_of_num:num->real)2)
            (n:num)) [17]
      by MIZ3_HOL_BRANCHES ["Z-0"] 1 (CONV_TAC (quant_right_CONV "n")),3,16;
    ?(n:num).
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (R:real) /\
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
        ==> (real_lt:real->real->bool) (R:real)
            ((real_mul:real->real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)2)
             (n:num))
            (e:real)) [18]
      by MIZ3_HOL_BRANCHES ["Z-0"] 1 (ASM_SIMP_TAC [GSYM REAL_LT_LDIV_EQ]),3,17;
    ?(n:num).
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (R:real) /\
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
        ==> (real_lt:real->real->bool)
            ((real_mul:real->real->real)
             ((real_inv:real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)2)
             (n:num)))
            (R:real))
            (e:real) [19]
      by MIZ3_HOL_BRANCHES ["Z-0"] 1 (ASM_SIMP_TAC [REAL_INV_LT]),3,18;
    ?(n:num).
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (R:real) /\
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
        ==> (real_lt:real->real->bool)
            ((real_mul:real->real->real) (R:real)
            ((real_inv:real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)2)
            (n:num))))
            (e:real) [20]
      by MIZ3_HOL_BRANCHES ["Z-0"] 1 (ONCE_REWRITE_TAC [REAL_MUL_AC]),3,19;
  qed by MIZ3_HOL_BRANCHES [""] 1 (!EVERY_STEP_TAC),3,20;
  ?(n:num).
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (R:real) /\
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
      ==> (real_lt:real->real->bool)
          ((real_mul:real->real->real) (R:real)
          ((real_inv:real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (n:num))))
          (e:real) [21]
    by MIZ3_HOL_BRANCHES [] 1 (ASSUME_TAC
  (prove ((parse_term "!n. &.0 < &.2 pow n"), (then_ REDUCE_TAC ARITH_TAC)))),2;
  ?(n:num).
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (R:real) /\
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
      ==> (real_lt:real->real->bool)
          ((real_mul:real->real->real) (R:real)
          ((twopow:int->real)
          ((int_neg:int->int) ((int_of_num:num->int)(n:num)))))
          (e:real) [22]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [TWOPOW_NEG]),21;
qed by MIZ3_HOL_BRANCHES [] 1 (!EVERY_STEP_TAC),22;
|miz}))]);;

  (* }}} *)


(* ------------------------------------------------------------------ *)
(* finite products, in imitation of finite sums *)
(* ------------------------------------------------------------------ *)

let prod_EXISTS = prove_by_refinement(
  `?prod. (!f n.  prod(n,0) f = &1) /\
         (!f m n. prod(n,SUC m) f = prod(n,m) f * f(n + m))`,
(* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:212:4:prod_EXISTS:0", {miz|exists prod.
    (forall f n. prod (n,0) f = &1) /\
    (forall f m n. prod (n,SUC m) f = prod (n,m) f * f (n + m))
proof
  now [sufficient]
    let sm be num->num->(num->real)->real;
    assume (forall f n. sm n 0 f = &1) /\
    (forall f m n. sm n (SUC m) f = sm n m f * f (n + m)) [hyp];
    thus exists prod.
        (forall f n. prod (n,0) f = &1) /\
        (forall f m n. prod (n,SUC m) f = prod (n,m) f * f (n + m))
    proof
      (forall f n. (\(n,m) f. sm n m f) (n,0) f = &1) /\
      (forall f m n.
           (\(n,m) f. sm n m f) (n,SUC m) f =
           (\(n,m) f. sm n m f) (n,m) f * f (n + m)) [sufficient2] by (CONV_TAC (DEPTH_CONV GEN_BETA_CONV) THEN ASM_REWRITE_TAC []), hyp;
    qed by EXISTS_TAC `\(n,m) f. (sm:num->num->(num->real)->real) n m f`, hyp, sufficient2;
  end;
qed by (o) CHOOSE_TAC (prove_recursive_functions_exist num_RECURSION)
  `(!f n. sm n 0 f = &1) /\ (!f m n. sm  n (SUC m) f = sm n m f * f(n + m))`, sufficient;
|miz}))]);;
(* }}} *)

let prod_DEF = new_specification ["prod"] prod_EXISTS;;

let prod = Miz3_inline.prove
 (`!n m. (prod(n,0) f = &1) /\
   (prod(n,SUC m) f = prod(n,m) f * f(n + m))`,
(* {{{ proof *)
  ("@binding:Jordan/misc_defs_and_lemmas.ml:225:4:prod:0", {miz|parameter f be num->real;
forall n m.
    prod (n,0) f = &1 /\ prod (n,SUC m) f = prod (n,m) f * f (n + m) by REWRITE_TAC [prod_DEF];
|miz}));;
(* }}} *)

let PROD_TWO = prove_by_refinement(
 `!f n p. prod(0,n) f * prod(n,p) f = prod(0,n + p) f`,
(* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:232:4:PROD_TWO:0", {miz|forall f n p. prod (0,n) f * prod (n,p) f = prod (0,n + p) f
proof
  let f be num->real;
  let n be num;
  prod (0,n) f * prod (n,0) f = prod (0,n + 0) f [base] by REWRITE_TAC [prod; REAL_MUL_RID; MULT_CLAUSES; ADD_0];
  now [step]
    let p be num;
    assume prod (0,n) f * prod (n,p) f = prod (0,n + p) f [hyp];
    thus prod (0,n) f * prod (n,SUC p) f = prod (0,n + SUC p) f
    proof
      prod (0,n) f * prod (n,p) f * f (n + p) = prod (0,n + SUC p) f [sufficient]
      proof
        prod (0,n) f * prod (n,p) f * f (n + p) = prod (0,n + p) f * f (n + p) [sufficient2] by ASM_REWRITE_TAC [REAL_MUL_ASSOC], hyp;
      qed by REWRITE_TAC
        [ARITH_RULE (parse_term "n+| (SUC p) = (SUC (n+|p))");
        prod;
        ARITH_RULE (parse_term "0+|n = n")], hyp, sufficient2;
    qed by REWRITE_TAC [prod; REAL_MUL_RID; MULT_CLAUSES; ADD_0], sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz}))]);;
(* }}} *)


let ABS_PROD = prove_by_refinement(
 `!f m n. abs(prod(m,n) f) = prod(m,n) (\n. abs(f n))`,
(* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:243:4:ABS_PROD:0", {miz|forall f m n. abs (prod (m,n) f) = prod (m,n) (\n. abs (f n))
proof
  let f be num->real;
  let m be num;
  abs (prod (m,0) f) = prod (m,0) (\n. abs (f n)) [base]
  proof
    abs (&1) = &1 [sufficient] by REAL_ARITH_TAC;
  qed by REWRITE_TAC [prod], sufficient;
  now [step]
    let n be num;
    assume abs (prod (m,n) f) = prod (m,n) (\n. abs (f n)) [hyp];
    thus abs (prod (m,SUC n) f) = prod (m,SUC n) (\n. abs (f n)) by ASM_REWRITE_TAC [prod; ABS_MUL], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}))]);;
(* }}} *)

let PROD_EQ = prove_by_refinement
 (`!f g m n. (!r. m <= r /\ r < (n + m) ==> (f(r) = g(r)))
        ==> (prod(m,n) f = prod(m,n) g)`,
(* {{{ proof *)

  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:254:4:PROD_EQ:0", {miz|forall f g m n.
    (forall r. m <= r /\ r < n + m ==> f r = g r)
    ==> prod (m,n) f = prod (m,n) g
proof
  let f be num->real;
  let g be num->real;
  let m be num;
  (forall r. m <= r /\ r < 0 + m ==> f r = g r)
  ==> prod (m,0) f = prod (m,0) g [base] by REWRITE_TAC [prod];
  now [step]
    let n be num;
    assume (forall r. m <= r /\ r < n + m ==> f r = g r)
    ==> prod (m,n) f = prod (m,n) g [hyp];
    thus (forall r. m <= r /\ r < SUC n + m ==> f r = g r)
    ==> prod (m,SUC n) f = prod (m,SUC n) g
    proof
      f (m + n) = g (m + n)
      ==> (forall r. m <= r /\ r < SUC n + m ==> f r = g r)
      ==> prod (m,n) f * f (m + n) = prod (m,n) g * g (m + n) [sufficient3]
      proof
        assume f (m + n) = g (m + n) [hyp2];
        assume forall r. m <= r /\ r < SUC n + m ==> f r = g r [hyp3];
        forall r. m <= r /\ r < n + m ==> f r = g r [sufficient7]
        proof
          let r be num;
          assume m <= r /\ r < n + m [hyp4];
          m <= r /\ r < SUC n + m [sufficient8] by ASM_MESON_TAC
            [ARITH_RULE `r <| (n+| m) ==> (r <| (SUC n +| m))`], hyp2, hyp4;
        qed by FIRST_X_ASSUM MATCH_MP_TAC, hyp2, hyp3, hyp4, sufficient8;
        prod (m,n) f = prod (m,n) g [sufficient6] by FIRST_X_ASSUM MATCH_MP_TAC, hyp, hyp2, hyp3, sufficient7;
        (*) (prod (m,n) f) = (*) (prod (m,n) g) [sufficient5] by AP_TERM_TAC, sufficient6;
        prod (m,n) f * g (m + n) = prod (m,n) g * g (m + n) [sufficient4] by AP_THM_TAC, hyp, hyp2, hyp3, sufficient5;
      qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, sufficient4;
      (m <= m + n /\ m + n < SUC n + m ==> f (m + n) = g (m + n))
      ==> (forall r. m <= r /\ r < SUC n + m ==> f r = g r)
      ==> prod (m,n) f * f (m + n) = prod (m,n) g * g (m + n) [sufficient2] by REWRITE_TAC
        [ARITH_RULE `(m<=| (m+|n))/\ (m +| n <| (SUC n +| m))`], sufficient3;
      (forall r. m <= r /\ r < SUC n + m ==> f r = g r)
      ==> prod (m,n) f * f (m + n) = prod (m,n) g * g (m + n) [sufficient] by DISCH_THEN
        (fun th -> then_ (MP_TAC th) (MP_TAC (SPEC `m+|n` th))), hyp, sufficient2;
    qed by REWRITE_TAC [prod], sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz}))]);;

(* }}} *)

let PROD_POS = prove_by_refinement
 (`!f. (!n. &0 <= f(n)) ==> !m n. &0 <= prod(m,n) f`,
(* {{{ proof *)

  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:275:4:PROD_POS:0", {miz|forall f. (forall n. &0 <= f n) ==> (forall m n. &0 <= prod (m,n) f)
proof
  let f be num->real;
  assume forall n. &0 <= f n [hyp];
  let m be num;
  &0 <= prod (m,0) f [base]
  proof
    &0 <= &1 [sufficient] by REAL_ARITH_TAC, hyp;
  qed by REWRITE_TAC [prod], sufficient;
  now [step]
    let n be num;
    assume &0 <= prod (m,n) f [hyp2];
    thus &0 <= prod (m,SUC n) f
    proof
      &0 <= prod (m,n) f * f (m + n) [sufficient2] by ASM_MESON_TAC [REAL_LE_MUL], hyp, hyp2;
    qed by REWRITE_TAC [prod], sufficient2;
  end;
qed by INDUCT_TAC, base, step;
|miz}))]);;
(* }}} *)

let PROD_POS_GEN = prove_by_refinement
 (`!f m n.
     (!n. m <= n ==> &0 <= f(n))
     ==> &0 <= prod(m,n) f`,
(* {{{ proof *)

  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:286:4:PROD_POS_GEN:0", {miz|forall f m n. (forall n. m <= n ==> &0 <= f n) ==> &0 <= prod (m,n) f
proof
  let f be num->real;
  let m n be num;
  assume forall n. m <= n ==> &0 <= f n [hyp];
  forall n. &0 <= prod (m,n) f [sufficient]
  proof
    &0 <= prod (m,0) f [base]
    proof
      &0 <= &1 [sufficient2] by REAL_ARITH_TAC, hyp;
    qed by REWRITE_TAC [prod], sufficient2;
    now [step]
      let n be num;
      assume &0 <= prod (m,n) f [hyp2];
      thus &0 <= prod (m,SUC n) f
      proof
        &0 <= prod (m,n) f * f (m + n) [sufficient3] by ASM_MESON_TAC [REAL_LE_MUL; ARITH_RULE (parse_term "m <=| (m +| n)")], hyp, hyp2;
      qed by REWRITE_TAC [prod], sufficient3;
    end;
  qed by INDUCT_TAC, base, step;
qed by SPEC_TAC ((parse_term "n:num"), (parse_term "n:num")), hyp, sufficient;
|miz}))]);;
(* }}} *)


let PROD_ABS = Miz3_inline.prove
 (`!f m n. abs(prod(m,n) (\m. abs(f m))) = prod(m,n) (\m. abs(f m))`,
(* {{{ proof *)
  ("@binding:Jordan/misc_defs_and_lemmas.ml:300:4:PROD_ABS:0", {miz|forall f m n.
    abs (prod (m,n) (\m. abs (f m))) = prod (m,n) (\m. abs (f m)) by REWRITE_TAC [ABS_PROD; REAL_ARITH (parse_term "||. (||. x) = (||. x)")];
|miz}));;
(* }}} *)

let PROD_ZERO = prove_by_refinement
 (`!f m n. (?p. (m <= p /\ (p < (n+| m)) /\ (f p = (&.0)))) ==>
         (prod(m,n) f = &0)`,
(* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:306:4:PROD_ZERO:0", {miz|!(f:num->real) (m:num) (n:num).
    (?(p:num).
         (m:num) <= (p:num) /\
         (p:num) < (n:num) + (m:num) /\
         (f:num->real) (p:num) = (real_of_num:num->real)0)
    ==> (prod:num#num->(num->real)->real) ((m:num),(n:num))
        (f:num->real) =
        (real_of_num:num->real)0 [1]
proof
  let f be num->real;
  !(m:num) (n:num).
      (?(p:num).
           (m:num) <= (p:num) /\
           (p:num) < (n:num) + (m:num) /\
           (f:num->real) (p:num) = (real_of_num:num->real)0)
      ==> (prod:num#num->(num->real)->real) ((m:num),(n:num))
          (f:num->real) =
          (real_of_num:num->real)0 [2]
  proof
    let m be num;
    (?(p:num).
     (m:num) <= (p:num) /\
     (p:num) < 0 + (m:num) /\
     (f:num->real) (p:num) = (real_of_num:num->real)0)
    ==> (real_of_num:num->real)1 = (real_of_num:num->real)0 [3]
      by ARITH_TAC;
    (?(p:num).
         (m:num) <= (p:num) /\
         (p:num) < 0 + (m:num) /\
         (f:num->real) (p:num) = (real_of_num:num->real)0)
    ==> (prod:num#num->(num->real)->real) ((m:num),0) (f:num->real) =
        (real_of_num:num->real)0 [4]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [prod]),3;
    !(n:num).
        ((?(p:num).
              (m:num) <= (p:num) /\
              (p:num) < (n:num) + (m:num) /\
              (f:num->real) (p:num) = (real_of_num:num->real)0)
         ==> (prod:num#num->(num->real)->real) ((m:num),(n:num))
             (f:num->real) =
             (real_of_num:num->real)0)
        ==> (?(p:num).
                 (m:num) <= (p:num) /\
                 (p:num) < (SUC:num->num) (n:num) + (m:num) /\
                 (f:num->real) (p:num) = (real_of_num:num->real)0)
        ==> (prod:num#num->(num->real)->real)
            ((m:num),(SUC:num->num) (n:num))
            (f:num->real) =
            (real_of_num:num->real)0 [5]
    proof
      let n be num;
      assume (?(p:num).
                  (m:num) <= (p:num) /\
                  (p:num) < (n:num) + (m:num) /\
                  (f:num->real) (p:num) = (real_of_num:num->real)0)
             ==> (prod:num#num->(num->real)->real) ((m:num),(n:num))
                 (f:num->real) =
                 (real_of_num:num->real)0 [6];
      !(p:num).
          (m:num) <= (p:num) /\
          (p:num) < (SUC:num->num) (n:num) + (m:num) /\
          (f:num->real) (p:num) = (real_of_num:num->real)0
          ==> (real_mul:real->real->real)
              ((prod:num#num->(num->real)->real) ((m:num),(n:num))
              (f:num->real))
              ((f:num->real) ((m:num) + (n:num))) =
              (real_of_num:num->real)0 [7]
      proof
        let p be num;
        assume (m:num) <= (p:num) /\
               (p:num) < (SUC:num->num) (n:num) + (m:num) /\
               (f:num->real) (p:num) = (real_of_num:num->real)0 [8];
        (p:num) < (n:num) + (m:num)
        ==> (real_mul:real->real->real)
            ((prod:num#num->(num->real)->real) ((m:num),(n:num))
            (f:num->real))
            ((f:num->real) ((m:num) + (n:num))) =
            (real_of_num:num->real)0 [9]
        proof
          assume (p:num) < (n:num) + (m:num) [10];
          ?(p:num).
              (m:num) <= (p:num) /\
              (p:num) < (n:num) + (m:num) /\
              (f:num->real) (p:num) = (real_of_num:num->real)0 [11]
            by MIZ3_HOL_CONTEXT ["Z-1"; "Z-2"] (ASM_MESON_TAC []),8,10;
          (prod:num#num->(num->real)->real) ((m:num),(n:num))
          (f:num->real) =
          (real_of_num:num->real)0 [12]
            by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"] 1 (FIRST_X_ASSUM MATCH_MP_TAC),6,8,10,11;
          (real_mul:real->real->real)
          ((prod:num#num->(num->real)->real) ((m:num),(n:num))
          (f:num->real))
          ((f:num->real) ((m:num) + (n:num))) =
          (real_of_num:num->real)0 [13]
            by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"] 1 (MATCH_MP_TAC
  (prove
     ((parse_term "(x = (&.0)) ==> (x *. y = (&.0))"),
       (then_ (DISCH_THEN (fun th -> REWRITE_TAC [th])) REAL_ARITH_TAC)))),6,8,10,12;
        qed
          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; ""] 1 (!EVERY_STEP_TAC),6,8,10,13;
        ~((p:num) < (n:num) + (m:num))
        ==> (real_mul:real->real->real)
            ((prod:num#num->(num->real)->real) ((m:num),(n:num))
            (f:num->real))
            ((f:num->real) ((m:num) + (n:num))) =
            (real_of_num:num->real)0 [14]
        proof
          assume ~((p:num) < (n:num) + (m:num)) [15];
          ((p:num) < (SUC:num->num) (n:num) + (m:num)
           ==> (p:num) = (m:num) + (n:num))
          ==> (real_mul:real->real->real)
              ((prod:num#num->(num->real)->real) ((m:num),(n:num))
              (f:num->real))
              ((f:num->real) ((m:num) + (n:num))) =
              (real_of_num:num->real)0 [16]
          proof
            assume (p:num) < (SUC:num->num) (n:num) + (m:num)
                   ==> (p:num) = (m:num) + (n:num) [17];
            (f:num->real) ((m:num) + (n:num)) =
            (real_of_num:num->real)0 [18]
              by MIZ3_HOL_CONTEXT ["Z-0"; "Z-1"; "Z-2"] (ASM_MESON_TAC []),6,8,17;
            (real_mul:real->real->real)
            ((prod:num#num->(num->real)->real) ((m:num),(n:num))
            (f:num->real))
            ((f:num->real) ((m:num) + (n:num))) =
            (real_of_num:num->real)0 [19]
              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"] 1 (MATCH_MP_TAC
  (prove
     ((parse_term "(x = (&.0)) ==> (y *. x = (&.0))"),
       (then_ (DISCH_THEN (fun th -> REWRITE_TAC [th])) REAL_ARITH_TAC)))),6,8,17,18;
          qed
            by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; ""] 1 (!EVERY_STEP_TAC),6,8,17,19;
          (real_mul:real->real->real)
          ((prod:num#num->(num->real)->real) ((m:num),(n:num))
          (f:num->real))
          ((f:num->real) ((m:num) + (n:num))) =
          (real_of_num:num->real)0 [20] by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"] 1 (POP_ASSUM
  (fun th ->
     ASSUME_TAC
       (MATCH_MP
          (ARITH_RULE
             (parse_term
                "(~(p <| (n+|m)) ==> ((p <| ((SUC n) +| m)) ==> (p = ((m +| n)))))"))
          th))),6,8,15,16;
        qed
          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; ""] 1 (!EVERY_STEP_TAC),6,8,15,20;
        (real_mul:real->real->real)
        ((prod:num#num->(num->real)->real) ((m:num),(n:num))
        (f:num->real))
        ((f:num->real) ((m:num) + (n:num))) =
        (real_of_num:num->real)0 [21]
          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 2 (ASM_CASES_TAC (parse_term "p <| (n+| m)")),6,8,9,14;
      qed by MIZ3_HOL_BRANCHES ["Z-0"; ""] 1 (!EVERY_STEP_TAC),6,8,21;
      (?(p:num).
           (m:num) <= (p:num) /\
           (p:num) < (SUC:num->num) (n:num) + (m:num) /\
           (f:num->real) (p:num) = (real_of_num:num->real)0)
      ==> (real_mul:real->real->real)
          ((prod:num#num->(num->real)->real) ((m:num),(n:num))
          (f:num->real))
          ((f:num->real) ((m:num) + (n:num))) =
          (real_of_num:num->real)0 [22]
        by MIZ3_HOL_BRANCHES ["Z-0"] 1 (DISCH_THEN CHOOSE_TAC),6,7;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [prod]),6,22;
  qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),4,5;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}))]);;
(* }}} *)

let PROD_MUL = prove_by_refinement(
  `!f g m n. prod(m,n) (\n. f(n) * g(n)) = prod(m,n) f * prod(m,n) g`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:324:4:PROD_MUL:0", {miz|forall f g m n.
    prod (m,n) (\n. f n * g n) = prod (m,n) f * prod (m,n) g
proof
  let f g be num->real;
  let m be num;
  prod (m,0) (\n. f n * g n) = prod (m,0) f * prod (m,0) g [base]
  proof
    &1 = &1 * &1 [sufficient] by REAL_ARITH_TAC;
  qed by ASM_REWRITE_TAC [prod], sufficient;
  now [step]
    let n be num;
    assume prod (m,n) (\n. f n * g n) = prod (m,n) f * prod (m,n) g [hyp];
    thus prod (m,SUC n) (\n. f n * g n) = prod (m,SUC n) f * prod (m,SUC n) g
    proof
      (prod (m,n) f * prod (m,n) g) * f (m + n) * g (m + n) =
      (prod (m,n) f * f (m + n)) * prod (m,n) g * g (m + n) [sufficient2] by REWRITE_TAC [REAL_MUL_AC];
    qed by ASM_REWRITE_TAC [prod], hyp, sufficient2;
  end;
qed by INDUCT_TAC, base, step;
|miz}))]);;
  (* }}} *)

let PROD_CMUL = prove_by_refinement(
  `!f c m n. prod(m,n) (\n. c * f(n)) = (c **. n) * prod(m,n) f`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:334:4:PROD_CMUL:0", {miz|forall f c m n. prod (m,n) (\n. c * f n) = c pow n * prod (m,n) f
proof
  let f be num->real;
  let c be real;
  let m be num;
  prod (m,0) (\n. c * f n) = c pow 0 * prod (m,0) f [base]
  proof
    &1 = &1 * &1 [sufficient] by REAL_ARITH_TAC;
  qed by ASM_REWRITE_TAC [prod; pow], sufficient;
  now [step]
    let n be num;
    assume prod (m,n) (\n. c * f n) = c pow n * prod (m,n) f [hyp];
    thus prod (m,SUC n) (\n. c * f n) = c pow SUC n * prod (m,SUC n) f
    proof
      (c pow n * prod (m,n) f) * c * f (m + n) =
      (c * c pow n) * prod (m,n) f * f (m + n) [sufficient2] by REWRITE_TAC [REAL_MUL_AC];
    qed by ASM_REWRITE_TAC [prod; pow], hyp, sufficient2;
  end;
qed by INDUCT_TAC, base, step;
|miz}))]);;
  (* }}} *)

(* ------------------------------------------------------------------ *)
(*  LEMMAS ABOUT SETS                                                 *)
(* ------------------------------------------------------------------ *)

(* IN_ELIM_THM produces garbled results at times. I like this better: *)

(*** JRH replaced this with the "new" IN_ELIM_THM; see how it works.

let IN_ELIM_THM' = prove_by_refinement(
 `(!P. !x:A. x IN (GSPEC P) <=> P x) /\
   (!P. !x:A. x IN (\x. P x) <=> P x) /\
   (!P. !x:A. (GSPEC P) x <=> P x) /\
   (!P (x:A) (t:A). (\t. (?y:A. P y /\ (t = y))) x <=> P x)`,
  (* {{{ proof *)
  [
  REWRITE_TAC[IN; GSPEC];
  MESON_TAC[];
  ]);;
  (* }}} *)

 ****)

let IN_ELIM_THM' = (Miz3_inline.theorem "@binding:Jordan/misc_defs_and_lemmas.ml:366:4:IN_ELIM_THM':0" {miz|((((/\) :bool->bool->bool)
  (((!) :(((bool->A->bool)->bool)->bool)->bool)
   (\(P :(bool->A->bool)->bool).
    (((!) :(A->bool)->bool)
     (\(x :A).
      ((((=) :bool->bool->bool)
        ((((IN) :A->(A->bool)->bool) (x :A))
         ((GSPEC :(A->bool)->A->bool)
          (\(v :A).
           ((P :(bool->A->bool)->bool)
            ((SETSPEC :A->bool->A->bool) (v :A)))))))
       ((P :(bool->A->bool)->bool)
        (\(p :bool).
         (\(t :A).
          ((((/\) :bool->bool->bool) (p :bool))
           ((((=) :A->A->bool) (x :A)) (t :A))))))))))))
 ((((/\) :bool->bool->bool)
   (((!) :((A->bool)->bool)->bool)
    (\(p :A->bool).
     (((!) :(A->bool)->bool)
      (\(x :A).
       ((((=) :bool->bool->bool)
         ((((IN) :A->(A->bool)->bool) (x :A))
          ((GSPEC :(A->bool)->A->bool)
           (\(v :A).
            (((?) :(A->bool)->bool)
             (\(y :A).
              ((((SETSPEC :A->bool->A->bool) (v :A))
                ((p :A->bool) (y :A))) (y :A))))))))
        ((p :A->bool) (x :A))))))))
  ((((/\) :bool->bool->bool)
    (((!) :(((bool->A->bool)->bool)->bool)->bool)
     (\(P :(bool->A->bool)->bool).
      (((!) :(A->bool)->bool)
       (\(x :A).
        ((((=) :bool->bool->bool)
          (((GSPEC :(A->bool)->A->bool)
            (\(v :A).
             ((P :(bool->A->bool)->bool)
              ((SETSPEC :A->bool->A->bool) (v :A))))) (x :A)))
         ((P :(bool->A->bool)->bool)
          (\(p :bool).
           (\(t :A).
            ((((/\) :bool->bool->bool) (p :bool))
             ((((=) :A->A->bool) (x :A)) (t :A))))))))))))
   ((((/\) :bool->bool->bool)
     (((!) :((A->bool)->bool)->bool)
      (\(p :A->bool).
       (((!) :(A->bool)->bool)
        (\(x :A).
         ((((=) :bool->bool->bool)
           (((GSPEC :(A->bool)->A->bool)
             (\(v :A).
              (((?) :(A->bool)->bool)
               (\(y :A).
                ((((SETSPEC :A->bool->A->bool) (v :A))
                  ((p :A->bool) (y :A))) (y :A)))))) (x :A)))
          ((p :A->bool) (x :A))))))))
    (((!) :((A->bool)->bool)->bool)
     (\(p :A->bool).
      (((!) :(A->bool)->bool)
       (\(x :A).
        ((((=) :bool->bool->bool)
          ((((IN) :A->(A->bool)->bool) (x :A))
           (\(y :A). ((p :A->bool) (y :A))))) ((p :A->bool) (x :A))))))))))) [1] by ACCEPT_TAC (IN_ELIM_THM);
|miz});;

let SURJ_IMAGE = prove_by_refinement(
  `!(f:A->B) a b. SURJ f a b ==> (b = (IMAGE f a))`,
(* {{{ proof *)

  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:368:4:SURJ_IMAGE:0", {miz|!(f:A->B) a b. (SURJ f a b ==> b = IMAGE f a)
proof
  let f be A->B;
  let a be A->bool;
  let b be B->bool;
  (forall x. x IN a ==> f x IN b) /\
  (forall x. x IN b ==> (exists y. y IN a /\ f y = x))
  ==> b = {y | exists x. x IN a /\ y = f x} [sufficient]
  proof
    assume (forall x. x IN a ==> f x IN b) /\
    (forall x. x IN b ==> (exists y. y IN a /\ f y = x)) [hyp];
    forall x. x IN b <=> x IN {y | exists x. x IN a /\ y = f x} [sufficient2]
    proof
      let x be B;
      x IN b <=> (exists x'. x' IN a /\ x = f x') [sufficient3] by ASM_MESON_TAC [], hyp;
    qed by REWRITE_TAC [IN_ELIM_THM], sufficient3;
  qed by REWRITE_TAC [EXTENSION], sufficient2;
qed by REWRITE_TAC [SURJ; IMAGE], sufficient;
|miz}))]

(* }}} *)
);;


let SURJ_FINITE = prove_by_refinement(
  `!a b (f:A->B). FINITE a /\ (SURJ f a b) ==> FINITE b`,
(* {{{ *)

  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:385:4:SURJ_FINITE:0", {miz|!(a:A->bool) (b:B->bool) (f:A->B). (FINITE a /\ SURJ f a b ==> FINITE b) by ASM_MESON_TAC [SURJ_IMAGE; FINITE_IMAGE];
|miz}))]);;

(* }}} *)

let BIJ_INVERSE = prove_by_refinement(
  `!a b (f:A->B). (SURJ f a b) ==> (?(g:B->A). (INJ g b a))`,
(* {{{ proof *)

  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:395:4:BIJ_INVERSE:0", {miz|!(a:A->bool) (b:B->bool) (f:A->B).
    (SURJ:(A->B)->(A->bool)->(B->bool)->bool) (f:A->B) (a:A->bool)
    (b:B->bool)
    ==> (?(g:B->A).
             (INJ:(B->A)->(B->bool)->(A->bool)->bool) (g:B->A)
             (b:B->bool)
             (a:A->bool)) [1]
proof
  !(f:A->B) (b:B->bool) (a:A->bool).
      (SURJ:(A->B)->(A->bool)->(B->bool)->bool) (f:A->B) (a:A->bool)
      (b:B->bool)
      ==> (?(g:B->A).
               (INJ:(B->A)->(B->bool)->(A->bool)->bool) (g:B->A)
               (b:B->bool)
               (a:A->bool)) [2]
  proof
    let f be A->B;
    let b be B->bool;
    let a be A->bool;
    (SURJ:(A->B)->(A->bool)->(B->bool)->bool) (f:A->B) (a:A->bool)
    (b:B->bool)
    ==> (?(g:B->A).
             (INJ:(B->A)->(B->bool)->(A->bool)->bool) (g:B->A)
             (b:B->bool)
             (a:A->bool)) [3]
    proof
      assume (SURJ:(A->B)->(A->bool)->(B->bool)->bool) (f:A->B)
             (a:A->bool)
             (b:B->bool) [4];
      !(y:B).
          ?(u:A).
              (y:B) IN (b:B->bool)
              ==> (u:A) IN (a:A->bool) /\ (f:A->B) (u:A) = (y:B) [5]
        by MIZ3_HOL_CONTEXT ["Z-0"] (ASM_MESON_TAC [SURJ]),4;
      (!(y:B).
           ?(u:A).
               (y:B) IN (b:B->bool)
               ==> (u:A) IN (a:A->bool) /\ (f:A->B) (u:A) = (y:B))
      ==> (?(g:B->A).
               (INJ:(B->A)->(B->bool)->(A->bool)->bool) (g:B->A)
               (b:B->bool)
               (a:A->bool)) [6]
      proof
        assume !(y:B).
                   ?(u:A).
                       (y:B) IN (b:B->bool)
                       ==> (u:A) IN (a:A->bool) /\
                           (f:A->B) (u:A) = (y:B) [7];
        (?(u:B->A).
             !(y:B).
                 (y:B) IN (b:B->bool)
                 ==> (u:B->A) (y:B) IN (a:A->bool) /\
                     (f:A->B) ((u:B->A) (y:B)) = (y:B))
        ==> (?(g:B->A).
                 (INJ:(B->A)->(B->bool)->(A->bool)->bool) (g:B->A)
                 (b:B->bool)
                 (a:A->bool)) [8]
        proof
          assume ?(u:B->A).
                     !(y:B).
                         (y:B) IN (b:B->bool)
                         ==> (u:B->A) (y:B) IN (a:A->bool) /\
                             (f:A->B) ((u:B->A) (y:B)) = (y:B) [9];
          !(u:B->A).
              (!(y:B).
                   (y:B) IN (b:B->bool)
                   ==> (u:B->A) (y:B) IN (a:A->bool) /\
                       (f:A->B) ((u:B->A) (y:B)) = (y:B))
              ==> (?(g:B->A).
                       (INJ:(B->A)->(B->bool)->(A->bool)->bool)
                       (g:B->A)
                       (b:B->bool)
                       (a:A->bool)) [10]
          proof
            let u be B->A;
            assume !(y:B).
                     (y:B) IN (b:B->bool)
                     ==> (u:B->A) (y:B) IN (a:A->bool) /\
                         (f:A->B) ((u:B->A) (y:B)) = (y:B) [11];
            !(x:B).
                (x:B) IN (b:B->bool) ==> (u:B->A) (x:B) IN (a:A->bool) [12]
              by MIZ3_HOL_CONTEXT ["Z-0"; "Z-1"; "Z-2"] (ASM_MESON_TAC []),4,7,11;
            !(x:B) (y:B).
                (x:B) IN (b:B->bool) /\
                (y:B) IN (b:B->bool) /\
                (u:B->A) (x:B) = (u:B->A) (y:B)
                ==> (x:B) = (y:B) [13]
              by MIZ3_HOL_CONTEXT ["Z-0"; "Z-1"; "Z-2"] (ASM_MESON_TAC []),4,7,11;
            (!(x:B).
                 (x:B) IN (b:B->bool) ==> (u:B->A) (x:B) IN (a:A->bool)) /\
            (!(x:B) (y:B).
                 (x:B) IN (b:B->bool) /\
                 (y:B) IN (b:B->bool) /\
                 (u:B->A) (x:B) = (u:B->A) (y:B)
                 ==> (x:B) = (y:B)) [14]
              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"] 2 (CONJ_TAC),4,7,11,12,13;
            (INJ:(B->A)->(B->bool)->(A->bool)->bool) (u:B->A)
            (b:B->bool)
            (a:A->bool) [15]
              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"] 1 (REWRITE_TAC [INJ]),4,7,11,14;
            ?(g:B->A).
                (INJ:(B->A)->(B->bool)->(A->bool)->bool) (g:B->A)
                (b:B->bool)
                (a:A->bool) [16]
              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"] 1 (EXISTS_TAC (parse_term "u:B->A")),4,7,11,15;
          qed
            by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; ""] 1 (!EVERY_STEP_TAC),4,7,11,16;
          (?(u:B->A).
               !(y:B).
                   (y:B) IN (b:B->bool)
                   ==> (u:B->A) (y:B) IN (a:A->bool) /\
                       (f:A->B) ((u:B->A) (y:B)) = (y:B))
          ==> (?(g:B->A).
                   (INJ:(B->A)->(B->bool)->(A->bool)->bool) (g:B->A)
                   (b:B->bool)
                   (a:A->bool)) [17]
            by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (DISCH_THEN CHOOSE_TAC),4,7,10;
          ?(g:B->A).
              (INJ:(B->A)->(B->bool)->(A->bool)->bool) (g:B->A)
              (b:B->bool)
              (a:A->bool) [18]
            by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"] 1 (H_UNDISCH_TAC (HYP "2")),4,7,9,17;
        qed
          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; ""] 1 (!EVERY_STEP_TAC),4,7,9,18;
        ?(g:B->A).
            (INJ:(B->A)->(B->bool)->(A->bool)->bool) (g:B->A)
            (b:B->bool)
            (a:A->bool) [19]
          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (H_REWRITE_RULE [THM SKOLEM_THM] (HYP "1")),4,7,8;
      qed by MIZ3_HOL_BRANCHES ["Z-0"; ""] 1 (!EVERY_STEP_TAC),4,7,19;
      ?(g:B->A).
          (INJ:(B->A)->(B->bool)->(A->bool)->bool) (g:B->A) (b:B->bool)
          (a:A->bool) [20] by MIZ3_HOL_BRANCHES ["Z-0"] 2 (SUBGOAL_THEN
  (parse_term "!y. ?u. ((y IN b) ==> ((u IN a) /\\ ((f:A->B) u = y)))")
  ASSUME_TAC),4,5,6;
    qed by MIZ3_HOL_BRANCHES ["Z-0"] 1 (!EVERY_STEP_TAC),4,20;
  qed by MIZ3_HOL_BRANCHES [] 1 (!EVERY_STEP_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}))]

(* }}} *)
);;

(* complement of an intersection is a union of complements *)
let UNIONS_INTERS = prove_by_refinement(
  `!(X:A->bool)  V.
     (X DIFF (INTERS V) = UNIONS (IMAGE ((DIFF) X) V))`,
(* {{{ proof *)

  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:417:4:UNIONS_INTERS:0", {miz|!(X :A->bool) V.
    (X :A->bool) DIFF INTERS V = UNIONS (IMAGE ((DIFF) (X :A->bool)) V) [1]
proof
  let X be A->bool;
  let V be (A->bool)->bool;
  !c.
      c IN X DIFF INTERS V
      ==> c IN UNIONS {y | ?x. x IN V /\ y = X DIFF x} [2]
  proof
    let c be A;
    c IN X
    ==> (?t. ~(t IN V ==> c IN t))
    ==> (?t. t IN {y | ?x. x IN V /\ y = X DIFF x} /\ c IN t) [3]
    proof
      assume c IN X [4];
      assume ?t. ~(t IN V ==> c IN t) [5];
      !t.
          ~(t IN V ==> c IN t)
          ==> (?t. t IN {y | ?x. x IN V /\ y = X DIFF x} /\ c IN t) [6]
      proof
        let t be A->bool;
        assume ~(t IN V ==> c IN t) [7];
        t IN V /\ X DIFF t = X DIFF t [8]
          by MIZ3_HOL_CONTEXT ["Z-0"; "Z-1"] (ASM_MESON_TAC []),4,7;
        ?x. x IN V /\ X DIFF t = X DIFF x [9]
          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (EXISTS_TAC (parse_term "t:A->bool")),4,7,8;
        c IN X /\ ~(c IN t) [10]
          by MIZ3_HOL_CONTEXT ["Z-0"; "Z-1"] (ASM_MESON_TAC []),4,7;
        c IN X DIFF t [11]
          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (REWRITE_TAC [IN_DIFF]),4,7,10;
        (?x. x IN V /\ X DIFF t = X DIFF x) /\ c IN X DIFF t [12]
          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 2 (CONJ_TAC),4,7,9,11;
        X DIFF t IN {y | ?x. x IN V /\ y = X DIFF x} /\ c IN X DIFF t [13]
          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (REWRITE_TAC [IN_ELIM_THM]),4,7,12;
        ?t. t IN {y | ?x. x IN V /\ y = X DIFF x} /\ c IN t [14]
          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (EXISTS_TAC (parse_term "(X DIFF t):A->bool")),4,7,13;
      qed by MIZ3_HOL_BRANCHES ["Z-0"; ""] 1 (LABEL_ALL_TAC),4,7,14;
    qed
      by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (UNDISCH_FIND_THEN (parse_term "(?)") CHOOSE_TAC),5,4,6;
    c IN X /\ (?t. ~(t IN V ==> c IN t))
    ==> (?t. t IN {y | ?x. x IN V /\ y = X DIFF x} /\ c IN t) [15]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),3;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_DIFF; IN_INTERS; IN_UNIONS; NOT_FORALL_THM]),15;
  !x.
      x IN X DIFF INTERS V
      ==> x IN UNIONS {y | ?x. x IN V /\ y = X DIFF x} [16]
    by MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC (parse_term "c:A")),2;
  X DIFF INTERS V SUBSET UNIONS (IMAGE ((DIFF) X) V) [17]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SUBSET; IMAGE; IN_ELIM_THM]),16;
  !c.
      c IN UNIONS {y | ?x. x IN V /\ y = X DIFF x}
      ==> c IN X DIFF INTERS V [18]
  proof
    let c be A;
    !t.
    t IN {y | ?x. x IN V /\ y = X DIFF x} /\ c IN t
    ==> c IN X /\ ~(c IN INTERS V) [19]
    proof
      let t be A->bool;
      assume t IN {y | ?x. x IN V /\ y = X DIFF x} /\ c IN t [20];
      (?x. x IN V /\ t = X DIFF x)
      ==> c IN t
      ==> c IN X /\ ~(!t. t IN V ==> c IN t) [21]
      proof
        assume ?x. x IN V /\ t = X DIFF x [22];
        assume c IN t [23];
        !x.
            x IN V /\ t = X DIFF x
            ==> c IN X /\ ~(!t. t IN V ==> c IN t) [24]
        proof
          let x be A->bool;
          assume x IN V /\ t = X DIFF x [25];
          c IN X [26]
            by MIZ3_HOL_CONTEXT ["Z-1"; "Z-0"] (ASM_MESON_TAC [SUBSET_DIFF; SUBSET]),23,25;
          ~(x IN V ==> c IN x) [27]
            by MIZ3_HOL_CONTEXT ["Z-1"; "Z-0"] (ASM_MESON_TAC [IN_DIFF]),23,25;
          ?t. ~(t IN V ==> c IN t) [28]
            by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (EXISTS_TAC (parse_term "x:A->bool")),23,25,27;
          ~(!t. t IN V ==> c IN t) [29]
            by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (REWRITE_TAC [NOT_FORALL_THM]),23,25,28;
          c IN X /\ ~(!t. t IN V ==> c IN t) [30]
            by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 2 (CONJ_TAC),23,25,26,29;
        qed by MIZ3_HOL_BRANCHES ["Z-1"; ""] 1 (LABEL_ALL_TAC),23,25,30;
      qed
        by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (UNDISCH_FIND_THEN (parse_term "(?)") CHOOSE_TAC),23,22,24;
      (?x. x IN V /\ t = X DIFF x) /\ c IN t
      ==> c IN X /\ ~(!t. t IN V ==> c IN t) [31]
        by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),21;
      t IN {y | ?x. x IN V /\ y = X DIFF x} /\ c IN t
      ==> c IN X /\ ~(c IN INTERS V) [32]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_INTERS; IN_ELIM_THM]),31;
      c IN X /\ ~(c IN INTERS V) [33]
        by MIZ3_HOL_BRANCHES ["Z-0"] 1 (UNDISCH_FIND_TAC (parse_term "(IN)")),20,32;
    qed by MIZ3_HOL_BRANCHES [""] 1 (LABEL_ALL_TAC),20,33;
    (?t. t IN {y | ?x. x IN V /\ y = X DIFF x} /\ c IN t)
    ==> c IN X /\ ~(c IN INTERS V) [34]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN CHOOSE_TAC),19;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_DIFF; IN_UNIONS]),34;
  !x.
      x IN UNIONS {y | ?x. x IN V /\ y = X DIFF x}
      ==> x IN X DIFF INTERS V [35]
    by MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC (parse_term "c:A")),18;
  UNIONS (IMAGE ((DIFF) X) V) SUBSET X DIFF INTERS V [36]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SUBSET; IMAGE; IN_ELIM_THM]),35;
  X DIFF INTERS V SUBSET UNIONS (IMAGE ((DIFF) X) V) /\
  UNIONS (IMAGE ((DIFF) X) V) SUBSET X DIFF INTERS V [37]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),17,36;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC SUBSET_ANTISYM),37;
|miz}))]);;

(* }}} *)

let INTERS_SUBSET = prove_by_refinement (
   `!X (A:A->bool).  (A IN X) ==> (INTERS X SUBSET A)`,
(* {{{ *)
  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:455:4:INTERS_SUBSET:0", {miz|!(X:(A->bool)->bool) A. (A IN X ==> INTERS X SUBSET A)
proof
  let X be (A->bool)->bool;
  let A be A->bool;
  A IN X ==> (forall x. (forall t. t IN X ==> x IN t) ==> x IN A) [sufficient] by MESON_TAC [IN];
qed by REWRITE_TAC [SUBSET; IN_INTERS], sufficient;
|miz}))]);;
(* }}} *)

let sub_union = prove_by_refinement(
  `!X (U:(A->bool)->bool). (U X) ==> (X SUBSET (UNIONS U))`,
(* {{{ *)
 [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:465:4:sub_union:0", {miz|!(X:A->bool) U. (U X ==> X SUBSET UNIONS U)
proof
  let X be A->bool;
  let U be (A->bool)->bool;
  assume U X [hyp];
  forall x. X x ==> (exists u. U u /\ u x) [sufficient2]
  proof
    let x be A;
    assume X x [hyp2];
    take X;
  qed by ASM_REWRITE_TAC [], hyp, hyp2;
  forall x. x IN X ==> (exists u. u IN U /\ x IN u) [sufficient] by REWRITE_TAC [IN], sufficient2;
qed by REWRITE_TAC [SUBSET; IN_ELIM_THM; UNIONS], sufficient;
|miz}))]);;
(* }}} *)

let IMAGE_SURJ = prove_by_refinement(
 `!(f:A->B) a. SURJ f a (IMAGE f a)`,
(* {{{ *)
 [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:478:4:IMAGE_SURJ:0", {miz|!(f:A->B) (a:A->bool). (SURJ f a (IMAGE f a))
proof
  (((!) :((A->B)->bool)->bool)
   (\(f :A->B).
    (((!) :((A->bool)->bool)->bool)
     (\(a :A->bool).
      ((((/\) :bool->bool->bool)
        (((!) :(A->bool)->bool)
         (\(x :A).
          ((((==>) :bool->bool->bool)
            ((((IN) :A->(A->bool)->bool) (x :A)) (a :A->bool)))
           (((?) :(A->bool)->bool)
            (\(x' :A).
             ((((/\) :bool->bool->bool)
               ((((IN) :A->(A->bool)->bool) (x' :A)) (a :A->bool)))
              ((((=) :B->B->bool) ((f :A->B) (x :A)))
               ((f :A->B) (x' :A))))))))))
       (((!) :(B->bool)->bool)
        (\(x :B).
         ((((==>) :bool->bool->bool)
           (((?) :(A->bool)->bool)
            (\(x' :A).
             ((((/\) :bool->bool->bool)
               ((((IN) :A->(A->bool)->bool) (x' :A)) (a :A->bool)))
              ((((=) :B->B->bool) (x :B)) ((f :A->B) (x' :A)))))))
          (((?) :(A->bool)->bool)
           (\(y :A).
            ((((/\) :bool->bool->bool)
              ((((IN) :A->(A->bool)->bool) (y :A)) (a :A->bool)))
             ((((=) :B->B->bool) ((f :A->B) (y :A))) (x :B))))))))))))) [sufficient]
  proof
    now [sufficient2]
      let a be A->bool;
      let f be A->B;
      thus (forall x. a x ==> (exists x'. a x' /\ f x = f x')) /\
      (forall x.
           (exists x'. a x' /\ x = f x') ==> (exists y. a y /\ f y = x)) by MESON_TAC [IN];
    end;
  qed by !EVERY_STEP_TAC, sufficient2;
qed by REWRITE_TAC [SURJ; IMAGE; IN_ELIM_THM], sufficient;
|miz}))]);;
(* }}} *)

let SUBSET_PREIMAGE = prove_by_refinement(
  `!(f:A->B) X Y. (Y SUBSET (IMAGE f X)) ==>
    (?Z. (Z SUBSET X) /\ (Y = IMAGE f Z))`,
(* {{{ proof *)
 [
 DISCH_ALL_TAC;
 EXISTS_TAC `{x | (x IN (X:A->bool))/\ (f x IN (Y:B->bool)) }`;
 CONJ_TAC;
 REWRITE_TAC[SUBSET;IN_ELIM_THM];
 MESON_TAC[];
 REWRITE_TAC[EXTENSION];
 X_GEN_TAC `y:B`;
 UNDISCH_FIND_TAC `(SUBSET)`;
 REWRITE_TAC[SUBSET;IN_IMAGE];
 REWRITE_TAC[IN_ELIM_THM];
 DISCH_THEN (fun t-> MP_TAC (SPEC `y:B` t));
 MESON_TAC[];
 ]);;
(* }}} *)

let UNIONS_INTER = prove_by_refinement(
  `!(U:(A->bool)->bool) A. (((UNIONS U) INTER A) =
       (UNIONS (IMAGE ((INTER) A) U)))`,
 (* {{{ proof *)
 [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:507:4:UNIONS_INTER:0", {miz|!(U:(A->bool)->bool) (A:A->bool).
    (UNIONS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool) INTER
    (A:A->bool) =
    (UNIONS:((A->bool)->bool)->A->bool)
    ((IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
     (((INTER):(A->bool)->(A->bool)->A->bool) (A:A->bool))
    (U:(A->bool)->bool)) [1]
proof
  !(A:A->bool) (U:(A->bool)->bool).
      (UNIONS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool) INTER
      (A:A->bool) =
      (UNIONS:((A->bool)->bool)->A->bool)
      ((IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
       (((INTER):(A->bool)->(A->bool)->A->bool) (A:A->bool))
      (U:(A->bool)->bool)) [2]
  proof
    let A be A->bool;
    let U be (A->bool)->bool;
    !(x:A).
    (?(u:A->bool).
    (?(x:A->bool).
        (u:A->bool) = (A:A->bool) INTER (x:A->bool) /\
        (x:A->bool) IN (U:(A->bool)->bool)) /\
    (x:A) IN (u:A->bool))
    ==> (?(u:A->bool).
       (u:A->bool) IN (U:(A->bool)->bool) /\ (x:A) IN (u:A->bool)) [3]
      by SET_TAC [];
    !(x:A).
    (?(u:A->bool).
    (u:A->bool) IN
    (IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
    (((INTER):(A->bool)->(A->bool)->A->bool) (A:A->bool))
    (U:(A->bool)->bool) /\
    (x:A) IN (u:A->bool))
    ==> (?(u:A->bool).
       (u:A->bool) IN (U:(A->bool)->bool) /\ (x:A) IN (u:A->bool)) [4]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_IMAGE]),3;
    (UNIONS:((A->bool)->bool)->A->bool)
    ((IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
    (((INTER):(A->bool)->(A->bool)->A->bool) (A:A->bool))
    (U:(A->bool)->bool)) SUBSET
    (UNIONS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool) [5]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SUBSET; UNIONS; IN_ELIM_THM]),4;
    !(y:A).
    (?(u:A->bool).
    (?(x:A->bool).
        (u:A->bool) = (A:A->bool) INTER (x:A->bool) /\
        (x:A->bool) IN (U:(A->bool)->bool)) /\
    (y:A) IN (u:A->bool))
    ==> (y:A) IN (A:A->bool) [6]
    proof
      let y be A;
      !(u:A->bool).
          (?(x:A->bool).
               (u:A->bool) = (A:A->bool) INTER (x:A->bool) /\
               (x:A->bool) IN (U:(A->bool)->bool)) /\
          (y:A) IN (u:A->bool)
          ==> (y:A) IN (A:A->bool) [7]
      proof
        let u be A->bool;
        assume (?(x:A->bool).
                    (u:A->bool) = (A:A->bool) INTER (x:A->bool) /\
                    (x:A->bool) IN (U:(A->bool)->bool)) /\
               (y:A) IN (u:A->bool) [8];
        (y:A) IN (A:A->bool) [9]
          by MIZ3_HOL_CONTEXT ["Z-0"] (ASM_MESON_TAC [IN_INTER]),8;
      qed by MIZ3_HOL_BRANCHES [""] 1 (LABEL_ALL_TAC),8,9;
    qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN CHOOSE_TAC),7;
    !(x:A).
    (?(u:A->bool).
    (?(x:A->bool).
        (u:A->bool) = (A:A->bool) INTER (x:A->bool) /\
        (x:A->bool) IN (U:(A->bool)->bool)) /\
    (x:A) IN (u:A->bool))
    ==> (x:A) IN (A:A->bool) [10]
      by MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC (parse_term "y:A")),6;
    !(x:A).
    (x:A) IN
    {(x:A) | ?(u:A->bool).
           (?(x:A->bool).
                (u:A->bool) = (A:A->bool) INTER (x:A->bool) /\
                (x:A->bool) IN (U:(A->bool)->bool)) /\
           (x:A) IN (u:A->bool)}
    ==> (x:A) IN (A:A->bool) [11]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_ELIM_THM]),10;
    !(y:A).
    (y:A) IN (A:A->bool) /\
    (?(u:A->bool).
    (u:A->bool) IN (U:(A->bool)->bool) /\ (y:A) IN (u:A->bool))
    ==> (?(u:A->bool).
       (?(x:A->bool).
            (u:A->bool) = (A:A->bool) INTER (x:A->bool) /\
            (x:A->bool) IN (U:(A->bool)->bool)) /\
       (y:A) IN (u:A->bool)) [12]
    proof
      let y be A;
      (y:A) IN (A:A->bool)
      ==> (?(u:A->bool).
               (u:A->bool) IN (U:(A->bool)->bool) /\
               (y:A) IN (u:A->bool))
      ==> (?(u:A->bool).
               (?(x:A->bool).
                    (u:A->bool) = (A:A->bool) INTER (x:A->bool) /\
                    (x:A->bool) IN (U:(A->bool)->bool)) /\
               (y:A) IN (u:A->bool)) [13]
      proof
        assume (y:A) IN (A:A->bool) [14];
        assume ?(u:A->bool).
                   (u:A->bool) IN (U:(A->bool)->bool) /\
                   (y:A) IN (u:A->bool) [15];
        !(u:A->bool).
            (u:A->bool) IN (U:(A->bool)->bool) /\ (y:A) IN (u:A->bool)
            ==> (?(u:A->bool).
                     (?(x:A->bool).
                          (u:A->bool) = (A:A->bool) INTER (x:A->bool) /\
                          (x:A->bool) IN (U:(A->bool)->bool)) /\
                     (y:A) IN (u:A->bool)) [16]
        proof
          let u be A->bool;
          assume (u:A->bool) IN (U:(A->bool)->bool) /\
                 (y:A) IN (u:A->bool) [17];
          (?(x:A->bool).
               (A:A->bool) INTER (u:A->bool) =
               (A:A->bool) INTER (x:A->bool) /\
               (x:A->bool) IN (U:(A->bool)->bool)) /\
          (y:A) IN (A:A->bool) INTER (u:A->bool) [18]
            by MIZ3_HOL_CONTEXT ["Z-0"; "Z-1"] (ASM SET_TAC []),14,17;
          ?(u:A->bool).
              (?(x:A->bool).
                   (u:A->bool) = (A:A->bool) INTER (x:A->bool) /\
                   (x:A->bool) IN (U:(A->bool)->bool)) /\
              (y:A) IN (u:A->bool) [19]
            by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (EXISTS_TAC (parse_term "A INTER (u:A->bool)")),14,17,18;
        qed by MIZ3_HOL_BRANCHES ["Z-0"; ""] 1 (LABEL_ALL_TAC),14,17,19;
      qed
        by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (UNDISCH_FIND_THEN (parse_term "(?)") CHOOSE_TAC),15,14,16;
    qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),13;
    !(x:A).
    (x:A) IN (A:A->bool) /\
    (?(u:A->bool).
    (u:A->bool) IN (U:(A->bool)->bool) /\ (x:A) IN (u:A->bool))
    ==> (?(u:A->bool).
       (?(x:A->bool).
            (u:A->bool) = (A:A->bool) INTER (x:A->bool) /\
            (x:A->bool) IN (U:(A->bool)->bool)) /\
       (x:A) IN (u:A->bool)) [20]
      by MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC (parse_term "y:A")),12;
    !(x:A).
    (x:A) IN (A:A->bool) /\
    (x:A) IN
    {(x:A) | ?(u:A->bool).
           (u:A->bool) IN (U:(A->bool)->bool) /\ (x:A) IN (u:A->bool)}
    ==> (x:A) IN
    {(x:A) | ?(u:A->bool).
               (?(x:A->bool).
                    (u:A->bool) = (A:A->bool) INTER (x:A->bool) /\
                    (x:A->bool) IN (U:(A->bool)->bool)) /\
               (x:A) IN (u:A->bool)} [21]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_ELIM_THM]),20;
    !(x:A).
    (x:A) IN
    (A:A->bool) INTER
    {(x:A) | ?(u:A->bool).
           (u:A->bool) IN (U:(A->bool)->bool) /\ (x:A) IN (u:A->bool)}
    ==> (x:A) IN
    {(x:A) | ?(u:A->bool).
               (?(x:A->bool).
                    (u:A->bool) = (A:A->bool) INTER (x:A->bool) /\
                    (x:A->bool) IN (U:(A->bool)->bool)) /\
               (x:A) IN (u:A->bool)} [22]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_INTER]),21;
    (!(x:A).
    (x:A) IN
    {(x:A) | ?(u:A->bool).
            (?(x:A->bool).
                 (u:A->bool) = (A:A->bool) INTER (x:A->bool) /\
                 (x:A->bool) IN (U:(A->bool)->bool)) /\
            (x:A) IN (u:A->bool)}
    ==> (x:A) IN (A:A->bool)) /\
    (!(x:A).
    (x:A) IN
    (A:A->bool) INTER
    {(x:A) | ?(u:A->bool).
            (u:A->bool) IN (U:(A->bool)->bool) /\ (x:A) IN (u:A->bool)}
    ==> (x:A) IN
    {(x:A) | ?(u:A->bool).
                (?(x:A->bool).
                     (u:A->bool) = (A:A->bool) INTER (x:A->bool) /\
                     (x:A->bool) IN (U:(A->bool)->bool)) /\
                (x:A) IN (u:A->bool)}) [23]
      by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),11,22;
    (UNIONS:((A->bool)->bool)->A->bool)
    ((IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
    (((INTER):(A->bool)->(A->bool)->A->bool) (A:A->bool))
    (U:(A->bool)->bool)) SUBSET
    (A:A->bool) /\
    (A:A->bool) INTER (UNIONS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool) SUBSET
    (UNIONS:((A->bool)->bool)->A->bool)
    ((IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
    (((INTER):(A->bool)->(A->bool)->A->bool) (A:A->bool))
    (U:(A->bool)->bool)) [24]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SUBSET; UNIONS; IN_IMAGE]),23;
    (UNIONS:((A->bool)->bool)->A->bool)
    ((IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
    (((INTER):(A->bool)->(A->bool)->A->bool) (A:A->bool))
    (U:(A->bool)->bool)) SUBSET
    (UNIONS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool) /\
    (UNIONS:((A->bool)->bool)->A->bool)
    ((IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
    (((INTER):(A->bool)->(A->bool)->A->bool) (A:A->bool))
    (U:(A->bool)->bool)) SUBSET
    (A:A->bool) /\
    (A:A->bool) INTER (UNIONS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool) SUBSET
    (UNIONS:((A->bool)->bool)->A->bool)
    ((IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
    (((INTER):(A->bool)->(A->bool)->A->bool) (A:A->bool))
    (U:(A->bool)->bool)) [25] by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),5,24;
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (prove
     ((parse_term
         "((C SUBSET (B:A->bool)) /\\ (C SUBSET A) /\\ ((A INTER B) SUBSET C)) ==> ((B INTER A) = C)"),
       (SET_TAC [])))),25;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}))]);;
(* }}} *)

let UNIONS_SUBSET = prove_by_refinement(
 `!U (X:A->bool). (!A. (A IN U) ==> (A SUBSET X))  ==> (UNIONS U SUBSET X)`,
(* {{{ *)
 [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:534:4:UNIONS_SUBSET:0", {miz|!(U:(A->bool)->bool) X. ((forall A. A IN U ==> A SUBSET X) ==> UNIONS U SUBSET X)
proof
  let U be (A->bool)->bool;
  let X be A->bool;
qed by SET_TAC [];
|miz}))]);;
(* }}} *)

let SUBSET_INTER = prove_by_refinement(
 `!X A (B:A->bool). (X SUBSET (A INTER B)) <=> (X SUBSET A) /\ (X SUBSET B)`,
(* {{{ *)
 [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:543:4:SUBSET_INTER:0", {miz|!(X:A->bool) (A:A->bool) (B:A->bool). (X SUBSET A INTER B <=> X SUBSET A /\ X SUBSET B)
proof
  forall X A B.
      (forall (x :A). (x :A) IN X ==> (x :A) IN A /\ (x :A) IN B) <=>
      (forall (x :A). (x :A) IN X ==> (x :A) IN A) /\
      (forall (x :A). (x :A) IN X ==> (x :A) IN B) [sufficient]
  proof
    now [sufficient2]
      let A X B be A->bool;
      thus (forall x. X x ==> A x /\ B x) <=>
      (forall x. X x ==> A x) /\ (forall x. X x ==> B x) by MESON_TAC [IN];
    end;
  qed by !EVERY_STEP_TAC, sufficient2;
qed by REWRITE_TAC [SUBSET; INTER; IN_ELIM_THM], sufficient;
|miz}))]);;
(* }}} *)

let EMPTY_EXISTS = prove_by_refinement(
 `!X. ~(X = {}) <=> (? (u:A). (u IN X))`,
(* {{{ *)
 [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:552:4:EMPTY_EXISTS:0", {miz|!(X:A->bool). (~(X = {}) <=> (exists u. u IN X))
proof
  forall (X :A->bool).
      ~(forall x. ~(X :A->bool) x) <=> (exists u. (X :A->bool) u) [sufficient2] by MESON_TAC [];
  forall X.
      ~(forall (x :A). (x :A) IN X <=> (x :A) IN {}) <=>
      (exists u. u IN X) [sufficient] by REWRITE_TAC [IN; EMPTY], sufficient2;
qed by REWRITE_TAC [EXTENSION], sufficient;
|miz}))]);;
(* }}} *)

let UNIONS_UNIONS = prove_by_refinement(
 `!A B. (A SUBSET B) ==>(UNIONS (A:(A->bool)->bool) SUBSET (UNIONS B))`,
(* {{{ *)
 [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:562:4:UNIONS_UNIONS:0", {miz|!(A:(A->bool)->bool) B. (A SUBSET B ==> UNIONS A SUBSET UNIONS B)
proof
  forall A B.
      (forall (x :A->bool). (x :A->bool) IN A ==> (x :A->bool) IN B)
      ==> (forall x.
               (exists u. u IN A /\ x IN u)
               ==> (exists u. u IN B /\ x IN u)) [sufficient] by MESON_TAC [IN];
qed by REWRITE_TAC [SUBSET; UNIONS; IN_ELIM_THM], sufficient;
|miz}))]);;
(* }}} *)


(* nested union can flatten from outside in, or inside out *)
let UNIONS_IMAGE_UNIONS = prove_by_refinement(
  `!(X:((A->bool)->bool)->bool).
    UNIONS (UNIONS X) = (UNIONS (IMAGE UNIONS X))`,
 (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:573:4:UNIONS_IMAGE_UNIONS:0", {miz|!(X:((A->bool)->bool)->bool).
    (UNIONS:((A->bool)->bool)->A->bool)
    ((UNIONS:(((A->bool)->bool)->bool)->(A->bool)->bool)
    (X:((A->bool)->bool)->bool)) =
    (UNIONS:((A->bool)->bool)->A->bool)
    ((IMAGE:(((A->bool)->bool)->A->bool)->(((A->bool)->bool)->bool)->(A->bool)->bool)
     (UNIONS:((A->bool)->bool)->A->bool)
    (X:((A->bool)->bool)->bool)) [1]
proof
  let X be ((A->bool)->bool)->bool;
  !(x:A).
      (?(t:A->bool).
           (?(t':(A->bool)->bool).
                (t':(A->bool)->bool) IN (X:((A->bool)->bool)->bool) /\
                (t:A->bool) IN (t':(A->bool)->bool)) /\
           (x:A) IN (t:A->bool)) =
      (?(t:A->bool).
           (t:A->bool) IN
           (IMAGE:(((A->bool)->bool)->A->bool)->(((A->bool)->bool)->bool)->(A->bool)->bool)
           (UNIONS:((A->bool)->bool)->A->bool)
           (X:((A->bool)->bool)->bool) /\
           (x:A) IN (t:A->bool)) [2]
  proof
    let x be A;
    !(t:A->bool).
    (?(t':(A->bool)->bool).
    (t':(A->bool)->bool) IN (X:((A->bool)->bool)->bool) /\
    (t:A->bool) IN (t':(A->bool)->bool)) /\
    (x:A) IN (t:A->bool)
    ==> (?(t:A->bool).
       (t:A->bool) IN
       (IMAGE:(((A->bool)->bool)->A->bool)->(((A->bool)->bool)->bool)->(A->bool)->bool)
       (UNIONS:((A->bool)->bool)->A->bool)
       (X:((A->bool)->bool)->bool) /\
       (x:A) IN (t:A->bool)) [3]
    proof
      let t be A->bool;
      (?(t':(A->bool)->bool).
           (t':(A->bool)->bool) IN (X:((A->bool)->bool)->bool) /\
           (t:A->bool) IN (t':(A->bool)->bool))
      ==> (x:A) IN (t:A->bool)
      ==> (?(t:A->bool).
               (t:A->bool) IN
               (IMAGE:(((A->bool)->bool)->A->bool)->(((A->bool)->bool)->bool)->(A->bool)->bool)
               (UNIONS:((A->bool)->bool)->A->bool)
               (X:((A->bool)->bool)->bool) /\
               (x:A) IN (t:A->bool)) [4]
      proof
        assume ?(t':(A->bool)->bool).
                   (t':(A->bool)->bool) IN (X:((A->bool)->bool)->bool) /\
                   (t:A->bool) IN (t':(A->bool)->bool) [5];
        assume (x:A) IN (t:A->bool) [6];
        !(t':(A->bool)->bool).
            (t':(A->bool)->bool) IN (X:((A->bool)->bool)->bool) /\
            (t:A->bool) IN (t':(A->bool)->bool)
            ==> (?(t:A->bool).
                     (t:A->bool) IN
                     (IMAGE:(((A->bool)->bool)->A->bool)->(((A->bool)->bool)->bool)->(A->bool)->bool)
                     (UNIONS:((A->bool)->bool)->A->bool)
                     (X:((A->bool)->bool)->bool) /\
                     (x:A) IN (t:A->bool)) [7]
        proof
          let t' be (A->bool)->bool;
          assume (t':(A->bool)->bool) IN (X:((A->bool)->bool)->bool) /\
                 (t:A->bool) IN (t':(A->bool)->bool) [8];
          (UNIONS:((A->bool)->bool)->A->bool) (t':(A->bool)->bool) =
          (UNIONS:((A->bool)->bool)->A->bool) (t':(A->bool)->bool) /\
          (t':(A->bool)->bool) IN (X:((A->bool)->bool)->bool) [9]
            by MIZ3_HOL_CONTEXT ["Z-1"; "Z-0"; "Z-2"] (ASM_REWRITE_TAC []),6,5,8;
          ?(x:(A->bool)->bool).
              (UNIONS:((A->bool)->bool)->A->bool) (t':(A->bool)->bool) =
              (UNIONS:((A->bool)->bool)->A->bool) (x:(A->bool)->bool) /\
              (x:(A->bool)->bool) IN (X:((A->bool)->bool)->bool) [10]
            by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"] 1 (EXISTS_TAC (parse_term "(t':(A->bool)->bool)")),6,5,8,9;
          ?(t:A->bool).
              (t:A->bool) IN (t':(A->bool)->bool) /\
              (x:A) IN (t:A->bool) [11]
            by MIZ3_HOL_CONTEXT ["Z-1"; "Z-0"; "Z-2"] (ASM_MESON_TAC []),6,5,8;
          (?(x:(A->bool)->bool).
               (UNIONS:((A->bool)->bool)->A->bool) (t':(A->bool)->bool) =
               (UNIONS:((A->bool)->bool)->A->bool) (x:(A->bool)->bool) /\
               (x:(A->bool)->bool) IN (X:((A->bool)->bool)->bool)) /\
          (?(t:A->bool).
               (t:A->bool) IN (t':(A->bool)->bool) /\
               (x:A) IN (t:A->bool)) [12]
            by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"] 2 (CONJ_TAC),6,5,8,10,11;
          (UNIONS:((A->bool)->bool)->A->bool) (t':(A->bool)->bool) IN
          (IMAGE:(((A->bool)->bool)->A->bool)->(((A->bool)->bool)->bool)->(A->bool)->bool)
          (UNIONS:((A->bool)->bool)->A->bool)
          (X:((A->bool)->bool)->bool) /\
          (x:A) IN
          (UNIONS:((A->bool)->bool)->A->bool) (t':(A->bool)->bool) [13]
            by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"] 1 (PURE_REWRITE_TAC [IN_UNIONS; IN_IMAGE]),6,5,8,12;
          ?(t:A->bool).
              (t:A->bool) IN
              (IMAGE:(((A->bool)->bool)->A->bool)->(((A->bool)->bool)->bool)->(A->bool)->bool)
              (UNIONS:((A->bool)->bool)->A->bool)
              (X:((A->bool)->bool)->bool) /\
              (x:A) IN (t:A->bool) [14]
            by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"] 1 (EXISTS_TAC (parse_term "UNIONS (t':(A->bool)->bool)")),6,5,8,13;
        qed
          by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; ""] 1 (LABEL_ALL_TAC),6,5,8,14;
        (?(t':(A->bool)->bool).
             (t':(A->bool)->bool) IN (X:((A->bool)->bool)->bool) /\
             (t:A->bool) IN (t':(A->bool)->bool))
        ==> (?(t:A->bool).
                 (t:A->bool) IN
                 (IMAGE:(((A->bool)->bool)->A->bool)->(((A->bool)->bool)->bool)->(A->bool)->bool)
                 (UNIONS:((A->bool)->bool)->A->bool)
                 (X:((A->bool)->bool)->bool) /\
                 (x:A) IN (t:A->bool)) [15]
          by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (DISCH_THEN CHOOSE_TAC),6,5,7;
      qed
        by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (FIRST_ASSUM MP_TAC),6,5,15;
    qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),4;
    (?(t:A->bool).
    (?(t':(A->bool)->bool).
    (t':(A->bool)->bool) IN (X:((A->bool)->bool)->bool) /\
    (t:A->bool) IN (t':(A->bool)->bool)) /\
    (x:A) IN (t:A->bool))
    ==> (?(t:A->bool).
    (t:A->bool) IN
    (IMAGE:(((A->bool)->bool)->A->bool)->(((A->bool)->bool)->bool)->(A->bool)->bool)
    (UNIONS:((A->bool)->bool)->A->bool)
    (X:((A->bool)->bool)->bool) /\
    (x:A) IN (t:A->bool)) [16]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CHOOSE_THEN MP_TAC)),3;
    !(t:A->bool).
    (t:A->bool) IN
    (IMAGE:(((A->bool)->bool)->A->bool)->(((A->bool)->bool)->bool)->(A->bool)->bool)
    (UNIONS:((A->bool)->bool)->A->bool)
    (X:((A->bool)->bool)->bool) /\
    (x:A) IN (t:A->bool)
    ==> (?(t:A->bool).
       (?(t':(A->bool)->bool).
            (t':(A->bool)->bool) IN (X:((A->bool)->bool)->bool) /\
            (t:A->bool) IN (t':(A->bool)->bool)) /\
       (x:A) IN (t:A->bool)) [17]
    proof
      let t be A->bool;
      assume (t:A->bool) IN
             (IMAGE:(((A->bool)->bool)->A->bool)->(((A->bool)->bool)->bool)->(A->bool)->bool)
             (UNIONS:((A->bool)->bool)->A->bool)
             (X:((A->bool)->bool)->bool) /\
             (x:A) IN (t:A->bool) [18];
      (?(x:(A->bool)->bool).
           (t:A->bool) =
           (UNIONS:((A->bool)->bool)->A->bool) (x:(A->bool)->bool) /\
           (x:(A->bool)->bool) IN (X:((A->bool)->bool)->bool))
      ==> (x:A) IN (t:A->bool)
      ==> (?(t:A->bool).
               (?(t':(A->bool)->bool).
                    (t':(A->bool)->bool) IN (X:((A->bool)->bool)->bool) /\
                    (t:A->bool) IN (t':(A->bool)->bool)) /\
               (x:A) IN (t:A->bool)) [19]
      proof
        assume ?(x:(A->bool)->bool).
                   (t:A->bool) =
                   (UNIONS:((A->bool)->bool)->A->bool)
                   (x:(A->bool)->bool) /\
                   (x:(A->bool)->bool) IN (X:((A->bool)->bool)->bool) [20];
        assume (x:A) IN (t:A->bool) [21];
        !(x':(A->bool)->bool).
            (t:A->bool) =
            (UNIONS:((A->bool)->bool)->A->bool) (x':(A->bool)->bool) /\
            (x':(A->bool)->bool) IN (X:((A->bool)->bool)->bool)
            ==> (?(t:A->bool).
                     (?(t':(A->bool)->bool).
                          (t':(A->bool)->bool) IN
                          (X:((A->bool)->bool)->bool) /\
                          (t:A->bool) IN (t':(A->bool)->bool)) /\
                     (x:A) IN (t:A->bool)) [22]
        proof
          let x' be (A->bool)->bool;
          assume (t:A->bool) =
                 (UNIONS:((A->bool)->bool)->A->bool)
                 (x':(A->bool)->bool) /\
                 (x':(A->bool)->bool) IN (X:((A->bool)->bool)->bool) [23];
          !(t':A->bool).
              (t':A->bool) IN (x':(A->bool)->bool) /\
              (x:A) IN (t':A->bool)
              ==> (?(t:A->bool).
                       (?(t':(A->bool)->bool).
                            (t':(A->bool)->bool) IN
                            (X:((A->bool)->bool)->bool) /\
                            (t:A->bool) IN (t':(A->bool)->bool)) /\
                       (x:A) IN (t:A->bool)) [24]
          proof
            let t' be A->bool;
            assume (t':A->bool) IN (x':(A->bool)->bool) /\
                   (x:A) IN (t':A->bool) [25];
            (x':(A->bool)->bool) IN (X:((A->bool)->bool)->bool) /\
            (t':A->bool) IN (x':(A->bool)->bool) [26]
              by MIZ3_HOL_CONTEXT ["Z-0"; "Z-1"; "Z-3"; "Z-2"] (ASM_REWRITE_TAC []),18,20,23,25;
            ?(t:(A->bool)->bool).
                (t:(A->bool)->bool) IN (X:((A->bool)->bool)->bool) /\
                (t':A->bool) IN (t:(A->bool)->bool) [27]
              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-3"; "Z-2"] 1 (EXISTS_TAC (parse_term "x':(A->bool)->bool")),18,20,23,25,26;
            (x:A) IN (t':A->bool) [28]
              by MIZ3_HOL_CONTEXT ["Z-0"; "Z-1"; "Z-3"; "Z-2"] (ASM_REWRITE_TAC []),18,20,23,25;
            (?(t:(A->bool)->bool).
                 (t:(A->bool)->bool) IN (X:((A->bool)->bool)->bool) /\
                 (t':A->bool) IN (t:(A->bool)->bool)) /\
            (x:A) IN (t':A->bool) [29]
              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-3"; "Z-2"] 2 (CONJ_TAC),18,20,23,25,27,28;
            ?(t:A->bool).
                (?(t':(A->bool)->bool).
                     (t':(A->bool)->bool) IN
                     (X:((A->bool)->bool)->bool) /\
                     (t:A->bool) IN (t':(A->bool)->bool)) /\
                (x:A) IN (t:A->bool) [30]
              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-3"; "Z-2"] 1 (EXISTS_TAC (parse_term "t':(A->bool)")),18,20,23,25,29;
          qed
            by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-3"; ""] 1 (LABEL_ALL_TAC),18,20,23,25,30;
          (?(t:A->bool).
               (t:A->bool) IN (x':(A->bool)->bool) /\
               (x:A) IN (t:A->bool))
          ==> (?(t:A->bool).
                   (?(t':(A->bool)->bool).
                        (t':(A->bool)->bool) IN
                        (X:((A->bool)->bool)->bool) /\
                        (t:A->bool) IN (t':(A->bool)->bool)) /\
                   (x:A) IN (t:A->bool)) [31]
            by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-3"] 1 (DISCH_THEN CHOOSE_TAC),18,20,23,24;
          (x:A) IN
          (UNIONS:((A->bool)->bool)->A->bool) (x':(A->bool)->bool)
          ==> (?(t:A->bool).
                   (?(t':(A->bool)->bool).
                        (t':(A->bool)->bool) IN
                        (X:((A->bool)->bool)->bool) /\
                        (t:A->bool) IN (t':(A->bool)->bool)) /\
                   (x:A) IN (t:A->bool)) [32]
            by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-3"] 1 (PURE_REWRITE_TAC [IN_UNIONS]),18,20,23,31;
          (x:A) IN (t:A->bool)
          ==> (?(t:A->bool).
                   (?(t':(A->bool)->bool).
                        (t':(A->bool)->bool) IN
                        (X:((A->bool)->bool)->bool) /\
                        (t:A->bool) IN (t':(A->bool)->bool)) /\
                   (x:A) IN (t:A->bool)) [33]
            by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-3"] 1 (FIRST_ASSUM (fun t -> REWRITE_TAC [t])),18,20,23,32;
          ?(t:A->bool).
              (?(t':(A->bool)->bool).
                   (t':(A->bool)->bool) IN (X:((A->bool)->bool)->bool) /\
                   (t:A->bool) IN (t':(A->bool)->bool)) /\
              (x:A) IN (t:A->bool) [34]
            by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-1"; "Z-3"] 1 (UNDISCH_TAC (parse_term "(x:A) IN t")),18,21,20,23,33;
        qed
          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-1"; ""] 1 (LABEL_ALL_TAC),18,21,20,23,34;
        (?(x:(A->bool)->bool).
             (t:A->bool) =
             (UNIONS:((A->bool)->bool)->A->bool) (x:(A->bool)->bool) /\
             (x:(A->bool)->bool) IN (X:((A->bool)->bool)->bool))
        ==> (?(t:A->bool).
                 (?(t':(A->bool)->bool).
                      (t':(A->bool)->bool) IN
                      (X:((A->bool)->bool)->bool) /\
                      (t:A->bool) IN (t':(A->bool)->bool)) /\
                 (x:A) IN (t:A->bool)) [35]
          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-1"] 1 (DISCH_THEN CHOOSE_TAC),18,21,20,22;
      qed
        by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-1"] 1 (FIRST_ASSUM MP_TAC),18,21,20,35;
      (?(x:(A->bool)->bool).
           (t:A->bool) =
           (UNIONS:((A->bool)->bool)->A->bool) (x:(A->bool)->bool) /\
           (x:(A->bool)->bool) IN (X:((A->bool)->bool)->bool)) /\
      (x:A) IN (t:A->bool)
      ==> (?(t:A->bool).
               (?(t':(A->bool)->bool).
                    (t':(A->bool)->bool) IN (X:((A->bool)->bool)->bool) /\
                    (t:A->bool) IN (t':(A->bool)->bool)) /\
               (x:A) IN (t:A->bool)) [36]
        by MIZ3_HOL_BRANCHES ["Z-0"] 1 (DISCH_ALL_TAC),18,19;
      (t:A->bool) IN
      (IMAGE:(((A->bool)->bool)->A->bool)->(((A->bool)->bool)->bool)->(A->bool)->bool)
      (UNIONS:((A->bool)->bool)->A->bool)
      (X:((A->bool)->bool)->bool) /\
      (x:A) IN (t:A->bool)
      ==> (?(t:A->bool).
               (?(t':(A->bool)->bool).
                    (t':(A->bool)->bool) IN (X:((A->bool)->bool)->bool) /\
                    (t:A->bool) IN (t':(A->bool)->bool)) /\
               (x:A) IN (t:A->bool)) [37]
        by MIZ3_HOL_BRANCHES ["Z-0"] 1 (PURE_REWRITE_TAC [IN_IMAGE]),18,36;
      ?(t:A->bool).
          (?(t':(A->bool)->bool).
               (t':(A->bool)->bool) IN (X:((A->bool)->bool)->bool) /\
               (t:A->bool) IN (t':(A->bool)->bool)) /\
          (x:A) IN (t:A->bool) [38]
        by MIZ3_HOL_BRANCHES ["Z-0"] 1 (FIRST_ASSUM MP_TAC),18,37;
    qed by MIZ3_HOL_BRANCHES [""] 1 (LABEL_ALL_TAC),18,38;
    (?(t:A->bool).
    (t:A->bool) IN
    (IMAGE:(((A->bool)->bool)->A->bool)->(((A->bool)->bool)->bool)->(A->bool)->bool)
    (UNIONS:((A->bool)->bool)->A->bool)
    (X:((A->bool)->bool)->bool) /\
    (x:A) IN (t:A->bool))
    ==> (?(t:A->bool).
    (?(t':(A->bool)->bool).
        (t':(A->bool)->bool) IN (X:((A->bool)->bool)->bool) /\
        (t:A->bool) IN (t':(A->bool)->bool)) /\
    (x:A) IN (t:A->bool)) [39]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN CHOOSE_TAC),17;
  qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),16,39;
qed
  by MIZ3_HOL_BRANCHES [] 1 (PURE_REWRITE_TAC [EXTENSION; IN_UNIONS]),2;
|miz}))]);;
(* }}} *)


let INTERS_SUBSET2 = prove_by_refinement(
  `!X A. (?(x:A->bool). (A x /\ (x SUBSET X))) ==> ((INTERS A) SUBSET X)`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:612:4:INTERS_SUBSET2:0", {miz|!(X:A->bool) A. ((exists x. A x /\ x SUBSET X) ==> INTERS A SUBSET X)
proof
  forall X (A :(A->bool)->bool).
      (exists x. (A :(A->bool)->bool) x /\ (forall x'. x x' ==> X x'))
      ==> (forall x. (forall u. (A :(A->bool)->bool) u ==> u x) ==> X x) [sufficient2] by MESON_TAC [];
  forall X (A :(A->bool)->bool).
      (exists x.
           (A :(A->bool)->bool) x /\ (forall x'. x' IN x ==> x' IN X))
      ==> (forall x.
               (forall u. u IN (A :(A->bool)->bool) ==> x IN u)
               ==> x IN X) [sufficient] by REWRITE_TAC [IN], sufficient2;
qed by REWRITE_TAC [SUBSET; INTERS; IN_ELIM_THM'], sufficient;
|miz}))]);;
  (* }}} *)

(**** New proof by JRH; old one breaks because of new set comprehensions

let INTERS_EMPTY = prove_by_refinement(
  `INTERS EMPTY = (UNIV:A->bool)`,
  (* {{{ proof *)
  [
  REWRITE_TAC[INTERS;NOT_IN_EMPTY;IN_ELIM_THM';];
  REWRITE_TAC[UNIV;GSPEC];
  MATCH_MP_TAC  EQ_EXT;
  GEN_TAC;
  REWRITE_TAC[IN_ELIM_THM'];
  MESON_TAC[];
  ]);;
  (* }}} *)

 ****)

let INTERS_EMPTY = prove_by_refinement(
  `INTERS EMPTY = (UNIV:A->bool)`,
  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:639:4:INTERS_EMPTY:0", {miz|INTERS {} = (:A) by SET_TAC [];
|miz}))]);;

let preimage = new_definition `preimage dom (f:A->B)
  Z = {x | (x IN dom) /\ (f x IN Z)}`;;

let in_preimage = prove_by_refinement(
  `!f x Z dom. x IN (preimage dom (f:A->B) Z) <=> (x IN dom) /\ (f x IN Z)`,
(* {{{ *)
  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:646:4:in_preimage:0", {miz|!(f:A->B) x Z dom. (x IN preimage dom f Z <=> x IN dom /\ f x IN Z)
proof
  forall (f :A->B) x Z dom.
      x IN {x | x IN dom /\ (f :A->B) x IN Z} <=>
      x IN dom /\ (f :A->B) x IN Z [sufficient] by REWRITE_TAC [IN_ELIM_THM'];
qed by REWRITE_TAC [preimage], sufficient;
|miz}))]);;
(* }}} *)

(* Partial functions, which we identify with functions that
   take the canonical choice of element outside the domain. *)

let supp = new_definition
  `supp (f:A->B) = \ x.  ~(f x = (CHOICE (UNIV:B ->bool)) )`;;

let func = new_definition
  `func a b = (\ (f:A->B). ((!x. (x IN a) ==> (f x IN b)) /\
              ((supp f) SUBSET a))) `;;


(* relations *)
let reflexive = new_definition
  `reflexive (f:A->A->bool) <=> (!x. f x x)`;;

let symmetric = new_definition
  `symmetric (f:A->A->bool) <=> (!x y. f x y ==> f y x)`;;

let transitive = new_definition
  `transitive (f:A->A->bool) <=> (!x y z. f x y /\ f y z ==> f x z)`;;

let equivalence_relation = new_definition
  `equivalence_relation (f:A->A->bool) <=>
    (reflexive f) /\ (symmetric f) /\ (transitive f)`;;

(* We do not introduce the equivalence class of f explicitly, because
   it is represented directly in HOL by (f a) *)

let partition_DEF = new_definition
  `partition (A:A->bool) SA <=> (UNIONS SA = A) /\
   (!a b. ((a IN SA) /\ (b IN SA) /\ (~(a = b)) ==> ({} = (a INTER b))))`;;

let DIFF_DIFF2 = prove_by_refinement(
  `!X (A:A->bool). (A SUBSET X) ==> ((X DIFF (X DIFF A)) = A)`,
  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:687:4:DIFF_DIFF2:0", {miz|!(X:A->bool) (A:A->bool). (A SUBSET X ==> X DIFF (X DIFF A) = A) by SET_TAC [];
|miz}))]);;

(*** Old proof replaced by JRH: no longer UNWIND_THM[12] clause in IN_ELIM_THM

let GSPEC_THM = prove_by_refinement(
  `!P (x:A). (?y. P y /\ (x = y)) <=> P x`,
  [REWRITE_TAC[IN_ELIM_THM]]);;

***)

let GSPEC_THM = prove_by_refinement(
  `!P (x:A). (?y. P y /\ (x = y)) <=> P x`,
  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:701:4:GSPEC_THM:0", {miz|!(P:A->bool) (x:A). ((exists y. P y /\ x = y) <=> P x) by MESON_TAC [];
|miz}))]);;

let CARD_GE_REFL = Miz3_inline.prove
 (`!s:A->bool. s >=_c s`,
  ("@binding:Jordan/misc_defs_and_lemmas.ml:705:4:CARD_GE_REFL:0", {miz|!(s:A->bool). (s >=_c s)
proof
  let s be A->bool;
  exists f. forall y. y IN s ==> (exists x. x IN s /\ y = f x) [sufficient]
  proof
    take \(x :A). (x :A);
  qed by MESON_TAC [];
qed by REWRITE_TAC [GE_C], sufficient;
|miz}));;

let FINITE_HAS_SIZE_LEMMA = Miz3_inline.prove
 (`!s:A->bool. FINITE s ==> ?n:num. {x | x < n} >=_c s`,
  ("@binding:Jordan/misc_defs_and_lemmas.ml:710:4:FINITE_HAS_SIZE_LEMMA:0", {miz|!(s:A->bool).
    (FINITE:(A->bool)->bool) (s:A->bool)
    ==> (?(n:num). {(x:num) | (x:num) < (n:num)} >=_c (s:A->bool)) [1]
proof
  ((((>=_c) :(num->bool)->(A->bool)->bool)
    ((GSPEC :(num->bool)->num->bool)
     (\(v :num).
      (((?) :(num->bool)->bool)
       (\(x :num).
        ((((SETSPEC :num->bool->num->bool) (v :num))
          ((((<) :num->num->bool) (x :num))
           ((NUMERAL :num->num) (_0 :num)))) (x :num)))))))
   (EMPTY :A->bool)) [2]
    by REWRITE_TAC [NOT_IN_EMPTY; GE_C; IN_ELIM_THM];
  (((?) :(num->bool)->bool)
   (\(n :num).
    ((((>=_c) :(num->bool)->(A->bool)->bool)
      ((GSPEC :(num->bool)->num->bool)
       (\(v :num).
        (((?) :(num->bool)->bool)
         (\(x :num).
          ((((SETSPEC :num->bool->num->bool) (v :num))
            ((((<) :num->num->bool) (x :num)) (n :num))) (x :num)))))))
     (EMPTY :A->bool)))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "0")),2;
  (((!) :(A->bool)->bool)
   (\(x :A).
    (((!) :((A->bool)->bool)->bool)
     (\(s :A->bool).
      ((((==>) :bool->bool->bool)
        (((?) :(num->bool)->bool)
         (\(n :num).
          ((((>=_c) :(num->bool)->(A->bool)->bool)
            ((GSPEC :(num->bool)->num->bool)
             (\(v :num).
              (((?) :(num->bool)->bool)
               (\(x :num).
                ((((SETSPEC :num->bool->num->bool) (v :num))
                  ((((<) :num->num->bool) (x :num)) (n :num)))
                 (x :num))))))) (s :A->bool)))))
       (((?) :(num->bool)->bool)
        (\(n :num).
         ((((>=_c) :(num->bool)->(A->bool)->bool)
           ((GSPEC :(num->bool)->num->bool)
            (\(v :num).
             (((?) :(num->bool)->bool)
              (\(x :num).
               ((((SETSPEC :num->bool->num->bool) (v :num))
                 ((((<) :num->num->bool) (x :num)) (n :num))) (x :num)))))))
          ((((INSERT) :A->(A->bool)->A->bool) (x :A)) (s :A->bool)))))))))) [4]
  proof
    let x be A;
    let s be A->bool;
    !(N:num).
        {(x:num) | (x:num) < (N:num)} >=_c (s:A->bool)
        ==> (?(n:num).
                 {(x:num) | (x:num) < (n:num)} >=_c
                 (x:A) INSERT (s:A->bool)) [5]
    proof
      let N be num;
      assume {(x:num) | (x:num) < (N:num)} >=_c (s:A->bool) [6];
      !(f:num->A).
          (!(y:A).
               (y:A) IN (s:A->bool)
               ==> (?(x:num).
                        (x:num) IN {(x:num) | (x:num) < (N:num)} /\
                        (y:A) = (f:num->A) (x:num)))
          ==> (?(f:num->A).
                   !(y:A).
                       (y:A) IN (x:A) INSERT (s:A->bool)
                       ==> (?(x:num).
                                (x:num) IN
                                {(x:num) | (x:num) <
                                           (SUC:num->num) (N:num)} /\
                                (y:A) = (f:num->A) (x:num))) [7]
      proof
        let f be num->A;
        assume !(y:A).
                   (y:A) IN (s:A->bool)
                   ==> (?(x:num).
                            (x:num) IN {(x:num) | (x:num) < (N:num)} /\
                            (y:A) = (f:num->A) (x:num)) [8];
        !(y:A).
            (y:A) IN (x:A) INSERT (s:A->bool)
            ==> (?(x':num).
                     (x':num) IN
                     {(x:num) | (x:num) < (SUC:num->num) (N:num)} /\
                     (y:A) =
                     (\(n:num).
                          if (n:num) = (N:num)
                          then (x:A)
                          else (f:num->A) (n:num))
                     (x':num)) [9]
        proof
          let y be A;
          (N:num) < (SUC:num->num) (N:num) [10]
            by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),8;
          (N:num) IN {(x:num) | (x:num) < (SUC:num->num) (N:num)} /\
          (x:A) =
          (\(n:num).
               if (n:num) = (N:num) then (x:A) else (f:num->A) (n:num))
          (N:num) [11]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [IN_ELIM_THM])),8,10;
          ?(x':num).
              (x':num) IN {(x:num) | (x:num) < (SUC:num->num) (N:num)} /\
              (x:A) =
              (\(n:num).
                   if (n:num) = (N:num)
                   then (x:A)
                   else (f:num->A) (n:num))
              (x':num) [12]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "N:num"))),8,11;
          !(n:num).
              (n:num) IN {(x:num) | (x:num) < (N:num)} /\
              (y:A) = (f:num->A) (n:num)
              ==> (?(x':num).
                       (x':num) IN
                       {(x:num) | (x:num) < (SUC:num->num) (N:num)} /\
                       (y:A) =
                       (\(n:num).
                            if (n:num) = (N:num)
                            then (x:A)
                            else (f:num->A) (n:num))
                       (x':num)) [13]
          proof
            let n be num;
            (y:A) = (f:num->A) (n:num)
            ==> (n:num) < (N:num)
            ==> (?(x':num).
                     (x':num) < (SUC:num->num) (N:num) /\
                     (y:A) =
                     (if (x':num) = (N:num)
                      then (x:A)
                      else (f:num->A) (x':num))) [14]
            proof
              assume (y:A) = (f:num->A) (n:num) [15];
              assume (n:num) < (N:num) [16];
              (n:num) = (N:num)
              ==> (n:num) < (N:num)
              ==> (n:num) < (SUC:num->num) (N:num) /\
                  (f:num->A) (n:num) = (x:A) [17]
              proof
                assume (n:num) = (N:num) [18];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [LT_REFL]),8,15,18;
              ~((n:num) = (N:num))
              ==> (n:num) < (N:num)
              ==> (n:num) < (SUC:num->num) (N:num) /\
                  (f:num->A) (n:num) = (f:num->A) (n:num) [19]
              proof
                assume ~((n:num) = (N:num)) [20];
                (n:num) < (N:num) ==> (n:num) < (SUC:num->num) (N:num) [21]
                  by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),8,15,20;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [LT_REFL]),8,15,20,21;
              (n:num) < (N:num)
              ==> (n:num) < (SUC:num->num) (N:num) /\
                  (f:num->A) (n:num) =
                  (if (n:num) = (N:num)
                   then (x:A)
                   else (f:num->A) (n:num)) [22]
                by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),8,15,17,19;
              (n:num) < (SUC:num->num) (N:num) /\
              (f:num->A) (n:num) =
              (if (n:num) = (N:num) then (x:A) else (f:num->A) (n:num)) [23]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "n:num < N")),8,16,15,22;
              (n:num) < (SUC:num->num) (N:num) /\
              (y:A) =
              (if (n:num) = (N:num) then (x:A) else (f:num->A) (n:num)) [24]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),8,16,15,23;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "n:num")),8,16,15,24;
            (n:num) < (N:num) /\ (y:A) = (f:num->A) (n:num)
            ==> (?(x':num).
                     (x':num) < (SUC:num->num) (N:num) /\
                     (y:A) =
                     (if (x':num) = (N:num)
                      then (x:A)
                      else (f:num->A) (x':num))) [25]
              by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),8,14;
          qed
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IN_ELIM_THM])),8,25;
          (?(x:num).
               (x:num) IN {(x:num) | (x:num) < (N:num)} /\
               (y:A) = (f:num->A) (x:num))
          ==> (?(x':num).
                   (x':num) IN
                   {(x:num) | (x:num) < (SUC:num->num) (N:num)} /\
                   (y:A) =
                   (\(n:num).
                        if (n:num) = (N:num)
                        then (x:A)
                        else (f:num->A) (n:num))
                   (x':num)) [26]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "n:num") MP_TAC))),8,13;
          (y:A) = (x:A) \/ (y:A) IN (s:A->bool)
          ==> (?(x':num).
                   (x':num) IN
                   {(x:num) | (x:num) < (SUC:num->num) (N:num)} /\
                   (y:A) =
                   (\(n:num).
                        if (n:num) = (N:num)
                        then (x:A)
                        else (f:num->A) (n:num))
                   (x':num)) [27]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 2 (DISCH_THEN (DISJ_CASES_THEN2 SUBST_ALL_TAC (ANTE_RES_THEN MP_TAC)))),8,12,26;
        qed
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (PURE_REWRITE_TAC [IN_INSERT])),8,27;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "\\n:num. if n = N then x:A else f n")),8,9;
      (?(f:num->A).
           !(y:A).
               (y:A) IN (s:A->bool)
               ==> (?(x:num).
                        (x:num) IN {(x:num) | (x:num) < (N:num)} /\
                        (y:A) = (f:num->A) (x:num)))
      ==> (?(f:num->A).
               !(y:A).
                   (y:A) IN (x:A) INSERT (s:A->bool)
                   ==> (?(x:num).
                            (x:num) IN
                            {(x:num) | (x:num) < (SUC:num->num) (N:num)} /\
                            (y:A) = (f:num->A) (x:num))) [28]
        by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "f:num->A"))),7;
      {(x:num) | (x:num) < (N:num)} >=_c (s:A->bool)
      ==> {(x:num) | (x:num) < (SUC:num->num) (N:num)} >=_c
          (x:A) INSERT (s:A->bool) [29]
        by MIZ3_HOL_BRANCHES [] 1 (PURE_REWRITE_TAC [GE_C]),28;
      {(x:num) | (x:num) < (SUC:num->num) (N:num)} >=_c
      (x:A) INSERT (s:A->bool) [30]
        by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),6,29;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "SUC N")),6,30;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "N:num"))),5;
  ((((/\) :bool->bool->bool)
    (((?) :(num->bool)->bool)
     (\(n :num).
      ((((>=_c) :(num->bool)->(A->bool)->bool)
        ((GSPEC :(num->bool)->num->bool)
         (\(v :num).
          (((?) :(num->bool)->bool)
           (\(x :num).
            ((((SETSPEC :num->bool->num->bool) (v :num))
              ((((<) :num->num->bool) (x :num)) (n :num))) (x :num)))))))
       (EMPTY :A->bool)))))
   (((!) :(A->bool)->bool)
    (\(x :A).
     (((!) :((A->bool)->bool)->bool)
      (\(s :A->bool).
       ((((==>) :bool->bool->bool)
         (((?) :(num->bool)->bool)
          (\(n :num).
           ((((>=_c) :(num->bool)->(A->bool)->bool)
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(x :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((((<) :num->num->bool) (x :num)) (n :num)))
                  (x :num))))))) (s :A->bool)))))
        (((?) :(num->bool)->bool)
         (\(n :num).
          ((((>=_c) :(num->bool)->(A->bool)->bool)
            ((GSPEC :(num->bool)->num->bool)
             (\(v :num).
              (((?) :(num->bool)->bool)
               (\(x :num).
                ((((SETSPEC :num->bool->num->bool) (v :num))
                  ((((<) :num->num->bool) (x :num)) (n :num)))
                 (x :num)))))))
           ((((INSERT) :A->(A->bool)->A->bool) (x :A)) (s :A->bool))))))))))) [31]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_INDUCT),31;
|miz}));;

let NUM_COUNTABLE = prove_by_refinement(
  `COUNTABLE (UNIV:num->bool)`,
  (* {{{ proof *)

  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:727:4:NUM_COUNTABLE:0", {miz|COUNTABLE (:num) by REWRITE_TAC [COUNTABLE; CARD_GE_REFL];
|miz}))]);;

  (* }}} *)

let NUM2_COUNTABLE = prove_by_refinement(
  `COUNTABLE {((x:num),(y:num)) | T}`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:737:4:NUM2_COUNTABLE:0", {miz|(COUNTABLE :(num#num->bool)->bool) {x,y | T} [1]
proof
  !fn.
      fn 0 = 0,0 /\
      (!n.
           fn (SUC n) =
           (\(a,b) n. if b = 0 then 0,a + b + 1 else a + 1,b - 1)
           (fn n)
           n)
      ==> (COUNTABLE :(num#num->bool)->bool) {x,y | T} [2]
  proof
    let fn be num->num#num;
    assume fn 0 = 0,0 /\
           (!n.
                fn (SUC n) =
                (\(a,b) n. if b = 0 then 0,a + b + 1 else a + 1,b - 1)
                (fn n)
                n) [3];
    !p. (?x y'. p = x,y') ==> (?x. x IN (:num) /\ p = fn x) [4]
    proof
      let p be num#num;
      !x y'. p = x,y' ==> (?x. x IN (:num) /\ p = fn x) [5]
      proof
        let x y' be num;
        ?t. t = x + y' [6] by MIZ3_HOL_CONTEXT ["Z-0"] (MESON_TAC []),3;
        !a b. a = 0 /\ b = 0 ==> (?x'. a,b = fn x') [7]
        proof
          let a b be num;
          0,0 = fn 0 [8]
            by MIZ3_HOL_CONTEXT ["Z-0"] (ASM_REWRITE_TAC []),3;
          ?x'. 0,0 = fn x' [9]
            by MIZ3_HOL_BRANCHES ["Z-0"] 1 (EXISTS_TAC (parse_term "0")),3,8;
        qed
          by MIZ3_HOL_BRANCHES ["Z-0"] 1 (DISCH_THEN (fun t -> REWRITE_TAC [t])),3,9;
        !b a. a = 0 /\ b = 0 ==> (?x'. a,b = fn x') [10]
          by MIZ3_HOL_BRANCHES ["Z-0"] 1 (REP_GEN_TAC),3,7;
        !b a. 0 = a + b ==> (?x'. a,b = fn x') [11]
          by MIZ3_HOL_BRANCHES ["Z-0"] 1 (REDUCE_TAC),3,10;
        !t.
            (!b a. t = a + b ==> (?x'. a,b = fn x'))
            ==> (!b a. SUC t = a + b ==> (?x'. a,b = fn x')) [12]
        proof
          let t be num;
          assume !b a. t = a + b ==> (?x'. a,b = fn x') [13];
          !b. SUC t = b ==> (?x'. 0,b = fn x') [14]
          proof
            let b be num;
            (t = t + 0 ==> (?x'. t,0 = fn x'))
            ==> SUC t = b
            ==> (?x'. 0,b = fn x') [15]
            proof
              assume t = t + 0 ==> (?x'. t,0 = fn x') [16];
              !n. t,0 = fn n ==> SUC t = b ==> (?x'. 0,b = fn x') [17]
              proof
                let n be num;
                assume t,0 = fn n [18];
                (!n.
                     fn (SUC n) =
                     (\(a,b) n.
                          if b = 0 then 0,a + b + 1 else a + 1,b - 1)
                     (fn n)
                     n)
                ==> fn 0 = 0,0
                ==> SUC t = b
                ==> (?x'. 0,b = fn x') [19]
                proof
                  assume !n.
                             fn (SUC n) =
                             (\(a,b) n.
                                  if b = 0
                                  then 0,a + b + 1
                                  else a + 1,b - 1)
                             (fn n)
                             n [20];
                  assume fn 0 = 0,0 [21];
                  fn (SUC n) =
                  (\(a,b) n.
                       if b = 0 then 0,a + b + 1 else a + 1,b - 1)
                  (fn n)
                  n
                  ==> SUC t = b
                  ==> (?x'. 0,b = fn x') [22]
                  proof
                    assume fn (SUC n) =
                           (\(a,b) n.
                                if b = 0
                                then 0,a + b + 1
                                else a + 1,b - 1)
                           (fn n)
                           n [23];
                    SUC t = b
                    ==> fn (SUC n) = 0,t + 1
                    ==> (?x'. 0,b = fn x') [24]
                    proof
                      assume SUC t = b [25];
                      assume fn (SUC n) = 0,t + 1 [26];
                      0,SUC t = 0,t + 1 [27]
                        by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"] (REWRITE_TAC [ARITH_RULE (parse_term "SUC t = t+|1")]),21,26;
                      0,SUC t = fn (SUC n) [28]
                        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"] 1 (ASM_REWRITE_TAC []),21,26,27;
                      0,b = fn (SUC n) [29]
                        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"] 1 (EXPAND_TAC "b"),21,26,25,28;
                    qed
                      by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"] 1 (EXISTS_TAC (parse_term "SUC n")),21,26,25,29;
                    fn (SUC n) = 0,t + 1
                    ==> SUC t = b
                    ==> (?x'. 0,b = fn x') [30]
                      by MIZ3_HOL_BRANCHES ["Z-2"] 1 (DISCH_ALL_TAC),21,24;
                    fn (SUC n) = 0,t + 0 + 1
                    ==> SUC t = b
                    ==> (?x'. 0,b = fn x') [31]
                      by MIZ3_HOL_BRANCHES ["Z-2"] 1 (REDUCE_TAC),21,30;
                    t,0 = fn n
                    ==> fn (SUC n) =
                        (\(a,b) n.
                             if b = 0 then 0,a + b + 1 else a + 1,b - 1)
                        (fn n)
                        n
                    ==> SUC t = b
                    ==> (?x'. 0,b = fn x') [32]
                      by MIZ3_HOL_BRANCHES ["Z-2"] 1 (DISCH_THEN (fun t -> REWRITE_TAC [GSYM t])),21,31;
                    fn (SUC n) =
                    (\(a,b) n.
                         if b = 0 then 0,a + b + 1 else a + 1,b - 1)
                    (fn n)
                    n
                    ==> SUC t = b
                    ==> (?x'. 0,b = fn x') [33]
                      by MIZ3_HOL_BRANCHES ["Z-1"; "Z-2"] 1 (UND 1),18,21,32;
                    SUC t = b ==> (?x'. 0,b = fn x') [34]
                      by MIZ3_HOL_BRANCHES ["Z-1"; "Z-2"; "Z-0"] 1 (UND 0),18,21,23,33;
                  qed
                    by MIZ3_HOL_BRANCHES ["Z-1"; "Z-2"; ""] 1 (LABEL_ALL_TAC),18,21,23,34;
                  SUC t = b ==> (?x'. 0,b = fn x') [35]
                    by MIZ3_HOL_BRANCHES ["Z-1"; "Z-2"; "Z-0"] 1 (USE 0 (SPEC (parse_term "n:num"))),18,21,20,22;
                qed
                  by MIZ3_HOL_BRANCHES ["Z-1"; ""; ""] 1 (LABEL_ALL_TAC),18,21,20,35;
                SUC t = b ==> (?x'. 0,b = fn x') [36]
                  by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (AND 0),3,18,19;
              qed
                by MIZ3_HOL_BRANCHES ["Z-0"; ""] 1 (LABEL_ALL_TAC),3,18,36;
              (?x'. t,0 = fn x') ==> SUC t = b ==> (?x'. 0,b = fn x') [37]
                by MIZ3_HOL_BRANCHES ["Z-0"] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "n:num"))),3,17;
              (t = t + 0 ==> (?x'. t,0 = fn x'))
              ==> SUC t = b
              ==> (?x'. 0,b = fn x') [38]
                by MIZ3_HOL_BRANCHES ["Z-0"] 1 (REDUCE_TAC),3,37;
              SUC t = b ==> (?x'. 0,b = fn x') [39]
                by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (UND 1),3,16,38;
            qed
              by MIZ3_HOL_BRANCHES ["Z-0"; ""] 1 (LABEL_ALL_TAC),3,16,39;
          qed
            by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (USE 1 (SPECL [parse_term "0"; parse_term "t:num"])),3,13,15;
          !b. SUC t = 0 + b ==> (?x'. 0,b = fn x') [40]
            by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (REDUCE_TAC),3,13,14;
          !a.
              (!b. SUC t = a + b ==> (?x'. a,b = fn x'))
              ==> (!b. SUC t = SUC a + b ==> (?x'. SUC a,b = fn x')) [41]
          proof
            let a be num;
            assume !b. SUC t = a + b ==> (?x'. a,b = fn x') [42];
            !b. SUC t = SUC a + b ==> (?x'. SUC a,b = fn x') [43]
            proof
              let b be num;
              !t'.
                  SUC t = t'
                  ==> (!b. t' = a + b ==> (?x'. a,b = fn x'))
                  ==> t' = SUC a + b
                  ==> (?x'. SUC a,b = fn x') [44]
              proof
                let t' be num;
                assume SUC t = t' [45];
                assume !b. t' = a + b ==> (?x'. a,b = fn x') [46];
                (t' = a + SUC b ==> (?x'. a,SUC b = fn x'))
                ==> t' = SUC a + b
                ==> (?x'. SUC a,b = fn x') [47]
                proof
                  assume t' = a + SUC b ==> (?x'. a,SUC b = fn x') [48];
                  t' = SUC a + b ==> (?x'. SUC a,b = fn x') [49]
                  proof
                    assume t' = SUC a + b [50];
                    !n. a,SUC b = fn n ==> (?x'. SUC a,b = fn x') [51]
                    proof
                      let n be num;
                      assume a,SUC b = fn n [52];
                      (!n.
                           fn (SUC n) =
                           (\(a,b) n.
                                if b = 0
                                then 0,a + b + 1
                                else a + 1,b - 1)
                           (fn n)
                           n)
                      ==> fn 0 = 0,0
                      ==> SUC a,b = fn (SUC n) [53]
                      proof
                        assume !n.
                                   fn (SUC n) =
                                   (\(a,b) n.
                                        if b = 0
                                        then 0,a + b + 1
                                        else a + 1,b - 1)
                                   (fn n)
                                   n [54];
                        assume fn 0 = 0,0 [55];
                        fn (SUC n) =
                        (\(a,b) n.
                             if b = 0 then 0,a + b + 1 else a + 1,b - 1)
                        (fn n)
                        n
                        ==> SUC a,b = fn (SUC n) [56]
                        proof
                          assume fn (SUC n) =
                                 (\(a,b) n.
                                      if b = 0
                                      then 0,a + b + 1
                                      else a + 1,b - 1)
                                 (fn n)
                                 n [57];
                          SUC a,b = a + 1,b [58]
                            by MIZ3_HOL_CONTEXT ["Z-1"; "Z-3"; "Z-4"; "Z-5"] (REWRITE_TAC [ARITH_RULE (parse_term "SUC a = a+| 1")]),13,45,50,55;
                          fn (SUC n) = a + 1,b ==> SUC a,b = fn (SUC n) [59]
                            by MIZ3_HOL_BRANCHES ["Z-1"; "Z-3"; "Z-4"; "Z-5"] 1 (DISCH_THEN (fun t -> REWRITE_TAC [t])),13,45,50,55,58;
                          fn (SUC n) =
                          (if SUC b = 0
                           then 0,a + SUC b + 1
                           else a + 1,SUC b - 1)
                          ==> SUC a,b = fn (SUC n) [60]
                            by MIZ3_HOL_BRANCHES ["Z-1"; "Z-3"; "Z-4"; "Z-5"] 1 (REDUCE_TAC),13,45,50,55,59;
                          a,SUC b = fn n
                          ==> fn (SUC n) =
                              (\(a,b) n.
                                   if b = 0
                                   then 0,a + b + 1
                                   else a + 1,b - 1)
                              (fn n)
                              n
                          ==> SUC a,b = fn (SUC n) [61]
                            by MIZ3_HOL_BRANCHES ["Z-1"; "Z-3"; "Z-4"; "Z-5"] 1 (DISCH_THEN (fun t -> REWRITE_TAC [GSYM t])),13,45,50,55,60;
                          fn (SUC n) =
                          (\(a,b) n.
                               if b = 0
                               then 0,a + b + 1
                               else a + 1,b - 1)
                          (fn n)
                          n
                          ==> SUC a,b = fn (SUC n) [62]
                            by MIZ3_HOL_BRANCHES ["Z-1"; "Z-3"; "Z-4"; "Z-2"; "Z-5"] 1 (UND 2),13,45,50,52,55,61;
                          SUC a,b = fn (SUC n) [63]
                            by MIZ3_HOL_BRANCHES ["Z-1"; "Z-3"; "Z-4"; "Z-2"; "Z-5"; "Z-0"] 1 (UND 0),13,45,50,52,55,57,62;
                        qed
                          by MIZ3_HOL_BRANCHES ["Z-1"; "Z-3"; "Z-4"; "Z-2"; "Z-5"; ""] 1 (LABEL_ALL_TAC),13,45,50,52,55,57,63;
                        SUC a,b = fn (SUC n) [64]
                          by MIZ3_HOL_BRANCHES ["Z-1"; "Z-3"; "Z-4"; "Z-2"; "Z-5"; "Z-0"] 1 (USE 0 (SPEC (parse_term "n:num"))),13,45,50,52,55,54,56;
                      qed
                        by MIZ3_HOL_BRANCHES ["Z-1"; "Z-3"; "Z-4"; "Z-2"; ""; ""] 1 (LABEL_ALL_TAC),13,45,50,52,55,54,64;
                      SUC a,b = fn (SUC n) [65]
                        by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-3"; "Z-4"; "Z-2"] 1 (AND 0),3,13,45,50,52,53;
                      ?x'. SUC a,b = fn x' [66]
                        by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-3"; "Z-4"; "Z-2"] 1 (EXISTS_TAC (parse_term "SUC n")),3,13,45,50,52,65;
                    qed
                      by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-3"; "Z-4"; ""] 1 (LABEL_ALL_TAC),3,13,45,50,52,66;
                    (?x'. a,SUC b = fn x') ==> (?x'. SUC a,b = fn x') [67]
                      by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-3"; "Z-4"] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "n:num"))),3,13,45,50,51;
                    (SUC a + b = a + SUC b ==> (?x'. a,SUC b = fn x'))
                    ==> (?x'. SUC a,b = fn x') [68]
                      by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-3"; "Z-4"] 1 (REWRITE_TAC [ARITH_RULE (parse_term "SUC a +| b = a +| SUC b")]),3,13,45,50,67;
                    (t' = a + SUC b ==> (?x'. a,SUC b = fn x'))
                    ==> (?x'. SUC a,b = fn x') [69]
                      by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-3"; "Z-4"] 1 (ASM_REWRITE_TAC []),3,13,45,50,68;
                    ?x'. SUC a,b = fn x' [70]
                      by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-3"; "Z-2"; "Z-4"] 1 (UND 2),3,13,45,48,50,69;
                  qed
                    by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-3"; "Z-2"; ""] 1 (LABEL_ALL_TAC),3,13,45,48,50,70;
                qed
                  by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-3"; ""] 1 (LABEL_ALL_TAC),3,13,45,48,49;
                t' = SUC a + b ==> (?x'. SUC a,b = fn x') [71]
                  by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"; "Z-3"] 1 (USE 2 (SPEC (parse_term "SUC b"))),3,13,46,45,47;
              qed
                by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"; ""] 1 (LABEL_ALL_TAC),3,13,46,45,71;
            qed
              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"] 1 (ABBREV_TAC (parse_term "t'  = SUC t")),3,13,42,44;
          qed
            by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; ""] 1 (LABEL_ALL_TAC),3,13,42,43;
          !a b. SUC t = a + b ==> (?x'. a,b = fn x') [72]
            by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 2 (INDUCT_TAC),3,13,40,41;
          !b a. SUC t = a + b ==> (?x'. a,b = fn x') [73]
            by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (CONV_TAC (quant_left_CONV "a")),3,13,72;
        qed by MIZ3_HOL_BRANCHES ["Z-0"; ""] 1 (LABEL_ALL_TAC),3,13,73;
        !t b a. t = a + b ==> (?x'. a,b = fn x') [74]
          by MIZ3_HOL_BRANCHES ["Z-0"] 2 (INDUCT_TAC),3,11,12;
        !b t a. t = a + b ==> (?x'. a,b = fn x') [75]
          by MIZ3_HOL_BRANCHES ["Z-0"] 1 (CONV_TAC (quant_left_CONV "t")),3,74;
        !b a t. t = a + b ==> (?x'. a,b = fn x') [76]
          by MIZ3_HOL_BRANCHES ["Z-0"] 1 (CONV_TAC (quant_left_CONV "t")),3,75;
        !b a. (?t. t = a + b) ==> (?x'. a,b = fn x') [77]
          by MIZ3_HOL_BRANCHES ["Z-0"] 1 (CONV_TAC (quant_left_CONV "t")),3,76;
        !a. (?t. t = a + y') ==> (?x'. a,y' = fn x') [78]
          by MIZ3_HOL_BRANCHES ["Z-0"] 1 (SPEC_TAC ((parse_term "y':num"), (parse_term "b:num"))),3,77;
        (?t. t = x + y') ==> (?x'. x,y' = fn x') [79]
          by MIZ3_HOL_BRANCHES ["Z-0"] 1 (SPEC_TAC ((parse_term "x:num"), (parse_term "a:num"))),3,78;
        ?x'. x,y' = fn x' [80]
          by MIZ3_HOL_BRANCHES ["Z-0"] 2 (SUBGOAL_TAC (parse_term "?t. t = x+|y'")),3,6,79;
        ?x'. x' IN (:num) /\ x,y' = fn x' [81]
          by MIZ3_HOL_BRANCHES ["Z-0"] 1 (REWRITE_TAC [IN_UNIV]),3,80;
      qed
        by MIZ3_HOL_BRANCHES ["Z-0"] 1 (DISCH_THEN (fun t -> REWRITE_TAC [t])),3,81;
    qed
      by MIZ3_HOL_BRANCHES ["Z-0"] 1 (REPEAT (DISCH_THEN (CHOOSE_THEN MP_TAC))),3,5;
    !y. (?x y'. y = x,y') ==> (?x. x IN (:num) /\ y = fn x) [82]
      by MIZ3_HOL_BRANCHES ["Z-0"] 1 (X_GEN_TAC (parse_term "p:num#num")),3,4;
    ?f.
    !(y :num#num).
    (?x y'. (y :num#num) = x,y')
    ==> (?x. x IN (:num) /\ (y :num#num) = f x) [83]
      by MIZ3_HOL_BRANCHES ["Z-0"] 1 (EXISTS_TAC (parse_term "fn:num -> (num#num)")),3,82;
    ?f.
    !(y :num#num).
    (?x y'. (y :num#num) = x,y')
    ==> (?x. x IN (:num) /\ (y :num#num) = f x) [84]
      by MIZ3_HOL_BRANCHES ["Z-0"] 1 (NAME_CONFLICT_TAC),3,83;
    (COUNTABLE :(num#num->bool)->bool) {x,y | T} [85]
      by MIZ3_HOL_BRANCHES ["Z-0"] 1 (REWRITE_TAC [COUNTABLE; GE_C; IN_ELIM_THM']),3,84;
  qed by MIZ3_HOL_BRANCHES [""] 1 (LABEL_ALL_TAC),3,85;
qed by MIZ3_HOL_BRANCHES [] 1 (CHOOSE_TAC
  (ISPECL
     [parse_term "(0,0)";
     parse_term
       "(\\ (a:num,b:num) (n:num) . if (b=0) then (0,a+b+1) else (a+1,b-1))"]
     num_RECURSION)),2;
|miz}))]);;
  (* }}} *)

let COUNTABLE_UNIONS = prove_by_refinement(
  `!A:(A->bool)->bool. (COUNTABLE A) /\
      (!a. (a IN A) ==> (COUNTABLE a)) ==> (COUNTABLE (UNIONS A))`,
  (* {{{ proof *)
  [
  GEN_TAC;
  DISCH_ALL_TAC;
  USE 0 (REWRITE_RULE[COUNTABLE;GE_C;IN_UNIV]);
  CHO 0;
  USE 0 (CONV_RULE (quant_left_CONV "x"));
  USE 0 (CONV_RULE (quant_left_CONV "x"));
  CHO 0;
  USE 1 (REWRITE_RULE[COUNTABLE;GE_C;IN_UNIV]);
  USE 1 (CONV_RULE (quant_left_CONV "f"));
  USE 1 (CONV_RULE (quant_left_CONV "f"));
  UND 1;
  DISCH_THEN (X_CHOOSE_TAC `g:(A->bool)->num->A`);
  SUBGOAL_TAC `!a y. (a IN (A:(A->bool)->bool)) /\ (y IN a) ==> (? (u:num) (v:num). ( a = f u) /\ (y = g a v))`;
  REP_GEN_TAC;
  DISCH_ALL_TAC;
  USE 1 (SPEC `a:A->bool`);
  USE 0 (SPEC `a:A->bool`);
  EXISTS_TAC `(x:(A->bool)->num) a`;
  ASM_SIMP_TAC[];
  ASSUME_TAC NUM2_COUNTABLE;
  USE 2 (REWRITE_RULE[COUNTABLE;GE_C;IN_ELIM_THM';IN_UNIV]);
  USE 2 (CONV_RULE NAME_CONFLICT_CONV);
  UND 2 THEN (DISCH_THEN (X_CHOOSE_TAC `h:num->(num#num)`));
  DISCH_TAC;
  REWRITE_TAC[COUNTABLE;GE_C;IN_ELIM_THM';IN_UNIV;IN_UNIONS];
  EXISTS_TAC `(\p. (g:(A->bool)->num->A) ((f:num->(A->bool)) (FST ((h:num->(num#num)) p))) (SND (h p)))`;
  BETA_TAC;
  GEN_TAC;
  DISCH_THEN (CHOOSE_THEN MP_TAC);
  DISCH_ALL_TAC;
  USE 3 (SPEC `t:A->bool`);
  USE 3 (SPEC `y:A`);
  UND 3 THEN (ASM_REWRITE_TAC[]);
  REPEAT (DISCH_THEN(CHOOSE_THEN (MP_TAC)));
  DISCH_ALL_TAC;
  USE 2 (SPEC `(u:num,v:num)`);
  SUBGOAL_TAC `?x' y'. (u:num,v:num) = (x',y')`;
  MESON_TAC[];
  DISCH_TAC;
  UND 2;
  ASM_REWRITE_TAC[];
  DISCH_THEN (CHOOSE_THEN (ASSUME_TAC o GSYM));
  EXISTS_TAC `x':num`;
  ASM_REWRITE_TAC[];
  ]);;
  (* }}} *)

let COUNTABLE_IMAGE = prove_by_refinement(
  `!(A:A->bool) (B:B->bool) . (COUNTABLE A) /\ (?f. (B SUBSET IMAGE f A)) ==>
        (COUNTABLE B)`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:857:4:COUNTABLE_IMAGE:0", {miz|!(A:A->bool) (B:B->bool).
    (COUNTABLE:(A->bool)->bool) (A:A->bool) /\
    (?(f:A->B).
         (B:B->bool) SUBSET
         (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (A:A->bool))
    ==> (COUNTABLE:(B->bool)->bool) (B:B->bool) [1]
proof
  !(A:A->bool) (B:B->bool).
      (?(f:num->A).
           !(y:A).
               (y:A) IN (A:A->bool)
               ==> (?(x:num). (y:A) = (f:num->A) (x:num)))
      ==> (?(f:A->B).
               !(x:B).
                   (x:B) IN (B:B->bool)
                   ==> (x:B) IN
                       (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                       (A:A->bool))
      ==> (?(f:num->B).
               !(y:B).
                   (y:B) IN (B:B->bool)
                   ==> (?(x:num). (y:B) = (f:num->B) (x:num))) [2]
  proof
    let A be A->bool;
    let B be B->bool;
    assume ?(f:num->A).
               !(y:A).
                   (y:A) IN (A:A->bool)
                   ==> (?(x:num). (y:A) = (f:num->A) (x:num)) [3];
    assume ?(f:A->B).
               !(x:B).
                   (x:B) IN (B:B->bool)
                   ==> (x:B) IN
                       (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                       (A:A->bool) [4];
    !(f:num->A).
    (!(y:A). (y:A) IN (A:A->bool) ==> (?(x:num). (y:A) = (f:num->A) (x:num)))
    ==> (?(f:num->B).
       !(y:B).
           (y:B) IN (B:B->bool)
           ==> (?(x:num). (y:B) = (f:num->B) (x:num))) [5]
    proof
      let f be num->A;
      assume !(y:A).
                 (y:A) IN (A:A->bool)
                 ==> (?(x:num). (y:A) = (f:num->A) (x:num)) [6];
      (?(f:A->B).
           !(x:B).
               (x:B) IN (B:B->bool)
               ==> (?(x':A).
                        (x':A) IN (A:A->bool) /\
                        (x:B) = (f:A->B) (x':A)))
      ==> (?(f:num->B).
               !(y:B).
                   (y:B) IN (B:B->bool)
                   ==> (?(x:num). (y:B) = (f:num->B) (x:num))) [7]
      proof
        assume ?(f:A->B).
                   !(x:B).
                       (x:B) IN (B:B->bool)
                       ==> (?(x':A).
                                (x':A) IN (A:A->bool) /\
                                (x:B) = (f:A->B) (x':A)) [8];
        !(f':A->B).
            (!(x:B).
                 (x:B) IN (B:B->bool)
                 ==> (?(x':A).
                          (x':A) IN (A:A->bool) /\
                          (x:B) = (f':A->B) (x':A)))
            ==> (?(f:num->B).
                     !(y:B).
                         (y:B) IN (B:B->bool)
                         ==> (?(x:num). (y:B) = (f:num->B) (x:num))) [9]
        proof
          let f' be A->B;
          assume !(x:B).
                     (x:B) IN (B:B->bool)
                     ==> (?(x':A).
                              (x':A) IN (A:A->bool) /\
                              (x:B) = (f':A->B) (x':A)) [10];
          (!(x:B).
               (x:B) IN (B:B->bool)
               ==> (?(x':A).
                        (x':A) IN (A:A->bool) /\
                        (x:B) = (f':A->B) (x':A)))
          ==> (?(f:num->B).
                   !(y:B).
                       (y:B) IN (B:B->bool)
                       ==> (?(x:num). (y:B) = (f:num->B) (x:num))) [11]
          proof
            assume !(x:B).
                       (x:B) IN (B:B->bool)
                       ==> (?(x':A).
                                (x':A) IN (A:A->bool) /\
                                (x:B) = (f':A->B) (x':A)) [12];
            !(y:B).
                (y:B) IN (B:B->bool)
                ==> (?(x:num). (y:B) = (f':A->B) ((f:num->A) (x:num))) [13]
            proof
              let y be B;
              assume (y:B) IN (B:B->bool) [14];
              ((y:B) IN (B:B->bool)
               ==> (?(x':A).
                        (x':A) IN (A:A->bool) /\
                        (y:B) = (f':A->B) (x':A)))
              ==> (?(x:num). (y:B) = (f':A->B) ((f:num->A) (x:num))) [15]
              proof
                assume (y:B) IN (B:B->bool)
                       ==> (?(x':A).
                                (x':A) IN (A:A->bool) /\
                                (y:B) = (f':A->B) (x':A)) [16];
                !(x':A).
                    (x':A) IN (A:A->bool) /\ (y:B) = (f':A->B) (x':A)
                    ==> (?(x:num).
                             (y:B) = (f':A->B) ((f:num->A) (x:num))) [17]
                proof
                  let x' be A;
                  assume (x':A) IN (A:A->bool) /\
                         (y:B) = (f':A->B) (x':A) [18];
                  ((x':A) IN (A:A->bool)
                   ==> (?(x:num). (x':A) = (f:num->A) (x:num)))
                  ==> (?(x:num).
                           (y:B) = (f':A->B) ((f:num->A) (x:num))) [19]
                  proof
                    assume (x':A) IN (A:A->bool)
                           ==> (?(x:num). (x':A) = (f:num->A) (x:num)) [20];
                    (?(x:num). (x':A) = (f:num->A) (x:num))
                    ==> (?(x:num).
                             (f':A->B) (x':A) =
                             (f':A->B) ((f:num->A) (x:num))) [21]
                    proof
                      assume ?(x:num). (x':A) = (f:num->A) (x:num) [22];
                      ?(x:num).
                          (f':A->B) (x':A) =
                          (f':A->B) ((f:num->A) (x:num)) [23]
                        by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"] (ASM_MESON_TAC []),14,18,22;
                    qed
                      by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; ""] 1 (LABEL_ALL_TAC),14,18,22,23;
                    ((x':A) IN (A:A->bool)
                     ==> (?(x:num). (x':A) = (f:num->A) (x:num)))
                    ==> (?(x:num).
                             (y:B) = (f':A->B) ((f:num->A) (x:num))) [24]
                      by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"] 1 (ASM_REWRITE_TAC []),14,18,21;
                    ?(x:num). (y:B) = (f':A->B) ((f:num->A) (x:num)) [25]
                      by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"] 1 (UND 0),14,18,20,24;
                  qed
                    by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; ""] 1 (LABEL_ALL_TAC),14,18,20,25;
                  ?(x:num). (y:B) = (f':A->B) ((f:num->A) (x:num)) [26]
                    by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-1"] 1 (USE 0 (SPEC (parse_term "x':A"))),6,14,18,19;
                qed
                  by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; ""] 1 (LABEL_ALL_TAC),6,14,18,26;
                (?(x':A).
                     (x':A) IN (A:A->bool) /\ (y:B) = (f':A->B) (x':A))
                ==> (?(x:num). (y:B) = (f':A->B) ((f:num->A) (x:num))) [27]
                  by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"] 1 (DISCH_THEN CHOOSE_TAC),6,14,17;
                ((y:B) IN (B:B->bool)
                 ==> (?(x':A).
                          (x':A) IN (A:A->bool) /\
                          (y:B) = (f':A->B) (x':A)))
                ==> (?(x:num). (y:B) = (f':A->B) ((f:num->A) (x:num))) [28]
                  by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"] 1 (ASM_REWRITE_TAC []),6,14,27;
                ?(x:num). (y:B) = (f':A->B) ((f:num->A) (x:num)) [29]
                  by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-1"] 1 (UND 1),6,14,16,28;
              qed
                by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; ""] 1 (LABEL_ALL_TAC),6,14,16,29;
            qed
              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"] 1 (USE 1 (SPEC (parse_term "y:B"))),6,12,14,15;
            !(y:B).
                (y:B) IN (B:B->bool)
                ==> (?(x:num).
                         (y:B) = ((f':A->B) o (f:num->A)) (x:num)) [30]
              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (REWRITE_TAC [o_DEF]),6,12,13;
            ?(f:num->B).
                !(y:B).
                    (y:B) IN (B:B->bool)
                    ==> (?(x:num). (y:B) = (f:num->B) (x:num)) [31]
              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (EXISTS_TAC (parse_term "(f':A->B) o (f:num->A)")),6,12,30;
          qed by MIZ3_HOL_BRANCHES ["Z-0"; ""] 1 (LABEL_ALL_TAC),6,12,31;
          ?(f:num->B).
              !(y:B).
                  (y:B) IN (B:B->bool)
                  ==> (?(x:num). (y:B) = (f:num->B) (x:num)) [32]
            by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (USE 1 (CONV_RULE NAME_CONFLICT_CONV)),6,10,11;
        qed by MIZ3_HOL_BRANCHES ["Z-0"; ""] 1 (LABEL_ALL_TAC),6,10,32;
        ?(f:num->B).
            !(y:B).
                (y:B) IN (B:B->bool)
                ==> (?(x:num). (y:B) = (f:num->B) (x:num)) [33]
          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (CHO 1),6,8,9;
      qed by MIZ3_HOL_BRANCHES ["Z-0"; ""] 1 (LABEL_ALL_TAC),6,8,33;
      ?(f:num->B).
          !(y:B).
              (y:B) IN (B:B->bool)
              ==> (?(x:num). (y:B) = (f:num->B) (x:num)) [34]
        by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (USE 1 (REWRITE_RULE [IMAGE; IN_ELIM_THM'])),4,6,7;
    qed by MIZ3_HOL_BRANCHES ["Z-1"; ""] 1 (LABEL_ALL_TAC),4,6,34;
  qed by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (CHO 0),4,3,5;
  !(A:A->bool) (B:B->bool).
      (?(f:num->A).
           !(y:A).
               (y:A) IN (A:A->bool)
               ==> (?(x:num). (y:A) = (f:num->A) (x:num))) /\
      (?(f:A->B).
           !(x:B).
               (x:B) IN (B:B->bool)
               ==> (x:B) IN
                   (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                   (A:A->bool))
      ==> (?(f:num->B).
               !(y:B).
                   (y:B) IN (B:B->bool)
                   ==> (?(x:num). (y:B) = (f:num->B) (x:num))) [35]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [COUNTABLE; GE_C; IN_UNIV; IN_ELIM_THM'; SUBSET]),35;
|miz}))]);;
  (* }}} *)

let COUNTABLE_CARD = prove_by_refinement(
  `!(A:A->bool) (B:B->bool). (COUNTABLE A) /\ (A >=_c B) ==>
     (COUNTABLE B)`,
  (* {{{ proof *)

  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:882:4:COUNTABLE_CARD:0", {miz|!(A :A->bool) (B :B->bool).
    COUNTABLE (A :A->bool) /\ (A :A->bool) >=_c (B :B->bool)
    ==> COUNTABLE (B :B->bool) [1]
proof
  !(A :A->bool) (B :B->bool).
      COUNTABLE (A :A->bool)
      ==> (A :A->bool) >=_c (B :B->bool)
      ==> COUNTABLE (B :B->bool) [2]
  proof
    let A be A->bool;
    let B be B->bool;
    assume COUNTABLE A [3];
    assume A >=_c B [4];
    (?f. !y. y IN B ==> (?x. x IN A /\ y = f x))
    ==> (?f. !x. x IN B ==> (?x'. x' IN A /\ x = f x')) [5]
    proof
      assume ?f. !y. y IN B ==> (?x. x IN A /\ y = f x) [6];
    qed by ACCEPT_TAC,6;
    ?f. !x. x IN B ==> (?x'. x' IN A /\ x = f x') [7]
      by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (USE 1 (REWRITE_RULE [GE_C])),4,3,5;
    ?f. B SUBSET IMAGE f A [8]
      by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (REWRITE_TAC [IMAGE; SUBSET; IN_ELIM_THM']),4,3,7;
    COUNTABLE A /\ (?f. B SUBSET IMAGE f A) [9]
      by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (ASM_REWRITE_TAC []),4,3,8;
    ?(A :A->bool). COUNTABLE (A :A->bool) /\ (?f. B SUBSET IMAGE f (A :A->bool)) [10]
      by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (EXISTS_TAC (parse_term "A:A->bool")),4,3,9;
  qed
    by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (MATCH_MP_TAC COUNTABLE_IMAGE),4,3,10;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),2;
|miz}))]);;

  (* }}} *)

let COUNTABLE_NUMSEG = prove_by_refinement(
  `!n. COUNTABLE {x | x <| n}`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:901:4:COUNTABLE_NUMSEG:0", {miz|!(n:num). (COUNTABLE {x | x < n})
proof
  let n be num;
  (((?) :((num->num)->bool)->bool)
   (\(f :num->num).
    (((!) :(num->bool)->bool)
     (\(y :num).
      ((((==>) :bool->bool->bool)
        ((((IN) :num->(num->bool)->bool) (y :num))
         ((GSPEC :(num->bool)->num->bool)
          (\(v :num).
           (((?) :(num->bool)->bool)
            (\(x :num).
             ((((SETSPEC :num->bool->num->bool) (v :num))
               ((((<) :num->num->bool) (x :num)) (n :num))) (x :num))))))))
       (((?) :(num->bool)->bool)
        (\(x :num).
         ((((=) :num->num->bool) (y :num)) ((f :num->num) (x :num)))))))))) [sufficient]
  proof
    take (I :num->num);
    forall y. y < n ==> (exists x. y = x) [sufficient3] by MESON_TAC [];
    forall y. y IN {x | x < n} ==> (exists x. y = x) [sufficient2] by REWRITE_TAC [IN_ELIM_THM'], sufficient3;
  qed by REDUCE_TAC, sufficient2;
qed by REWRITE_TAC [COUNTABLE; GE_C; IN_UNIV], sufficient;
|miz}))]);;
  (* }}} *)

let FINITE_COUNTABLE = prove_by_refinement(
  `!(A:A->bool). (FINITE A) ==> (COUNTABLE A)`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:914:4:FINITE_COUNTABLE:0", {miz|!(A:A->bool).
    (FINITE:(A->bool)->bool) (A:A->bool)
    ==> (COUNTABLE:(A->bool)->bool) (A:A->bool) [1]
proof
  let A be A->bool;
  assume (FINITE:(A->bool)->bool) (A:A->bool) [2];
  (?(n:num). {(x:num) | (x:num) < (n:num)} >=_c (A:A->bool))
  ==> (COUNTABLE:(A->bool)->bool) (A:A->bool) [3]
  proof
    assume ?(n:num). {(x:num) | (x:num) < (n:num)} >=_c (A:A->bool) [4];
    !(n:num).
        {(x:num) | (x:num) < (n:num)} >=_c (A:A->bool)
        ==> (COUNTABLE:(A->bool)->bool) (A:A->bool) [5]
    proof
      let n be num;
      assume {(x:num) | (x:num) < (n:num)} >=_c (A:A->bool) [6];
      (COUNTABLE:(num->bool)->bool) {(x:num) | (x:num) < (n:num)}
      ==> (COUNTABLE:(A->bool)->bool) (A:A->bool) [7]
      proof
        assume (COUNTABLE:(num->bool)->bool)
               {(x:num) | (x:num) < (n:num)} [8];
        (COUNTABLE:(num->bool)->bool) {(x:num) | (x:num) < (n:num)} /\
        {(x:num) | (x:num) < (n:num)} >=_c (A:A->bool)
        ==> (COUNTABLE:(A->bool)->bool) (A:A->bool) [9]
        proof
          assume (COUNTABLE:(num->bool)->bool)
                 {(x:num) | (x:num) < (n:num)} /\
                 {(x:num) | (x:num) < (n:num)} >=_c (A:A->bool) [10];
          (COUNTABLE:(A->bool)->bool) (A:A->bool)
          ==> (COUNTABLE:(A->bool)->bool) (A:A->bool) [11]
          proof
            assume (COUNTABLE:(A->bool)->bool) (A:A->bool) [12];
          qed by MIZ3_HOL_BRANCHES [""] 1 (!EVERY_STEP_TAC),12,12;
          (COUNTABLE:(A->bool)->bool) (A:A->bool) [13]
            by MIZ3_HOL_BRANCHES ["Z-0"] 1 (USE 0 (MATCH_MP COUNTABLE_CARD)),10,11;
        qed by MIZ3_HOL_BRANCHES [""] 1 (!EVERY_STEP_TAC),10,13;
        (COUNTABLE:(A->bool)->bool) (A:A->bool) [14]
          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (JOIN 1 0),6,8,9;
      qed by MIZ3_HOL_BRANCHES ["Z-0"; ""] 1 (!EVERY_STEP_TAC),6,8,14;
      (COUNTABLE:(A->bool)->bool) (A:A->bool) [15]
        by MIZ3_HOL_BRANCHES ["Z-0"] 1 (ASSUME_TAC (SPEC (parse_term "n:num") COUNTABLE_NUMSEG)),6,7;
    qed by MIZ3_HOL_BRANCHES [""] 1 (!EVERY_STEP_TAC),6,15;
    (COUNTABLE:(A->bool)->bool) (A:A->bool) [16]
      by MIZ3_HOL_BRANCHES ["Z-0"] 1 (CHO 0),4,5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (!EVERY_STEP_TAC),4,16;
  (COUNTABLE:(A->bool)->bool) (A:A->bool) [17]
    by MIZ3_HOL_BRANCHES ["Z-0"] 1 (USE 0 (MATCH_MP FINITE_HAS_SIZE_LEMMA)),2,3;
qed by MIZ3_HOL_BRANCHES ["Z-0"] 1 (!EVERY_STEP_TAC),2,17;
|miz}))]);;
  (* }}} *)

let num_infinite = prove_by_refinement(
  `~ (FINITE (UNIV:num->bool))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:928:4:num_infinite:0", {miz|~(FINITE:(num->bool)->bool) (:num) [1]
proof
  ~ ~(FINITE:(num->bool)->bool) (:num) ==> (F:bool) [2]
  proof
    assume ~ ~(FINITE:(num->bool)->bool) (:num) [3];
    (FINITE:(num->bool)->bool) (:num) ==> (F:bool) [4]
    proof
      assume (FINITE:(num->bool)->bool) (:num) [5];
      (?(a:num). ~((a:num) IN (:num))) ==> (F:bool) [6]
      proof
        assume ?(a:num). ~((a:num) IN (:num)) [7];
        (F:bool) ==> (F:bool) [8]
        proof
          assume (F:bool) [9];
        qed by MIZ3_HOL_BRANCHES [""] 1 (!EVERY_STEP_TAC),9,9;
        (F:bool) [10]
          by MIZ3_HOL_BRANCHES ["Z-0"] 1 (USE 0 (REWRITE_RULE [IN_UNIV])),7,8;
      qed by MIZ3_HOL_BRANCHES [""] 1 (!EVERY_STEP_TAC),7,10;
      (F:bool) [11]
        by MIZ3_HOL_BRANCHES ["Z-0"] 1 (USE 0 (MATCH_MP num_FINITE_AVOID)),5,6;
    qed by MIZ3_HOL_BRANCHES [""] 1 (!EVERY_STEP_TAC),5,11;
    (F:bool) [12]
      by MIZ3_HOL_BRANCHES ["Z-0"] 1 (USE 0 (REWRITE_RULE [])),3,4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (!EVERY_STEP_TAC),3,12;
qed by MIZ3_HOL_BRANCHES [] 1 (PROOF_BY_CONTR_TAC),2;
|miz}))]);;
  (* }}} *)

let num_SEG_UNION = prove_by_refinement(
  `!i. ({u | i <| u} UNION {m | m <=| i}) = UNIV`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:940:4:num_SEG_UNION:0", {miz|!i. ({u | i < u} UNION {m | m <= i} = (:num))
proof
  let i be num;
  {u | i < u} UNION {m | m <= i} = (:num) [first]
  proof
    forall x. ({u | i < u} UNION {m | m <= i}) x <=> (:num) x [sufficient]
    proof
      let x be num;
      i < x \/ x <= i [sufficient2] by ARITH_TAC;
    qed by REWRITE_TAC [UNIV; UNION; IN_ELIM_THM'], sufficient2;
  qed by MATCH_MP_TAC EQ_EXT, sufficient;
  {u | i < u} UNION {m | m <= i} = (:num)
  ==> {u | i < u} UNION {m | m <= i} = (:num) [second] by REWRITE_TAC [];
qed by SUBGOAL_TAC `({u | i <| u} UNION {m | m <=| i}) = UNIV`, first, second;
|miz}))]);;
  (* }}} *)

let num_above_infinite = prove_by_refinement(
  `!i. ~ (FINITE {u | i <| u})`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:954:4:num_above_infinite:0", {miz|!(i:num). ~(FINITE:(num->bool)->bool) {(u:num) | (i:num) < (u:num)} [1]
proof
  let i be num;
  ~ ~(FINITE:(num->bool)->bool) {(u:num) | (i:num) < (u:num)}
  ==> (F:bool) [2]
  proof
    assume ~ ~(FINITE:(num->bool)->bool) {(u:num) | (i:num) < (u:num)} [3];
    (FINITE:(num->bool)->bool) {(u:num) | (i:num) < (u:num)}
    ==> (F:bool) [4]
    proof
      assume (FINITE:(num->bool)->bool) {(u:num) | (i:num) < (u:num)} [5];
      (FINITE:(num->bool)->bool) {(m:num) | (m:num) <= (i:num)}
      ==> (F:bool) [6]
      proof
        assume (FINITE:(num->bool)->bool) {(m:num) | (m:num) <= (i:num)} [7];
        (FINITE:(num->bool)->bool) {(u:num) | (i:num) < (u:num)} /\
        (FINITE:(num->bool)->bool) {(m:num) | (m:num) <= (i:num)}
        ==> (F:bool) [8]
        proof
          assume (FINITE:(num->bool)->bool)
                 {(u:num) | (i:num) < (u:num)} /\
                 (FINITE:(num->bool)->bool)
                 {(m:num) | (m:num) <= (i:num)} [9];
          (FINITE:(num->bool)->bool)
          ({(u:num) | (i:num) < (u:num)} UNION
           {(m:num) | (m:num) <= (i:num)})
          ==> (F:bool) [10]
          proof
            assume (FINITE:(num->bool)->bool)
                   ({(u:num) | (i:num) < (u:num)} UNION
                   {(m:num) | (m:num) <= (i:num)}) [11];
            {(u:num) | (i:num) < (u:num)} UNION
            {(m:num) | (m:num) <= (i:num)} =
            (:num) [12]
              by MIZ3_HOL_CONTEXT ["Z-0"] (REWRITE_TAC [num_SEG_UNION]),11;
            {(u:num) | (i:num) < (u:num)} UNION
            {(m:num) | (m:num) <= (i:num)} =
            (:num)
            ==> (F:bool) [13]
            proof
              assume {(u:num) | (i:num) < (u:num)} UNION
                     {(m:num) | (m:num) <= (i:num)} =
                     (:num) [14];
              ~(FINITE:(num->bool)->bool) (:num) [15]
                by MIZ3_HOL_CONTEXT ["Z-1"] (REWRITE_TAC [num_infinite]),14;
              (FINITE:(num->bool)->bool)
              ({(u:num) | (i:num) < (u:num)} UNION
               {(m:num) | (m:num) <= (i:num)})
              ==> (F:bool) [16]
                by MIZ3_HOL_BRANCHES ["Z-1"] 1 (ASM_REWRITE_TAC []),14,15;
              (F:bool) [17]
                by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (UND 0),11,14,16;
            qed
              by MIZ3_HOL_BRANCHES ["Z-0"; ""] 1 (!EVERY_STEP_TAC),11,14,17;
            (F:bool) [18]
              by MIZ3_HOL_BRANCHES ["Z-0"] 2 (SUBGOAL_TAC (parse_term "({u | i <| u} UNION {m | m <=| i}) = UNIV")),11,12,13;
          qed by MIZ3_HOL_BRANCHES [""] 1 (!EVERY_STEP_TAC),11,18;
          (F:bool) [19]
            by MIZ3_HOL_BRANCHES ["Z-0"] 1 (USE 0 (MATCH_MP FINITE_UNION_IMP)),9,10;
        qed by MIZ3_HOL_BRANCHES [""] 1 (!EVERY_STEP_TAC),9,19;
        (F:bool) [20]
          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (JOIN 0 1),5,7,8;
      qed by MIZ3_HOL_BRANCHES ["Z-0"; ""] 1 (!EVERY_STEP_TAC),5,7,20;
      (F:bool) [21]
        by MIZ3_HOL_BRANCHES ["Z-0"] 1 (ASSUME_TAC (SPEC (parse_term "i:num") FINITE_NUMSEG_LE)),5,6;
    qed by MIZ3_HOL_BRANCHES [""] 1 (!EVERY_STEP_TAC),5,21;
    (F:bool) [22]
      by MIZ3_HOL_BRANCHES ["Z-0"] 1 (USE 0 (REWRITE_RULE [])),3,4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (!EVERY_STEP_TAC),3,22;
  ~(FINITE:(num->bool)->bool) {(u:num) | (i:num) < (u:num)} [23]
    by MIZ3_HOL_BRANCHES [] 1 (PROOF_BY_CONTR_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (!EVERY_STEP_TAC),23;
|miz}))]);;
  (* }}} *)

let INTER_FINITE = prove_by_refinement(
  `!s (t:A->bool). (FINITE s ==> FINITE(s INTER t)) /\ (FINITE t ==> FINITE (s INTER t))`,
  (* {{{ proof *)

  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:973:4:INTER_FINITE:0", {miz|!(s:A->bool) t. ((FINITE s ==> FINITE (s INTER t)) /\ (FINITE t ==> FINITE (s INTER t)))
proof
  forall (s :A->bool) t.
      FINITE (s :A->bool) ==> FINITE ((s :A->bool) INTER t) [first]
  proof
    let s t be A->bool;
    assume FINITE s [hyp];
    s INTER t SUBSET s [first2] by SET_TAC [], hyp;
    s INTER t SUBSET s ==> FINITE (s INTER t) [second] by ASM_MESON_TAC [FINITE_SUBSET], hyp;
  qed by SUBGOAL_TAC `s INTER t SUBSET (s:A->bool)`, hyp, first2, second;
  (forall (s :A->bool) t.
       FINITE (s :A->bool) ==> FINITE ((s :A->bool) INTER t))
  ==> (forall (s :A->bool) t. FINITE t ==> FINITE ((s :A->bool) INTER t)) [second2] by MESON_TAC [INTER_COMM];
  (forall (s :A->bool) t.
       FINITE (s :A->bool) ==> FINITE ((s :A->bool) INTER t)) /\
  (forall (s :A->bool) t. FINITE t ==> FINITE ((s :A->bool) INTER t)) [sufficient2] by SUBCONJ_TAC, first, second2;
  forall (s :A->bool).
      (forall t. FINITE (s :A->bool) ==> FINITE ((s :A->bool) INTER t)) /\
      (forall t. FINITE t ==> FINITE ((s :A->bool) INTER t)) [sufficient] by CONV_TAC (quant_right_CONV "s"), sufficient2;
qed by CONV_TAC (quant_right_CONV "t"), sufficient;
|miz}))]);;

  (* }}} *)

let num_above_finite = prove_by_refinement(
  `!i J. (FINITE (J INTER {u | (i <| u)})) ==> (FINITE J)`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:990:4:num_above_finite:0", {miz|!(i:num) J. (FINITE (J INTER {u | i < u}) ==> FINITE J)
proof
  let i be num;
  let J be num->bool;
  assume FINITE (J INTER {u | i < u}) [hyp];
  J = J INTER {u | i < u} UNION J INTER {m | m <= i} [first] by REWRITE_TAC [GSYM UNION_OVER_INTER; num_SEG_UNION; INTER_UNIV];
  J = J INTER {u | i < u} UNION J INTER {m | m <= i} ==> FINITE J [second]
  proof
    assume J = J INTER {u | i < u} UNION J INTER {m | m <= i} [hyp2];
    FINITE {m | m <= i} ==> FINITE (J INTER {m | m <= i}) [sufficient4] by REWRITE_TAC [INTER_FINITE];
    FINITE (J INTER {m | m <= i}) [sufficient3] by MP_TAC (SPEC `i:num` FINITE_NUMSEG_LE), hyp, hyp2, sufficient4;
    FINITE (J INTER {u | i < u}) /\ FINITE (J INTER {m | m <= i}) [sufficient2] by ASM_REWRITE_TAC [], hyp, hyp2, sufficient3;
    FINITE (J INTER {u | i < u} UNION J INTER {m | m <= i}) [sufficient] by REWRITE_TAC [FINITE_UNION], sufficient2;
  qed by ASM ONCE_REWRITE_TAC [], hyp, hyp2, sufficient;
qed by SUBGOAL_TAC
  `J = (J INTER {u | (i <| u)}) UNION (J INTER {m | m <=| i})`, hyp, first, second;
|miz}))]);;
  (* }}} *)

let SUBSET_SUC = prove_by_refinement(
  `!(f:num->A->bool). (!i. f i SUBSET f (SUC i)) ==> (! i j. ( i <=| j) ==> (f i SUBSET f j))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:1006:4:SUBSET_SUC:0", {miz|!(f:num->A->bool).
    (!(i:num).
         (f:num->A->bool) (i:num) SUBSET
         (f:num->A->bool) ((SUC:num->num) (i:num)))
    ==> (!(i:num) (j:num).
             (i:num) <= (j:num)
             ==> (f:num->A->bool) (i:num) SUBSET
                 (f:num->A->bool) (j:num)) [1]
proof
  let f be num->A->bool;
  (!(i:num).
       (f:num->A->bool) (i:num) SUBSET
       (f:num->A->bool) ((SUC:num->num) (i:num)))
  ==> (!(i:num) (j:num).
           (i:num) <= (j:num)
           ==> (f:num->A->bool) (i:num) SUBSET (f:num->A->bool) (j:num)) [2]
  proof
    assume !(i:num).
               (f:num->A->bool) (i:num) SUBSET
               (f:num->A->bool) ((SUC:num->num) (i:num)) [3];
    !(i:num) (j:num).
    (i:num) <= (j:num)
    ==> (f:num->A->bool) (i:num) SUBSET (f:num->A->bool) (j:num) [4]
    proof
      let i j be num;
      !(i:num) (j:num).
          0 = (j:num) - (i:num)
          ==> (i:num) <= (j:num)
          ==> (f:num->A->bool) (i:num) SUBSET (f:num->A->bool) (j:num) [5]
      proof
        let i j be num;
        (i:num) <= (j:num)
        ==> 0 = (j:num) - (i:num)
        ==> (f:num->A->bool) (i:num) SUBSET (f:num->A->bool) (j:num) [6]
        proof
          assume (i:num) <= (j:num) [7];
          assume 0 = (j:num) - (i:num) [8];
          (i:num) <= (j:num) /\ 0 = (j:num) - (i:num)
          ==> (f:num->A->bool) (i:num) SUBSET (f:num->A->bool) (j:num) [9]
          proof
            assume (i:num) <= (j:num) /\ 0 = (j:num) - (i:num) [10];
            (i:num) = (j:num)
            ==> (f:num->A->bool) (i:num) SUBSET
                (f:num->A->bool) (j:num) [11]
            proof
              assume (i:num) = (j:num) [12];
              (f:num->A->bool) (i:num) SUBSET (f:num->A->bool) (j:num) [13]
                by MIZ3_HOL_CONTEXT ["Z-0"; "Z-1"] (ASM_REWRITE_TAC [SUBSET]),3,12;
            qed
              by MIZ3_HOL_BRANCHES ["Z-0"; ""] 1 (LABEL_ALL_TAC),3,12,13;
            (f:num->A->bool) (i:num) SUBSET (f:num->A->bool) (j:num) [14]
              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (USE 1 (CONV_RULE REDUCE_CONV)),3,10,11;
          qed by MIZ3_HOL_BRANCHES ["Z-0"; ""] 1 (LABEL_ALL_TAC),3,10,14;
        qed
          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-1"] 1 (JOIN 1 2),3,8,7,9;
      qed by MIZ3_HOL_BRANCHES ["Z-0"] 1 (DISCH_ALL_TAC),3,6;
      !(j:num) (i:num).
          0 = (j:num) - (i:num)
          ==> (i:num) <= (j:num)
          ==> (f:num->A->bool) (i:num) SUBSET (f:num->A->bool) (j:num) [15]
        by MIZ3_HOL_BRANCHES ["Z-0"] 1 (REP_GEN_TAC),3,5;
      !(n:num).
          (!(j:num) (i:num).
               (n:num) = (j:num) - (i:num)
               ==> (i:num) <= (j:num)
               ==> (f:num->A->bool) (i:num) SUBSET
                   (f:num->A->bool) (j:num))
          ==> (!(j:num) (i:num).
                   (SUC:num->num) (n:num) = (j:num) - (i:num)
                   ==> (i:num) <= (j:num)
                   ==> (f:num->A->bool) (i:num) SUBSET
                       (f:num->A->bool) (j:num)) [16]
      proof
        let n be num;
        assume !(j:num) (i:num).
                   (n:num) = (j:num) - (i:num)
                   ==> (i:num) <= (j:num)
                   ==> (f:num->A->bool) (i:num) SUBSET
                       (f:num->A->bool) (j:num) [17];
        !(i:num) (j:num).
            (SUC:num->num) (n:num) = (j:num) - (i:num)
            ==> (i:num) <= (j:num)
            ==> (f:num->A->bool) (i:num) SUBSET
                (f:num->A->bool) (j:num) [18]
        proof
          let i j be num;
          (SUC:num->num) (n:num) = (j:num) - (i:num)
          ==> (i:num) <= (j:num)
          ==> (f:num->A->bool) (i:num) SUBSET (f:num->A->bool) (j:num) [19]
          proof
            assume (SUC:num->num) (n:num) = (j:num) - (i:num) [20];
            (j:num) = 0
            ==> (?(j':num). (j:num) = (SUC:num->num) (j':num)) [21]
            proof
              assume (j:num) = 0 [22];
              (SUC:num->num) (n:num) = 0 - (i:num)
              ==> (?(j':num). 0 = (SUC:num->num) (j':num)) [23]
                by MIZ3_HOL_CONTEXT ["Z-0"; "Z-1"; "Z-3"] (REDUCE_TAC),3,17,22;
              (SUC:num->num) (n:num) = (j:num) - (i:num)
              ==> (?(j':num). (j:num) = (SUC:num->num) (j':num)) [24]
                by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-3"] 1 (ASM_REWRITE_TAC []),3,17,22,23;
              ?(j':num). (j:num) = (SUC:num->num) (j':num) [25]
                by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"; "Z-3"] 1 (UND 2),3,17,20,22,24;
            qed
              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"; ""] 1 (LABEL_ALL_TAC),3,17,20,22,25;
            (?(n:num). (j:num) = (SUC:num->num) (n:num))
            ==> (?(j':num). (j:num) = (SUC:num->num) (j':num)) [26]
            proof
              assume ?(n:num). (j:num) = (SUC:num->num) (n:num) [27];
            qed by ACCEPT_TAC,27;
            ?(j':num). (j:num) = (SUC:num->num) (j':num) [28]
              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"] 2 (DISJ_CASES_TAC (SPEC (parse_term "j:num") num_CASES)),3,17,20,21,26;
            !(j':num).
                (j:num) = (SUC:num->num) (j':num)
                ==> (i:num) <= (j:num)
                ==> (f:num->A->bool) (i:num) SUBSET
                    (f:num->A->bool) (j:num) [29]
            proof
              let j' be num;
              assume (j:num) = (SUC:num->num) (j':num) [30];
              (f:num->A->bool) (j':num) SUBSET
              (f:num->A->bool) ((SUC:num->num) (j':num))
              ==> (i:num) <= (SUC:num->num) (j':num)
              ==> (f:num->A->bool) (i:num) SUBSET
                  (f:num->A->bool) ((SUC:num->num) (j':num)) [31]
              proof
                assume (f:num->A->bool) (j':num) SUBSET
                       (f:num->A->bool) ((SUC:num->num) (j':num)) [32];
                ((n:num) = (j':num) - (i:num)
                 ==> (i:num) <= (j':num)
                 ==> (f:num->A->bool) (i:num) SUBSET
                     (f:num->A->bool) (j':num))
                ==> (i:num) <= (SUC:num->num) (j':num)
                ==> (f:num->A->bool) (i:num) SUBSET
                    (f:num->A->bool) ((SUC:num->num) (j':num)) [33]
                proof
                  assume (n:num) = (j':num) - (i:num)
                         ==> (i:num) <= (j':num)
                         ==> (f:num->A->bool) (i:num) SUBSET
                             (f:num->A->bool) (j':num) [34];
                  (i:num) <= (SUC:num->num) (j':num)
                  ==> (f:num->A->bool) (i:num) SUBSET
                      (f:num->A->bool) ((SUC:num->num) (j':num)) [35]
                  proof
                    assume (i:num) <= (SUC:num->num) (j':num) [36];
                    (SUC:num->num) (n:num) =
                    (SUC:num->num) (j':num) - (i:num)
                    ==> (n:num) = (j':num) - (i:num) [37]
                      by MIZ3_HOL_CONTEXT ["Z-3"; "Z-0"; "Z-1"; "Z-4"] (ARITH_TAC),30,32,34,36;
                    (SUC:num->num) (n:num) = (j:num) - (i:num)
                    ==> (n:num) = (j':num) - (i:num) [38]
                      by MIZ3_HOL_BRANCHES ["Z-3"; "Z-0"; "Z-1"; "Z-4"] 1 (ASM_REWRITE_TAC []),30,32,34,36,37;
                    (n:num) = (j':num) - (i:num) [39]
                      by MIZ3_HOL_BRANCHES ["Z-2"; "Z-3"; "Z-0"; "Z-1"; "Z-4"] 1 (UND 2),20,30,32,34,36,38;
                    (n:num) = (j':num) - (i:num)
                    ==> (f:num->A->bool) (i:num) SUBSET
                        (f:num->A->bool) ((SUC:num->num) (j':num)) [40]
                    proof
                      assume (n:num) = (j':num) - (i:num) [41];
                      0 < (j:num) - (i:num) ==> (i:num) <= (j':num) [42]
                      proof
                        assume 0 < (j:num) - (i:num) [43];
                        0 < (SUC:num->num) (j':num) - (i:num)
                        ==> (i:num) <= (j':num) [44]
                          by MIZ3_HOL_CONTEXT ["Z-3"; "Z-0"; "Z-1"; "Z-4"; "Z-5"] (ARITH_TAC),30,32,34,36,41;
                        0 < (j:num) - (i:num) ==> (i:num) <= (j':num) [45]
                          by MIZ3_HOL_BRANCHES ["Z-3"; "Z-0"; "Z-1"; "Z-4"; "Z-5"] 1 (ASM_REWRITE_TAC []),30,32,34,36,41,44;
                        (i:num) <= (j':num) [46]
                          by MIZ3_HOL_BRANCHES ["Z-3"; "Z-0"; "Z-1"; "Z-4"; "Z-5"; "Z-2"] 1 (UND 2),30,32,34,36,41,43,45;
                      qed
                        by MIZ3_HOL_BRANCHES ["Z-3"; "Z-0"; "Z-1"; "Z-4"; "Z-5"; ""] 1 (LABEL_ALL_TAC),30,32,34,36,41,43,46;
                      (i:num) <= (j':num) [47]
                        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-3"; "Z-0"; "Z-1"; "Z-4"; "Z-5"] 1 (USE 2
  (MATCH_MP (ARITH_RULE (parse_term "(SUC n = j -| i) ==> (0 < j -| i)")))),20,30,32,34,36,41,42;
                      (i:num) <= (j':num)
                      ==> ((i:num) <= (j':num)
                           ==> (f:num->A->bool) (i:num) SUBSET
                               (f:num->A->bool) (j':num))
                      ==> (f:num->A->bool) (i:num) SUBSET
                          (f:num->A->bool) ((SUC:num->num) (j':num)) [48]
                      proof
                        assume (i:num) <= (j':num) [49];
                        assume (i:num) <= (j':num)
                               ==> (f:num->A->bool) (i:num) SUBSET
                                   (f:num->A->bool) (j':num) [50];
                        (f:num->A->bool) (i:num) SUBSET
                        (f:num->A->bool) (j':num)
                        ==> (f:num->A->bool) (i:num) SUBSET
                            (f:num->A->bool) ((SUC:num->num) (j':num)) [51]
                        proof
                          assume (f:num->A->bool) (i:num) SUBSET
                                 (f:num->A->bool) (j':num) [52];
                          (f:num->A->bool) (i:num) SUBSET
                          (f:num->A->bool) ((SUC:num->num) (j':num)) [53]
                            by MIZ3_HOL_CONTEXT ["Z-2"; "Z-3"; "Z-0"; "Z-4"; "Z-5"; "Z-1"; "Z-6"] (ASM_MESON_TAC [SUBSET_TRANS]),20,30,32,36,41,49,52;
                        qed
                          by MIZ3_HOL_BRANCHES ["Z-2"; "Z-3"; "Z-0"; "Z-4"; "Z-5"; "Z-1"; ""] 1 (LABEL_ALL_TAC),20,30,32,36,41,49,52,53;
                      qed
                        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-3"; "Z-0"; "Z-4"; "Z-5"; "Z-6"; "Z-1"] 1 (REWR 6),20,30,32,36,41,50,49,51;
                      ((i:num) <= (j':num)
                       ==> (f:num->A->bool) (i:num) SUBSET
                           (f:num->A->bool) (j':num))
                      ==> (i:num) <= (j':num)
                      ==> (f:num->A->bool) (i:num) SUBSET
                          (f:num->A->bool) ((SUC:num->num) (j':num)) [54]
                        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-3"; "Z-0"; "Z-4"; "Z-5"] 1 (DISCH_ALL_TAC),20,30,32,36,41,48;
                      ((n:num) = (j':num) - (i:num)
                       ==> (i:num) <= (j':num)
                       ==> (f:num->A->bool) (i:num) SUBSET
                           (f:num->A->bool) (j':num))
                      ==> (i:num) <= (j':num)
                      ==> (f:num->A->bool) (i:num) SUBSET
                          (f:num->A->bool) ((SUC:num->num) (j':num)) [55]
                        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-3"; "Z-0"; "Z-4"; "Z-5"] 1 (ASM_REWRITE_TAC []),20,30,32,36,41,54;
                      (i:num) <= (j':num)
                      ==> (f:num->A->bool) (i:num) SUBSET
                          (f:num->A->bool) ((SUC:num->num) (j':num)) [56]
                        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-3"; "Z-0"; "Z-1"; "Z-4"; "Z-5"] 1 (UND 1),20,30,32,34,36,41,55;
                      (f:num->A->bool) (i:num) SUBSET
                      (f:num->A->bool) ((SUC:num->num) (j':num)) [57]
                        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-3"; "Z-0"; "Z-1"; "Z-4"; "Z-5"] 2 (SUBGOAL_TAC (parse_term "(i<=| j')")),20,30,32,34,36,41,47,56;
                    qed
                      by MIZ3_HOL_BRANCHES ["Z-2"; "Z-3"; "Z-0"; "Z-1"; "Z-4"; ""] 1 (LABEL_ALL_TAC),20,30,32,34,36,41,57;
                    (f:num->A->bool) (i:num) SUBSET
                    (f:num->A->bool) ((SUC:num->num) (j':num)) [58]
                      by MIZ3_HOL_BRANCHES ["Z-2"; "Z-3"; "Z-0"; "Z-1"; "Z-4"] 2 (SUBGOAL_TAC (parse_term "(n = j'-|i)")),20,30,32,34,36,39,40;
                  qed
                    by MIZ3_HOL_BRANCHES ["Z-2"; "Z-3"; "Z-0"; "Z-1"; ""] 1 (LABEL_ALL_TAC),20,30,32,34,36,58;
                qed
                  by MIZ3_HOL_BRANCHES ["Z-2"; "Z-3"; "Z-0"; ""] 1 (LABEL_ALL_TAC),20,30,32,34,35;
                (i:num) <= (SUC:num->num) (j':num)
                ==> (f:num->A->bool) (i:num) SUBSET
                    (f:num->A->bool) ((SUC:num->num) (j':num)) [59]
                  by MIZ3_HOL_BRANCHES ["Z-1"; "Z-2"; "Z-3"; "Z-0"] 1 (USE 1 (SPECL [parse_term "j':num"; parse_term "i:num"])),17,20,30,32,33;
              qed
                by MIZ3_HOL_BRANCHES ["Z-1"; "Z-2"; "Z-3"; ""] 1 (LABEL_ALL_TAC),17,20,30,32,59;
              (i:num) <= (SUC:num->num) (j':num)
              ==> (f:num->A->bool) (i:num) SUBSET
                  (f:num->A->bool) ((SUC:num->num) (j':num)) [60]
                by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"; "Z-3"] 1 (USE 0 (SPEC (parse_term "j':num"))),3,17,20,30,31;
              (i:num) <= (j:num)
              ==> (f:num->A->bool) (i:num) SUBSET
                  (f:num->A->bool) (j:num) [61]
                by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"; "Z-3"] 1 (ASM_REWRITE_TAC []),3,17,20,30,60;
            qed
              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"; ""] 1 (LABEL_ALL_TAC),3,17,20,30,61;
            (?(j':num). (j:num) = (SUC:num->num) (j':num))
            ==> (i:num) <= (j:num)
            ==> (f:num->A->bool) (i:num) SUBSET
                (f:num->A->bool) (j:num) [62]
              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"] 1 (DISCH_THEN CHOOSE_TAC),3,17,20,29;
            (i:num) <= (j:num)
            ==> (f:num->A->bool) (i:num) SUBSET
                (f:num->A->bool) (j:num) [63]
              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"] 2 (SUBGOAL_TAC (parse_term "?j'. j = SUC j'")),3,17,20,28,62;
          qed
            by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; ""] 1 (LABEL_ALL_TAC),3,17,20,63;
        qed by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (DISCH_TAC),3,17,19;
        !(j:num) (i:num).
            (SUC:num->num) (n:num) = (j:num) - (i:num)
            ==> (i:num) <= (j:num)
            ==> (f:num->A->bool) (i:num) SUBSET
                (f:num->A->bool) (j:num) [64]
          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (REP_GEN_TAC),3,17,18;
      qed by MIZ3_HOL_BRANCHES ["Z-0"; ""] 1 (LABEL_ALL_TAC),3,17,64;
      !(n:num) (j:num) (i:num).
          (n:num) = (j:num) - (i:num)
          ==> (i:num) <= (j:num)
          ==> (f:num->A->bool) (i:num) SUBSET (f:num->A->bool) (j:num) [65]
        by MIZ3_HOL_BRANCHES ["Z-0"] 2 (INDUCT_TAC),3,15,16;
      !(j:num) (i:num) (n:num).
          (n:num) = (j:num) - (i:num)
          ==> (i:num) <= (j:num)
          ==> (f:num->A->bool) (i:num) SUBSET (f:num->A->bool) (j:num) [66]
        by MIZ3_HOL_BRANCHES ["Z-0"] 1 (REP 2 (CONV_TAC (quant_left_CONV "n"))),3,65;
      !(i:num) (n:num).
          (n:num) = (j:num) - (i:num)
          ==> (i:num) <= (j:num)
          ==> (f:num->A->bool) (i:num) SUBSET (f:num->A->bool) (j:num) [67]
        by MIZ3_HOL_BRANCHES ["Z-0"] 1 (SPEC_TAC ((parse_term "j:num"), (parse_term "j:num"))),3,66;
      !(n:num).
          (n:num) = (j:num) - (i:num)
          ==> (i:num) <= (j:num)
          ==> (f:num->A->bool) (i:num) SUBSET (f:num->A->bool) (j:num) [68]
        by MIZ3_HOL_BRANCHES ["Z-0"] 1 (SPEC_TAC ((parse_term "i:num"), (parse_term "i:num"))),3,67;
      (?(n:num). (n:num) = (j:num) - (i:num))
      ==> (i:num) <= (j:num)
      ==> (f:num->A->bool) (i:num) SUBSET (f:num->A->bool) (j:num) [69]
        by MIZ3_HOL_BRANCHES ["Z-0"] 1 (CONV_TAC (quant_left_CONV "n")),3,68;
    qed
      by MIZ3_HOL_BRANCHES ["Z-0"] 1 (MP_TAC (prove ((parse_term "?n. n = j -| i"), (MESON_TAC [])))),3,69;
  qed by MIZ3_HOL_BRANCHES [""] 1 (LABEL_ALL_TAC),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),2;
|miz}))]);;
  (* }}} *)

let SUBSET_SUC2 = prove_by_refinement(
  `!(f:num->A->bool). (!i. f (SUC i) SUBSET (f i)) ==> (! i j. ( i <=| j) ==> (f j SUBSET f i))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:1055:4:SUBSET_SUC2:0", {miz|!(f :num->A->bool).
    (!i. (f :num->A->bool) (SUC i) SUBSET (f :num->A->bool) i)
    ==> (!i j.
             i <= j ==> (f :num->A->bool) j SUBSET (f :num->A->bool) i) [1]
proof
  let f be num->A->bool;
  (!i. f (SUC i) SUBSET f i) ==> (!i j. i <= j ==> f j SUBSET f i) [2]
  proof
    assume !i. f (SUC i) SUBSET f i [3];
    !j i. i <= j ==> f j SUBSET f i [4]
    proof
      let j i be num;
      !j i. 0 = j - i ==> i <= j ==> f j SUBSET f i [5]
      proof
        let j i be num;
        i <= j ==> 0 = j - i ==> f j SUBSET f i [6]
        proof
          assume i <= j [7];
          assume 0 = j - i [8];
          i <= j /\ 0 = j - i ==> f j SUBSET f i [9]
          proof
            assume i <= j /\ 0 = j - i [10];
            i = j ==> f j SUBSET f i [11]
            proof
              assume i = j [12];
              f j SUBSET f i [13]
                by MIZ3_HOL_CONTEXT ["Z-0"; "Z-1"] (ASM_REWRITE_TAC [SUBSET]),3,12;
            qed
              by MIZ3_HOL_BRANCHES ["Z-0"; ""] 1 (LABEL_ALL_TAC),3,12,13;
            f j SUBSET f i [14]
              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (USE 1 (CONV_RULE REDUCE_CONV)),3,10,11;
          qed by MIZ3_HOL_BRANCHES ["Z-0"; ""] 1 (LABEL_ALL_TAC),3,10,14;
        qed
          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-1"] 1 (JOIN 1 2),3,8,7,9;
      qed by MIZ3_HOL_BRANCHES ["Z-0"] 1 (DISCH_ALL_TAC),3,6;
      !n.
          (!j i. n = j - i ==> i <= j ==> f j SUBSET f i)
          ==> (!j i. SUC n = j - i ==> i <= j ==> f j SUBSET f i) [15]
      proof
        let n be num;
        assume !j i. n = j - i ==> i <= j ==> f j SUBSET f i [16];
        !j i. SUC n = j - i ==> i <= j ==> f j SUBSET f i [17]
        proof
          let j i be num;
          SUC n = j - i ==> i <= j ==> f j SUBSET f i [18]
          proof
            assume SUC n = j - i [19];
            j = 0 ==> (?j'. j = SUC j') [20]
            proof
              assume j = 0 [21];
              SUC n = 0 - i ==> (?j'. 0 = SUC j') [22]
                by MIZ3_HOL_CONTEXT ["Z-0"; "Z-1"; "Z-3"] (REDUCE_TAC),3,16,21;
              SUC n = j - i ==> (?j'. j = SUC j') [23]
                by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-3"] 1 (ASM_REWRITE_TAC []),3,16,21,22;
              ?j'. j = SUC j' [24]
                by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"; "Z-3"] 1 (UND 2),3,16,19,21,23;
            qed
              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"; ""] 1 (LABEL_ALL_TAC),3,16,19,21,24;
            (?n. j = SUC n) ==> (?j'. j = SUC j') [25]
            proof
              assume ?n. j = SUC n [26];
            qed by ACCEPT_TAC,26;
            ?j'. j = SUC j' [27]
              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"] 2 (DISJ_CASES_TAC (SPEC (parse_term "j:num") num_CASES)),3,16,19,20,25;
            !j'. j = SUC j' ==> i <= j ==> f j SUBSET f i [28]
            proof
              let j' be num;
              assume j = SUC j' [29];
              f (SUC j') SUBSET f j'
              ==> i <= SUC j'
              ==> f (SUC j') SUBSET f i [30]
              proof
                assume f (SUC j') SUBSET f j' [31];
                (n = j' - i ==> i <= j' ==> f j' SUBSET f i)
                ==> i <= SUC j'
                ==> f (SUC j') SUBSET f i [32]
                proof
                  assume n = j' - i ==> i <= j' ==> f j' SUBSET f i [33];
                  i <= SUC j' ==> f (SUC j') SUBSET f i [34]
                  proof
                    assume i <= SUC j' [35];
                    SUC n = SUC j' - i ==> n = j' - i [36]
                      by MIZ3_HOL_CONTEXT ["Z-3"; "Z-0"; "Z-1"; "Z-4"] (ARITH_TAC),29,31,33,35;
                    SUC n = j - i ==> n = j' - i [37]
                      by MIZ3_HOL_BRANCHES ["Z-3"; "Z-0"; "Z-1"; "Z-4"] 1 (ASM_REWRITE_TAC []),29,31,33,35,36;
                    n = j' - i [38]
                      by MIZ3_HOL_BRANCHES ["Z-2"; "Z-3"; "Z-0"; "Z-1"; "Z-4"] 1 (UND 2),19,29,31,33,35,37;
                    n = j' - i ==> f (SUC j') SUBSET f i [39]
                    proof
                      assume n = j' - i [40];
                      0 < j - i ==> i <= j' [41]
                      proof
                        assume 0 < j - i [42];
                        0 < SUC j' - i ==> i <= j' [43]
                          by MIZ3_HOL_CONTEXT ["Z-3"; "Z-0"; "Z-1"; "Z-4"; "Z-5"] (ARITH_TAC),29,31,33,35,40;
                        0 < j - i ==> i <= j' [44]
                          by MIZ3_HOL_BRANCHES ["Z-3"; "Z-0"; "Z-1"; "Z-4"; "Z-5"] 1 (ASM_REWRITE_TAC []),29,31,33,35,40,43;
                        i <= j' [45]
                          by MIZ3_HOL_BRANCHES ["Z-3"; "Z-0"; "Z-1"; "Z-4"; "Z-5"; "Z-2"] 1 (UND 2),29,31,33,35,40,42,44;
                      qed
                        by MIZ3_HOL_BRANCHES ["Z-3"; "Z-0"; "Z-1"; "Z-4"; "Z-5"; ""] 1 (LABEL_ALL_TAC),29,31,33,35,40,42,45;
                      i <= j' [46]
                        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-3"; "Z-0"; "Z-1"; "Z-4"; "Z-5"] 1 (USE 2
  (MATCH_MP (ARITH_RULE (parse_term "(SUC n = j -| i) ==> (0 < j -| i)")))),19,29,31,33,35,40,41;
                      i <= j'
                      ==> (i <= j' ==> f j' SUBSET f i)
                      ==> f (SUC j') SUBSET f i [47]
                      proof
                        assume i <= j' [48];
                        assume i <= j' ==> f j' SUBSET f i [49];
                        f j' SUBSET f i ==> f (SUC j') SUBSET f i [50]
                        proof
                          assume f j' SUBSET f i [51];
                          f (SUC j') SUBSET f i [52]
                            by MIZ3_HOL_CONTEXT ["Z-2"; "Z-3"; "Z-0"; "Z-4"; "Z-5"; "Z-1"; "Z-6"] (ASM_MESON_TAC [SUBSET_TRANS]),19,29,31,35,40,48,51;
                        qed
                          by MIZ3_HOL_BRANCHES ["Z-2"; "Z-3"; "Z-0"; "Z-4"; "Z-5"; "Z-1"; ""] 1 (LABEL_ALL_TAC),19,29,31,35,40,48,51,52;
                      qed
                        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-3"; "Z-0"; "Z-4"; "Z-5"; "Z-6"; "Z-1"] 1 (REWR 6),19,29,31,35,40,49,48,50;
                      (i <= j' ==> f j' SUBSET f i)
                      ==> i <= j'
                      ==> f (SUC j') SUBSET f i [53]
                        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-3"; "Z-0"; "Z-4"; "Z-5"] 1 (DISCH_ALL_TAC),19,29,31,35,40,47;
                      (n = j' - i ==> i <= j' ==> f j' SUBSET f i)
                      ==> i <= j'
                      ==> f (SUC j') SUBSET f i [54]
                        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-3"; "Z-0"; "Z-4"; "Z-5"] 1 (ASM_REWRITE_TAC []),19,29,31,35,40,53;
                      i <= j' ==> f (SUC j') SUBSET f i [55]
                        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-3"; "Z-0"; "Z-1"; "Z-4"; "Z-5"] 1 (UND 1),19,29,31,33,35,40,54;
                      f (SUC j') SUBSET f i [56]
                        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-3"; "Z-0"; "Z-1"; "Z-4"; "Z-5"] 2 (SUBGOAL_TAC (parse_term "(i<=| j')")),19,29,31,33,35,40,46,55;
                    qed
                      by MIZ3_HOL_BRANCHES ["Z-2"; "Z-3"; "Z-0"; "Z-1"; "Z-4"; ""] 1 (LABEL_ALL_TAC),19,29,31,33,35,40,56;
                    f (SUC j') SUBSET f i [57]
                      by MIZ3_HOL_BRANCHES ["Z-2"; "Z-3"; "Z-0"; "Z-1"; "Z-4"] 2 (SUBGOAL_TAC (parse_term "(n = j'-|i)")),19,29,31,33,35,38,39;
                  qed
                    by MIZ3_HOL_BRANCHES ["Z-2"; "Z-3"; "Z-0"; "Z-1"; ""] 1 (LABEL_ALL_TAC),19,29,31,33,35,57;
                qed
                  by MIZ3_HOL_BRANCHES ["Z-2"; "Z-3"; "Z-0"; ""] 1 (LABEL_ALL_TAC),19,29,31,33,34;
                i <= SUC j' ==> f (SUC j') SUBSET f i [58]
                  by MIZ3_HOL_BRANCHES ["Z-1"; "Z-2"; "Z-3"; "Z-0"] 1 (USE 1 (SPECL [parse_term "j':num"; parse_term "i:num"])),16,19,29,31,32;
              qed
                by MIZ3_HOL_BRANCHES ["Z-1"; "Z-2"; "Z-3"; ""] 1 (LABEL_ALL_TAC),16,19,29,31,58;
              i <= SUC j' ==> f (SUC j') SUBSET f i [59]
                by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"; "Z-3"] 1 (USE 0 (SPEC (parse_term "j':num"))),3,16,19,29,30;
              i <= j ==> f j SUBSET f i [60]
                by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"; "Z-3"] 1 (ASM_REWRITE_TAC []),3,16,19,29,59;
            qed
              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"; ""] 1 (LABEL_ALL_TAC),3,16,19,29,60;
            (?j'. j = SUC j') ==> i <= j ==> f j SUBSET f i [61]
              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"] 1 (DISCH_THEN CHOOSE_TAC),3,16,19,28;
            i <= j ==> f j SUBSET f i [62]
              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"] 2 (SUBGOAL_TAC (parse_term "?j'. j = SUC j'")),3,16,19,27,61;
          qed
            by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; ""] 1 (LABEL_ALL_TAC),3,16,19,62;
        qed by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (DISCH_TAC),3,16,18;
      qed by MIZ3_HOL_BRANCHES ["Z-0"; ""] 1 (LABEL_ALL_TAC),3,16,17;
      !n j i. n = j - i ==> i <= j ==> f j SUBSET f i [63]
        by MIZ3_HOL_BRANCHES ["Z-0"] 2 (INDUCT_TAC),3,5,15;
      !j i n. n = j - i ==> i <= j ==> f j SUBSET f i [64]
        by MIZ3_HOL_BRANCHES ["Z-0"] 1 (REP 2 (CONV_TAC (quant_left_CONV "n"))),3,63;
      !i n. n = j - i ==> i <= j ==> f j SUBSET f i [65]
        by MIZ3_HOL_BRANCHES ["Z-0"] 1 (SPEC_TAC ((parse_term "j:num"), (parse_term "j:num"))),3,64;
      !n. n = j - i ==> i <= j ==> f j SUBSET f i [66]
        by MIZ3_HOL_BRANCHES ["Z-0"] 1 (SPEC_TAC ((parse_term "i:num"), (parse_term "i:num"))),3,65;
      (?n. n = j - i) ==> i <= j ==> f j SUBSET f i [67]
        by MIZ3_HOL_BRANCHES ["Z-0"] 1 (CONV_TAC (quant_left_CONV "n")),3,66;
    qed
      by MIZ3_HOL_BRANCHES ["Z-0"] 1 (MP_TAC (prove ((parse_term "?n. n = j -| i"), (MESON_TAC [])))),3,67;
    !i j. i <= j ==> f j SUBSET f i [68]
      by MIZ3_HOL_BRANCHES ["Z-0"] 1 (REP_GEN_TAC),3,4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (LABEL_ALL_TAC),3,68;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),2;
|miz}))]);;
  (* }}} *)

let INFINITE_PIGEONHOLE = prove_by_refinement(
  `!I (f:A->B) B C. (~(FINITE {i | (I i) /\ (C (f i))})) /\ (FINITE B) /\
    (C SUBSET (UNIONS B)) ==>
    (?b. (B b) /\ ~(FINITE {i | (I i) /\ (C INTER b) (f i) }))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:1104:4:INFINITE_PIGEONHOLE:0", {miz|!I (f :A->B) B C.
    ~FINITE {i | I i /\ C ((f :A->B) i)} /\
    FINITE B /\
    C SUBSET UNIONS B
    ==> (?b. B b /\ ~FINITE {i | I i /\ (C INTER b) ((f :A->B) i)}) [1]
proof
  !B (I' :A->bool) (C :B->bool) f.
      ~FINITE {i | (I' :A->bool) i /\ (C :B->bool) (f i)}
      ==> FINITE B
      ==> (C :B->bool) SUBSET UNIONS B
      ==> (?b.
               B b /\
               ~FINITE
                {i | (I' :A->bool) i /\ ((C :B->bool) INTER b) (f i)}) [2]
  proof
    let B be (B->bool)->bool;
    let I' be A->bool;
    let C be B->bool;
    let f be A->B;
    assume ~FINITE {i | I' i /\ C (f i)} [3];
    assume FINITE B [4];
    assume C SUBSET UNIONS B [5];
    ~(?b. B b /\ ~FINITE {i | I' i /\ (C INTER b) (f i)}) ==> F [6]
    proof
      assume ~(?b. B b /\ ~FINITE {i | I' i /\ (C INTER b) (f i)}) [7];
      (!b. ~(B b /\ ~FINITE {i | I' i /\ (C INTER b) (f i)})) ==> F [8]
      proof
        assume !b. ~(B b /\ ~FINITE {i | I' i /\ (C INTER b) (f i)}) [9];
        !x.
            {i | I' i /\ C (f i)} x =
            {x | ?u.
                     (?x.
                          u = {i | I' i /\ (C INTER x) (f i)} /\ x IN B) /\
                     x IN u}
            x [10]
        proof
          let x be A;
          !j.
              x = j
              ==> (I' j /\ C (f j)) =
                  (?u.
                       (?x.
                            u = {i | I' i /\ (C INTER x) (f i)} /\
                            x IN B) /\
                       j IN u) [11]
          proof
            let j be A;
            assume x = j [12];
            I' j
            ==> C (f j)
            ==> (?u.
                     (?x.
                          u = {i | I' i /\ (C INTER x) (f i)} /\ x IN B) /\
                     j IN u) [13]
            proof
              assume I' j [14];
              assume C (f j) [15];
              (!x. x IN C ==> x IN {x | ?u. u IN B /\ x IN u})
              ==> (?u.
                       (?x.
                            u = {i | I' i /\ (C INTER x) (f i)} /\
                            x IN B) /\
                       j IN u) [16]
              proof
                assume !x. x IN C ==> x IN {x | ?u. u IN B /\ x IN u} [17];
                (!x. x IN C ==> (?u. u IN B /\ x IN u))
                ==> (?u.
                         (?x.
                              u = {i | I' i /\ (C INTER x) (f i)} /\
                              x IN B) /\
                         j IN u) [18]
                proof
                  assume !x. x IN C ==> (?u. u IN B /\ x IN u) [19];
                  (f j IN C ==> (?u. u IN B /\ f j IN u))
                  ==> (?u.
                           (?x.
                                u = {i | I' i /\ (C INTER x) (f i)} /\
                                x IN B) /\
                           j IN u) [20]
                  proof
                    assume f j IN C ==> (?u. u IN B /\ f j IN u) [21];
                    (C (f j) ==> (?u. B u /\ u (f j)))
                    ==> (?u.
                             (?x.
                                  u = {i | I' i /\ (C INTER x) (f i)} /\
                                  x IN B) /\
                             j IN u) [22]
                    proof
                      assume C (f j) ==> (?u. B u /\ u (f j)) [23];
                      (?u. B u /\ u (f j))
                      ==> (?u.
                               (?x.
                                    u = {i | I' i /\ (C INTER x) (f i)} /\
                                    x IN B) /\
                               j IN u) [24]
                      proof
                        assume ?u. B u /\ u (f j) [25];
                        !u.
                            B u /\ u (f j)
                            ==> (?u.
                                     (?x.
                                          u =
                                          {i | I' i /\
                                               (C INTER x) (f i)} /\
                                          x IN B) /\
                                     j IN u) [26]
                        proof
                          let u be B->bool;
                          assume B u /\ u (f j) [27];
                          B u /\ I' j /\ C (f j) /\ u (f j) [28]
                            by MIZ3_HOL_CONTEXT ["Z-1"; "Z-3"; "Z-0"; "Z-5"; "Z-4"; "Z-2"] (ASM_REWRITE_TAC []),4,9,12,15,14,27;
                          u IN B /\ I' j /\ f j IN C /\ f j IN u [29]
                            by MIZ3_HOL_BRANCHES ["Z-1"; "Z-3"; "Z-0"; "Z-5"; "Z-4"; "Z-2"] 1 (REWRITE_TAC [IN]),4,9,12,15,14,27,28;
                          u IN B /\
                          j IN {i' | I' i' /\ (C INTER u) (f i')} [30]
                            by MIZ3_HOL_BRANCHES ["Z-1"; "Z-3"; "Z-0"; "Z-5"; "Z-4"; "Z-2"] 1 (REWRITE_TAC [IN_ELIM_THM'; INTER]),4,9,12,15,14,27,29;
                          ({i' | I' i' /\ (C INTER u) (f i')} =
                           {i | I' i /\ (C INTER u) (f i)} /\
                           u IN B) /\
                          j IN {i' | I' i' /\ (C INTER u) (f i')} [31]
                            by MIZ3_HOL_BRANCHES ["Z-1"; "Z-3"; "Z-0"; "Z-5"; "Z-4"; "Z-2"] 1 (ASM_REWRITE_TAC []),4,9,12,15,14,27,30;
                          ?u'.
                              (u' = {i | I' i /\ (C INTER u) (f i)} /\
                               u IN B) /\
                              j IN u' [32]
                            by MIZ3_HOL_BRANCHES ["Z-1"; "Z-3"; "Z-0"; "Z-5"; "Z-4"; "Z-2"] 1 (EXISTS_TAC (parse_term "{i' | I' i' /\\ (C INTER u) ((f:A->B) i')}")),4,9,12,15,14,27,31;
                          ?u'.
                              (u' = {i | I' i /\ (C INTER u) (f i)} /\
                               u IN B) /\
                              j IN u' [33]
                            by MIZ3_HOL_BRANCHES ["Z-1"; "Z-3"; "Z-0"; "Z-5"; "Z-4"; "Z-2"] 1 (NAME_CONFLICT_TAC),4,9,12,15,14,27,32;
                          ?x u.
                              (u = {i | I' i /\ (C INTER x) (f i)} /\
                               x IN B) /\
                              j IN u [34]
                            by MIZ3_HOL_BRANCHES ["Z-1"; "Z-3"; "Z-0"; "Z-5"; "Z-4"; "Z-2"] 1 (EXISTS_TAC (parse_term "u:B->bool")),4,9,12,15,14,27,33;
                          ?u x.
                              (u = {i | I' i /\ (C INTER x) (f i)} /\
                               x IN B) /\
                              j IN u [35]
                            by MIZ3_HOL_BRANCHES ["Z-1"; "Z-3"; "Z-0"; "Z-5"; "Z-4"; "Z-2"] 1 (CONV_TAC (quant_left_CONV "x")),4,9,12,15,14,27,34;
                          ?u.
                              (?x.
                                   u = {i | I' i /\ (C INTER x) (f i)} /\
                                   x IN B) /\
                              j IN u [36]
                            by MIZ3_HOL_BRANCHES ["Z-1"; "Z-3"; "Z-0"; "Z-5"; "Z-4"; "Z-2"] 1 (CONV_TAC (quant_left_CONV "x")),4,9,12,15,14,27,35;
                        qed
                          by MIZ3_HOL_BRANCHES ["Z-1"; "Z-3"; "Z-0"; "Z-5"; "Z-4"; ""] 1 (LABEL_ALL_TAC),4,9,12,15,14,27,36;
                        ?u.
                            (?x.
                                 u = {i | I' i /\ (C INTER x) (f i)} /\
                                 x IN B) /\
                            j IN u [37]
                          by MIZ3_HOL_BRANCHES ["Z-1"; "Z-3"; "Z-0"; "Z-5"; "Z-4"; "Z-2"] 1 (CHO 2),4,9,12,15,14,25,26;
                      qed
                        by MIZ3_HOL_BRANCHES ["Z-1"; "Z-3"; "Z-0"; "Z-5"; "Z-4"; ""] 1 (LABEL_ALL_TAC),4,9,12,15,14,25,37;
                      ?u.
                          (?x.
                               u = {i | I' i /\ (C INTER x) (f i)} /\
                               x IN B) /\
                          j IN u [38]
                        by MIZ3_HOL_BRANCHES ["Z-1"; "Z-3"; "Z-0"; "Z-5"; "Z-4"; "Z-2"] 1 (REWR 2),4,9,12,15,14,23,24;
                    qed
                      by MIZ3_HOL_BRANCHES ["Z-1"; "Z-3"; "Z-0"; "Z-5"; "Z-4"; ""] 1 (LABEL_ALL_TAC),4,9,12,15,14,23,38;
                    ?u.
                        (?x.
                             u = {i | I' i /\ (C INTER x) (f i)} /\
                             x IN B) /\
                        j IN u [39]
                      by MIZ3_HOL_BRANCHES ["Z-1"; "Z-3"; "Z-0"; "Z-5"; "Z-4"; "Z-2"] 1 (USE 2 (REWRITE_RULE [IN])),4,9,12,15,14,21,22;
                  qed
                    by MIZ3_HOL_BRANCHES ["Z-1"; "Z-3"; "Z-0"; "Z-5"; "Z-4"; ""] 1 (LABEL_ALL_TAC),4,9,12,15,14,21,39;
                  ?u.
                      (?x.
                           u = {i | I' i /\ (C INTER x) (f i)} /\
                           x IN B) /\
                      j IN u [40]
                    by MIZ3_HOL_BRANCHES ["Z-1"; "Z-3"; "Z-0"; "Z-5"; "Z-4"; "Z-2"] 1 (USE 2 (SPEC (parse_term "(f:A->B) j"))),4,9,12,15,14,19,20;
                qed
                  by MIZ3_HOL_BRANCHES ["Z-1"; "Z-3"; "Z-0"; "Z-5"; "Z-4"; ""] 1 (LABEL_ALL_TAC),4,9,12,15,14,19,40;
                ?u.
                    (?x. u = {i | I' i /\ (C INTER x) (f i)} /\ x IN B) /\
                    j IN u [41]
                  by MIZ3_HOL_BRANCHES ["Z-1"; "Z-3"; "Z-0"; "Z-5"; "Z-4"; "Z-2"] 1 (USE 2 (REWRITE_RULE [IN_ELIM_THM'])),4,9,12,15,14,17,18;
              qed
                by MIZ3_HOL_BRANCHES ["Z-1"; "Z-3"; "Z-0"; "Z-5"; "Z-4"; ""] 1 (LABEL_ALL_TAC),4,9,12,15,14,17,41;
            qed
              by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-3"; "Z-0"; "Z-5"; "Z-4"] 1 (USE 2 (REWRITE_RULE [SUBSET; UNIONS])),5,4,9,12,15,14,16;
            I' j /\ C (f j)
            ==> (?u.
                     (?x.
                          u = {i | I' i /\ (C INTER x) (f i)} /\ x IN B) /\
                     j IN u) [42]
              by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-3"; "Z-0"] 1 (DISCH_ALL_TAC),5,4,9,12,13;
            (?u.
                 (?x. u = {i | I' i /\ (C INTER x) (f i)} /\ x IN B) /\
                 j IN u)
            ==> I' j /\ C (f j) [43]
            proof
              assume ?u.
                         (?x.
                              u = {i | I' i /\ (C INTER x) (f i)} /\
                              x IN B) /\
                         j IN u [44];
              !u.
                  (?x. u = {i | I' i /\ (C INTER x) (f i)} /\ x IN B) /\
                  j IN u
                  ==> I' j /\ C (f j) [45]
              proof
                let u be A->bool;
                assume (?x.
                            u = {i | I' i /\ (C INTER x) (f i)} /\
                            x IN B) /\
                       j IN u [46];
                j IN u
                ==> (?x. u = {i | I' i /\ (C INTER x) (f i)} /\ x IN B)
                ==> I' j /\ C (f j) [47]
                proof
                  assume j IN u [48];
                  assume ?x.
                             u = {i | I' i /\ (C INTER x) (f i)} /\
                             x IN B [49];
                  !x'.
                      u = {i | I' i /\ (C INTER x') (f i)} /\ x' IN B
                      ==> I' j /\ C (f j) [50]
                  proof
                    let x' be B->bool;
                    assume u = {i | I' i /\ (C INTER x') (f i)} /\
                           x' IN B [51];
                    j IN {i | I' i /\ (C INTER x') (f i)}
                    ==> I' j /\ C (f j) [52]
                    proof
                      assume j IN {i | I' i /\ (C INTER x') (f i)} [53];
                      I' j /\ f j IN C /\ f j IN x' ==> I' j /\ C (f j) [54]
                      proof
                        assume I' j /\ f j IN C /\ f j IN x' [55];
                        I' j /\ C (f j) /\ x' (f j) ==> I' j /\ C (f j) [56]
                        proof
                          assume I' j /\ C (f j) /\ x' (f j) [57];
                          I' j /\ C (f j) [58]
                            by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-3"; "Z-0"; "Z-5"; "Z-4"] (ASM_REWRITE_TAC []),5,4,9,12,51,57;
                        qed
                          by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-3"; "Z-0"; "Z-5"; ""] 1 (LABEL_ALL_TAC),5,4,9,12,51,57,58;
                        I' j /\ C (f j) [59]
                          by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-3"; "Z-0"; "Z-5"; "Z-4"] 1 (USE 4 (REWRITE_RULE [IN])),5,4,9,12,51,55,56;
                      qed
                        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-3"; "Z-0"; "Z-5"; ""] 1 (LABEL_ALL_TAC),5,4,9,12,51,55,59;
                      I' j /\ C (f j) [60]
                        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-3"; "Z-0"; "Z-5"; "Z-4"] 1 (USE 4 (REWRITE_RULE [IN_ELIM_THM'; INTER])),5,4,9,12,51,53,54;
                    qed
                      by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-3"; "Z-0"; "Z-5"; ""] 1 (LABEL_ALL_TAC),5,4,9,12,51,53,60;
                    I' j /\ C (f j) [61]
                      by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-3"; "Z-0"; "Z-4"; "Z-5"] 1 (REWR 4),5,4,9,12,48,51,52;
                  qed
                    by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-3"; "Z-0"; "Z-4"; ""] 1 (LABEL_ALL_TAC),5,4,9,12,48,51,61;
                  I' j /\ C (f j) [62]
                    by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-3"; "Z-0"; "Z-5"; "Z-4"] 1 (CHO 5),5,4,9,12,49,48,50;
                qed
                  by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-3"; "Z-0"; ""; ""] 1 (LABEL_ALL_TAC),5,4,9,12,49,48,62;
                I' j /\ C (f j) [63]
                  by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-3"; "Z-0"; "Z-4"] 1 (AND 4),5,4,9,12,46,47;
              qed
                by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-3"; "Z-0"; ""] 1 (LABEL_ALL_TAC),5,4,9,12,46,63;
              I' j /\ C (f j) [64]
                by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-3"; "Z-0"; "Z-4"] 1 (CHO 4),5,4,9,12,44,45;
            qed
              by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-3"; "Z-0"; ""] 1 (LABEL_ALL_TAC),5,4,9,12,44,64;
            (I' j /\ C (f j)) =
            (?u.
                 (?x. u = {i | I' i /\ (C INTER x) (f i)} /\ x IN B) /\
                 j IN u) [65]
              by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-3"; "Z-0"] 2 (EQ_TAC),5,4,9,12,42,43;
          qed
            by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-3"; ""] 1 (LABEL_ALL_TAC),5,4,9,12,65;
          (I' x /\ C (f x)) =
          (?u.
               (?x. u = {i | I' i /\ (C INTER x) (f i)} /\ x IN B) /\
               x IN u) [66]
            by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-3"] 1 (ABBREV_TAC (parse_term "j = (x:A)")),5,4,9,11;
        qed
          by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-3"] 1 (REWRITE_TAC [IN_ELIM_THM']),5,4,9,66;
        {i | I' i /\ C (f i)} =
        {x | ?u.
                 (?x. u = {i | I' i /\ (C INTER x) (f i)} /\ x IN B) /\
                 x IN u} [67]
          by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-3"] 1 (MATCH_MP_TAC EQ_EXT),5,4,9,10;
        {i | I' i /\ C (f i)} =
        UNIONS (IMAGE (\b. {i | I' i /\ (C INTER b) (f i)}) B) [68]
          by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-3"] 1 (REWRITE_TAC [UNIONS; IN_IMAGE]),5,4,9,67;
        {i | I' i /\ C (f i)} =
        UNIONS (IMAGE (\b. {i | I' i /\ (C INTER b) (f i)}) B)
        ==> FINITE {i | I' i /\ C (f i)} [69]
        proof
          assume {i | I' i /\ C (f i)} =
                 UNIONS (IMAGE (\b. {i | I' i /\ (C INTER b) (f i)}) B) [70];
          FINITE (IMAGE (\b. {i | I' i /\ (C INTER b) (f i)}) B) [71]
            by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-3"; "Z-0"] 1 (MATCH_MP_TAC FINITE_IMAGE),5,4,9,70,4;
          FINITE (IMAGE (\b. {i | I' i /\ (C INTER b) (f i)}) B)
          ==> (!t.
                   t IN IMAGE (\b. {i | I' i /\ (C INTER b) (f i)}) B
                   ==> FINITE t) [72]
          proof
            assume FINITE
                   (IMAGE (\b. {i | I' i /\ (C INTER b) (f i)}) B) [73];
            !t.
                t IN IMAGE (\b. {i | I' i /\ (C INTER b) (f i)}) B
                ==> FINITE t [74]
            proof
              let t be A->bool;
              !b.
                  t = {i | I' i /\ (C INTER b) (f i)} /\ b IN B
                  ==> FINITE t [75]
              proof
                let b be B->bool;
                assume t = {i | I' i /\ (C INTER b) (f i)} /\ b IN B [76];
                ~(B b /\ ~FINITE {i | I' i /\ (C INTER b) (f i)})
                ==> FINITE {i | I' i /\ (C INTER b) (f i)} [77]
                proof
                  assume ~(B b /\
                           ~FINITE {i | I' i /\ (C INTER b) (f i)}) [78];
                  b IN B
                  ==> t = {i | I' i /\ (C INTER b) (f i)}
                  ==> ~(B b /\ ~FINITE {i | I' i /\ (C INTER b) (f i)})
                  ==> FINITE {i | I' i /\ (C INTER b) (f i)} [79]
                  proof
                    assume b IN B [80];
                    assume t = {i | I' i /\ (C INTER b) (f i)} [81];
                    !r.
                        {i | I' i /\ (C INTER b) (f i)} = r
                        ==> t = r
                        ==> b IN B
                        ==> ~(B b /\ ~FINITE r)
                        ==> FINITE r [82]
                    proof
                      let r be A->bool;
                      assume {i | I' i /\ (C INTER b) (f i)} = r [83];
                      assume t = r [84];
                      b IN B ==> ~(B b /\ ~FINITE r) ==> FINITE r [85]
                        by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-5"; "Z-3"] (MESON_TAC [IN]),5,4,70,73,84,83;
                    qed
                      by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-5"; ""] 1 (LABEL_ALL_TAC),5,4,70,73,84,83,85;
                    b IN B
                    ==> ~(B b /\
                          ~FINITE {i | I' i /\ (C INTER b) (f i)})
                    ==> FINITE {i | I' i /\ (C INTER b) (f i)} [86]
                      by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-5"] 1 (ABBREV_TAC (parse_term "r = {i | I' i /\\ (C INTER b) ((f:A->B) i)}")),5,4,70,73,81,82;
                    ~(B b /\ ~FINITE {i | I' i /\ (C INTER b) (f i)})
                    ==> FINITE {i | I' i /\ (C INTER b) (f i)} [87]
                      by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-5"; "Z-3"] 1 (UND 3),5,4,70,73,81,80,86;
                  qed
                    by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; "Z-4"; ""; ""] 1 (LABEL_ALL_TAC),5,4,70,73,81,80,87;
                  ~(B b /\ ~FINITE {i | I' i /\ (C INTER b) (f i)})
                  ==> FINITE {i | I' i /\ (C INTER b) (f i)} [88]
                    by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-5"] 1 (AND 5),5,4,70,73,76,79;
                  FINITE {i | I' i /\ (C INTER b) (f i)} [89]
                    by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-5"; "Z-3"] 1 (UND 3),5,4,70,73,76,78,88;
                qed
                  by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-5"; ""] 1 (LABEL_ALL_TAC),5,4,70,73,76,78,89;
                FINITE {i | I' i /\ (C INTER b) (f i)} [90]
                  by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-3"; "Z-0"; "Z-4"; "Z-5"] 1 (USE 3 (SPEC (parse_term "b:B->bool"))),5,4,9,70,73,76,77;
                FINITE t [91]
                  by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-3"; "Z-0"; "Z-4"; "Z-5"] 1 (ASM_REWRITE_TAC []),5,4,9,70,73,76,90;
              qed
                by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-3"; "Z-0"; "Z-4"; ""] 1 (LABEL_ALL_TAC),5,4,9,70,73,76,91;
              (?x. t = {i | I' i /\ (C INTER x) (f i)} /\ x IN B)
              ==> FINITE t [92]
                by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-3"; "Z-0"; "Z-4"] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "b:B->bool"))),5,4,9,70,73,75;
            qed
              by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-3"; "Z-0"; "Z-4"] 1 (REWRITE_TAC [IN_IMAGE]),5,4,9,70,73,92;
          qed
            by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-3"; "Z-0"; ""] 1 (LABEL_ALL_TAC),5,4,9,70,73,74;
          FINITE (IMAGE (\b. {i | I' i /\ (C INTER b) (f i)}) B)
          ==> FINITE
              (UNIONS (IMAGE (\b. {i | I' i /\ (C INTER b) (f i)}) B)) [93]
            by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-3"; "Z-0"] 1 (SIMP_TAC [FINITE_UNIONS]),5,4,9,70,72;
          FINITE
          (UNIONS (IMAGE (\b. {i | I' i /\ (C INTER b) (f i)}) B)) [94]
            by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-3"; "Z-0"] 2 (SUBGOAL_TAC
  (parse_term
     "FINITE (IMAGE (\\b. {i | I' i /\\ (C INTER b) ((f:A->B) i)}) B)")),5,4,9,70,71,93;
          FINITE {i | I' i /\ C (f i)} [95]
            by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-3"; "Z-0"] 1 (ASM_REWRITE_TAC []),5,4,9,70,94;
        qed
          by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-3"; ""] 1 (LABEL_ALL_TAC),5,4,9,70,95;
        FINITE {i | I' i /\ C (f i)} [96]
          by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-3"] 2 (SUBGOAL_TAC
  (parse_term
     "{i | I' i /\\ (C ((f:A->B) i))} = UNIONS (IMAGE (\\b. {i | I' i /\\ ((C INTER b) (f i))}) B)")),5,4,9,68,69;
        ~FINITE {i | I' i /\ C (f i)} ==> F [97]
          by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-3"] 1 (TAUT_TAC (parse_term "P ==> (~P ==> F)")),5,4,9,96;
        F [98]
          by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; "Z-3"] 1 (UND 0),5,4,3,9,97;
      qed
        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""] 1 (LABEL_ALL_TAC),5,4,3,9,98;
      F [99]
        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; "Z-3"] 1 (USE 3 (CONV_RULE (quant_left_CONV "b"))),5,4,3,7,8;
    qed
      by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""] 1 (LABEL_ALL_TAC),5,4,3,7,99;
  qed
    by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"] 1 (PROOF_BY_CONTR_TAC),5,4,3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),2;
|miz}))]);;
  (* }}} *)

let real_FINITE = prove_by_refinement(
  `!(s:real->bool). FINITE s ==> (?a. !x. x IN s ==> (x <=. a))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:1166:4:real_FINITE:0", {miz|!s. FINITE s ==> (?a. !x. x IN s ==> real_le x a) [1]
proof
  let s be real->bool;
  assume FINITE s [2];
  (!x. ?n. real_le x (real_of_num n))
  ==> (?a. !x. x IN s ==> real_le x a) [3]
  proof
    assume !x. ?n. real_le x (real_of_num n) [4];
    (?n. !x. real_le x (real_of_num (n x))) ==> (?a. !x. x IN s ==> real_le x a) [5]
    proof
      assume ?n. !x. real_le x (real_of_num (n x)) [6];
      !n.
          (!x. real_le x (real_of_num (n x)))
          ==> (?a. !x. x IN s ==> real_le x a) [7]
      proof
        let n be real->num;
        assume !x. real_le x (real_of_num (n x)) [8];
        FINITE (IMAGE n s) [9]
          by MIZ3_HOL_CONTEXT ["Z-0"; "Z-1"] (ASM_MESON_TAC [FINITE_IMAGE]),2,8;
        (FINITE (IMAGE n s) ==> (?a. !x. x IN IMAGE n s ==> x <= a))
        ==> FINITE (IMAGE n s)
        ==> (?a. !x. x IN s ==> real_le x a) [10]
        proof
          assume FINITE (IMAGE n s)
                 ==> (?a. !x. x IN IMAGE n s ==> x <= a) [11];
          FINITE (IMAGE n s) ==> (?a. !x. x IN s ==> real_le x a) [12]
          proof
            assume FINITE (IMAGE n s) [13];
            (?a. !x. x IN IMAGE n s ==> x <= a)
            ==> (?a. !x. x IN s ==> real_le x a) [14]
            proof
              assume ?a. !x. x IN IMAGE n s ==> x <= a [15];
              !a.
                  (!x. x IN IMAGE n s ==> x <= a)
                  ==> (?a. !x. x IN s ==> real_le x a) [16]
              proof
                let a be num;
                assume !x. x IN IMAGE n s ==> x <= a [17];
                (!x. (?x'. x = n x' /\ x' IN s) ==> x <= a)
                ==> (?a. !x. x IN s ==> real_le x a) [18]
                proof
                  assume !x. (?x'. x = n x' /\ x' IN s) ==> x <= a [19];
                  (!x. (?x'. x = n x' /\ x' IN s) ==> x <= a)
                  ==> (?a. !x. x IN s ==> real_le x a) [20]
                  proof
                    assume !x. (?x'. x = n x' /\ x' IN s) ==> x <= a [21];
                    !x. x IN s ==> real_le x (real_of_num a) [22]
                    proof
                      let x be real;
                      (!x x'. x = n x' /\ x' IN s ==> x <= a)
                      ==> x IN s
                      ==> real_le x (real_of_num a) [23]
                      proof
                        assume !x x'. x = n x' /\ x' IN s ==> x <= a [24];
                        (!x' x. x = n x' /\ x' IN s ==> x <= a)
                        ==> x IN s
                        ==> real_le x (real_of_num a) [25]
                        proof
                          assume !x' x. x = n x' /\ x' IN s ==> x <= a [26];
                          (!x'. x' = n x /\ x IN s ==> x' <= a)
                          ==> x IN s
                          ==> real_le x (real_of_num a) [27]
                          proof
                            assume !x'. x' = n x /\ x IN s ==> x' <= a [28];
                            (n x = n x /\ x IN s ==> n x <= a)
                            ==> x IN s
                            ==> real_le x (real_of_num a) [29]
                            proof
                              assume n x = n x /\ x IN s ==> n x <= a [30];
                              x IN s ==> real_le x (real_of_num a) [31]
                              proof
                                assume x IN s [32];
                                n x <= a ==> real_le x (real_of_num a) [33]
                                proof
                                  assume n x <= a [34];
                                  real_le x (real_of_num (n x))
                                  ==> real_le x (real_of_num a) [35]
                                  proof
                                    assume real_le x
                                           (real_of_num (n x)) [36];
                                    real_le (real_of_num (n x))
                                    (real_of_num a) [37]
                                      by MIZ3_HOL_BRANCHES ["Z-0"; "Z-3"; "Z-4"; "Z-2"] 1 (REDUCE_TAC),2,13,32,34,34;
                                    real_le x (real_of_num (n x))
                                    ==> real_le x (real_of_num a) [38]
                                      by MIZ3_HOL_BRANCHES ["Z-0"; "Z-3"; "Z-4"; "Z-2"] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "a<=b ==> ((x <= a) ==> (x <=. b))"))),2,13,32,34,37;
                                    real_le x (real_of_num a) [39]
                                      by MIZ3_HOL_BRANCHES ["Z-0"; "Z-3"; "Z-4"; "Z-2"; "Z-1"] 1 (UND 1),2,13,32,34,36,38;
                                  qed
                                    by MIZ3_HOL_BRANCHES ["Z-0"; "Z-3"; "Z-4"; "Z-2"; ""] 1 (LABEL_ALL_TAC),2,13,32,34,36,39;
                                  real_le x (real_of_num a) [40]
                                    by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-3"; "Z-4"; "Z-2"] 1 (USE 1 (SPEC (parse_term "x:real"))),2,8,13,32,34,35;
                                qed
                                  by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-3"; "Z-4"; ""] 1 (LABEL_ALL_TAC),2,8,13,32,34,40;
                                real_le x (real_of_num a) [41]
                                  by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-3"; "Z-2"; "Z-4"] 1 (REWR 2),2,8,13,30,32,33;
                              qed
                                by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-3"; "Z-2"; ""] 1 (LABEL_ALL_TAC),2,8,13,30,32,41;
                            qed
                              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-3"; ""] 1 (LABEL_ALL_TAC),2,8,13,30,31;
                            x IN s ==> real_le x (real_of_num a) [42]
                              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-3"; "Z-2"] 1 (USE 2 (SPEC (parse_term "(n:real->num) x"))),2,8,13,28,29;
                          qed
                            by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-3"; ""] 1 (LABEL_ALL_TAC),2,8,13,28,42;
                          x IN s ==> real_le x (real_of_num a) [43]
                            by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-3"; "Z-2"] 1 (USE 2 (SPEC (parse_term "x:real"))),2,8,13,26,27;
                        qed
                          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-3"; ""] 1 (LABEL_ALL_TAC),2,8,13,26,43;
                        x IN s ==> real_le x (real_of_num a) [44]
                          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-3"; "Z-2"] 1 (USE 2 (CONV_RULE (quant_left_CONV "x'"))),2,8,13,24,25;
                      qed
                        by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-3"; ""] 1 (LABEL_ALL_TAC),2,8,13,24,44;
                    qed
                      by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-3"; "Z-2"] 1 (USE 2 (CONV_RULE (quant_left_CONV "x'"))),2,8,13,21,23;
                    ?a. !x. x IN s ==> real_le x a [45]
                      by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-3"; "Z-2"] 1 (EXISTS_TAC (parse_term "&.a")),2,8,13,21,22;
                  qed
                    by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-3"; ""] 1 (LABEL_ALL_TAC),2,8,13,21,45;
                  ?a. !x. x IN s ==> real_le x a [46]
                    by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-3"; "Z-2"] 1 (USE 2 (CONV_RULE NAME_CONFLICT_CONV)),2,8,13,19,20;
                qed
                  by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-3"; ""] 1 (LABEL_ALL_TAC),2,8,13,19,46;
                ?a. !x. x IN s ==> real_le x a [47]
                  by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-3"; "Z-2"] 1 (USE 2 (REWRITE_RULE [IN_IMAGE])),2,8,13,17,18;
              qed
                by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-3"; ""] 1 (LABEL_ALL_TAC),2,8,13,17,47;
              ?a. !x. x IN s ==> real_le x a [48]
                by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-3"; "Z-2"] 1 (CHO 2),2,8,13,15,16;
            qed
              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-3"; ""] 1 (LABEL_ALL_TAC),2,8,13,15,48;
            ?a. !x. x IN s ==> real_le x a [49]
              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"; "Z-3"] 1 (REWR 2),2,8,11,13,14;
          qed
            by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"; ""] 1 (LABEL_ALL_TAC),2,8,11,13,49;
        qed
          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; ""] 1 (LABEL_ALL_TAC),2,8,11,12;
        FINITE (IMAGE n s) ==> (?a. !x. x IN s ==> real_le x a) [50]
          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (ASSUME_TAC
  (fst (EQ_IMP_RULE (SPEC (parse_term "IMAGE (n:real->num) s") num_FINITE)))),2,8,10;
        ?a. !x. x IN s ==> real_le x a [51]
          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 2 (SUBGOAL_TAC (parse_term "FINITE (IMAGE (n:real->num) s)")),2,8,9,50;
      qed by MIZ3_HOL_BRANCHES ["Z-0"; ""] 1 (LABEL_ALL_TAC),2,8,51;
      ?a. !x. x IN s ==> real_le x a [52]
        by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (CHO 1),2,6,7;
    qed by MIZ3_HOL_BRANCHES ["Z-0"; ""] 1 (LABEL_ALL_TAC),2,6,52;
    ?a. !x. x IN s ==> real_le x a [53]
      by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (USE 1 (CONV_RULE (quant_left_CONV "n"))),2,4,5;
  qed by MIZ3_HOL_BRANCHES ["Z-0"; ""] 1 (LABEL_ALL_TAC),2,4,53;
qed by MIZ3_HOL_BRANCHES ["Z-0"] 1 (ASSUME_TAC REAL_ARCH_SIMPLE),2,3;
|miz}))]);;
  (* }}} *)

let UNIONS_DELETE = prove_by_refinement(
  `!s. (UNIONS (s:(A->bool)->bool)) = (UNIONS (s DELETE (EMPTY)))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:1201:4:UNIONS_DELETE:0", {miz|!(s:(A->bool)->bool). (UNIONS s = UNIONS (s DELETE {}))
proof
  forall s.
      {x | exists (u :A->bool). (u :A->bool) IN s /\ x IN (u :A->bool)} =
      {x | exists (u :A->bool).
               (u :A->bool) IN {y | y IN s /\ ~(y = (\x. false))} /\
               x IN (u :A->bool)} [sufficient]
  proof
    let s be (A->bool)->bool;
    forall x.
        (exists u. u IN s /\ x IN u) <=>
        (exists u. (u IN s /\ ~(u = (\x. false))) /\ x IN u) [sufficient3]
    proof
      let x be A;
      (exists u. s u /\ u x) <=>
      (exists u. (s u /\ ~(u = (\x. false))) /\ u x) [sufficient4] by MESON_TAC [];
    qed by REWRITE_TAC [IN], sufficient4;
    forall x.
        {x | exists u. u IN s /\ x IN u} x <=>
        {x | exists u. u IN {y | y IN s /\ ~(y = (\x. false))} /\ x IN u} x [sufficient2] by REWRITE_TAC [IN_ELIM_THM'], sufficient3;
  qed by MATCH_MP_TAC EQ_EXT, sufficient2;
qed by REWRITE_TAC [UNIONS; DELETE; EMPTY], sufficient;
|miz}))]);;
  (* }}} *)


(* ------------------------------------------------------------------ *)
(* Partial functions, which we identify with functions that
   take the canonical choice of element outside the domain. *)
(* ------------------------------------------------------------------ *)

let SUPP = new_definition
  `SUPP (f:A->B) = \ x.  ~(f x = (CHOICE (UNIV:B ->bool)) )`;;

let FUN = new_definition
  `FUN a b = (\ (f:A->B). ((!x. (x IN a) ==> (f x IN b)) /\
              ((SUPP f) SUBSET a))) `;;

(* ------------------------------------------------------------------ *)
(* compositions *)
(* ------------------------------------------------------------------ *)

let compose = new_definition
  `compose f g = \x. (f (g x))`;;

let COMP_ASSOC = prove_by_refinement(
   `!(f:num ->num) (g:num->num) (h:num->num).
      (compose f (compose g h)) = (compose (compose f g) h)`,
(* {{{ proof *)

   [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:1235:4:COMP_ASSOC:0", {miz|!(f:num->num) (g:num->num) (h:num->num). (compose f (compose g h) = compose (compose f g) h)
proof
  let f g h be num->num;
qed by REWRITE_TAC [compose];
|miz}))]);;
(* }}} *)

let COMP_INJ = Miz3_inline.prove (`!(f:A->B) (g:B->C) s t u.
      INJ f s t /\ (INJ g t u) ==>
  (INJ (compose g f) s u)`,
(* {{{ proof *)

   ("@binding:Jordan/misc_defs_and_lemmas.ml:1245:4:COMP_INJ:0", {miz|!(f:A->B) (g:B->C) (s:A->bool) (t:B->bool) (u:C->bool). (INJ f s t /\ INJ g t u ==> INJ (compose g f) s u) by EVERY
  [REPEAT GEN_TAC;
  REWRITE_TAC [INJ; compose];
  DISCH_ALL_TAC;
  ASM_MESON_TAC []];
|miz}));;
(* }}} *)

let COMP_SURJ = Miz3_inline.prove (`!(f:A->B) (g:B->C) s t u.
   SURJ f s t /\ (SURJ g t u) ==> (SURJ (compose g f) s u)`,
(* {{{ proof *)

   ("@binding:Jordan/misc_defs_and_lemmas.ml:1256:4:COMP_SURJ:0", {miz|!(f:A->B) (g:B->C) (s:A->bool) (t:B->bool) (u:C->bool). (SURJ f s t /\ SURJ g t u ==> SURJ (compose g f) s u) by EVERY [REWRITE_TAC [SURJ; compose]; DISCH_ALL_TAC; ASM_MESON_TAC []];
|miz}));;
(* }}} *)

let COMP_BIJ = Miz3_inline.prove (`!(f:A->B) s t (g:B->C) u.
    BIJ f s t /\ (BIJ g t u) ==> (BIJ (compose g f) s u)`,
(* {{{ proof *)

   ("@binding:Jordan/misc_defs_and_lemmas.ml:1265:4:COMP_BIJ:0", {miz|!(f:A->B) (s:A->bool) (t:B->bool) (g:B->C) (u:C->bool). (BIJ f s t /\ BIJ g t u ==> BIJ (compose g f) s u) by EVERY
  [REPEAT GEN_TAC;
  REWRITE_TAC [BIJ];
  DISCH_ALL_TAC;
  ASM_MESON_TAC [COMP_INJ; COMP_SURJ]];
|miz}));;

(* }}} *)


(* ------------------------------------------------------------------ *)
(* general construction of an inverse function on a domain *)
(* ------------------------------------------------------------------ *)

let INVERSE_FN = prove_by_refinement(
  `?INV. (! (f:A->B) a b. (SURJ f a b) ==> ((INJ (INV f a b) b a) /\
       (!(x:B). (x IN b) ==> (f ((INV f a b) x) = x))))`,
(* {{{ proof *)

  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:1282:4:INVERSE_FN:0", {miz|?(INV:(A->B)->(A->bool)->(B->bool)->B->A).
    !(f:A->B) (a:A->bool) (b:B->bool).
        (SURJ:(A->B)->(A->bool)->(B->bool)->bool) (f:A->B) (a:A->bool)
        (b:B->bool)
        ==> (INJ:(B->A)->(B->bool)->(A->bool)->bool)
            ((INV:(A->B)->(A->bool)->(B->bool)->B->A) (f:A->B)
             (a:A->bool)
            (b:B->bool))
            (b:B->bool)
            (a:A->bool) /\
            (!(x:B).
                 (x:B) IN (b:B->bool)
                 ==> (f:A->B)
                     ((INV:(A->B)->(A->bool)->(B->bool)->B->A) (f:A->B)
                      (a:A->bool)
                      (b:B->bool)
                     (x:B)) =
                     (x:B)) [1]
proof
  !(a:A->bool) (b:B->bool) (f:A->B).
      ?(INV':B->A).
          (SURJ:(A->B)->(A->bool)->(B->bool)->bool) (f:A->B)
          (a:A->bool)
          (b:B->bool)
          ==> (INJ:(B->A)->(B->bool)->(A->bool)->bool) (INV':B->A)
              (b:B->bool)
              (a:A->bool) /\
              (!(x:B).
                   (x:B) IN (b:B->bool)
                   ==> (f:A->B) ((INV':B->A) (x:B)) = (x:B)) [2]
  proof
    let a be A->bool;
    let b be B->bool;
    let f be A->B;
    (!x. x IN a ==> f x IN b)
    ==> (!x. x IN b ==> (?y. y IN a /\ f y = x))
    ==> (?INV.
    ((!x. x IN b ==> INV x IN a) /\
    (!x y. x IN b /\ y IN b /\ INV x = INV y ==> x = y)) /\
    (!x. x IN b ==> f (INV x) = x)) [3]
    proof
      assume !(x:A).
                 (x:A) IN (a:A->bool) ==> (f:A->B) (x:A) IN (b:B->bool) [4];
      assume !(x:B).
                 (x:B) IN (b:B->bool)
                 ==> (?(y:A).
                          (y:A) IN (a:A->bool) /\
                          (f:A->B) (y:A) = (x:B)) [5];
      !(y:B).
          ?(u:A).
              (y:B) IN (b:B->bool)
              ==> (u:A) IN (a:A->bool) /\ (f:A->B) (u:A) = (y:B) [6]
      proof
        let y be B;
      qed by MIZ3_HOL_CONTEXT ["Z-1"; "Z-0"] (ASM_MESON_TAC []),5,4;
      ?(u:B->A).
          !(y:B).
              (y:B) IN (b:B->bool)
              ==> (u:B->A) (y:B) IN (a:A->bool) /\
                  (f:A->B) ((u:B->A) (y:B)) = (y:B) [7]
        by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (REWRITE_TAC [GSYM SKOLEM_THM]),5,4,6;
      !u.
          (!y. y IN b ==> u y IN a /\ f (u y) = y)
          ==> (?INV.
                   ((!x. x IN b ==> INV x IN a) /\
                    (!x y. x IN b /\ y IN b /\ INV x = INV y ==> x = y)) /\
                   (!x. x IN b ==> f (INV x) = x)) [8]
      proof
        let u be B->A;
        assume !(y:B).
                   (y:B) IN (b:B->bool)
                   ==> (u:B->A) (y:B) IN (a:A->bool) /\
                       (f:A->B) ((u:B->A) (y:B)) = (y:B) [9];
        !(x:B). (x:B) IN (b:B->bool) ==> (u:B->A) (x:B) IN (a:A->bool) [10]
          by MIZ3_HOL_CONTEXT ["Z-1"; "Z-0"; "Z-2"] (ASM_MESON_TAC []),5,4,9;
        !(x:B) (y:B).
            (x:B) IN (b:B->bool) /\
            (y:B) IN (b:B->bool) /\
            (u:B->A) (x:B) = (u:B->A) (y:B)
            ==> (x:B) = (y:B) [11]
        proof
          let x y be B;
          (x:B) IN (b:B->bool)
          ==> (y:B) IN (b:B->bool)
          ==> (u:B->A) (x:B) = (u:B->A) (y:B)
          ==> (x:B) = (y:B) [12]
          proof
            assume (x:B) IN (b:B->bool) [13];
            assume (y:B) IN (b:B->bool) [14];
            assume (u:B->A) (x:B) = (u:B->A) (y:B) [15];
            (f:A->B) ((u:B->A) (x:B)) = (f:A->B) ((u:B->A) (y:B))
            ==> (x:B) = (y:B) [16]
            proof
              assume (f:A->B) ((u:B->A) (x:B)) =
                     (f:A->B) ((u:B->A) (y:B)) [17];
              (x:B) = (y:B) [18]
                by MIZ3_HOL_CONTEXT ["Z-1"; "Z-0"; "Z-2"; "Z-4"; "Z-3"; "Z-5"] (ASM_MESON_TAC []),5,4,9,14,13,17;
            qed
              by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-4"; "Z-3"; ""] 1 (LABEL_ALL_TAC),5,4,9,14,13,17,18;
          qed
            by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-5"; "Z-4"; "Z-3"] 1 (FIRST_X_ASSUM (fun th -> ASSUME_TAC (AP_TERM (parse_term "f:A->B") th))),5,4,9,15,14,13,16;
        qed
          by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"] 1 (DISCH_ALL_TAC),5,4,9,12;
        !(x:B).
            (x:B) IN (b:B->bool) ==> (f:A->B) ((u:B->A) (x:B)) = (x:B) [19]
          by MIZ3_HOL_CONTEXT ["Z-1"; "Z-0"; "Z-2"] (ASM_MESON_TAC []),5,4,9;
        ((!(x:B).
              (x:B) IN (b:B->bool) ==> (u:B->A) (x:B) IN (a:A->bool)) /\
         (!(x:B) (y:B).
              (x:B) IN (b:B->bool) /\
              (y:B) IN (b:B->bool) /\
              (u:B->A) (x:B) = (u:B->A) (y:B)
              ==> (x:B) = (y:B))) /\
        (!(x:B).
             (x:B) IN (b:B->bool) ==> (f:A->B) ((u:B->A) (x:B)) = (x:B)) [20]
          by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"] 3 (REPEAT CONJ_TAC),5,4,9,10,11,19;
        ?INV.
            ((!x. x IN b ==> INV x IN a) /\
             (!x y. x IN b /\ y IN b /\ INV x = INV y ==> x = y)) /\
            (!x. x IN b ==> f (INV x) = x) [21]
          by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"] 1 (EXISTS_TAC (parse_term "u:B->A")),5,4,9,20;
      qed
        by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; ""] 1 (LABEL_ALL_TAC),5,4,9,21;
      (?u. !y. y IN b ==> u y IN a /\ f (u y) = y)
      ==> (?INV.
               ((!x. x IN b ==> INV x IN a) /\
                (!x y. x IN b /\ y IN b /\ INV x = INV y ==> x = y)) /\
               (!x. x IN b ==> f (INV x) = x)) [22]
        by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (DISCH_THEN CHOOSE_TAC),5,4,8;
    qed
      by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 2 (SUBGOAL_TAC
  (parse_term "?u. !y. ((y IN b)==> ((u y IN a) /\\ ((f:A->B) (u y) = y)))")),5,4,7,22;
    (!x. x IN a ==> f x IN b) /\ (!x. x IN b ==> (?y. y IN a /\ f y = x))
    ==> (?INV.
    ((!x. x IN b ==> INV x IN a) /\
    (!x y. x IN b /\ y IN b /\ INV x = INV y ==> x = y)) /\
    (!x. x IN b ==> f (INV x) = x)) [23]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),3;
    SURJ f a b ==> (?INV. INJ INV b a /\ (!x. x IN b ==> f (INV x) = x)) [24]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SURJ; INJ]),23;
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (prove_by_refinement
     ((parse_term "!A B. (A ==> (?x. (B x))) ==> (?(x:B->A). (A ==> (B x)))"),
       [MESON_TAC []]))),24;
  !(f:A->B) (a:A->bool) (b:B->bool).
      ?(INV':B->A).
          (SURJ:(A->B)->(A->bool)->(B->bool)->bool) (f:A->B)
          (a:A->bool)
          (b:B->bool)
          ==> (INJ:(B->A)->(B->bool)->(A->bool)->bool) (INV':B->A)
              (b:B->bool)
              (a:A->bool) /\
              (!(x:B).
                   (x:B) IN (b:B->bool)
                   ==> (f:A->B) ((INV':B->A) (x:B)) = (x:B)) [25]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM SKOLEM_THM]),25;
|miz}))]);;

(* }}} *)

let INVERSE_DEF = new_specification ["INV"] INVERSE_FN;;

let INVERSE_BIJ = prove_by_refinement(
  `!(f:A->B) a b. (BIJ f a b) ==> ((BIJ (INV f a b) b a))`,
(* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:1312:4:INVERSE_BIJ:0", {miz|!(f :A->B) a b. BIJ (f :A->B) a b ==> BIJ (INV (f :A->B) a b) b a [1]
proof
  !(f :A->B) b a. BIJ (f :A->B) a b ==> BIJ (INV (f :A->B) a b) b a [2]
  proof
    let f be A->B;
    let b be B->bool;
    let a be A->bool;
    INJ f a b ==> SURJ f a b ==> INJ (INV f a b) b a /\ SURJ (INV f a b) b a [3]
    proof
      assume INJ f a b [4];
      assume SURJ f a b [5];
      !x. x IN b ==> INV f a b x IN a [6]
        by MIZ3_HOL_CONTEXT ["Z-1"; "Z-0"] (ASM_MESON_TAC [INVERSE_DEF; INJ]),5,4;
      !x. x IN a ==> (?y. y IN b /\ INV f a b y = x) [7]
      proof
        let x be A;
        x IN a ==> (?y. y IN b /\ INV f a b y = x) [8]
        proof
          assume x IN a [9];
          f x IN b [10]
            by MIZ3_HOL_CONTEXT ["Z-1"; "Z-0"; "Z-2"] (ASM_MESON_TAC [INJ]),5,4,9;
          f x IN b ==> INV f a b (f x) = x [11]
          proof
            assume f x IN b [12];
            f (INV f a b (f x)) = f x [13]
              by MIZ3_HOL_CONTEXT ["Z-1"; "Z-0"; "Z-2"; "Z-3"] (ASM_MESON_TAC [INVERSE_DEF]),5,4,9,12;
            f (INV f a b (f x)) = f x ==> INV f a b (f x) = x [14]
            proof
              assume f (INV f a b (f x)) = f x [15];
              (!x. x IN a ==> f x IN b)
              ==> (!x y. x IN a /\ y IN a /\ f x = f y ==> x = y)
              ==> INV f a b (f x) = x [16]
              proof
                assume !x. x IN a ==> f x IN b [17];
                assume !x y. x IN a /\ y IN a /\ f x = f y ==> x = y [18];
                (INV f a b (f x) IN a ==> INV f a b (f x) = x)
                ==> INV f a b (f x) = x [19]
                proof
                  assume INV f a b (f x) IN a ==> INV f a b (f x) = x [20];
                  INV f a b (f x) IN a [21]
                    by MIZ3_HOL_CONTEXT ["Z-1"; "Z-2"; "Z-3"; "Z-4"; "Z-0"; "Z-5"] (ASM_MESON_TAC [INVERSE_DEF; INJ]),5,9,12,15,17,20;
                qed
                  by MIZ3_HOL_BRANCHES ["Z-1"; "Z-2"; "Z-3"; "Z-4"; "Z-0"; "Z-5"] 2 (SUBGOAL_THEN (parse_term "INV (f:A->B) a b (f x) IN a") ASSUME_TAC),5,9,12,15,17,20,21,20;
                (INV f a b (f x) IN a /\
                 x IN a /\
                 f (INV f a b (f x)) = f x
                 ==> INV f a b (f x) = x)
                ==> INV f a b (f x) = x [22]
                  by MIZ3_HOL_BRANCHES ["Z-1"; "Z-2"; "Z-3"; "Z-4"; "Z-0"] 1 (ASM_REWRITE_TAC []),5,9,12,15,17,19;
              qed
                by MIZ3_HOL_BRANCHES ["Z-1"; "Z-2"; "Z-3"; "Z-4"; "Z-5"; "Z-0"] 1 (FIRST_X_ASSUM
  (fun th ->
     MP_TAC
       (SPECL [parse_term "INV (f:A->B) a b (f x)"; parse_term "x:A"] th))),5,9,12,15,18,17,22;
              (!x. x IN a ==> f x IN b) /\
              (!x y. x IN a /\ y IN a /\ f x = f y ==> x = y)
              ==> INV f a b (f x) = x [23]
                by MIZ3_HOL_BRANCHES ["Z-1"; "Z-2"; "Z-3"; "Z-4"] 1 (DISCH_ALL_TAC),5,9,12,15,16;
              INJ f a b ==> INV f a b (f x) = x [24]
                by MIZ3_HOL_BRANCHES ["Z-1"; "Z-2"; "Z-3"; "Z-4"] 1 (REWRITE_TAC [INJ]),5,9,12,15,23;
              INV f a b (f x) = x [25]
                by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"; "Z-4"] 1 (H_UNDISCH_TAC (HYP "0")),5,4,9,12,15,24;
            qed
              by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"; ""] 1 (LABEL_ALL_TAC),5,4,9,12,15,25;
            INV f a b (f x) = x [26]
              by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"] 2 (SUBGOAL_THEN (parse_term "(f:A->B) (INV f a b (f x)) = (f x)") ASSUME_TAC),5,4,9,12,13,14;
          qed
            by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; ""] 1 (LABEL_ALL_TAC),5,4,9,12,26;
          INV f a b (f x) = x [27]
            by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"] 2 (SUBGOAL_THEN (parse_term "((f:A->B) x) IN b") ASSUME_TAC),5,4,9,10,11;
          f x IN b /\ INV f a b (f x) = x [28]
            by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"] 2 (CONJ_TAC),5,4,9,10,27;
          ?y. y IN b /\ INV f a b y = x [29]
            by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"] 1 (EXISTS_TAC (parse_term "(f:A->B) x")),5,4,9,28;
        qed
          by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; ""] 1 (LABEL_ALL_TAC),5,4,9,29;
      qed by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (DISCH_TAC),5,4,8;
      (!x. x IN b ==> INV f a b x IN a) /\
      (!x. x IN a ==> (?y. y IN b /\ INV f a b y = x)) [30]
        by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 2 (CONJ_TAC),5,4,6,7;
      SURJ (INV f a b) b a [31]
        by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (REWRITE_TAC [SURJ]),5,4,30;
    qed
      by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (ASM_SIMP_TAC [INVERSE_DEF]),5,4,31;
    INJ f a b /\ SURJ f a b ==> INJ (INV f a b) b a /\ SURJ (INV f a b) b a [32]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [BIJ]),32;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}))]);;
(* }}} *)

let INVERSE_XY = prove_by_refinement(
  `!(f:A->B) a b x y. (BIJ f a b) /\ (x IN a) /\ (y IN b) ==> ((INV f a b y = x) <=> (f x = y))`,
(* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:1343:4:INVERSE_XY:0", {miz|!(f:A->B) (a:A->bool) (b:B->bool) (x:A) (y:B).
    (BIJ:(A->B)->(A->bool)->(B->bool)->bool) (f:A->B) (a:A->bool)
    (b:B->bool) /\
    (x:A) IN (a:A->bool) /\
    (y:B) IN (b:B->bool)
    ==> ((INV:(A->B)->(A->bool)->(B->bool)->B->A) (f:A->B) (a:A->bool)
         (b:B->bool)
         (y:B) =
         (x:A)) =
        (f:A->B) (x:A) =
        (y:B) [1]
proof
  !(a:A->bool) (b:B->bool) (f:A->B) (x:A) (y:B).
      (BIJ:(A->B)->(A->bool)->(B->bool)->bool) (f:A->B) (a:A->bool)
      (b:B->bool) /\
      (x:A) IN (a:A->bool) /\
      (y:B) IN (b:B->bool)
      ==> ((INV:(A->B)->(A->bool)->(B->bool)->B->A) (f:A->B)
           (a:A->bool)
           (b:B->bool)
           (y:B) =
           (x:A)) =
          (f:A->B) (x:A) =
          (y:B) [2]
  proof
    let a be A->bool;
    let b be B->bool;
    let f be A->B;
    let x be A;
    let y be B;
    (BIJ:(A->B)->(A->bool)->(B->bool)->bool) (f:A->B) (a:A->bool) (b:B->bool)
    ==> (x:A) IN (a:A->bool)
    ==> (y:B) IN (b:B->bool)
    ==> ((INV:(A->B)->(A->bool)->(B->bool)->B->A) (f:A->B) (a:A->bool)
    (b:B->bool)
    (y:B) =
    (x:A)) =
    (f:A->B) (x:A) =
    (y:B) [3]
    proof
      assume (BIJ:(A->B)->(A->bool)->(B->bool)->bool) (f:A->B)
             (a:A->bool)
             (b:B->bool) [4];
      assume (x:A) IN (a:A->bool) [5];
      assume (y:B) IN (b:B->bool) [6];
      (INJ:(B->A)->(B->bool)->(A->bool)->bool)
      ((INV:(A->B)->(A->bool)->(B->bool)->B->A) (f:A->B) (a:A->bool)
      (b:B->bool))
      (b:B->bool)
      (a:A->bool) /\
      (!(x:B).
           (x:B) IN (b:B->bool)
           ==> (f:A->B)
               ((INV:(A->B)->(A->bool)->(B->bool)->B->A) (f:A->B)
                (a:A->bool)
                (b:B->bool)
               (x:B)) =
               (x:B))
      ==> (INV:(A->B)->(A->bool)->(B->bool)->B->A) (f:A->B) (a:A->bool)
          (b:B->bool)
          (y:B) =
          (x:A)
      ==> (f:A->B) (x:A) = (y:B) [7]
      proof
        assume (INJ:(B->A)->(B->bool)->(A->bool)->bool)
               ((INV:(A->B)->(A->bool)->(B->bool)->B->A) (f:A->B)
                (a:A->bool)
               (b:B->bool))
               (b:B->bool)
               (a:A->bool) /\
               (!(x:B).
                    (x:B) IN (b:B->bool)
                    ==> (f:A->B)
                        ((INV:(A->B)->(A->bool)->(B->bool)->B->A)
                         (f:A->B)
                         (a:A->bool)
                         (b:B->bool)
                        (x:B)) =
                        (x:B)) [8];
        (INV:(A->B)->(A->bool)->(B->bool)->B->A) (f:A->B) (a:A->bool)
        (b:B->bool)
        (y:B) =
        (x:A)
        ==> (f:A->B) (x:A) = (y:B) [9]
          by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-3"; "Z-0"] (ASM_MESON_TAC []),6,5,4,8;
      qed
        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; ""; ""] 1 (LABEL_ALL_TAC),6,5,4,8,9;
      (INV:(A->B)->(A->bool)->(B->bool)->B->A) (f:A->B) (a:A->bool)
      (b:B->bool)
      (y:B) =
      (x:A)
      ==> (f:A->B) (x:A) = (y:B) [10]
        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"] 1 (FIRST_X_ASSUM
  (fun th ->
     then_ (ASSUME_TAC th)
       (ASSUME_TAC (MATCH_MP INVERSE_DEF (CONJUNCT2 (REWRITE_RULE [BIJ] th)))))),6,5,4,7;
      (!(x:A) (y:A).
           (x:A) IN (a:A->bool) /\
           (y:A) IN (a:A->bool) /\
           (f:A->B) (x:A) = (f:A->B) (y:A)
           ==> (x:A) = (y:A))
      ==> (f:A->B) (x:A) = (y:B)
      ==> (INV:(A->B)->(A->bool)->(B->bool)->B->A) (f:A->B) (a:A->bool)
          (b:B->bool)
          (y:B) =
          (x:A) [11]
      proof
        assume !(x:A) (y:A).
                   (x:A) IN (a:A->bool) /\
                   (y:A) IN (a:A->bool) /\
                   (f:A->B) (x:A) = (f:A->B) (y:A)
                   ==> (x:A) = (y:A) [12];
        (f:A->B) (x:A) = (y:B)
        ==> (INV:(A->B)->(A->bool)->(B->bool)->B->A) (f:A->B)
            (a:A->bool)
            (b:B->bool)
            ((f:A->B) (x:A)) =
            (x:A) [13]
        proof
          assume (f:A->B) (x:A) = (y:B) [14];
          (BIJ:(B->A)->(B->bool)->(A->bool)->bool)
          ((INV:(A->B)->(A->bool)->(B->bool)->B->A) (f:A->B)
           (a:A->bool)
          (b:B->bool))
          (b:B->bool)
          (a:A->bool)
          ==> (INV:(A->B)->(A->bool)->(B->bool)->B->A) (f:A->B)
              (a:A->bool)
              (b:B->bool)
              (y:B) IN
              (a:A->bool) [15]
          proof
            assume (BIJ:(B->A)->(B->bool)->(A->bool)->bool)
                   ((INV:(A->B)->(A->bool)->(B->bool)->B->A) (f:A->B)
                    (a:A->bool)
                   (b:B->bool))
                   (b:B->bool)
                   (a:A->bool) [16];
            (INV:(A->B)->(A->bool)->(B->bool)->B->A) (f:A->B)
            (a:A->bool)
            (b:B->bool)
            (y:B) IN
            (a:A->bool) [17]
              by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-3"; "Z-4"; "Z-0"] (ASM_MESON_TAC [BIJ; INJ]),6,5,4,14,16;
          qed
            by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-3"; "Z-4"; ""] 1 (LABEL_ALL_TAC),6,5,4,14,16,17;
          (INV:(A->B)->(A->bool)->(B->bool)->B->A) (f:A->B) (a:A->bool)
          (b:B->bool)
          (y:B) IN
          (a:A->bool) [18]
            by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-3"; "Z-4"] 1 (IMP_RES_THEN ASSUME_TAC INVERSE_BIJ),6,5,4,14,15;
          (INV:(A->B)->(A->bool)->(B->bool)->B->A) (f:A->B) (a:A->bool)
          (b:B->bool)
          ((f:A->B) (x:A)) IN
          (a:A->bool) [19]
            by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-3"; "Z-4"] 1 (ASM_REWRITE_TAC []),6,5,4,14,18;
          (SURJ:(A->B)->(A->bool)->(B->bool)->bool) (f:A->B)
          (a:A->bool)
          (b:B->bool)
          ==> (f:A->B)
              ((INV:(A->B)->(A->bool)->(B->bool)->B->A) (f:A->B)
               (a:A->bool)
               (b:B->bool)
              ((f:A->B) (x:A))) =
              (f:A->B) (x:A) [20]
          proof
            assume (SURJ:(A->B)->(A->bool)->(B->bool)->bool) (f:A->B)
                   (a:A->bool)
                   (b:B->bool) [21];
            (!(x:B).
                 (x:B) IN (b:B->bool)
                 ==> (f:A->B)
                     ((INV:(A->B)->(A->bool)->(B->bool)->B->A) (f:A->B)
                      (a:A->bool)
                      (b:B->bool)
                     (x:B)) =
                     (x:B))
            ==> (f:A->B)
                ((INV:(A->B)->(A->bool)->(B->bool)->B->A) (f:A->B)
                 (a:A->bool)
                 (b:B->bool)
                ((f:A->B) (x:A))) =
                (f:A->B) (x:A) [22]
            proof
              assume !(x:B).
                         (x:B) IN (b:B->bool)
                         ==> (f:A->B)
                             ((INV:(A->B)->(A->bool)->(B->bool)->B->A)
                              (f:A->B)
                              (a:A->bool)
                              (b:B->bool)
                             (x:B)) =
                             (x:B) [23];
              (f:A->B)
              ((INV:(A->B)->(A->bool)->(B->bool)->B->A) (f:A->B)
               (a:A->bool)
               (b:B->bool)
              ((f:A->B) (x:A))) =
              (f:A->B) (x:A) [24]
                by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-4"; "Z-0"; "Z-3"] (ASM_MESON_TAC []),6,5,14,21,23;
            qed
              by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-4"; "Z-0"; ""] 1 (LABEL_ALL_TAC),6,5,14,21,23,24;
            (f:A->B)
            ((INV:(A->B)->(A->bool)->(B->bool)->B->A) (f:A->B)
             (a:A->bool)
             (b:B->bool)
            ((f:A->B) (x:A))) =
            (f:A->B) (x:A) [25]
              by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-4"; "Z-0"] 1 (IMP_RES_THEN (fun th -> ASSUME_TAC (CONJUNCT2 th)) INVERSE_DEF),6,5,14,21,22;
          qed
            by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-4"; ""] 1 (LABEL_ALL_TAC),6,5,14,21,25;
          (f:A->B)
          ((INV:(A->B)->(A->bool)->(B->bool)->B->A) (f:A->B)
           (a:A->bool)
           (b:B->bool)
          ((f:A->B) (x:A))) =
          (f:A->B) (x:A) [26]
            by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-3"; "Z-4"] 1 (FIRST_X_ASSUM (fun th -> ASSUME_TAC (CONJUNCT2 (REWRITE_RULE [BIJ] th)))),6,5,4,14,20;
          (INV:(A->B)->(A->bool)->(B->bool)->B->A) (f:A->B) (a:A->bool)
          (b:B->bool)
          ((f:A->B) (x:A)) IN
          (a:A->bool) /\
          (x:A) IN (a:A->bool) /\
          (f:A->B)
          ((INV:(A->B)->(A->bool)->(B->bool)->B->A) (f:A->B)
           (a:A->bool)
           (b:B->bool)
          ((f:A->B) (x:A))) =
          (f:A->B) (x:A) [27]
            by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-3"; "Z-4"] 3 (REPEAT CONJ_TAC),6,5,4,14,19,5,26;
          (INV:(A->B)->(A->bool)->(B->bool)->B->A) (f:A->B) (a:A->bool)
          (b:B->bool)
          ((f:A->B) (x:A)) =
          (x:A) [28]
            by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-3"; "Z-0"; "Z-4"] 1 (FIRST_X_ASSUM MATCH_MP_TAC),6,5,4,12,14,27;
        qed
          by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-3"; "Z-0"; ""] 1 (LABEL_ALL_TAC),6,5,4,12,14,28;
        (f:A->B) (x:A) = (y:B)
        ==> (INV:(A->B)->(A->bool)->(B->bool)->B->A) (f:A->B)
            (a:A->bool)
            (b:B->bool)
            (y:B) =
            (x:A) [29]
          by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-3"; "Z-0"] 1 (DISCH_THEN (fun th -> then_ (ASSUME_TAC th) (REWRITE_TAC [GSYM th]))),6,5,4,12,13;
      qed
        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; ""; ""] 1 (LABEL_ALL_TAC),6,5,4,12,29;
      (f:A->B) (x:A) = (y:B)
      ==> (INV:(A->B)->(A->bool)->(B->bool)->B->A) (f:A->B) (a:A->bool)
          (b:B->bool)
          (y:B) =
          (x:A) [30]
        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"] 1 (POP_ASSUM
  (fun th ->
     then_ (ASSUME_TAC th)
       (ASSUME_TAC
          (CONJUNCT2 (REWRITE_RULE [INJ] (CONJUNCT1 (REWRITE_RULE [BIJ] th))))))),6,5,4,11;
    qed
      by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"] 2 (EQ_TAC),6,5,4,10,30;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}))]);;
(* }}} *)

let FINITE_BIJ = Miz3_inline.prove(
  `!a b (f:A->B). FINITE a /\ (BIJ f a b) ==> (FINITE b)`,
(* {{{ proof *)

  ("@binding:Jordan/misc_defs_and_lemmas.ml:1366:4:FINITE_BIJ:0", {miz|!(a:A->bool) (b:B->bool) (f:A->B). (FINITE a /\ BIJ f a b ==> FINITE b) by MESON_TAC [SURJ_IMAGE; BIJ; INJ; FINITE_IMAGE];
|miz})
);;

(* }}} *)

let FINITE_INJ = prove_by_refinement(
  `!a b (f:A->B). FINITE b /\ (INJ f a b) ==> (FINITE a)`,
(* {{{ proof *)

  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:1375:4:FINITE_INJ:0", {miz|forall a b (f :A->B). FINITE b /\ INJ (f :A->B) a b ==> FINITE a
proof
  let a be A->bool;
  let b be B->bool;
  let f be A->B;
  assume FINITE b /\ INJ f a b [hyp];
  ((forall x y. x IN a /\ y IN a /\ f x = f y ==> x = y) /\ FINITE b
   ==> FINITE {x | x IN a /\ f x IN b})
  ==> FINITE a [sufficient]
  proof
    assume (forall x y. x IN a /\ y IN a /\ f x = f y ==> x = y) /\ FINITE b
    ==> FINITE {x | x IN a /\ f x IN b} [hyp2];
    a SUBSET {x | x IN a /\ f x IN b} [fact]
    proof
      forall x. x IN a ==> x IN {x | x IN a /\ f x IN b} [sufficient4]
      proof
        let x be A;
        x IN a ==> x IN a /\ f x IN b [sufficient6] by ASM_MESON_TAC [BIJ; INJ], hyp;
        x IN a ==> x IN a /\ f x IN b [sufficient5] by POPL_TAC [0; 1], hyp, hyp2, sufficient6;
      qed by REWRITE_TAC [IN_ELIM_THM], sufficient5;
    qed by REWRITE_TAC [SUBSET], sufficient4;
    exists t. FINITE t /\ a SUBSET t [sufficient2]
    proof
      take {x | x IN a /\ f x IN b};
      thus FINITE {x | x IN a /\ f x IN b}
      proof
        (forall x y. x IN a /\ y IN a /\ f x = f y ==> x = y) /\ FINITE b [sufficient3]
        proof
          thus forall x y. x IN a /\ y IN a /\ f x = f y ==> x = y by ASM_MESON_TAC [BIJ; INJ], hyp, fact;
          thus FINITE b by ASM_REWRITE_TAC [], hyp;
        end;
      qed by FIRST_X_ASSUM (fun th -> MATCH_MP_TAC th), hyp, hyp2, fact, sufficient3;
      thus a SUBSET {x | x IN a /\ f x IN b} by ASM_REWRITE_TAC [], fact;
    end;
  qed by MATCH_MP_TAC FINITE_SUBSET, sufficient2;
qed by MP_TAC
  (SPECL
     [`f:A->B`; `b:B->bool`; `a:A->bool`]
     FINITE_IMAGE_INJ_GENERAL), hyp, sufficient;
|miz}))]
);;

(* }}} *)

let FINITE_BIJ2 = prove_by_refinement(
  `!a b (f:A->B). FINITE b /\ (BIJ f a b) ==> (FINITE a)`,
(* {{{ proof *)

  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:1403:4:FINITE_BIJ2:0", {miz|!(a:A->bool) (b:B->bool) (f:A->B). (FINITE b /\ BIJ f a b ==> FINITE a) by MESON_TAC [BIJ; FINITE_INJ];
|miz}))]);;
(* }}} *)

let BIJ_CARD = prove_by_refinement(
  `!a b (f:A->B). FINITE a /\ (BIJ f a b) ==> (CARD a = (CARD b))`,
(* {{{ proof *)

  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:1412:4:BIJ_CARD:0", {miz|!(a:A->bool) (b:B->bool) (f:A->B).
    (FINITE:(A->bool)->bool) (a:A->bool) /\
    (BIJ:(A->B)->(A->bool)->(B->bool)->bool) (f:A->B) (a:A->bool)
    (b:B->bool)
    ==> (CARD:(A->bool)->num) (a:A->bool) =
        (CARD:(B->bool)->num) (b:B->bool) [1] by ASM_MESON_TAC [SURJ_IMAGE; BIJ; INJ; CARD_IMAGE_INJ];
|miz}))]);;

(* }}} *)

let PAIR_LEMMA = prove_by_refinement(
   `!(x:num#num) i j. ((FST x = i) /\ (SND x = j)) <=> (x = (i,j))` ,
(* {{{ proof *)

   [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:1422:4:PAIR_LEMMA:0", {miz|forall x i j. (FST :num#num->num) x = i /\ SND x = j <=> x = i,j by MESON_TAC [FST; SND; PAIR];
|miz}))]);;
(* }}} *)

let CARD_SING = prove_by_refinement(
      `!(u:A->bool). (SING u ) ==> (CARD u = 1)`,
(* {{{ proof *)
   [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:1431:4:CARD_SING:0", {miz|!(u:A->bool). (SING u ==> CARD u = 1)
proof
  forall (u :A->bool).
      (exists x. (u :A->bool) = {x}) ==> CARD (u :A->bool) = 1 [sufficient]
  proof
    let u be A->bool;
    assume exists x. u = {x} [given];
    consider x such that u = {x} [given_fact] by MESON_TAC, given;
    (FINITE :(A->bool)->bool) {} /\
    (forall x s.
         (FINITE :(A->bool)->bool) s
         ==> (FINITE :(A->bool)->bool) (x INSERT s)) [fact] by MATCH_ACCEPT_TAC, FINITE_RULES;
    SUC 0 = 1 [sufficient3] by ACCEPT_TAC (NUM_RED_CONV `SUC 0`), given_fact, fact;
    CARD {x} = 1 [sufficient2] by ASM_SIMP_TAC [CARD_CLAUSES; NOT_IN_EMPTY], given_fact, fact, sufficient3;
  qed by ASM_REWRITE_TAC [], given_fact, sufficient2;
qed by REWRITE_TAC [SING], sufficient;
|miz}))]);;
(* }}} *)

let FINITE_SING = prove_by_refinement(
    `!(x:A). FINITE ({x})`,
(* {{{ proof *)

    [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:1445:4:FINITE_SING:0", {miz|!(x:A). (FINITE {x}) by MESON_TAC [FINITE_RULES];
|miz}))]);;
(* }}} *)

let NUM_INTRO = prove_by_refinement(
  `!f P.((!(n:num). !(g:A). (f g = n) ==> (P g)) ==> (!g. (P g)))`,
(* {{{ proof *)

  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:1454:4:NUM_INTRO:0", {miz|!(f:A->num) (P:A->bool).
    (!(n:num) (g:A). (f:A->num) (g:A) = (n:num) ==> (P:A->bool) (g:A))
    ==> (!(g:A). (P:A->bool) (g:A)) [1]
proof
  let f be A->num;
  let P be A->bool;
  (!(n:num) (g:A). (f:A->num) (g:A) = (n:num) ==> (P:A->bool) (g:A))
  ==> (!(g:A). (P:A->bool) (g:A)) [2]
  proof
    assume !(n:num) (g:A).
               (f:A->num) (g:A) = (n:num) ==> (P:A->bool) (g:A) [3];
    !(g:A). (P:A->bool) (g:A) [4]
    proof
      let g be A;
      ((f:A->num) (g:A) = (f:A->num) (g:A) ==> (P:A->bool) (g:A))
      ==> (P:A->bool) (g:A) [5]
      proof
        assume (f:A->num) (g:A) = (f:A->num) (g:A)
               ==> (P:A->bool) (g:A) [6];
        (P:A->bool) (g:A) [7]
          by MIZ3_HOL_CONTEXT ["Z-0"; "Z-1"] (ASM_MESON_TAC []),3,6;
      qed by MIZ3_HOL_BRANCHES ["Z-0"; ""] 1 (LABEL_ALL_TAC),3,6,7;
    qed
      by MIZ3_HOL_BRANCHES ["Z-0"] 1 (H_VAL (SPECL [parse_term "(f:A->num) (g:A)"; parse_term "g:A"]) (HYP "0")),3,5;
  qed by MIZ3_HOL_BRANCHES ["Z-0"] 1 (GEN_TAC),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),2;
|miz}))]);;
(* }}} *)



(* ------------------------------------------------------------------ *)
(* Lemmas about the support of a function *)
(* ------------------------------------------------------------------ *)


(* Law of cardinal exponents B^0 = 1 *)
let DOMAIN_EMPTY = prove_by_refinement(
  `!b. FUN (EMPTY:A->bool) b = { (\ (u:A). (CHOICE (UNIV:B->bool))) }`,
(* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:1475:4:DOMAIN_EMPTY:0", {miz|!b. ((FUN :(A->bool)->(B->bool)->(A->B)->bool) {} b = {(\u. CHOICE (:B))})
proof
  let b be B->bool;
  now [sufficient2]
    let f be A->B;
    thus f IN (\f. (forall x. x IN {} ==> f x IN b) /\ SUPP f SUBSET {}) <=>
    f IN {(\u. CHOICE (:B))}
    proof
      (forall x. f x = CHOICE (:B)) ==> f = (\u. CHOICE (:B)) [forward]
      proof
        assume forall x. f x = CHOICE (:B) [hyp];
        forall x. f x = (\u. CHOICE (:B)) x [sufficient7] by BETA_TAC, hyp, hyp;
      qed by MATCH_MP_TAC EQ_EXT, sufficient7;
      f = (\u. CHOICE (:B)) ==> (forall x. f x = CHOICE (:B)) [backward]
      proof
        assume f = (\u. CHOICE (:B)) [hyp2];
      qed by ASM_REWRITE_TAC [], hyp2;
      (forall x. f x = CHOICE (:B)) <=> f = (\u. CHOICE (:B)) [sufficient6] by EQ_TAC, forward, backward;
      (forall x. x IN (\x. ~(f x = CHOICE (:B))) <=> x IN (\x. false)) <=>
      f = (\u. CHOICE (:B)) [sufficient5] by REWRITE_TAC [IN], sufficient6;
      (\x. ~(f x = CHOICE (:B))) = (\x. false) <=> f = (\u. CHOICE (:B)) [sufficient4] by ONCE_REWRITE_TAC [EXTENSION], sufficient5;
      (\x. ~(f x = CHOICE (:B))) = {} <=> f = (\u. CHOICE (:B)) [sufficient3] by REWRITE_TAC [EMPTY], sufficient4;
    qed by REWRITE_TAC [IN_ELIM_THM; INSERT; NOT_IN_EMPTY; SUBSET_EMPTY; SUPP], sufficient3;
  end;
  forall (x :A->B).
      (x :A->B) IN
      (\f. (forall x. x IN {} ==> f x IN b) /\ SUPP f SUBSET {}) <=>
      (x :A->B) IN {(\u. CHOICE (:B))} [sufficient] by X_GEN_TAC `f:A->B`, sufficient2;
qed by REWRITE_TAC [EXTENSION; FUN], sufficient;
|miz}))]);;
(* }}} *)

(* Law of cardinal exponents B^A * B = B^(A+1) *)
let DOMAIN_INSERT = prove_by_refinement(
  `!a b s. (~((s:A) IN a) ==>
      (?F.   (BIJ F (FUN (s INSERT a) b)
           { (u,v) | (u IN (FUN a b)) /\ ((v:B) IN b) }
           )))`,
(* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:1495:4:DOMAIN_INSERT:0", {miz|!a b (s :A).
    ~((s :A) IN a)
    ==> (?F.
             BIJ F (FUN ((s :A) INSERT a) b)
             {u,(v' :B) | u IN FUN a b /\ (v' :B) IN b}) [1]
proof
  !(s :A) a b.
      ~((s :A) IN a)
      ==> (?F.
               BIJ F (FUN ((s :A) INSERT a) b)
               {u,(v' :B) | u IN FUN a b /\ (v' :B) IN b}) [2]
  proof
    let s be A;
    let a be A->bool;
    let b be B->bool;
    ~(s IN a)
    ==> (?F. BIJ F (FUN (s INSERT a) b) {u,v' | u IN FUN a b /\ v' IN b}) [3]
    proof
      assume ~(s IN a) [4];
      !f.
          f IN FUN (s INSERT a) b
          ==> (\x. if x = s then CHOICE (:B) else f x),f s IN
              {u,v' | u IN FUN a b /\ v' IN b} [5]
      proof
        let f be A->B;
        (!x. ~(f x = CHOICE (:B)) ==> x IN a \/ x = s)
        ==> (!x. x IN a \/ x = s ==> f x IN b)
        ==> (?u v.
                 (((!x. x IN a ==> u x IN b) /\
                   (!x. ~(u x = CHOICE (:B)) ==> x IN a)) /\
                  v IN b) /\
                 (\x. if x = s then CHOICE (:B) else f x),f s = u,v) [6]
        proof
          assume !x. ~(f x = CHOICE (:B)) ==> x IN a \/ x = s [7];
          assume !x. x IN a \/ x = s ==> f x IN b [8];
          !g.
              (\x. if x = s then CHOICE (:B) else f x) = g
              ==> (?u v.
                       (((!x. x IN a ==> u x IN b) /\
                         (!x. ~(u x = CHOICE (:B)) ==> x IN a)) /\
                        v IN b) /\
                       g,f s = u,v) [9]
          proof
            let g be A->B;
            assume (\x. if x = s then CHOICE (:B) else f x) = g [10];
            !x. x IN a ==> (if x = s then CHOICE (:B) else f x) IN b [11]
            proof
              let x be A;
              a x
              ==> (x = s ==> b (CHOICE (:B))) /\ (~(x = s) ==> b (f x)) [12]
                by MIZ3_HOL_CONTEXT ["Z-0"; "Z-2"; "Z-1"; "Z-3"] (ASM_MESON_TAC [IN]),4,8,7,10;
            qed
              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-1"; "Z-3"] 1 (REWRITE_TAC [IN; COND_ELIM_THM]),4,8,7,10,12;
            !x. x IN a ==> g x IN b [13]
              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-1"; "Z-3"] 1 (EXPAND_TAC "g"),4,8,7,10,11;
            !x.
                ~((if x = s then CHOICE (:B) else f x) = CHOICE (:B))
                ==> x IN a [14]
            proof
              let x be A;
              x = s
              ==> ~((if x = s then CHOICE (:B) else f x) = CHOICE (:B))
              ==> x IN a [15]
              proof
                assume x = s [16];
                ~((if x = s then CHOICE (:B) else f x) = CHOICE (:B))
                ==> x IN a [17]
                  by MIZ3_HOL_CONTEXT ["Z-0"; "Z-2"; "Z-1"; "Z-3"; "Z-4"] (ASM_REWRITE_TAC []),4,8,7,10,16;
              qed
                by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-1"; "Z-3"; ""] 1 (LABEL_ALL_TAC),4,8,7,10,16,17;
              ~(x = s)
              ==> ~((if x = s then CHOICE (:B) else f x) = CHOICE (:B))
              ==> x IN a [18]
              proof
                assume ~(x = s) [19];
                ~(f x = CHOICE (:B)) ==> x IN a [20]
                  by MIZ3_HOL_CONTEXT ["Z-0"; "Z-2"; "Z-1"; "Z-3"; "Z-4"] (ASM_MESON_TAC []),4,8,7,10,19;
                ~((if x = s then CHOICE (:B) else f x) = CHOICE (:B))
                ==> x IN a [21]
                  by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-1"; "Z-3"; "Z-4"] 1 (ASM_REWRITE_TAC []),4,8,7,10,19,20;
              qed
                by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-1"; "Z-3"; ""] 1 (LABEL_ALL_TAC),4,8,7,10,19,21;
            qed
              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-1"; "Z-3"] 2 (ASM_CASES_TAC (parse_term "(x:A) = s")),4,8,7,10,15,18;
            !x. ~(g x = CHOICE (:B)) ==> x IN a [22]
              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-1"; "Z-3"] 1 (EXPAND_TAC "g"),4,8,7,10,14;
            f s IN b [23]
              by MIZ3_HOL_CONTEXT ["Z-0"; "Z-2"; "Z-1"; "Z-3"] (ASM_MESON_TAC []),4,8,7,10;
            ((!x. x IN a ==> g x IN b) /\
             (!x. ~(g x = CHOICE (:B)) ==> x IN a)) /\
            f s IN b [24]
              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-1"; "Z-3"] 3 (REPEAT CONJ_TAC),4,8,7,10,13,22,23;
            (((!x. x IN a ==> g x IN b) /\
              (!x. ~(g x = CHOICE (:B)) ==> x IN a)) /\
             f s IN b) /\
            g,f s = g,f s [25]
              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-1"; "Z-3"] 1 (REWRITE_TAC []),4,8,7,10,24;
            ?v.
                (((!x. x IN a ==> g x IN b) /\
                  (!x. ~(g x = CHOICE (:B)) ==> x IN a)) /\
                 v IN b) /\
                g,f s = g,v [26]
              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-1"; "Z-3"] 1 (EXISTS_TAC (parse_term "(f:A->B) s")),4,8,7,10,25;
            ?u v.
                (((!x. x IN a ==> u x IN b) /\
                  (!x. ~(u x = CHOICE (:B)) ==> x IN a)) /\
                 v IN b) /\
                g,f s = u,v [27]
              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-1"; "Z-3"] 1 (EXISTS_TAC (parse_term "g:A->B")),4,8,7,10,26;
          qed
            by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-1"; ""] 1 (LABEL_ALL_TAC),4,8,7,10,27;
          ?u v.
              (((!x. x IN a ==> u x IN b) /\
                (!x. ~(u x = CHOICE (:B)) ==> x IN a)) /\
               v IN b) /\
              (\x. if x = s then CHOICE (:B) else f x),f s = u,v [28]
            by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-1"] 1 (ABBREV_TAC
  (parse_term
     "g = \\ x. (if (x=(s:A)) then (CHOICE (UNIV:B->bool)) else (f x)) ")),4,8,7,9;
        qed
          by MIZ3_HOL_BRANCHES ["Z-0"; ""; ""] 1 (LABEL_ALL_TAC),4,8,7,28;
        (!x. x IN a \/ x = s ==> f x IN b) /\
        (!x. ~(f x = CHOICE (:B)) ==> x IN a \/ x = s)
        ==> (?u v.
                 (((!x. x IN a ==> u x IN b) /\
                   (!x. ~(u x = CHOICE (:B)) ==> x IN a)) /\
                  v IN b) /\
                 (\x. if x = s then CHOICE (:B) else f x),f s = u,v) [29]
          by MIZ3_HOL_BRANCHES ["Z-0"] 1 (STRIP_TAC),4,6;
        (!x. x IN {y | y IN a \/ y = s} ==> f x IN b) /\
        (!x. x IN SUPP f ==> x IN {y | y IN a \/ y = s})
        ==> (?u v.
                 (((!x. x IN a ==> u x IN b) /\
                   (!x. x IN SUPP u ==> x IN a)) /\
                  v IN b) /\
                 (\x. if x = s then CHOICE (:B) else f x),f s = u,v) [30]
          by MIZ3_HOL_BRANCHES ["Z-0"] 1 (REWRITE_TAC [IN_ELIM_THM; SUPP]),4,29;
        (!x. x IN s INSERT a ==> f x IN b) /\ SUPP f SUBSET s INSERT a
        ==> (?u v.
                 (((!x. x IN a ==> u x IN b) /\ SUPP u SUBSET a) /\
                  v IN b) /\
                 (\x. if x = s then CHOICE (:B) else f x),f s = u,v) [31]
          by MIZ3_HOL_BRANCHES ["Z-0"] 1 (REWRITE_TAC [INSERT; SUBSET]),4,30;
      qed
        by MIZ3_HOL_BRANCHES ["Z-0"] 1 (REWRITE_TAC [FUN; IN_ELIM_THM]),4,31;
      !x.
          x IN FUN (s INSERT a) b
          ==> (\x'. if x' = s then CHOICE (:B) else x x'),x s IN
              {u,v' | u IN FUN a b /\ v' IN b} [32]
        by MIZ3_HOL_BRANCHES ["Z-0"] 1 (X_GEN_TAC (parse_term "(f:A->B)")),4,5;
      (!x.
           x IN
           (\f.
                (!x. x IN s INSERT a ==> f x IN b) /\
                (\x. ~(f x = CHOICE (:B))) SUBSET s INSERT a)
           ==> (\x'. if x' = s then CHOICE (:B) else x x'),x s IN
               {u,v' | u IN
                       (\f.
                            (!x. x IN a ==> f x IN b) /\
                            (\x. ~(f x = CHOICE (:B))) SUBSET a) /\
                       v' IN b})
      ==> (!x y.
               x IN
               (\f.
                    (!x. x IN s INSERT a ==> f x IN b) /\
                    (\x. ~(f x = CHOICE (:B))) SUBSET s INSERT a) /\
               y IN
               (\f.
                    (!x. x IN s INSERT a ==> f x IN b) /\
                    (\x. ~(f x = CHOICE (:B))) SUBSET s INSERT a) /\
               (\x'. if x' = s then CHOICE (:B) else x x'),x s =
               (\x. if x = s then CHOICE (:B) else y x),y s
               ==> x = y) [33]
      proof
        assume !x.
                   x IN
                   (\f.
                        (!x. x IN s INSERT a ==> f x IN b) /\
                        (\x. ~(f x = CHOICE (:B))) SUBSET s INSERT a)
                   ==> (\x'. if x' = s then CHOICE (:B) else x x'),x s IN
                       {u,v' | u IN
                               (\f.
                                    (!x. x IN a ==> f x IN b) /\
                                    (\x. ~(f x = CHOICE (:B))) SUBSET a) /\
                               v' IN b} [34];
        !f1 y.
            f1 IN
            (\f.
                 (!x. x IN s INSERT a ==> f x IN b) /\
                 (\x. ~(f x = CHOICE (:B))) SUBSET s INSERT a) /\
            y IN
            (\f.
                 (!x. x IN s INSERT a ==> f x IN b) /\
                 (\x. ~(f x = CHOICE (:B))) SUBSET s INSERT a) /\
            (\x. if x = s then CHOICE (:B) else f1 x),f1 s =
            (\x. if x = s then CHOICE (:B) else y x),y s
            ==> f1 = y [35]
        proof
          let f1 be A->B;
          !f2.
              f1 IN
              (\f.
                   (!x. x IN s INSERT a ==> f x IN b) /\
                   (\x. ~(f x = CHOICE (:B))) SUBSET s INSERT a) /\
              f2 IN
              (\f.
                   (!x. x IN s INSERT a ==> f x IN b) /\
                   (\x. ~(f x = CHOICE (:B))) SUBSET s INSERT a) /\
              (\x. if x = s then CHOICE (:B) else f1 x),f1 s =
              (\x. if x = s then CHOICE (:B) else f2 x),f2 s
              ==> f1 = f2 [36]
          proof
            let f2 be A->B;
            (!x. (s INSERT a) x ==> b (f1 x))
            ==> (\x. ~(f1 x = CHOICE (:B))) SUBSET s INSERT a
            ==> (!x. (s INSERT a) x ==> b (f2 x))
            ==> (\x. ~(f2 x = CHOICE (:B))) SUBSET s INSERT a
            ==> (\x. if x = s then CHOICE (:B) else f1 x),f1 s =
                (\x. if x = s then CHOICE (:B) else f2 x),f2 s
            ==> f1 = f2 [37]
            proof
              assume !x. (s INSERT a) x ==> b (f1 x) [38];
              assume (\x. ~(f1 x = CHOICE (:B))) SUBSET s INSERT a [39];
              assume !x. (s INSERT a) x ==> b (f2 x) [40];
              assume (\x. ~(f2 x = CHOICE (:B))) SUBSET s INSERT a [41];
              assume (\x. if x = s then CHOICE (:B) else f1 x),f1 s =
                     (\x. if x = s then CHOICE (:B) else f2 x),f2 s [42];
              !x. f1 x = f2 x [43]
              proof
                let x be A;
                x = s ==> f1 x = f2 x [44]
                proof
                  assume x = s [45];
                  f1 s = f2 s [46]
                    by MIZ3_HOL_CONTEXT ["Z-6"; "Z-7"] (ASM_MESON_TAC [PAIR; FST; SND]),42,45;
                  f1 x = f2 x [47]
                    by MIZ3_HOL_BRANCHES ["Z-6"; "Z-7"] 1 (ASM_REWRITE_TAC []),42,45,46;
                qed
                  by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; ""] 1 (LABEL_ALL_TAC),4,34,42,41,40,39,38,45,47;
                ~(x = s) ==> f1 x = f2 x [48]
                proof
                  assume ~(x = s) [49];
                  (\x. if x = s then CHOICE (:B) else f1 x) =
                  (\x. if x = s then CHOICE (:B) else f2 x)
                  ==> f1 x = f2 x [50]
                  proof
                    assume (\x. if x = s then CHOICE (:B) else f1 x) =
                           (\x. if x = s then CHOICE (:B) else f2 x) [51];
                    (x = s
                     ==> (if x = s then CHOICE (:B) else f1 x) =
                         CHOICE (:B)) /\
                    (~(x = s)
                     ==> (if x = s then CHOICE (:B) else f1 x) = f2 x)
                    ==> f1 x = f2 x [52]
                    proof
                      assume (x = s
                              ==> (if x = s then CHOICE (:B) else f1 x) =
                                  CHOICE (:B)) /\
                             (~(x = s)
                              ==> (if x = s then CHOICE (:B) else f1 x) =
                                  f2 x) [53];
                      x = s
                      ==> (T ==> CHOICE (:B) = CHOICE (:B)) /\
                          (~T ==> CHOICE (:B) = f2 x)
                      ==> f1 x = f2 x [54]
                      proof
                        assume x = s [55];
                        (T ==> CHOICE (:B) = CHOICE (:B)) /\
                        (~T ==> CHOICE (:B) = f2 x)
                        ==> f1 x = f2 x [56]
                          by MIZ3_HOL_CONTEXT ["Z-7"; "Z-0"] (ASM_MESON_TAC []),49,55;
                      qed
                        by MIZ3_HOL_BRANCHES ["Z-7"; ""] 1 (LABEL_ALL_TAC),49,55,56;
                      (F ==> f1 x = CHOICE (:B)) /\
                      (~F ==> f1 x = f2 x)
                      ==> f1 x = f2 x [57]
                        by MIZ3_HOL_CONTEXT ["Z-7"; "Z-0"] (ASM_MESON_TAC []),49,49;
                      (x = s
                       ==> (if x = s then CHOICE (:B) else f1 x) =
                           CHOICE (:B)) /\
                      (~(x = s)
                       ==> (if x = s then CHOICE (:B) else f1 x) = f2 x)
                      ==> f1 x = f2 x [58]
                        by MIZ3_HOL_BRANCHES ["Z-7"] 2 (COND_CASES_TAC),49,54,57;
                      f1 x = f2 x [59]
                        by MIZ3_HOL_BRANCHES ["Z-7"; "Z-0"] 1 (H_UNDISCH_TAC (HYP "0")),49,53,58;
                    qed
                      by MIZ3_HOL_BRANCHES ["Z-7"; ""] 1 (LABEL_ALL_TAC),49,53,59;
                    f1 x = f2 x [60] by MIZ3_HOL_BRANCHES ["Z-7"; "Z-0"] 1 (FIRST_X_ASSUM
  (fun th ->
     ASSUME_TAC
       (REWRITE_RULE [COND_ELIM_THM]
          (BETA_RULE (AP_THM th (parse_term "x:A")))))),49,51,52;
                  qed
                    by MIZ3_HOL_BRANCHES ["Z-7"; ""] 1 (LABEL_ALL_TAC),49,51,60;
                  f1 x = f2 x [61]
                    by MIZ3_HOL_BRANCHES ["Z-6"; "Z-7"] 1 (FIRST_X_ASSUM
  (fun th ->
     ASSUME_TAC
       (REWRITE_RULE [FST] (AP_TERM (parse_term "FST:((A->B)#B)->(A->B)") th)))),42,49,50;
                qed
                  by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; ""] 1 (LABEL_ALL_TAC),4,34,42,41,40,39,38,49,61;
              qed
                by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"] 2 (ASM_CASES_TAC (parse_term "(x:A) = s")),4,34,42,41,40,39,38,44,48;
            qed
              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"] 1 (MATCH_MP_TAC EQ_EXT),4,34,42,41,40,39,38,43;
            ((!x. (s INSERT a) x ==> b (f1 x)) /\
             (\x. ~(f1 x = CHOICE (:B))) SUBSET s INSERT a) /\
            ((!x. (s INSERT a) x ==> b (f2 x)) /\
             (\x. ~(f2 x = CHOICE (:B))) SUBSET s INSERT a) /\
            (\x. if x = s then CHOICE (:B) else f1 x),f1 s =
            (\x. if x = s then CHOICE (:B) else f2 x),f2 s
            ==> f1 = f2 [62]
              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (DISCH_ALL_TAC),4,34,37;
          qed
            by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (REWRITE_TAC [IN]),4,34,62;
        qed
          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (X_GEN_TAC (parse_term "f2:A->B")),4,34,36;
        !x y.
            x IN
            (\f.
                 (!x. x IN s INSERT a ==> f x IN b) /\
                 (\x. ~(f x = CHOICE (:B))) SUBSET s INSERT a) /\
            y IN
            (\f.
                 (!x. x IN s INSERT a ==> f x IN b) /\
                 (\x. ~(f x = CHOICE (:B))) SUBSET s INSERT a) /\
            (\x'. if x' = s then CHOICE (:B) else x x'),x s =
            (\x. if x = s then CHOICE (:B) else y x),y s
            ==> x = y [63]
          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (X_GEN_TAC (parse_term "f1:A->B")),4,34,35;
      qed by MIZ3_HOL_BRANCHES ["Z-0"; ""] 1 (LABEL_ALL_TAC),4,34,63;
      (!x.
           x IN FUN (s INSERT a) b
           ==> (\x'. if x' = s then CHOICE (:B) else x x'),x s IN
               {u,v' | u IN FUN a b /\ v' IN b})
      ==> (!x y.
               x IN FUN (s INSERT a) b /\
               y IN FUN (s INSERT a) b /\
               (\x'. if x' = s then CHOICE (:B) else x x'),x s =
               (\x. if x = s then CHOICE (:B) else y x),y s
               ==> x = y) [64]
        by MIZ3_HOL_BRANCHES ["Z-0"] 1 (REWRITE_TAC [FUN; SUPP]),4,33;
      (!x.
           (!x'. {y | a y \/ y = s} x' ==> b (x x')) /\
           (!x'. ~(x x' = CHOICE (:B)) ==> {y | a y \/ y = s} x')
           ==> (?u v.
                    (((!x. a x ==> b (u x)) /\
                      (!x. ~(u x = CHOICE (:B)) ==> a x)) /\
                     b v) /\
                    (\x'. if x' = s then CHOICE (:B) else x x'),x s =
                    u,v))
      ==> (!x.
               (?u v.
                    (((!x. a x ==> b (u x)) /\
                      (!x. ~(u x = CHOICE (:B)) ==> a x)) /\
                     b v) /\
                    x = u,v)
               ==> (?y.
                        ((!x. {y | a y \/ y = s} x ==> b (y x)) /\
                         (!x.
                              ~(y x = CHOICE (:B))
                              ==> {y | a y \/ y = s} x)) /\
                        (\x. if x = s then CHOICE (:B) else y x),y s =
                        x)) [65]
      proof
        assume !x.
                   (!x'. {y | a y \/ y = s} x' ==> b (x x')) /\
                   (!x'.
                        ~(x x' = CHOICE (:B)) ==> {y | a y \/ y = s} x')
                   ==> (?u v.
                            (((!x. a x ==> b (u x)) /\
                              (!x. ~(u x = CHOICE (:B)) ==> a x)) /\
                             b v) /\
                            (\x'. if x' = s then CHOICE (:B) else x x'),
                            x s =
                            u,v) [66];
        !p.
            (?u v.
                 (((!x. a x ==> b (u x)) /\
                   (!x. ~(u x = CHOICE (:B)) ==> a x)) /\
                  b v) /\
                 p = u,v)
            ==> (?y.
                     ((!x. {y | a y \/ y = s} x ==> b (y x)) /\
                      (!x.
                           ~(y x = CHOICE (:B))
                           ==> {y | a y \/ y = s} x)) /\
                     (\x. if x = s then CHOICE (:B) else y x),y s = p) [67]
        proof
          let p be (A->B)#B;
          !u.
              (?v.
                   (((!x. a x ==> b (u x)) /\
                     (!x. ~(u x = CHOICE (:B)) ==> a x)) /\
                    b v) /\
                   p = u,v)
              ==> (?y.
                       ((!x. {y | a y \/ y = s} x ==> b (y x)) /\
                        (!x.
                             ~(y x = CHOICE (:B))
                             ==> {y | a y \/ y = s} x)) /\
                       (\x. if x = s then CHOICE (:B) else y x),y s = p) [68]
          proof
            let u be A->B;
            assume ?v.
                       (((!x. a x ==> b (u x)) /\
                         (!x. ~(u x = CHOICE (:B)) ==> a x)) /\
                        b v) /\
                       p = u,v [69];
            !v.
                (((!x. a x ==> b (u x)) /\
                  (!x. ~(u x = CHOICE (:B)) ==> a x)) /\
                 b v) /\
                p = u,v
                ==> (?y.
                         ((!x. {y | a y \/ y = s} x ==> b (y x)) /\
                          (!x.
                               ~(y x = CHOICE (:B))
                               ==> {y | a y \/ y = s} x)) /\
                         (\x. if x = s then CHOICE (:B) else y x),y s =
                         p) [70]
            proof
              let v be B;
              assume (((!x. a x ==> b (u x)) /\
                       (!x. ~(u x = CHOICE (:B)) ==> a x)) /\
                      b v) /\
                     p = u,v [71];
              (!x. a x ==> b (u x))
              ==> (!x. ~(u x = CHOICE (:B)) ==> a x)
              ==> b v
              ==> p = u,v
              ==> (?y.
                       ((!x. {y | a y \/ y = s} x ==> b (y x)) /\
                        (!x.
                             ~(y x = CHOICE (:B))
                             ==> {y | a y \/ y = s} x)) /\
                       (\x. if x = s then CHOICE (:B) else y x),y s = p) [72]
              proof
                assume !x. a x ==> b (u x) [73];
                assume !x. ~(u x = CHOICE (:B)) ==> a x [74];
                assume b v [75];
                assume p = u,v [76];
                !t.
                    {y | a y \/ y = s} t
                    ==> b ((\x. if x = s then v else u x) t) [77]
                proof
                  let t be A;
                  a t \/ t = s
                  ==> (t = s ==> b v) /\ (~(t = s) ==> b (u t)) [78]
                    by MIZ3_HOL_CONTEXT ["Z-4"; "Z-2"] (ASM_MESON_TAC []),75,73;
                  {y | a y \/ y = s} t ==> b (if t = s then v else u t) [79]
                    by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-5"; "Z-4"; "Z-3"; "Z-2"] 1 (REWRITE_TAC [IN_ELIM_THM; COND_ELIM_THM]),4,66,76,75,74,73,78;
                qed
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-5"; "Z-4"; "Z-3"; "Z-2"] 1 (BETA_TAC)),4,66,76,75,74,73,79;
                !x.
                    {y | a y \/ y = s} x
                    ==> b ((\x. if x = s then v else u x) x) [80]
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-5"; "Z-4"; "Z-3"; "Z-2"] 1 (X_GEN_TAC (parse_term "t:A"))),4,66,76,75,74,73,77;
                !t.
                    ~((\x. if x = s then v else u x) t = CHOICE (:B))
                    ==> {y | a y \/ y = s} t [81]
                proof
                  let t be A;
                  t = s
                  ==> ~((if t = s then v else u t) = CHOICE (:B))
                  ==> a t \/ t = s [82]
                  proof
                    assume t = s [83];
                    ~((if t = s then v else u t) = CHOICE (:B))
                    ==> a t \/ t = s [84]
                      by MIZ3_HOL_CONTEXT ["Z-3"; "Z-6"] (ASM_REWRITE_TAC []),74,83;
                  qed
                    by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; ""] 1 (LABEL_ALL_TAC),4,66,76,75,74,73,83,84;
                  ~(t = s)
                  ==> ~((if t = s then v else u t) = CHOICE (:B))
                  ==> a t \/ t = s [85]
                  proof
                    assume ~(t = s) [86];
                    (~(u t = CHOICE (:B)) ==> a t)
                    ==> ~((if t = s then v else u t) = CHOICE (:B))
                    ==> a t \/ t = s [87]
                    proof
                      assume ~(u t = CHOICE (:B)) ==> a t [88];
                      ~((if t = s then v else u t) = CHOICE (:B))
                      ==> a t \/ t = s [89]
                        by MIZ3_HOL_CONTEXT ["Z-6"; "Z-0"] (ASM_SIMP_TAC
  [prove ((parse_term "~((t:A)=s) ==> ((t=s)=F)"), (MESON_TAC []))]),86,88;
                    qed
                      by MIZ3_HOL_BRANCHES ["Z-6"; ""] 1 (LABEL_ALL_TAC),86,88,89;
                    ~((if t = s then v else u t) = CHOICE (:B))
                    ==> a t \/ t = s [90]
                      by MIZ3_HOL_BRANCHES ["Z-3"; "Z-6"] 1 (FIRST_X_ASSUM (fun th -> ASSUME_TAC (SPEC (parse_term "t:A") th))),74,86,87;
                  qed
                    by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; ""] 1 (LABEL_ALL_TAC),4,66,76,75,74,73,86,90;
                  ~((if t = s then v else u t) = CHOICE (:B))
                  ==> a t \/ t = s [91]
                    by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-5"; "Z-4"; "Z-3"; "Z-2"] 2 (ASM_CASES_TAC (parse_term "(t:A) = s")),4,66,76,75,74,73,82,85;
                  ~((if t = s then v else u t) = CHOICE (:B))
                  ==> {y | a y \/ y = s} t [92]
                    by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-5"; "Z-4"; "Z-3"; "Z-2"] 1 (REWRITE_TAC [IN_ELIM_THM; COND_ELIM_THM]),4,66,76,75,74,73,91;
                qed
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-5"; "Z-4"; "Z-3"; "Z-2"] 1 (BETA_TAC)),4,66,76,75,74,73,92;
                !x.
                    ~((\x. if x = s then v else u x) x = CHOICE (:B))
                    ==> {y | a y \/ y = s} x [93]
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-5"; "Z-4"; "Z-3"; "Z-2"] 1 (X_GEN_TAC (parse_term "t:A"))),4,66,76,75,74,73,81;
                !t.
                    (\x.
                         if x = s
                         then CHOICE (:B)
                         else if x = s then v else u x)
                    t =
                    u t [94]
                proof
                  let t be A;
                  (t = s) = T
                  ==> (if t = s
                       then CHOICE (:B)
                       else if t = s then v else u t) =
                      u t [95]
                  proof
                    assume (t = s) = T [96];
                    CHOICE (:B) = u t [97]
                      by MIZ3_HOL_CONTEXT ["Z-0"; "Z-3"; "Z-1"] (ASM_MESON_TAC [IN]),4,74,96;
                    (if t = s
                     then CHOICE (:B)
                     else if t = s then v else u t) =
                    u t [98]
                      by MIZ3_HOL_BRANCHES ["Z-0"; "Z-3"; "Z-1"] 1 (ASM_REWRITE_TAC []),4,74,96,97;
                  qed
                    by MIZ3_HOL_BRANCHES ["Z-0"; "Z-3"; ""] 1 (LABEL_ALL_TAC),4,74,96,98;
                  (t = s) = F
                  ==> (if t = s
                       then CHOICE (:B)
                       else if t = s then v else u t) =
                      u t [99]
                  proof
                    assume (t = s) = F [100];
                    (if t = s
                     then CHOICE (:B)
                     else if t = s then v else u t) =
                    u t [101]
                      by MIZ3_HOL_CONTEXT ["Z-0"; "Z-3"; "Z-1"] (ASM_REWRITE_TAC []),4,74,100;
                  qed
                    by MIZ3_HOL_BRANCHES ["Z-0"; "Z-3"; ""] 1 (LABEL_ALL_TAC),4,74,100,101;
                  (if t = s
                   then CHOICE (:B)
                   else if t = s then v else u t) =
                  u t [102]
                    by MIZ3_HOL_BRANCHES ["Z-0"; "Z-3"] 2 (DISJ_CASES_TAC
  (prove ((parse_term "(((t:A)=s) <=> T) \\/ ((t=s) <=> F)"), (MESON_TAC [])))),4,74,95,99;
                qed
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES ["Z-0"; "Z-3"] 1 (BETA_TAC)),4,74,102;
                !x.
                    (\x.
                         if x = s
                         then CHOICE (:B)
                         else if x = s then v else u x)
                    x =
                    u x [103]
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES ["Z-0"; "Z-3"] 1 (X_GEN_TAC (parse_term "t:A"))),4,74,94;
                (\x.
                     if x = s
                     then CHOICE (:B)
                     else if x = s then v else u x) =
                u [104]
                  by MIZ3_HOL_BRANCHES ["Z-0"; "Z-3"] 1 (MATCH_MP_TAC EQ_EXT),4,74,103;
                ((,) :(A->B)->B->(A->B)#B)
                (\x.
                     if x = s
                     then CHOICE (:B)
                     else if x = s then v else u x) =
                ((,) :(A->B)->B->(A->B)#B) u [105]
                  by MIZ3_HOL_BRANCHES ["Z-0"; "Z-3"] 1 (AP_TERM_TAC),4,74,104;
                (\x.
                     if x = s
                     then CHOICE (:B)
                     else if x = s then v else u x),
                v =
                u,v [106]
                  by MIZ3_HOL_BRANCHES ["Z-0"; "Z-3"] 1 (AP_THM_TAC),4,74,105;
                (\x.
                     if x = s
                     then CHOICE (:B)
                     else if x = s then v else u x),
                (if s = s then v else u s) =
                u,v [107]
                  by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-5"; "Z-4"; "Z-3"; "Z-2"] 1 (REWRITE_TAC []),4,66,76,75,74,73,106;
                (\x.
                     if x = s
                     then CHOICE (:B)
                     else (\x. if x = s then v else u x) x),
                (\x. if x = s then v else u x) s =
                u,v [108]
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-5"; "Z-4"; "Z-3"; "Z-2"] 1 (BETA_TAC)),4,66,76,75,74,73,107;
                ((!x.
                      {y | a y \/ y = s} x
                      ==> b ((\x. if x = s then v else u x) x)) /\
                 (!x.
                      ~((\x. if x = s then v else u x) x = CHOICE (:B))
                      ==> {y | a y \/ y = s} x)) /\
                (\x.
                     if x = s
                     then CHOICE (:B)
                     else (\x. if x = s then v else u x) x),
                (\x. if x = s then v else u x) s =
                u,v [109]
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-5"; "Z-4"; "Z-3"; "Z-2"] 3 (REPEAT CONJ_TAC)),4,66,76,75,74,73,80,93,108;
                ?y.
                    ((!x. {y | a y \/ y = s} x ==> b (y x)) /\
                     (!x.
                          ~(y x = CHOICE (:B)) ==> {y | a y \/ y = s} x)) /\
                    (\x. if x = s then CHOICE (:B) else y x),y s = u,v [110]
                  by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-5"; "Z-4"; "Z-3"; "Z-2"] 1 (EXISTS_TAC (parse_term "\\ (x:A). if (x = s) then (v:B) else (u x)")),4,66,76,75,74,73,109;
              qed
                by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-5"; "Z-4"; "Z-3"; "Z-2"] 1 (ASM_REWRITE_TAC []),4,66,76,75,74,73,110;
              (((!x. a x ==> b (u x)) /\
                (!x. ~(u x = CHOICE (:B)) ==> a x)) /\
               b v) /\
              p = u,v
              ==> (?y.
                       ((!x. {y | a y \/ y = s} x ==> b (y x)) /\
                        (!x.
                             ~(y x = CHOICE (:B))
                             ==> {y | a y \/ y = s} x)) /\
                       (\x. if x = s then CHOICE (:B) else y x),y s = p) [111]
                by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (DISCH_ALL_TAC),4,66,72;
              ?y.
                  ((!x. {y | a y \/ y = s} x ==> b (y x)) /\
                   (!x. ~(y x = CHOICE (:B)) ==> {y | a y \/ y = s} x)) /\
                  (\x. if x = s then CHOICE (:B) else y x),y s = p [112]
                by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"] 1 (FIRST_X_ASSUM MP_TAC),4,66,71,111;
            qed
              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; ""] 1 (LABEL_ALL_TAC),4,66,71,112;
            (?v.
                 (((!x. a x ==> b (u x)) /\
                   (!x. ~(u x = CHOICE (:B)) ==> a x)) /\
                  b v) /\
                 p = u,v)
            ==> (?y.
                     ((!x. {y | a y \/ y = s} x ==> b (y x)) /\
                      (!x.
                           ~(y x = CHOICE (:B))
                           ==> {y | a y \/ y = s} x)) /\
                     (\x. if x = s then CHOICE (:B) else y x),y s = p) [113]
              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (DISCH_THEN CHOOSE_TAC),4,66,70;
            ?y.
                ((!x. {y | a y \/ y = s} x ==> b (y x)) /\
                 (!x. ~(y x = CHOICE (:B)) ==> {y | a y \/ y = s} x)) /\
                (\x. if x = s then CHOICE (:B) else y x),y s = p [114]
              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"] 1 (FIRST_X_ASSUM (fun th -> MP_TAC th)),4,66,69,113;
          qed
            by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; ""] 1 (LABEL_ALL_TAC),4,66,69,114;
        qed
          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (DISCH_THEN CHOOSE_TAC),4,66,68;
      qed
        by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (X_GEN_TAC (parse_term "p:(A->B)#B")),4,66,67;
      (!x.
           (!x'. x' IN s INSERT a ==> x x' IN b) /\
           (\x'. ~(x x' = CHOICE (:B))) SUBSET s INSERT a
           ==> (?u v.
                    (((!x. x IN a ==> u x IN b) /\
                      (\x. ~(u x = CHOICE (:B))) SUBSET a) /\
                     v IN b) /\
                    (\x'. if x' = s then CHOICE (:B) else x x'),x s =
                    u,v))
      ==> (!x.
               (?u v.
                    (((!x. x IN a ==> u x IN b) /\
                      (\x. ~(u x = CHOICE (:B))) SUBSET a) /\
                     v IN b) /\
                    x = u,v)
               ==> (?y.
                        ((!x. x IN s INSERT a ==> y x IN b) /\
                         (\x. ~(y x = CHOICE (:B))) SUBSET s INSERT a) /\
                        (\x. if x = s then CHOICE (:B) else y x),y s =
                        x)) [115]
        by MIZ3_HOL_BRANCHES ["Z-0"] 1 (REWRITE_TAC [IN; INSERT; SUBSET]),4,65;
      (!x.
           x IN FUN (s INSERT a) b
           ==> (\x'. if x' = s then CHOICE (:B) else x x'),x s IN
               {u,v' | u IN FUN a b /\ v' IN b})
      ==> (!x.
               x IN {u,v' | u IN FUN a b /\ v' IN b}
               ==> (?y.
                        y IN FUN (s INSERT a) b /\
                        (\x. if x = s then CHOICE (:B) else y x),y s =
                        x)) [116]
        by MIZ3_HOL_BRANCHES ["Z-0"] 1 (REWRITE_TAC [FUN; SUPP; IN_ELIM_THM]),4,115;
      (!x.
           x IN FUN (s INSERT a) b
           ==> (\x'. if x' = s then CHOICE (:B) else x x'),x s IN
               {u,v' | u IN FUN a b /\ v' IN b}) /\
      ((!x.
            x IN FUN (s INSERT a) b
            ==> (\x'. if x' = s then CHOICE (:B) else x x'),x s IN
                {u,v' | u IN FUN a b /\ v' IN b})
       ==> (!x y.
                x IN FUN (s INSERT a) b /\
                y IN FUN (s INSERT a) b /\
                (\x'. if x' = s then CHOICE (:B) else x x'),x s =
                (\x. if x = s then CHOICE (:B) else y x),y s
                ==> x = y)) /\
      ((!x.
            x IN FUN (s INSERT a) b
            ==> (\x'. if x' = s then CHOICE (:B) else x x'),x s IN
                {u,v' | u IN FUN a b /\ v' IN b})
       ==> (!x.
                x IN {u,v' | u IN FUN a b /\ v' IN b}
                ==> (?y.
                         y IN FUN (s INSERT a) b /\
                         (\x. if x = s then CHOICE (:B) else y x),y s =
                         x))) [117]
        by MIZ3_HOL_BRANCHES ["Z-0"] 3 (REPEAT CONJ_TAC),4,32,64,116;
      ((!x.
            x IN FUN (s INSERT a) b
            ==> (\x'. if x' = s then CHOICE (:B) else x x'),x s IN
                {u,v' | u IN FUN a b /\ v' IN b}) /\
       (!x y.
            x IN FUN (s INSERT a) b /\
            y IN FUN (s INSERT a) b /\
            (\x'. if x' = s then CHOICE (:B) else x x'),x s =
            (\x. if x = s then CHOICE (:B) else y x),y s
            ==> x = y)) /\
      (!x.
           x IN FUN (s INSERT a) b
           ==> (\x'. if x' = s then CHOICE (:B) else x x'),x s IN
               {u,v' | u IN FUN a b /\ v' IN b}) /\
      (!x.
           x IN {u,v' | u IN FUN a b /\ v' IN b}
           ==> (?y.
                    y IN FUN (s INSERT a) b /\
                    (\x. if x = s then CHOICE (:B) else y x),y s = x)) [118]
        by MIZ3_HOL_BRANCHES ["Z-0"] 1 (TAUT_TAC
  (parse_term "(A /\\ (A ==> B) /\\ (A ==>C))  ==> ((A/\\ B) /\\ (A /\\ C))")),4,117;
      BIJ (\f. (\x. if x = s then CHOICE (:B) else f x),f s)
      (FUN (s INSERT a) b)
      {u,v' | u IN FUN a b /\ v' IN b} [119]
        by MIZ3_HOL_BRANCHES ["Z-0"] 1 (REWRITE_TAC [BIJ; INJ; SURJ]),4,118;
      ?F. BIJ F (FUN (s INSERT a) b) {u,v' | u IN FUN a b /\ v' IN b} [120]
        by MIZ3_HOL_BRANCHES ["Z-0"] 1 (EXISTS_TAC
  (parse_term
     "\\ f. ((\\ x. (if (x=(s:A)) then (CHOICE (UNIV:B->bool)) else (f x))),(f s))")),4,119;
    qed by MIZ3_HOL_BRANCHES [""] 1 (LABEL_ALL_TAC),4,120;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}))]);;
(* }}} *)

let CARD_DELETE_CHOICE = prove_by_refinement(
  `!(a:(A->bool)). ((FINITE a) /\ (~(a=EMPTY))) ==>
   (SUC (CARD (a DELETE (CHOICE a))) = (CARD a))`,
(* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:1594:4:CARD_DELETE_CHOICE:0", {miz|!(a:A->bool). (FINITE a /\ ~(a = {}) ==> SUC (CARD (a DELETE CHOICE a)) = CARD a)
proof
  let a be A->bool;
  assume FINITE a /\ ~(a = {}) [hyp];
  ~(CARD a = 0) [sufficient3] by ASM_MESON_TAC [HAS_SIZE_0; HAS_SIZE], hyp;
  SUC (CARD a - 1) = CARD a [sufficient2] by MATCH_MP_TAC (ARITH_RULE `~(x=0) ==> (SUC (x -| 1) = x)`), sufficient3;
  SUC (if CHOICE a IN a then CARD a - 1 else CARD a) = CARD a [sufficient] by ASM_SIMP_TAC [CHOICE_DEF], hyp, sufficient2;
qed by ASM_SIMP_TAC [CARD_DELETE], hyp, sufficient;
|miz}))]);;
(* }}} *)


(*
let dets_flag = ref true;;
dets_flag:= !labels_flag;;
*)


labels_flag:=false;;

(* Law of cardinals |B^A| = |B|^|A| *)
let FUN_SIZE = prove_by_refinement(
  `!b a. (FINITE (a:A->bool)) /\ (FINITE (b:B->bool))
          ==> ((FUN a b) HAS_SIZE ((CARD b) EXP (CARD a)))`,
(* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:1618:4:FUN_SIZE:0", {miz|!(b :B->bool) (a :A->bool).
    FINITE (a :A->bool) /\ FINITE (b :B->bool)
    ==> FUN (a :A->bool) (b :B->bool) HAS_SIZE
        CARD (b :B->bool) EXP CARD (a :A->bool) [1]
proof
  let b be B->bool;
  !(a :A->bool).
      CARD (a :A->bool) = 0
      ==> FINITE (a :A->bool) /\ FINITE b
      ==> FUN (a :A->bool) b HAS_SIZE CARD b EXP CARD (a :A->bool) [2]
  proof
    let a be A->bool;
    FINITE a ==> FINITE b ==> CARD a = 0 ==> FUN a b HAS_SIZE CARD b EXP CARD a [3]
    proof
      assume FINITE a [4];
      assume FINITE b [5];
      assume CARD a = 0 [6];
      a = {} [7]
        by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"] (ASM_REWRITE_TAC [GSYM HAS_SIZE_0; HAS_SIZE]),6,5,4;
      a = {} ==> FUN a b HAS_SIZE 1 [8]
      proof
        assume a = {} [9];
        (FINITE :((A->B)->bool)->bool) {(\u. CHOICE (:B))} [10]
          by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"; ""] (REWRITE_TAC [FINITE_SING]),6,5,4,9;
        ?(x :A->B). {(\u. CHOICE (:B))} = {(x :A->B)} [11]
          by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"; ""] (MESON_TAC []),6,5,4,9;
        (SING :((A->B)->bool)->bool) {(\u. CHOICE (:B))} [12]
          by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""] 1 (REWRITE_TAC [SING]),6,5,4,9,11;
        (CARD :((A->B)->bool)->num) {(\u. CHOICE (:B))} = 1 [13]
          by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""] 1 (MATCH_MP_TAC CARD_SING),6,5,4,9,12;
        (FINITE :((A->B)->bool)->bool) {(\u. CHOICE (:B))} /\
        (CARD :((A->B)->bool)->num) {(\u. CHOICE (:B))} = 1 [14]
          by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""] 2 (CONJ_TAC),6,5,4,9,10,13;
      qed
        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""] 1 (ASM_REWRITE_TAC [HAS_SIZE; DOMAIN_EMPTY]),6,5,4,9,14;
      FUN a b HAS_SIZE 1 [15]
        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"] 2 (SUBGOAL_THEN (parse_term "(a:A->bool) = EMPTY") ASSUME_TAC),6,5,4,7,8;
      FUN a b HAS_SIZE CARD b EXP 0 [16]
        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"] 1 (REWRITE_TAC [EXP]),6,5,4,15;
    qed
      by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"] 1 (ASM_REWRITE_TAC []),6,5,4,16;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),3;
  !n.
      (!(a :A->bool).
           CARD (a :A->bool) = n
           ==> FINITE (a :A->bool) /\ FINITE b
           ==> FUN (a :A->bool) b HAS_SIZE CARD b EXP CARD (a :A->bool))
      ==> (!(a :A->bool).
               CARD (a :A->bool) = SUC n
               ==> FINITE (a :A->bool) /\ FINITE b
               ==> FUN (a :A->bool) b HAS_SIZE
                   CARD b EXP CARD (a :A->bool)) [17]
  proof
    let n be num;
    assume !(a :A->bool).
               CARD (a :A->bool) = n
               ==> FINITE (a :A->bool) /\ FINITE b
               ==> FUN (a :A->bool) b HAS_SIZE
                   CARD b EXP CARD (a :A->bool) [18];
    !(a :A->bool).
    CARD (a :A->bool) = SUC n
    ==> FINITE (a :A->bool) /\ FINITE b
    ==> FUN (a :A->bool) b HAS_SIZE CARD b EXP CARD (a :A->bool) [19]
    proof
      let a be A->bool;
      (CARD (a DELETE CHOICE a) = n
       ==> FINITE (a DELETE CHOICE a) /\ FINITE b
       ==> FUN (a DELETE CHOICE a) b HAS_SIZE
           CARD b EXP CARD (a DELETE CHOICE a))
      ==> CARD a = SUC n
      ==> FINITE a /\ FINITE b
      ==> FUN a b HAS_SIZE CARD b EXP CARD a [20]
      proof
        assume CARD (a DELETE CHOICE a) = n
               ==> FINITE (a DELETE CHOICE a) /\ FINITE b
               ==> FUN (a DELETE CHOICE a) b HAS_SIZE
                   CARD b EXP CARD (a DELETE CHOICE a) [21];
        FINITE a
        ==> FINITE b
        ==> CARD a = SUC n
        ==> FUN a b HAS_SIZE CARD b EXP CARD a [22]
        proof
          assume FINITE a [23];
          assume FINITE b [24];
          assume CARD a = SUC n [25];
          (!x. x = SUC n ==> ~(x = 0)) ==> ~(a = {}) [26]
          proof
            assume !x. x = SUC n ==> ~(x = 0) [27];
            ~(FINITE a /\ CARD a = 0) [28]
              by MIZ3_HOL_CONTEXT ["Z-3"; "Z-2"; "Z-1"; "Z-0"; ""] (ASM_MESON_TAC []),21,25,24,23,27;
          qed
            by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"; ""] 1 (REWRITE_TAC [GSYM HAS_SIZE_0; HAS_SIZE]),21,25,24,23,27,28;
          ~(a = {}) [29]
            by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (ASSUME_TAC (ARITH_RULE (parse_term "!x. (x = (SUC n)) ==> (~(x = 0))"))),21,25,24,23,26;
          CHOICE a IN a [30]
            by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (MATCH_MP_TAC CHOICE_DEF),21,25,24,23,29;
          CHOICE a IN a
          ==> (if CHOICE a IN a then SUC n - 1 else SUC n) = n [31]
          proof
            assume CHOICE a IN a [32];
            SUC n - 1 = n [33]
              by MIZ3_HOL_CONTEXT ["Z-3"; "Z-2"; "Z-1"; "Z-0"; ""] (MESON_TAC [ARITH_RULE (parse_term "!n. (SUC n -| 1) = n")]),21,25,24,23,32;
          qed
            by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"; ""] 1 (ASM_REWRITE_TAC []),21,25,24,23,32,33;
          (if CHOICE a IN a then SUC n - 1 else SUC n) = n [34]
            by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"] 2 (SUBGOAL_THEN (parse_term "CHOICE (a:A->bool) IN a") ASSUME_TAC),21,25,24,23,30,31;
          CARD (a DELETE CHOICE a) = n [35]
            by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (ASM_SIMP_TAC [CARD_DELETE]),21,25,24,23,34;
          CARD (a DELETE CHOICE a) = n
          ==> FUN a b HAS_SIZE CARD b EXP CARD a [36]
          proof
            assume CARD (a DELETE CHOICE a) = n [37];
            (FINITE (a DELETE CHOICE a) /\ FINITE b
             ==> FUN (a DELETE CHOICE a) b HAS_SIZE
                 CARD b EXP CARD (a DELETE CHOICE a))
            ==> FUN a b HAS_SIZE CARD b EXP CARD a [38]
            proof
              assume FINITE (a DELETE CHOICE a) /\ FINITE b
                     ==> FUN (a DELETE CHOICE a) b HAS_SIZE
                         CARD b EXP CARD (a DELETE CHOICE a) [39];
              FUN (a DELETE CHOICE a) b HAS_SIZE
              CARD b EXP CARD (a DELETE CHOICE a) [40]
                by MIZ3_HOL_CONTEXT ["Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-4"; ""] (ASM_MESON_TAC [FINITE_DELETE]),21,25,24,23,37,39;
              FUN (a DELETE CHOICE a) b HAS_SIZE
              CARD b EXP CARD (a DELETE CHOICE a)
              ==> FUN a b HAS_SIZE CARD b EXP CARD a [41]
              proof
                assume FUN (a DELETE CHOICE a) b HAS_SIZE
                       CARD b EXP CARD (a DELETE CHOICE a) [42];
                (~(CHOICE a IN a DELETE CHOICE a)
                 ==> (?F.
                          BIJ F
                          (FUN (CHOICE a INSERT (a DELETE CHOICE a)) b)
                          {u,v' | u IN FUN (a DELETE CHOICE a) b /\
                                  v' IN b}))
                ==> FUN a b HAS_SIZE CARD b EXP CARD a [43]
                proof
                  assume ~(CHOICE a IN a DELETE CHOICE a)
                         ==> (?F.
                                  BIJ F
                                  (FUN
                                   (CHOICE a INSERT
                                    (a DELETE CHOICE a))
                                  b)
                                  {u,v' | u IN
                                          FUN (a DELETE CHOICE a) b /\
                                          v' IN b}) [44];
                  ~(a = {})
                  ==> (?F.
                           BIJ F
                           (FUN (CHOICE a INSERT (a DELETE CHOICE a))
                           b)
                           {u,v' | u IN FUN (a DELETE CHOICE a) b /\
                                   v' IN b})
                  ==> FUN a b HAS_SIZE CARD b EXP CARD a [45]
                  proof
                    assume ~(a = {}) [46];
                    !F'.
                        BIJ F' (FUN a b)
                        {u,v' | u IN FUN (a DELETE CHOICE a) b /\
                                v' IN b}
                        ==> FUN a b HAS_SIZE CARD b EXP SUC n [47]
                    proof
                      let F' be (A->B)->(A->B)#B;
                      assume BIJ F' (FUN a b)
                             {u,v' | u IN FUN (a DELETE CHOICE a) b /\
                                     v' IN b} [48];
                      FINITE (FUN (a DELETE CHOICE a) b) [49]
                        by MIZ3_HOL_CONTEXT ["Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-7"; "Z-6"; ""; ""] (ASM_MESON_TAC [HAS_SIZE]),21,25,24,23,37,39,42,46,48;
                      FINITE (FUN (a DELETE CHOICE a) b) /\ FINITE b [50]
                        by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-7"; "Z-6"; ""; ""] 1 (ASM_REWRITE_TAC []),21,25,24,23,37,39,42,46,48,49;
                      FINITE
                      {u,v' | u IN FUN (a DELETE CHOICE a) b /\ v' IN b} [51]
                        by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-7"; "Z-6"; ""; ""] 1 (MATCH_MP_TAC FINITE_PRODUCT),21,25,24,23,37,39,42,46,48,50;
                      FINITE
                      {u,v' | u IN FUN (a DELETE CHOICE a) b /\ v' IN b} /\
                      BIJ F' (FUN a b)
                      {u,v' | u IN FUN (a DELETE CHOICE a) b /\ v' IN b} [52]
                        by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-7"; "Z-6"; ""; ""] 1 (ASM_REWRITE_TAC []),21,25,24,23,37,39,42,46,48,51;
                      ?f.
                          FINITE
                          {u,v' | u IN FUN (a DELETE CHOICE a) b /\
                                  v' IN b} /\
                          BIJ f (FUN a b)
                          {u,v' | u IN FUN (a DELETE CHOICE a) b /\
                                  v' IN b} [53]
                        by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-7"; "Z-6"; ""; ""] 1 (EXISTS_TAC (parse_term "F':(A->B)->((A->B)#B)")),21,25,24,23,37,39,42,46,48,52;
                      ?(b' :(A->B)#B->bool) f.
                          FINITE (b' :(A->B)#B->bool) /\
                          BIJ f (FUN a b) (b' :(A->B)#B->bool) [54]
                        by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-7"; "Z-6"; ""; ""] 1 (EXISTS_TAC
  (parse_term "{u,v | (u:A->B) IN FUN (a DELETE CHOICE a) b /\\ (v:B) IN b}")),21,25,24,23,37,39,42,46,48,53;
                      FINITE (FUN a b) [55]
                        by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-7"; "Z-6"; ""; ""] 1 (MATCH_MP_TAC
  (SPEC (parse_term "FUN (a:A->bool) (b:B->bool)")
     (PINST
        [((parse_type "A->B"), (parse_type "A"));
        ((parse_type "(A->B)#B"), (parse_type "B"))] [] FINITE_BIJ2))),21,25,24,23,37,39,42,46,48,54;
                      FINITE (FUN a b)
                      ==> FINITE (FUN a b) /\
                          CARD (FUN a b) = CARD b EXP SUC n [56]
                      proof
                        assume FINITE (FUN a b) [57];
                        FINITE (FUN a b) /\
                        BIJ F' (FUN a b)
                        {u,v' | u IN FUN (a DELETE CHOICE a) b /\
                                v' IN b} [58]
                          by MIZ3_HOL_CONTEXT ["Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-7"; "Z-6"; ""; ""; ""] (ASM_REWRITE_TAC []),21,25,24,23,37,39,42,46,48,57;
                        ?f.
                            FINITE (FUN a b) /\
                            BIJ f (FUN a b)
                            {u,v' | u IN FUN (a DELETE CHOICE a) b /\
                                    v' IN b} [59]
                          by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-7"; "Z-6"; ""; ""; ""] 1 (EXISTS_TAC (parse_term "F':(A->B)->((A->B)#B)")),21,25,24,23,37,39,42,46,48,57,58;
                        CARD (FUN a b) =
                        CARD
                        {u,v' | u IN FUN (a DELETE CHOICE a) b /\
                                v' IN b} [60]
                          by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-7"; "Z-6"; ""; ""; ""] 1 (MATCH_MP_TAC BIJ_CARD),21,25,24,23,37,39,42,46,48,57,59;
                        CARD (FUN a b) =
                        CARD
                        {u,v' | u IN FUN (a DELETE CHOICE a) b /\
                                v' IN b}
                        ==> CARD (FUN a b) = CARD b EXP SUC n [61]
                        proof
                          assume CARD (FUN a b) =
                                 CARD
                                 {u,v' | u IN FUN (a DELETE CHOICE a) b /\
                                         v' IN b} [62];
                          FINITE (a DELETE CHOICE a) [63]
                            by MIZ3_HOL_CONTEXT ["Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-7"; "Z-6"; ""; ""; ""; ""] (ASM_MESON_TAC [FINITE_DELETE]),21,25,24,23,37,39,42,46,48,57,62;
                          FINITE (a DELETE CHOICE a)
                          ==> CARD
                              {u,v' | u IN FUN (a DELETE CHOICE a) b /\
                                      v' IN b} =
                              CARD b EXP SUC n [64]
                          proof
                            assume FINITE (a DELETE CHOICE a) [65];
                            FUN (a DELETE CHOICE a) b HAS_SIZE
                            CARD b EXP CARD (a DELETE CHOICE a)
                            ==> FINITE (FUN (a DELETE CHOICE a) b) /\
                                CARD (FUN (a DELETE CHOICE a) b) =
                                CARD b EXP CARD (a DELETE CHOICE a)
                            ==> CARD
                                {u,v' | u IN FUN (a DELETE CHOICE a) b /\
                                        v' IN b} =
                                CARD b EXP SUC n [66]
                            proof
                              assume FUN (a DELETE CHOICE a) b HAS_SIZE
                                     CARD b EXP
                                     CARD (a DELETE CHOICE a) [67];
                              assume FINITE (FUN (a DELETE CHOICE a) b) /\
                                     CARD (FUN (a DELETE CHOICE a) b) =
                                     CARD b EXP
                                     CARD (a DELETE CHOICE a) [68];
                              CARD b EXP n * CARD b = CARD b EXP SUC n [69]
                                by MIZ3_HOL_CONTEXT ["Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-7"; "Z-6"; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [EXP; MULT_AC]),21,25,24,23,37,39,67,46,48,57,62,65,68,67;
                            qed
                              by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-7"; "Z-6"; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [CARD_PRODUCT]),21,25,24,23,37,39,67,46,48,57,62,65,68,67,69;
                            CARD
                            {u,v' | u IN FUN (a DELETE CHOICE a) b /\
                                    v' IN b} =
                            CARD b EXP SUC n [70]
                              by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-7"; "Z-6"; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM
  (fun th -> then_ (ASSUME_TAC (REWRITE_RULE [HAS_SIZE] th)) (ASSUME_TAC th))),21,25,24,23,37,39,42,46,48,57,62,65,42,66;
                          qed by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-7"; "Z-6"; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(FUN ((a:A->bool) DELETE CHOICE a) (b:B->bool)) HAS_SIZE (CARD b **| (CARD (a DELETE CHOICE a)))")
  ASSUME_TAC),21,25,24,23,37,39,42,46,48,57,62,65,42,70;
                          CARD
                          {u,v' | u IN FUN (a DELETE CHOICE a) b /\
                                  v' IN b} =
                          CARD b EXP SUC n [71]
                            by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-7"; "Z-6"; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "FINITE (a DELETE CHOICE (a:A->bool))") ASSUME_TAC),21,25,24,23,37,39,42,46,48,57,62,63,64;
                        qed
                          by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-7"; "Z-6"; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),21,25,24,23,37,39,42,46,48,57,62,71;
                        CARD (FUN a b) = CARD b EXP SUC n [72] by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-7"; "Z-6"; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "CARD (FUN (a:A->bool) (b:B->bool)) = (CARD {u,v | (u:A->B) IN FUN (a DELETE CHOICE a) b /\\ (v:B) IN b})")
  ASSUME_TAC),21,25,24,23,37,39,42,46,48,57,60,61;
                      qed
                        by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-7"; "Z-6"; ""; ""; ""] 1 (ASM_REWRITE_TAC []),21,25,24,23,37,39,42,46,48,57,72;
                      FINITE (FUN a b) /\
                      CARD (FUN a b) = CARD b EXP SUC n [73]
                        by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-7"; "Z-6"; ""; ""] 2 (SUBGOAL_THEN (parse_term "FINITE (FUN (a:A->bool) (b:B->bool))") ASSUME_TAC),21,25,24,23,37,39,42,46,48,55,56;
                    qed
                      by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-7"; "Z-6"; ""; ""] 1 (REWRITE_TAC [HAS_SIZE]),21,25,24,23,37,39,42,46,48,73;
                    (?F.
                         BIJ F (FUN a b)
                         {u,v' | u IN FUN (a DELETE CHOICE a) b /\
                                 v' IN b})
                    ==> FUN a b HAS_SIZE CARD b EXP SUC n [74]
                      by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-7"; "Z-6"; ""] 1 (DISCH_THEN CHOOSE_TAC),21,25,24,23,37,39,42,46,47;
                  qed
                    by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-7"; "Z-6"; ""] 1 (ASM_SIMP_TAC [INSERT_DELETE; CHOICE_DEF]),21,25,24,23,37,39,42,46,74;
                  (?F.
                       BIJ F
                       (FUN (CHOICE a INSERT (a DELETE CHOICE a)) b)
                       {u,v' | u IN FUN (a DELETE CHOICE a) b /\
                               v' IN b})
                  ==> FUN a b HAS_SIZE CARD b EXP CARD a [75]
                    by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-7"; "Z-6"] 2 (SUBGOAL_THEN (parse_term "~((a:A->bool) = EMPTY)") ASSUME_TAC),21,25,24,23,37,39,42,29,45;
                  (~(CHOICE a IN a DELETE CHOICE a)
                   ==> (?F.
                            BIJ F
                            (FUN (CHOICE a INSERT (a DELETE CHOICE a))
                            b)
                            {u,v' | u IN FUN (a DELETE CHOICE a) b /\
                                    v' IN b}))
                  ==> FUN a b HAS_SIZE CARD b EXP CARD a [76]
                    by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-7"; "Z-6"] 1 (REWRITE_TAC [IN_DELETE]),21,25,24,23,37,39,42,75;
                  FUN a b HAS_SIZE CARD b EXP CARD a [77]
                    by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-7"; "Z-6"; "Z-5"] 1 (H_UNDISCH_TAC (HYP "5")),21,25,24,23,37,39,42,44,76;
                qed
                  by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-4"; ""; ""; ""] 1 (LABEL_ALL_TAC),21,25,24,23,37,39,42,44,77;
              qed
                by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-4"; ""; ""] 1 (ASSUME_TAC
  (SPECL
     [parse_term "((a:A->bool) DELETE (CHOICE a))";
     parse_term "b:B->bool";
     parse_term "(CHOICE (a:A->bool))"] DOMAIN_INSERT)),21,25,24,23,37,39,42,43;
            qed by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-4"; ""] 2 (SUBGOAL_THEN
  (parse_term
     "FUN ((a:A->bool) DELETE CHOICE a) (b:B->bool) HAS_SIZE CARD b **| CARD (a DELETE CHOICE a)")
  ASSUME_TAC),21,25,24,23,37,39,40,41;
            FUN a b HAS_SIZE CARD b EXP CARD a [78]
              by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-4"] 1 (H_MATCH_MP (HYP "3") (HYP "4")),21,25,24,23,37,38;
          qed
            by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"; ""] 1 (LABEL_ALL_TAC),21,25,24,23,37,78;
        qed by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"] 2 (SUBGOAL_THEN (parse_term "CARD ((a:A->bool) DELETE (CHOICE a)) = n")
  ASSUME_TAC),21,25,24,23,35,36;
      qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_ALL_TAC),21,22;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM
  (fun th ->
     ASSUME_TAC (SPEC (parse_term "(a:A->bool) DELETE (CHOICE a)") th))),18,20;
  qed by MIZ3_HOL_BRANCHES [""] 1 (GEN_TAC),18,19;
  !n (a :A->bool).
      CARD (a :A->bool) = n
      ==> FINITE (a :A->bool) /\ FINITE b
      ==> FUN (a :A->bool) b HAS_SIZE CARD b EXP CARD (a :A->bool) [79]
    by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,17;
qed
  by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (SPEC (parse_term "CARD:(A->bool)->num")
     (INST_TYPE [((parse_type "A->bool"), (parse_type "A"))] NUM_INTRO))),79;
|miz}))]);;
(* }}} *)

labels_flag:= true;;


(* ------------------------------------------------------------------ *)
(* ------------------------------------------------------------------ *)



(* Definitions in math tend to be n-tuples of data.  Let's make it
   easy to pick out the individual components of a definition *)

(* pick out the rest of n-tuples. Indexing consistent with lib.drop *)
let drop0 = new_definition(`drop0 (u:A#B) = SND u`);;
let drop1 = new_definition(`drop1 (u:A#B#C) = SND (SND u)`);;
let drop2 = new_definition(`drop2 (u:A#B#C#D) = SND (SND (SND u))`);;
let drop3 = new_definition(`drop3 (u:A#B#C#D#E) = SND (SND (SND (SND u)))`);;

(* pick out parts of n-tuples *)

let part0 = new_definition(`part0 (u:A#B) = FST u`);;
let part1 = new_definition(`part1 (u:A#B#C) = FST (drop0 u)`);;
let part2 = new_definition(`part2 (u:A#B#C#D) = FST (drop1 u)`);;
let part3 = new_definition(`part3 (u:A#B#C#D#E) = FST (drop2 u)`);;
let part4 = new_definition(`part4 (u:A#B#C#D#E#F) = FST (drop3 u)`);;
let part5 = new_definition(`part5 (u:A#B#C#D#E#F#G) =
   FST (SND (SND (SND (SND (SND u)))))`);;
let part6 = new_definition(`part6 (u:A#B#C#D#E#F#G#H) =
   FST (SND (SND (SND (SND (SND (SND u))))))`);;
let part7 = new_definition(`part7 (u:A#B#C#D#E#F#G#H#I) =
   FST (SND (SND (SND (SND (SND (SND (SND u)))))))`);;


(* ------------------------------------------------------------------ *)
(* Basic Definitions of Euclidean Space, Metric Spaces, and Topology *)
(* ------------------------------------------------------------------ *)

(* ------------------------------------------------------------------ *)
(* Interface *)
(* ------------------------------------------------------------------ *)

let euclid_def = local_definition "euclid";;
mk_local_interface "euclid";;

overload_interface
 ("+", `euclid'euclid_plus:(num->real)->(num->real)->(num->real)`);;

make_overloadable "*#" `:A -> B -> B`;;

let euclid_scale = euclid_def
  `euclid_scale t f = \ (i:num). (t*. (f i))`;;

overload_interface ("*#",`euclid'euclid_scale`);;

parse_as_infix("*#",(20,"right"));;

let euclid_neg = euclid_def `euclid_neg f = \ (i:num). (--. (f i))`;;

(* This is highly ambiguous: -- f x can be read as
   (-- f) x or as -- (f x).  *)
overload_interface ("--",`euclid'euclid_neg`);;

overload_interface
  ("-", `euclid'euclid_minus:(num->real)->(num->real)->(num->real)`);;

(* ------------------------------------------------------------------ *)
(* Euclidean Space *)
(* ------------------------------------------------------------------ *)

let euclid_plus = euclid_def
  `euclid_plus f g = \ (i:num). (f i) +. (g i)`;;

let euclid = euclid_def `euclid n v <=> !m. (n <=| m) ==> (v m = &.0)`;;

let euclidean = euclid_def `euclidean v <=> ?n. euclid n v`;;

let euclid_minus = euclid_def
  `euclid_minus f g = \(i:num). (f i) -. (g i)`;;

let euclid0 = euclid_def `euclid0 = \(i:num). &.0`;;

let coord = euclid_def `coord i (f:num->real) = f i`;;

let dot = euclid_def `dot f g =
  let (n = (min_num (\m. (euclid m f) /\ (euclid m g)))) in
  sum (0,n) (\i. (f i)*(g i))`;;

let norm = euclid_def `norm f = sqrt(dot f f)`;;

let d_euclid = euclid_def `d_euclid f g = norm (f - g)`;;



(* ------------------------------------------------------------------ *)
(* Euclidean and Convex geometry *)
(* ------------------------------------------------------------------ *)


let sum_vector_EXISTS = prove_by_refinement(
  `?sum_vector. (!f n. sum_vector(n,0) f = (\n. &.0)) /\
    (!f m n. sum_vector(n,SUC m) f = sum_vector(n,m) f + f(n + m))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:1789:4:sum_vector_EXISTS:0", {miz|exists sum_vector.
    (forall f n. sum_vector (n,0) f = (\n. &0)) /\
    (forall f m n.
         sum_vector (n,SUC m) f =
         euclid_plus (sum_vector (n,m) f) (f (n + m)))
proof
  now [sufficient]
    let sm be num->num->(num->num->real)->num->real;
    assume (forall f n. sm n 0 f = (\n. &0)) /\
    (forall f m n. sm n (SUC m) f = euclid_plus (sm n m f) (f (n + m))) [hyp];
    thus exists sum_vector.
        (forall f n. sum_vector (n,0) f = (\n. &0)) /\
        (forall f m n.
             sum_vector (n,SUC m) f =
             euclid_plus (sum_vector (n,m) f) (f (n + m)))
    proof
      (forall f n. (\(n,m) f. sm n m f) (n,0) f = (\n. &0)) /\
      (forall f m n.
           (\(n,m) f. sm n m f) (n,SUC m) f =
           euclid_plus ((\(n,m) f. sm n m f) (n,m) f) (f (n + m))) [sufficient2] by CONV_TAC (DEPTH_CONV GEN_BETA_CONV), hyp, hyp;
    qed by EXISTS_TAC
      `\(n,m) f. (sm:num->num->(num->(num->real))->(num->real)) n m f`, hyp, sufficient2;
  end;
qed by (o) CHOOSE_TAC (prove_recursive_functions_exist num_RECURSION)
  `(!f n. sm n 0 f = (\n. &0)) /\ (!f m n. sm  n (SUC m) f = sm n m f + f(n + m))`, sufficient;
|miz}))]);;
  (* }}} *)

let sum_vector = new_specification ["sum_vector"] sum_vector_EXISTS;;

let mk_segment = euclid_def
  `mk_segment x y = { u | ?a. (&.0 <=. a) /\ (a <=. &.1) /\
        (u = a *# x + (&.1 - a) *# y) }`;;

let mk_open_segment = euclid_def
  `mk_open_segment x y = { u | ?a. (&.0 <. a) /\ (a <. &.1) /\
        (u = a *# x + (&.1 - a) *# y) }`;;

let convex = euclid_def
  `convex S <=> !x y. (S x) /\ (S y) ==> (mk_segment x y SUBSET S)`;;

let convex_hull = euclid_def
  `convex_hull S = { u | ?f alpha m. (!n. (n< m) ==> (S (f n))) /\
    (sum(0,m) alpha = &.1) /\ (!n. (n< m) ==> (&.0 <=. (alpha n))) /\
    (u = sum_vector(0,m) (\n. (alpha n) *# (f n)))}`;;

let affine_hull = euclid_def
  `affine_hull S = { u | ?f alpha m. (!n. (n< m) ==> (S (f n))) /\
    (sum(0,m) alpha = &.1) /\
    (u = sum_vector(0,m) (\n. (alpha n) *# (f n)))}`;;

let mk_line = euclid_def `mk_line x y =
   {z| ?t. (z = (t *# x) + ((&.1 - t) *# y)) }`;;

let affine = euclid_def
  `affine S <=> !x y. (S x ) /\ (S y) ==> (mk_line x y SUBSET S)`;;

let affine_dim = euclid_def
  `affine_dim n S <=>
    (?T. (T HAS_SIZE (SUC n)) /\ (affine_hull T = affine_hull S)) /\
    (!T m. (T HAS_SIZE (SUC m)) /\ (m < n) ==> ~(affine_hull T = affine_hull S))`;;

let collinear = euclid_def
  `collinear S <=> (?n. affine_dim n S /\ (n < 2))`;;

let coplanar = euclid_def
  `coplanar S <=> (?n. affine_dim n S /\ (n < 3))`;;

let line = euclid_def
  `line L <=> (affine L) /\ (affine_dim 1 L)`;;

let plane = euclid_def
  `plane P <=> (affine P) /\ (affine_dim 2 P)`;;

let space = euclid_def
  `space R <=> (affine R) /\ (affine_dim 3 R)`;;

(*

General constructor of conical objects, including
  rays, cones, half-planes, etc.

L is the edge.  C is the set of generators in the positive
direction.

If L is a line, and C = {c}, we get the half-plane bounded by
L and containing c.

If L is a point, and C is general, we get the cone at L generated
by C.

If L and C are both singletons, we get the ray ending at L.

  *)

let mk_open_half_set = euclid_def
  `mk_open_half_set L S  =
   { u | ?t v c. (L v) /\ (S c) /\ (&.0 < t) /\
      (u = (t *# (c - v) + (&.1 - t) *# v)) }`;;

let mk_half_set = euclid_def
  `mk_half_set L S  =
   { u | ?t v c. (L v) /\ (S c) /\ (&.0 <=. t) /\
      (u = (t *# (c - v) + (&.1 - t) *# v)) }`;;


let mk_angle = euclid_def `mk_angle x y z =
   (mk_half_set {x} {y}) UNION (mk_half_set {x} {z})`;;

let mk_signed_angle = euclid_def `mk_signed_angle x y z =
   (mk_half_set {x} {y} , mk_half_set {x} {z})`;;

let mk_convex_cone = euclid_def
  `mk_convex_cone v (S:(num->real)->bool) =
    mk_half_set {v} (convex_hull S)`;;

(* we always normalize the radius of balls in a packing to 1 *)
let packing = euclid_def(`packing (S:(num->real)->bool) <=>
        !x y. ( ((S x) /\ (S y) /\ ((d_euclid x y) < (&.2))) ==>
                (x = y))`);;

let saturated_packing = euclid_def(`saturated_packing S <=>
        (( packing S) /\
        (!z. (affine_hull S z)  ==>
               (?x. ((S x) /\ ((d_euclid x z) < (&.2))))))`);;


(* 3 dimensions specific:  *)
let cross_product3 = euclid_def(`cross_product3 v1 v2 =
        let (x1 = v1 0) and (x2 = v1 1) and (x3 = v1 2) in
        let (y1 = v2 0) and (y2 = v2 1) and (y3 = v2 2) in
        (\k.
                (if (k=0) then (x2*y3-x3*y2)
                else if (k=1) then (x3*y1-x1*y3)
                else if (k=2) then (x1*y2-x2*y1)
                else (&0)))`);;

let triple_product = euclid_def(`triple_product v1 v2 v3 =
        dot v1 (cross_product3 v2 v3)`);;

(* the bounding edge *)
let mk_triangle = euclid_def `mk_triangle v1 v2 v3 =
  (mk_segment v1 v2) UNION (mk_segment v2 v3) UNION (mk_segment v3 v1)`;;

(* the interior *)
let mk_interior_triangle = euclid_def
  `mk_interior_triangle v1 v2 v3 =
     mk_open_half_set (mk_line v1 v2) {v3} INTER
       (mk_open_half_set (mk_line v2 v3) {v1}) INTER
       (mk_open_half_set (mk_line v3 v1) {v2})`;;

let mk_triangular_region = euclid_def
  `mk_triangular_region v1 v2 v3 =
    (mk_triangle v1 v2 v3) UNION (mk_interior_triangle v1 v2 v3)`;;


(* ------------------------------------------------------------------ *)
(* Statements of Theorems in Euclidean Geometry (no proofs *)
(* ------------------------------------------------------------------ *)

let half_set_convex = `!L S. convex (mk_half_set L S)`;;

let open_half_set_convex = `!L S . convex (mk_open_half_set L S )`;;

let affine_dim0 = `!S. (affine_dim 0 S) = (SING S)`;;

let hull_convex = `!S. (convex (convex_hull S))`;;

let hull_minimal = `!S T. (convex T) /\ (S SUBSET T) ==>
     (convex_hull S) SUBSET T`;;

let affine_hull_affine = `!S. (affine (affine_hull S))`;;

let affine_hull_minimal = `!S T. (affine T) /\ (S SUBSET T) ==>
     (affine_hull S) SUBSET T`;;

let mk_line_dim = `!x y. ~(x = y) ==> affine_dim 1 (mk_line x y)`;;

let affine_convex_hull = `!S. (affine_hull S) = (affine_hull (convex_hull S))`;;

let convex_hull_hull = `!S. (convex_hull S) = (convex_hull (convex_hull S))`;;

let euclid_affine_dim = `!n. affine_dim n (euclid n)`;;

let affine_dim_subset = `!m n T S.
  (affine_dim m T) /\ (affine_dim n S) /\ (T SUBSET S) ==> (m <= n)`;;

(* A few of the Birkhoff postulates of Geometry (incomplete) *)

let line_postulate = `!x y. ~(x = y) ==>
   (?!L. (L x) /\ (L y) /\ (line L))`;;

let ruler_postulate = `!L. (line L) ==>
  (?f. (BIJ f L UNIV) /\
  (!x y. (L x /\ L y ==> (d_euclid x y = abs(f x -. f y)))))`;;

let affine_postulate = `!n. (affine_dim n P) ==> (?S.
  (S SUBSET P) /\ (S HAS_SIZE n) /\ (affine_dim n S))`;;

let line_plane = `!P x y. (plane P) /\ (P x) /\ (P y) ==>
  (mk_line x y SUBSET P)`;;

let plane_of_pt = `!S. (S HAS_SIZE 3) ==> (?P. (plane P) /\
   (S SUBSET P))`;;

let plane_of_pt_unique = `!S. (S HAS_SIZE 3) ==> (collinear S) \/
  (?! P. (plane P) /\ (S SUBSET P))`;;

let plane_inter = `!P Q. (plane P) /\ (plane Q) ==>
  (P INTER Q = EMPTY) \/ (line (P INTER Q)) \/ (P = Q)`;;

(* each line separates a plane into two half-planes *)
let plane_separation =
  `!P L. (plane P) /\ (line L) /\ (L SUBSET P) ==>
  (?A B. (A INTER B = EMPTY) /\ (A INTER L = EMPTY) /\
    (B INTER L = EMPTY) /\ (L UNION A UNION B = P) /\
   (!c u. (P c) /\ (u = mk_open_half_set L {c}) ==>
      (u = A) \/ (u = B) \/ (u = L)) /\
   (!a b. (A a) /\ (B b) ==> ~(segment a b INTER L = EMPTY)))`;;

let space_separation =
  `!R P. (space R) /\ (plane P) /\ (P SUBSET R) ==>
  (?A B. (A INTER B = EMRTY) /\ (A INTER P = EMRTY) /\
    (B INTER P = EMRTY) /\ (P UNION A UNION B = R) /\
   (!c u. (R c) /\ (u = mk_open_half_set P {c}) ==>
      (u = A) \/ (u = B) \/ (u = P)) /\
     (!a b. (A a) /\ (B b) ==> ~(segment a b INTER L = EMPTY)))`;;

(* ------------------------------------------------------------------ *)
(* Metric Space *)
(* ------------------------------------------------------------------ *)

let metric_space = euclid_def `metric_space (X:A->bool,d:A->A->real)
   <=>
   !x y z.
      (X x) /\ (X y) /\ (X z) ==>
         (((&.0) <=. (d x y)) /\
          ((&.0 = d x y) = (x = y)) /\
          (d x y = d y x) /\
          (d x z <=. d x y + d y z))`;;

(* ------------------------------------------------------------------ *)
(* Measure *)
(* ------------------------------------------------------------------ *)

let set_translate = euclid_def
  `set_translate v X = { z | ?x. (X x) /\ (z = v + x) }`;;

let set_scale = euclid_def
  `set_scale r X = { z | ?x. (X x) /\ (z = r *# x) }`;;

let mk_rectangle = euclid_def
  `mk_rectangle a b = { z | !(i:num). (a i <=. z i) /\ (z i <. b i) }`;;

let one_vec = euclid_def
  `one_vec n = (\i. if (i<| n) then (&.1) else (&.0))`;;

let mk_cube = euclid_def
  `mk_cube n k v =
    let (r = twopow (--: (&: k))) in
    let (vv = (\i. (real_of_int (v i)))) in
     mk_rectangle (r *# vv) (r *# (vv + (one_vec n)))`;;

let inner_cube = euclid_def
  `inner_cube n k A =
    { v | (mk_cube n k v SUBSET A) /\
      (!i. (n <| i) ==> (&:0 = v i)) }`;;

let outer_cube = euclid_def
  `outer_cube n k A =
    { v | ~((mk_cube n k v) INTER A = EMPTY) /\
      (!i. (n <| i) ==> (&:0 = v i)) }`;;

let inner_vol = euclid_def
  `inner_vol n k A =
    (&. (CARD (inner_cube n k A)))*(twopow (--: (&: (n*k))))`;;

let outer_vol = euclid_def
  `outer_vol n k A =
    (&. (CARD (outer_cube n k A)))*(twopow (--: (&: (n*k))))`;;

let euclid_bounded = euclid_def
  `euclid_bounded A = (?R. !(x:num->real) i. (A x) ==> (x i <. R))`;;

let vol = euclid_def
  `vol n A = lim (\k. outer_vol n k A)`;;

(* ------------------------------------------------------------------ *)
(* COMPUTING PI *)
(* ------------------------------------------------------------------ *)

unambiguous_interface();;
prioritize_real();;

(* ------------------------------------------------------------------ *)
(* general series approximations *)
(* ------------------------------------------------------------------ *)

let SER_APPROX1 = prove_by_refinement(
  `!s f g.  (f sums s) /\ (summable g) ==>
    (!k. ((!n. (||. (f (n+k)) <=. (g (n+k)))) ==>
    ( (s - (sum(0,k) f)) <=. (suminf (\n. (g (n +| k)))))))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:2071:4:SER_APPROX1:0", {miz|!s f g.
    f sums s /\ summable g
    ==> (!k.
             (!n. real_le (real_abs (f (n + k))) (g (n + k)))
             ==> real_le (real_sub s (psum (0,k) f))
                 (suminf (\n. g (n + k)))) [1]
proof
  let s be real;
  let f g be num->real;
  f sums s
  ==> summable g
  ==> (!k.
           (!n. real_le (real_abs (f (n + k))) (g (n + k)))
           ==> real_le (real_sub s (psum (0,k) f))
               (suminf (\n. g (n + k)))) [2]
  proof
    assume f sums s [3];
    assume summable g [4];
    !k.
    (!n. real_le (real_abs (f (n + k))) (g (n + k)))
    ==> real_le (real_sub s (psum (0,k) f)) (suminf (\n. g (n + k))) [5]
    proof
      let k be num;
      (!n. real_le (real_abs (f (n + k))) (g (n + k)))
      ==> real_le (real_sub s (psum (0,k) f)) (suminf (\n. g (n + k))) [6]
      proof
        assume !n. real_le (real_abs (f (n + k))) (g (n + k)) [7];
        summable f
        ==> real_le (real_sub s (psum (0,k) f))
            (suminf (\n. g (n + k))) [8]
        proof
          assume summable f [9];
          (\n. g (n + k)) sums real_sub (suminf g) (psum (0,k) g)
          ==> (\n. f (n + k)) sums real_sub (suminf f) (psum (0,k) f)
          ==> real_le (real_sub s (psum (0,k) f))
              (suminf (\n. g (n + k))) [10]
          proof
            assume (\n. g (n + k)) sums
                   real_sub (suminf g) (psum (0,k) g) [11];
            assume (\n. f (n + k)) sums
                   real_sub (suminf f) (psum (0,k) f) [12];
            s = suminf f
            ==> real_sub (suminf f) (psum (0,k) f) =
                suminf (\n. f (n + k))
            ==> real_sub (suminf g) (psum (0,k) g) =
                suminf (\n. g (n + k))
            ==> real_le (real_sub s (psum (0,k) f))
                (suminf (\n. g (n + k))) [13]
            proof
              assume s = suminf f [14];
              assume real_sub (suminf f) (psum (0,k) f) =
                     suminf (\n. f (n + k)) [15];
              assume real_sub (suminf g) (psum (0,k) g) =
                     suminf (\n. g (n + k)) [16];
              (\n. f (n + k)) sums real_sub s (psum (0,k) f) [17]
                by MIZ3_HOL_CONTEXT ["Z-1"; "Z-0"; "Z-2"; "Z-3"; "Z-5"; "Z-4"; "Z-8"; "Z-7"; "Z-6"] (ASM_MESON_TAC []),4,3,7,9,12,11,16,15,14;
              (\n. f (n + k)) sums real_sub s (psum (0,k) f)
              ==> real_le (real_sub s (psum (0,k) f))
                  (suminf (\n. g (n + k))) [18]
              proof
                assume (\n. f (n + k)) sums real_sub s (psum (0,k) f) [19];
                (!k.
                     (\n. g (n + k)) sums
                     real_sub (suminf g) (psum (0,k) g))
                ==> (!k.
                         (\n. f (n + k)) sums
                         real_sub (suminf f) (psum (0,k) f))
                ==> summable (\n. g (n + k)) [20]
                proof
                  assume !k.
                             (\n. g (n + k)) sums
                             real_sub (suminf g) (psum (0,k) g) [21];
                  assume !k.
                             (\n. f (n + k)) sums
                             real_sub (suminf f) (psum (0,k) f) [22];
                  summable (\n. g (n + k)) [23]
                    by MIZ3_HOL_CONTEXT ["Z-1"; "Z-0"; "Z-2"; "Z-3"; "Z-5"; "Z-4"; "Z-8"; "Z-7"; "Z-6"; "Z-9"; "Z-11"; "Z-10"] (FIRST_X_ASSUM
  (fun th ->
     ACCEPT_TAC (MATCH_MP SUM_SUMMABLE (SPEC (parse_term "k:num") th)))),4,3,7,9,12,11,16,15,14,19,22,21;
                qed
                  by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"; "Z-5"; "Z-4"; "Z-8"; "Z-7"; "Z-6"; "Z-9"; ""; ""] 1 (LABEL_ALL_TAC),4,3,7,9,12,11,16,15,14,19,22,21,23;
                summable (\n. g (n + k)) [24]
                  by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"; "Z-5"; "Z-4"; "Z-8"; "Z-7"; "Z-6"; "Z-9"] 1 (IMP_RES_THEN ASSUME_TAC SER_OFFSET),4,3,7,9,12,11,16,15,14,19,20;
                (!n. real_le (real_abs (f (n + k))) (g (n + k))) /\
                summable (\n. g (n + k)) [25]
                  by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"; "Z-5"; "Z-4"; "Z-8"; "Z-7"; "Z-6"; "Z-9"] 1 (ASM_REWRITE_TAC []),4,3,7,9,12,11,16,15,14,19,24;
                (!n.
                     real_le (real_abs ((\n. f (n + k)) n))
                     ((\n. g (n + k)) n)) /\
                summable (\n. g (n + k)) [26]
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"; "Z-5"; "Z-4"; "Z-8"; "Z-7"; "Z-6"; "Z-9"] 1 (BETA_TAC)),4,3,7,9,12,11,16,15,14,19,25;
                summable (\n. f (n + k)) /\
                real_le (suminf (\n. f (n + k)))
                (suminf (\n. g (n + k))) [27]
                  by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"; "Z-5"; "Z-4"; "Z-8"; "Z-7"; "Z-6"; "Z-9"] 1 (MATCH_MP_TAC SER_LE2),4,3,7,9,12,11,16,15,14,19,26;
                summable (\n. f (n + k)) /\
                real_le (suminf (\n. f (n + k)))
                (suminf (\n. g (n + k)))
                ==> real_le (real_sub s (psum (0,k) f))
                    (suminf (\n. g (n + k))) [28]
                proof
                  assume summable (\n. f (n + k)) /\
                         real_le (suminf (\n. f (n + k)))
                         (suminf (\n. g (n + k))) [29];
                  real_le (real_sub s (psum (0,k) f))
                  (suminf (\n. g (n + k))) [30]
                    by MIZ3_HOL_CONTEXT ["Z-1"; "Z-0"; "Z-2"; "Z-3"; "Z-5"; "Z-4"; "Z-8"; "Z-7"; "Z-6"; "Z-9"; "Z-10"] (ASM_MESON_TAC [SUM_UNIQ]),4,3,7,9,12,11,16,15,14,19,29;
                qed
                  by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"; "Z-5"; "Z-4"; "Z-8"; "Z-7"; "Z-6"; "Z-9"; ""] 1 (LABEL_ALL_TAC),4,3,7,9,12,11,16,15,14,19,29,30;
                real_le (real_sub s (psum (0,k) f))
                (suminf (\n. g (n + k))) [31] by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"; "Z-5"; "Z-4"; "Z-8"; "Z-7"; "Z-6"; "Z-9"] 2 (SUBGOAL_THEN
  (parse_term
     "summable (\\n. (f (n+k))) /\\ (suminf (\\n. (f (n+k))) <=. (suminf (\\n. (g (n+k)))))")
  ASSUME_TAC),4,3,7,9,12,11,16,15,14,19,27,28;
              qed
                by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"; "Z-5"; "Z-4"; "Z-8"; "Z-7"; "Z-6"; ""] 1 (LABEL_ALL_TAC),4,3,7,9,12,11,16,15,14,19,31;
              real_le (real_sub s (psum (0,k) f))
              (suminf (\n. g (n + k))) [32] by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"; "Z-5"; "Z-4"; "Z-8"; "Z-7"; "Z-6"] 2 (SUBGOAL_THEN (parse_term "(\\n. (f (n+ k))) sums (s - (sum(0,k) f))")
  ASSUME_TAC),4,3,7,9,12,11,16,15,14,17,18;
            qed
              by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"; "Z-5"; "Z-4"; ""; ""; ""] 1 (LABEL_ALL_TAC),4,3,7,9,12,11,16,15,14,32;
            real_le (real_sub s (psum (0,k) f))
            (suminf (\n. g (n + k))) [33]
              by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"; "Z-5"; "Z-4"] 1 (IMP_RES_THEN ASSUME_TAC SUM_UNIQ),4,3,7,9,12,11,13;
          qed
            by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"; ""; ""] 1 (LABEL_ALL_TAC),4,3,7,9,12,11,33;
          real_le (real_sub s (psum (0,k) f)) (suminf (\n. g (n + k))) [34]
            by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"] 1 (IMP_RES_THEN (fun th -> ASSUME_TAC (SPEC (parse_term "k:num") th)) SER_OFFSET),4,3,7,9,10;
        qed
          by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; ""] 1 (LABEL_ALL_TAC),4,3,7,9,34;
        real_le (real_sub s (psum (0,k) f)) (suminf (\n. g (n + k))) [35]
          by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"] 1 (IMP_RES_THEN ASSUME_TAC SUM_SUMMABLE),4,3,7,8;
      qed
        by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; ""] 1 (LABEL_ALL_TAC),4,3,7,35;
    qed by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (DISCH_TAC),4,3,6;
  qed by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (GEN_TAC),4,3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),2;
|miz}))]);;
  (* }}} *)

let SER_APPROX = prove_by_refinement(
  `!s f g.  (f sums s) /\ (!n. (||. (f n) <=. (g n))) /\
       (summable g) ==>
    (!k. (abs (s - (sum(0,k) f)) <=. (suminf (\n. (g (n +| k))))))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:2096:4:SER_APPROX:0", {miz|!(s:real) (f:num->real) (g:num->real).
    (f:num->real) sums (s:real) /\
    (!(n:num).
         (real_le:real->real->bool)
         ((real_abs:real->real) ((f:num->real) (n:num)))
         ((g:num->real) (n:num))) /\
    (summable:(num->real)->bool) (g:num->real)
    ==> (!(k:num).
             (real_le:real->real->bool)
             ((real_abs:real->real)
             ((real_sub:real->real->real) (s:real)
             ((psum:num#num->(num->real)->real) (0,(k:num))
             (f:num->real))))
             ((suminf:(num->real)->real)
             (\(n:num). (g:num->real) ((n:num) + (k:num))))) [1]
proof
  let s be real;
  let f g be num->real;
  (f:num->real) sums (s:real)
  ==> (!(n:num).
           (real_le:real->real->bool)
           ((real_abs:real->real) ((f:num->real) (n:num)))
           ((g:num->real) (n:num)))
  ==> (summable:(num->real)->bool) (g:num->real)
  ==> (!(k:num).
           (real_le:real->real->bool)
           ((real_abs:real->real)
           ((real_sub:real->real->real) (s:real)
           ((psum:num#num->(num->real)->real) (0,(k:num))
           (f:num->real))))
           ((suminf:(num->real)->real)
           (\(n:num). (g:num->real) ((n:num) + (k:num))))) [2]
  proof
    assume (f:num->real) sums (s:real) [3];
    assume !(n:num).
               (real_le:real->real->bool)
               ((real_abs:real->real) ((f:num->real) (n:num)))
               ((g:num->real) (n:num)) [4];
    assume (summable:(num->real)->bool) (g:num->real) [5];
    !(k:num).
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) (s:real)
    ((psum:num#num->(num->real)->real) (0,(k:num)) (f:num->real))))
    ((suminf:(num->real)->real)
    (\(n:num). (g:num->real) ((n:num) + (k:num)))) [6]
    proof
      let k be num;
      (\(p:num). (real_neg:real->real) ((f:num->real) (p:num))) sums
      (real_neg:real->real) (s:real) [7]
        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"] 1 (MATCH_MP_TAC SER_NEG),5,4,3,3;
      (\(p:num). (real_neg:real->real) ((f:num->real) (p:num))) sums
      (real_neg:real->real) (s:real) /\
      (summable:(num->real)->bool) (g:num->real) [8]
        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"] 1 (ASM_REWRITE_TAC []),5,4,3,7;
      !(k:num).
          (!(n:num).
               (real_le:real->real->bool)
               ((real_abs:real->real)
               ((\(p:num).
                     (real_neg:real->real) ((f:num->real) (p:num)))
               ((n:num) + (k:num))))
               ((g:num->real) ((n:num) + (k:num))))
          ==> (real_le:real->real->bool)
              ((real_sub:real->real->real)
               ((real_neg:real->real) (s:real))
              ((psum:num#num->(num->real)->real) (0,(k:num))
              (\(p:num). (real_neg:real->real) ((f:num->real) (p:num)))))
              ((suminf:(num->real)->real)
              (\(n:num). (g:num->real) ((n:num) + (k:num)))) [9]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"] 1 (MATCH_MP_TAC SER_APPROX1)),5,4,3,8;
      (!(k:num).
           (!(n:num).
                (real_le:real->real->bool)
                ((real_abs:real->real)
                ((\(p:num).
                      (real_neg:real->real) ((f:num->real) (p:num)))
                ((n:num) + (k:num))))
                ((g:num->real) ((n:num) + (k:num))))
           ==> (real_le:real->real->bool)
               ((real_sub:real->real->real)
                ((real_neg:real->real) (s:real))
               ((psum:num#num->(num->real)->real) (0,(k:num))
               (\(p:num).
                    (real_neg:real->real) ((f:num->real) (p:num)))))
               ((suminf:(num->real)->real)
               (\(n:num). (g:num->real) ((n:num) + (k:num)))))
      ==> (real_le:real->real->bool)
          ((real_neg:real->real)
          ((suminf:(num->real)->real)
          (\(n:num). (g:num->real) ((n:num) + (k:num)))))
          ((real_sub:real->real->real) (s:real)
          ((psum:num#num->(num->real)->real) (0,(k:num)) (f:num->real))) [10]
      proof
        assume !(k:num).
                   (!(n:num).
                        (real_le:real->real->bool)
                        ((real_abs:real->real)
                        ((\(p:num).
                              (real_neg:real->real)
                              ((f:num->real) (p:num)))
                        ((n:num) + (k:num))))
                        ((g:num->real) ((n:num) + (k:num))))
                   ==> (real_le:real->real->bool)
                       ((real_sub:real->real->real)
                        ((real_neg:real->real) (s:real))
                       ((psum:num#num->(num->real)->real) (0,(k:num))
                       (\(p:num).
                            (real_neg:real->real)
                            ((f:num->real) (p:num)))))
                       ((suminf:(num->real)->real)
                       (\(n:num). (g:num->real) ((n:num) + (k:num)))) [11];
        !(n:num).
            (real_le:real->real->bool)
            ((real_abs:real->real)
            ((real_neg:real->real) ((f:num->real) ((n:num) + (k:num)))))
            ((g:num->real) ((n:num) + (k:num))) [12]
          by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"] (ASM_REWRITE_TAC [REAL_ABS_NEG]),5,4,3;
        !(n:num).
            (real_le:real->real->bool)
            ((real_abs:real->real)
            ((\(n:num). (real_neg:real->real) ((f:num->real) (n:num)))
            ((n:num) + (k:num))))
            ((g:num->real) ((n:num) + (k:num))) [13]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"] 1 (BETA_TAC)),5,4,3,12;
        (real_le:real->real->bool)
        ((real_sub:real->real->real) ((real_neg:real->real) (s:real))
        ((psum:num#num->(num->real)->real) (0,(k:num))
        (\(n:num). (real_neg:real->real) ((f:num->real) (n:num)))))
        ((suminf:(num->real)->real)
        (\(n:num). (g:num->real) ((n:num) + (k:num)))) [14]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; "Z-3"] 1 (FIRST_X_ASSUM (fun th -> MATCH_MP_TAC th))),5,4,3,11,13;
        (real_le:real->real->bool)
        ((real_sub:real->real->real) ((real_neg:real->real) (s:real))
        ((real_neg:real->real)
        ((psum:num#num->(num->real)->real) (0,(k:num)) (f:num->real))))
        ((suminf:(num->real)->real)
        (\(n:num). (g:num->real) ((n:num) + (k:num)))) [15]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; "Z-3"] 1 (ONCE_REWRITE_TAC [GSYM SUM_NEG])),5,4,3,11,14;
        (real_le:real->real->bool)
        ((real_neg:real->real)
        ((suminf:(num->real)->real)
        (\(n:num). (g:num->real) ((n:num) + (k:num)))))
        ((real_sub:real->real->real) (s:real)
        ((psum:num#num->(num->real)->real) (0,(k:num)) (f:num->real))) [16]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; "Z-3"] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term "(--. s -. (--. u) <=. x) ==> (--. x <=. (s -. u))")))),5,4,3,11,15;
      qed
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""] 1 (LABEL_ALL_TAC)),5,4,3,11,16;
      (real_le:real->real->bool)
      ((real_neg:real->real)
      ((suminf:(num->real)->real)
      (\(n:num). (g:num->real) ((n:num) + (k:num)))))
      ((real_sub:real->real->real) (s:real)
      ((psum:num#num->(num->real)->real) (0,(k:num)) (f:num->real))) [17] by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"] 2 (SUBGOAL_THEN
  (parse_term
     "(!k. ((!n. (||. ((\\p. (--. (f p))) (n+k))) <=. (g (n+k)))) ==> ((--.s) - (sum(0,k) (\\p. (--. (f p)))) <=. (suminf (\\n. (g (n +k))))))")
  ASSUME_TAC),5,4,3,9,10;
      (f:num->real) sums (s:real) /\
      (summable:(num->real)->bool) (g:num->real)
      ==> (real_le:real->real->bool)
          ((real_sub:real->real->real) (s:real)
          ((psum:num#num->(num->real)->real) (0,(k:num)) (f:num->real)))
          ((suminf:(num->real)->real)
          (\(n:num). (g:num->real) ((n:num) + (k:num)))) [18]
      proof
        assume (f:num->real) sums (s:real) /\
               (summable:(num->real)->bool) (g:num->real) [19];
        !(n:num).
            (real_le:real->real->bool)
            ((real_abs:real->real) ((f:num->real) ((n:num) + (k:num))))
            ((g:num->real) ((n:num) + (k:num))) [20]
        proof
          let n be num;
        qed
          by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"; "Z-3"] (ASM_MESON_TAC []),5,4,3,19;
        (real_le:real->real->bool)
        ((real_sub:real->real->real) (s:real)
        ((psum:num#num->(num->real)->real) (0,(k:num)) (f:num->real)))
        ((suminf:(num->real)->real)
        (\(n:num). (g:num->real) ((n:num) + (k:num)))) [21]
          by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; "Z-3"] 1 (IMP_RES_THEN MATCH_MP_TAC SER_APPROX1),5,4,3,19,20;
      qed
        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""] 1 (LABEL_ALL_TAC),5,4,3,19,21;
      (real_le:real->real->bool)
      ((real_sub:real->real->real) (s:real)
      ((psum:num#num->(num->real)->real) (0,(k:num)) (f:num->real)))
      ((suminf:(num->real)->real)
      (\(n:num). (g:num->real) ((n:num) + (k:num)))) [22]
        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"] 1 (H_VAL2 CONJ (HYP "0") (HYP "2")),5,4,3,18;
      (real_le:real->real->bool)
      ((real_neg:real->real)
      ((suminf:(num->real)->real)
      (\(n:num). (g:num->real) ((n:num) + (k:num)))))
      ((real_sub:real->real->real) (s:real)
      ((psum:num#num->(num->real)->real) (0,(k:num)) (f:num->real))) /\
      (real_le:real->real->bool)
      ((real_sub:real->real->real) (s:real)
      ((psum:num#num->(num->real)->real) (0,(k:num)) (f:num->real)))
      ((suminf:(num->real)->real)
      (\(n:num). (g:num->real) ((n:num) + (k:num)))) [23]
        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"] 2 (CONJ_TAC),5,4,3,17,22;
    qed
      by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"] 1 (REWRITE_TAC [REAL_ABS_BOUNDS]),5,4,3,23;
  qed by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"] 1 (GEN_TAC),5,4,3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),2;
|miz}))]);;
  (* }}} *)

(* ------------------------------------------------------------------ *)
(* now for pi calculation stuff *)
(* ------------------------------------------------------------------ *)


let local_def = local_definition "trig";;


let PI_EST = prove_by_refinement(
               `!n. (1 <=| n) ==> (abs(&4 / &(8 * n + 1) -
            &2 / &(8 * n + 4) -
            &1 / &(8 * n + 5) -
            &1 / &(8 * n + 6)) <= &.622/(&.819))`,
  (* {{{ proof *)
   [
   GEN_TAC THEN DISCH_ALL_TAC;
   REWRITE_TAC[real_div];
   MATCH_MP_TAC (REWRITE_RULE[real_div] (REWRITE_RULE[REAL_RAT_REDUCE_CONV `(&.4/(&.9) +(&.2/(&.12)) + (&.1/(&.13))+ (&.1/(&.14)))`] (REAL_ARITH `(abs((&.4)*.u)<=. (&.4)/(&.9)) /\ (abs((&.2)*.v)<=. (&.2)/(&.12)) /\ (abs((&.1)*w) <=. (&.1)/(&.13)) /\ (abs((&.1)*x) <=. (&.1)/(&.14)) ==> (abs((&.4)*u -(&.2)*v - (&.1)*w - (&.1)*x) <= (&.4/(&.9) +(&.2/(&.12)) + (&.1/(&.13))+ (&.1/(&.14))))`)));
   IMP_RES_THEN ASSUME_TAC (ARITH_RULE `1 <=| n ==> (0 < n)`);
   FIRST_X_ASSUM (fun th -> ASSUME_TAC (REWRITE_RULE[GSYM REAL_OF_NUM_LT] th));
   ASSUME_TAC (Miz3_inline.prove(`(a<=.b) ==> (&.n*a <=. (&.n)*b)`,("@binding:Jordan/misc_defs_and_lemmas.ml:2144:14:__miz3_local_60570:0", {miz|parameter a b be real;
parameter n be num;
a <= b ==> &n * a <= &n * b by MESON_TAC [REAL_PROP_LE_LMUL; REAL_POS];
|miz})));
   REWRITE_TAC[REAL_ABS_MUL;REAL_ABS_INV;Miz3_inline.prove(`||.(&.n) = (&.n)`,("@binding:Jordan/misc_defs_and_lemmas.ml:2145:41:__miz3_local_60693:0", {miz|parameter n be num;
abs (&n) = &n by MESON_TAC [REAL_POS; REAL_ABS_REFL];
|miz}))];
   REPEAT CONJ_TAC THEN (POP_ASSUM (fun th -> MATCH_MP_TAC th)) THEN (MATCH_MP_TAC (Miz3_inline.prove(`((&.0 <. (&.n)) /\ (&.n <=. a)) ==> (inv(a)<=. (inv(&.n)))`,("@binding:Jordan/misc_defs_and_lemmas.ml:2146:83:__miz3_local_60838:0", {miz|parameter a be real;
parameter n be num;
&0 < &n /\ &n <= a ==> inv a <= inv (&n) by MESON_TAC [REAL_ABS_REFL; REAL_ABS_INV; REAL_LE_INV2];
|miz})))) THEN
   REWRITE_TAC[REAL_LT;REAL_LE] THEN (H_UNDISCH_TAC (HYP"0")) THEN
   ARITH_TAC]);;
  (* }}} *)

let pi_fun = local_def `pi_fun n = inv (&.16 **. n) *.
          (&.4 / &.(8 *| n +| 1) -.
           &.2 / &.(8 *| n +| 4) -.
           &.1 / &.(8 *| n +| 5) -.
           &.1 / &.(8 *| n +| 6))`;;

let pi_bound_fun = local_def `pi_bound_fun n = if (n=0) then (&.8) else
    (((&.15)/(&.16))*(inv(&.16 **. n))) `;;

let PI_EST2 = prove_by_refinement(
    `!k. abs(pi_fun k) <=. (pi_bound_fun k)`,
  (* {{{ proof *)
   [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:2160:4:PI_EST2:0", {miz|!(k:num).
    (real_le:real->real->bool)
    ((real_abs:real->real) ((trig'pi_fun:num->real) (k:num)))
    ((trig'pi_bound_fun:num->real) (k:num)) [1]
proof
  let k be num;
  (k:num) = 0
  ==> (real_le:real->real->bool)
      ((real_abs:real->real)
      ((real_mul:real->real->real)
       ((real_inv:real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)16) (k:num)))
      ((real_sub:real->real->real)
       ((real_sub:real->real->real)
        ((real_sub:real->real->real)
         ((real_div:real->real->real) ((real_of_num:num->real)4)
         ((real_of_num:num->real)(8 * (k:num) + 1)))
        ((real_div:real->real->real) ((real_of_num:num->real)2)
        ((real_of_num:num->real)(8 * (k:num) + 4))))
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)(8 * (k:num) + 5))))
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)(8 * (k:num) + 6))))))
      ((real_of_num:num->real)8) [2]
  proof
    assume (k:num) = 0 [3];
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_mul:real->real->real)
     ((real_inv:real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)16) 0))
    ((real_sub:real->real->real)
     ((real_sub:real->real->real)
      ((real_sub:real->real->real)
       ((real_div:real->real->real) ((real_of_num:num->real)4)
       ((real_of_num:num->real)1))
      ((real_div:real->real->real) ((real_of_num:num->real)2)
      ((real_of_num:num->real)4)))
     ((real_div:real->real->real) ((real_of_num:num->real)1)
     ((real_of_num:num->real)5)))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)6)))))
    ((real_of_num:num->real)8) [4]
      by MIZ3_HOL_CONTEXT ["Z-0"] (CONV_TAC REAL_RAT_REDUCE_CONV),3;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_mul:real->real->real)
     ((real_inv:real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)16) 0))
    ((real_sub:real->real->real)
     ((real_sub:real->real->real)
      ((real_sub:real->real->real)
       ((real_div:real->real->real) ((real_of_num:num->real)4)
       ((real_of_num:num->real)(8 * 0 + 1)))
      ((real_div:real->real->real) ((real_of_num:num->real)2)
      ((real_of_num:num->real)(8 * 0 + 4))))
     ((real_div:real->real->real) ((real_of_num:num->real)1)
     ((real_of_num:num->real)(8 * 0 + 5))))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)(8 * 0 + 6))))))
    ((real_of_num:num->real)8) [5]
      by MIZ3_HOL_BRANCHES ["Z-0"] 1 (CONV_TAC NUM_REDUCE_CONV),3,4;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_mul:real->real->real)
     ((real_inv:real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)16) (k:num)))
    ((real_sub:real->real->real)
     ((real_sub:real->real->real)
      ((real_sub:real->real->real)
       ((real_div:real->real->real) ((real_of_num:num->real)4)
       ((real_of_num:num->real)(8 * (k:num) + 1)))
      ((real_div:real->real->real) ((real_of_num:num->real)2)
      ((real_of_num:num->real)(8 * (k:num) + 4))))
     ((real_div:real->real->real) ((real_of_num:num->real)1)
     ((real_of_num:num->real)(8 * (k:num) + 5))))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)(8 * (k:num) + 6))))))
    ((real_of_num:num->real)8) [6]
      by MIZ3_HOL_BRANCHES ["Z-0"] 1 (ASM_REWRITE_TAC []),3,5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (!EVERY_STEP_TAC),3,6;
  ~((k:num) = 0)
  ==> (real_le:real->real->bool)
      ((real_abs:real->real)
      ((real_mul:real->real->real)
       ((real_inv:real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)16) (k:num)))
      ((real_sub:real->real->real)
       ((real_sub:real->real->real)
        ((real_sub:real->real->real)
         ((real_div:real->real->real) ((real_of_num:num->real)4)
         ((real_of_num:num->real)(8 * (k:num) + 1)))
        ((real_div:real->real->real) ((real_of_num:num->real)2)
        ((real_of_num:num->real)(8 * (k:num) + 4))))
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)(8 * (k:num) + 5))))
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)(8 * (k:num) + 6))))))
      ((real_mul:real->real->real)
       ((real_div:real->real->real) ((real_of_num:num->real)15)
       ((real_of_num:num->real)16))
      ((real_inv:real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)16) (k:num)))) [7]
  proof
    assume ~((k:num) = 0) [8];
    (real_le:real->real->bool)
    ((real_div:real->real->real) ((real_of_num:num->real)622)
    ((real_of_num:num->real)819))
    ((real_div:real->real->real) ((real_of_num:num->real)15)
    ((real_of_num:num->real)16))
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_inv:real->real)
        ((real_pow:real->num->real) ((real_of_num:num->real)16)
        (k:num))) /\
        (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_div:real->real->real) ((real_of_num:num->real)4)
           ((real_of_num:num->real)(8 * (k:num) + 1)))
          ((real_div:real->real->real) ((real_of_num:num->real)2)
          ((real_of_num:num->real)(8 * (k:num) + 4))))
         ((real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_of_num:num->real)(8 * (k:num) + 5))))
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)(8 * (k:num) + 6)))))
        ((real_div:real->real->real) ((real_of_num:num->real)15)
        ((real_of_num:num->real)16)) [9]
    proof
      assume (real_le:real->real->bool)
             ((real_div:real->real->real) ((real_of_num:num->real)622)
             ((real_of_num:num->real)819))
             ((real_div:real->real->real) ((real_of_num:num->real)15)
             ((real_of_num:num->real)16)) [10];
      1 <= (k:num)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_inv:real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)16)
          (k:num))) /\
          (real_le:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_sub:real->real->real)
             ((real_div:real->real->real) ((real_of_num:num->real)4)
             ((real_of_num:num->real)(8 * (k:num) + 1)))
            ((real_div:real->real->real) ((real_of_num:num->real)2)
            ((real_of_num:num->real)(8 * (k:num) + 4))))
           ((real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)(8 * (k:num) + 5))))
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)(8 * (k:num) + 6)))))
          ((real_div:real->real->real) ((real_of_num:num->real)15)
          ((real_of_num:num->real)16)) [11]
      proof
        assume 1 <= (k:num) [12];
        (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_div:real->real->real) ((real_of_num:num->real)4)
           ((real_of_num:num->real)(8 * (k:num) + 1)))
          ((real_div:real->real->real) ((real_of_num:num->real)2)
          ((real_of_num:num->real)(8 * (k:num) + 4))))
         ((real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_of_num:num->real)(8 * (k:num) + 5))))
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)(8 * (k:num) + 6)))))
        ((real_div:real->real->real) ((real_of_num:num->real)622)
        ((real_of_num:num->real)819))
        ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((real_inv:real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)16)
            (k:num))) /\
            (real_le:real->real->bool)
            ((real_abs:real->real)
            ((real_sub:real->real->real)
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_div:real->real->real) ((real_of_num:num->real)4)
               ((real_of_num:num->real)(8 * (k:num) + 1)))
              ((real_div:real->real->real) ((real_of_num:num->real)2)
              ((real_of_num:num->real)(8 * (k:num) + 4))))
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(8 * (k:num) + 5))))
            ((real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_of_num:num->real)(8 * (k:num) + 6)))))
            ((real_div:real->real->real) ((real_of_num:num->real)15)
            ((real_of_num:num->real)16)) [13]
        proof
          assume (real_le:real->real->bool)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real)
                  ((real_sub:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_div:real->real->real)
                     ((real_of_num:num->real)4)
                    ((real_of_num:num->real)(8 * (k:num) + 1)))
                   ((real_div:real->real->real)
                    ((real_of_num:num->real)2)
                   ((real_of_num:num->real)(8 * (k:num) + 4))))
                  ((real_div:real->real->real)
                   ((real_of_num:num->real)1)
                  ((real_of_num:num->real)(8 * (k:num) + 5))))
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_of_num:num->real)(8 * (k:num) + 6)))))
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)622)
                 ((real_of_num:num->real)819)) [14];
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_inv:real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)16)
          (k:num))) [15]
            by MIZ3_HOL_CONTEXT ["Z-0"; "Z-1"; "Z-2"; "Z-3"] (SIMP_TAC [REAL_POW_LT; REAL_LT_INV; ARITH_RULE (parse_term "&.0 < (&.16)")]),8,10,12,14;
          (real_le:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_sub:real->real->real)
             ((real_div:real->real->real) ((real_of_num:num->real)4)
             ((real_of_num:num->real)(8 * (k:num) + 1)))
            ((real_div:real->real->real) ((real_of_num:num->real)2)
            ((real_of_num:num->real)(8 * (k:num) + 4))))
           ((real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)(8 * (k:num) + 5))))
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)(8 * (k:num) + 6)))))
          ((real_div:real->real->real) ((real_of_num:num->real)15)
          ((real_of_num:num->real)16)) [16]
            by MIZ3_HOL_CONTEXT ["Z-0"; "Z-1"; "Z-2"; "Z-3"] (ASM_MESON_TAC [REAL_LE_TRANS]),8,10,12,14;
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_inv:real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)16)
          (k:num))) /\
          (real_le:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_sub:real->real->real)
             ((real_div:real->real->real) ((real_of_num:num->real)4)
             ((real_of_num:num->real)(8 * (k:num) + 1)))
            ((real_div:real->real->real) ((real_of_num:num->real)2)
            ((real_of_num:num->real)(8 * (k:num) + 4))))
           ((real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)(8 * (k:num) + 5))))
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)(8 * (k:num) + 6)))))
          ((real_div:real->real->real) ((real_of_num:num->real)15)
          ((real_of_num:num->real)16)) [17]
            by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"; "Z-3"] 2 (CONJ_TAC),8,10,12,14,15,16;
        qed
          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"; ""] 1 (!EVERY_STEP_TAC),8,10,12,14,17;
        (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_inv:real->real)
        ((real_pow:real->num->real) ((real_of_num:num->real)16)
        (k:num))) /\
        (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_div:real->real->real) ((real_of_num:num->real)4)
           ((real_of_num:num->real)(8 * (k:num) + 1)))
          ((real_div:real->real->real) ((real_of_num:num->real)2)
          ((real_of_num:num->real)(8 * (k:num) + 4))))
         ((real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_of_num:num->real)(8 * (k:num) + 5))))
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)(8 * (k:num) + 6)))))
        ((real_div:real->real->real) ((real_of_num:num->real)15)
        ((real_of_num:num->real)16)) [18]
          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"] 1 (IMP_RES_THEN ASSUME_TAC PI_EST),8,10,12,13;
      qed
        by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; ""] 1 (!EVERY_STEP_TAC),8,10,12,18;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_inv:real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)16) (k:num))) /\
      (real_le:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real)
       ((real_sub:real->real->real)
        ((real_sub:real->real->real)
         ((real_div:real->real->real) ((real_of_num:num->real)4)
         ((real_of_num:num->real)(8 * (k:num) + 1)))
        ((real_div:real->real->real) ((real_of_num:num->real)2)
        ((real_of_num:num->real)(8 * (k:num) + 4))))
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)(8 * (k:num) + 5))))
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)(8 * (k:num) + 6)))))
      ((real_div:real->real->real) ((real_of_num:num->real)15)
      ((real_of_num:num->real)16)) [19]
        by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (IMP_RES_THEN ASSUME_TAC (ARITH_RULE (parse_term "~(k=0) ==> (1<=| k)"))),8,10,11;
    qed by MIZ3_HOL_BRANCHES ["Z-0"; ""] 1 (!EVERY_STEP_TAC),8,10,19;
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_inv:real->real)
    ((real_pow:real->num->real) ((real_of_num:num->real)16) (k:num))) /\
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real)
     ((real_sub:real->real->real)
      ((real_sub:real->real->real)
       ((real_div:real->real->real) ((real_of_num:num->real)4)
       ((real_of_num:num->real)(8 * (k:num) + 1)))
      ((real_div:real->real->real) ((real_of_num:num->real)2)
      ((real_of_num:num->real)(8 * (k:num) + 4))))
     ((real_div:real->real->real) ((real_of_num:num->real)1)
     ((real_of_num:num->real)(8 * (k:num) + 5))))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)(8 * (k:num) + 6)))))
    ((real_div:real->real->real) ((real_of_num:num->real)15)
    ((real_of_num:num->real)16)) [20]
      by MIZ3_HOL_BRANCHES ["Z-0"] 1 (ASSUME_TAC
  (REWRITE_RULE []
     (REAL_RAT_REDUCE_CONV (parse_term "(&.622)/(&.819) <=. (&.15)/(&.16)")))),8,9;
    (real_le:real->real->bool)
    ((real_mul:real->real->real)
     ((real_inv:real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)16) (k:num)))
    ((real_abs:real->real)
    ((real_sub:real->real->real)
     ((real_sub:real->real->real)
      ((real_sub:real->real->real)
       ((real_div:real->real->real) ((real_of_num:num->real)4)
       ((real_of_num:num->real)(8 * (k:num) + 1)))
      ((real_div:real->real->real) ((real_of_num:num->real)2)
      ((real_of_num:num->real)(8 * (k:num) + 4))))
     ((real_div:real->real->real) ((real_of_num:num->real)1)
     ((real_of_num:num->real)(8 * (k:num) + 5))))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)(8 * (k:num) + 6))))))
    ((real_mul:real->real->real)
     ((real_inv:real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)16) (k:num)))
    ((real_div:real->real->real) ((real_of_num:num->real)15)
    ((real_of_num:num->real)16))) [21] by MIZ3_HOL_BRANCHES ["Z-0"] 1 (MATCH_MP_TAC
  (prove
     ((parse_term "!x y z. (&.0 <. z /\\ (y <=. x) ==> (z*y <=. (z*x)))"),
       (MESON_TAC [REAL_LE_LMUL_EQ])))),8,20;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_mul:real->real->real)
     ((real_inv:real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)16) (k:num)))
    ((real_sub:real->real->real)
     ((real_sub:real->real->real)
      ((real_sub:real->real->real)
       ((real_div:real->real->real) ((real_of_num:num->real)4)
       ((real_of_num:num->real)(8 * (k:num) + 1)))
      ((real_div:real->real->real) ((real_of_num:num->real)2)
      ((real_of_num:num->real)(8 * (k:num) + 4))))
     ((real_div:real->real->real) ((real_of_num:num->real)1)
     ((real_of_num:num->real)(8 * (k:num) + 5))))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)(8 * (k:num) + 6))))))
    ((real_mul:real->real->real)
     ((real_inv:real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)16) (k:num)))
    ((real_div:real->real->real) ((real_of_num:num->real)15)
    ((real_of_num:num->real)16))) [22]
      by MIZ3_HOL_BRANCHES ["Z-0"] 1 (REWRITE_TAC
  [REAL_ABS_MUL;
  REAL_ABS_INV;
  REAL_ABS_POW;
  prove
    ((parse_term "||.(&.n) = (&.n)"), (MESON_TAC [REAL_POS; REAL_ABS_REFL]))]),8,21;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_mul:real->real->real)
     ((real_inv:real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)16) (k:num)))
    ((real_sub:real->real->real)
     ((real_sub:real->real->real)
      ((real_sub:real->real->real)
       ((real_div:real->real->real) ((real_of_num:num->real)4)
       ((real_of_num:num->real)(8 * (k:num) + 1)))
      ((real_div:real->real->real) ((real_of_num:num->real)2)
      ((real_of_num:num->real)(8 * (k:num) + 4))))
     ((real_div:real->real->real) ((real_of_num:num->real)1)
     ((real_of_num:num->real)(8 * (k:num) + 5))))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)(8 * (k:num) + 6))))))
    ((real_mul:real->real->real)
     ((real_div:real->real->real) ((real_of_num:num->real)15)
     ((real_of_num:num->real)16))
    ((real_inv:real->real)
    ((real_pow:real->num->real) ((real_of_num:num->real)16) (k:num)))) [23]
      by MIZ3_HOL_BRANCHES ["Z-0"] 1 (CONV_TAC (RAND_CONV (REWR_CONV (REAL_ARITH (parse_term "a*b = b*.a"))))),8,22;
  qed by MIZ3_HOL_BRANCHES [""] 1 (!EVERY_STEP_TAC),8,23;
  (real_le:real->real->bool)
  ((real_abs:real->real)
  ((real_mul:real->real->real)
   ((real_inv:real->real)
   ((real_pow:real->num->real) ((real_of_num:num->real)16) (k:num)))
  ((real_sub:real->real->real)
   ((real_sub:real->real->real)
    ((real_sub:real->real->real)
     ((real_div:real->real->real) ((real_of_num:num->real)4)
     ((real_of_num:num->real)(8 * (k:num) + 1)))
    ((real_div:real->real->real) ((real_of_num:num->real)2)
    ((real_of_num:num->real)(8 * (k:num) + 4))))
   ((real_div:real->real->real) ((real_of_num:num->real)1)
   ((real_of_num:num->real)(8 * (k:num) + 5))))
  ((real_div:real->real->real) ((real_of_num:num->real)1)
  ((real_of_num:num->real)(8 * (k:num) + 6))))))
  (if (k:num) = 0
   then (real_of_num:num->real)8
   else (real_mul:real->real->real)
        ((real_div:real->real->real) ((real_of_num:num->real)15)
        ((real_of_num:num->real)16))
        ((real_inv:real->real)
        ((real_pow:real->num->real) ((real_of_num:num->real)16)
        (k:num)))) [24] by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,7;
  (real_le:real->real->bool)
  ((real_abs:real->real) ((trig'pi_fun:num->real) (k:num)))
  ((trig'pi_bound_fun:num->real) (k:num)) [25]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [pi_fun; pi_bound_fun]),24;
qed by MIZ3_HOL_BRANCHES [] 1 (!EVERY_STEP_TAC),25;
|miz}))]);;
  (* }}} *)

let GP16 = prove_by_refinement(
  `!k. (\n. inv (&16 pow k) * inv (&16 pow n)) sums
         inv (&16 pow k) * &16 / &15`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:2182:4:GP16:0", {miz|!(k:num). ((\n. inv (&16 pow k) * inv (&16 pow n)) sums
inv (&16 pow k) * &16 / &15)
proof
  let k be num;
  now [sufficient]
    assume abs (&1 / &16) < &1 [hyp];
    thus (\n. inv (&16 pow k) * inv (&16 pow n)) sums
    inv (&16 pow k) * &16 / &15
    proof
      now [sufficient2]
        assume (\n. (&1 / &16) pow n) sums &16 / &15 [hyp2];
        thus (\n. inv (&16 pow k) * inv (&16 pow n)) sums
        inv (&16 pow k) * &16 / &15
        proof
          (\n. inv (&16 pow n)) sums &16 / &15 [sufficient3] by ASM_REWRITE_TAC [GSYM REAL_POW_INV; REAL_INV_1OVER], hyp2;
        qed by MATCH_MP_TAC SER_CMUL, sufficient3;
      end;
    qed by IMP_RES_THEN (fun th -> ASSUME_TAC (CONV_RULE REAL_RAT_REDUCE_CONV th)) GP, hyp, sufficient2;
  end;
qed by ASSUME_TAC
  (REWRITE_RULE []
     (REAL_RAT_REDUCE_CONV (parse_term "abs (&.1 / (&. 16)) <. (&.1)"))), sufficient;
|miz}))]);;
  (* }}} *)

let GP16a = prove_by_refinement(
   `!k. (0<|k) ==> (\n. (pi_bound_fun (n+k))) sums (inv(&.16 **. k))`,
  (* {{{ proof *)
   [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:2195:4:GP16a:0", {miz|!k. (0 <| k ==> (\n. trig'pi_bound_fun (n +| k)) sums inv (&16 pow k))
proof
  let k be num;
  assume 0 <| k [hyp];
  (\n. trig'pi_bound_fun (n +| k)) =
  (\n. &15 / &16 * inv (&16) pow k * inv (&16 pow n)) [first]
  proof
    now [sufficient2]
      let n be num;
      thus (\n. trig'pi_bound_fun (n +| k)) n =
      (\n. &15 / &16 * inv (&16) pow k * inv (&16 pow n)) n
      proof
        (if n +| k = 0 then &8 else &15 / &16 * inv (&16 pow (n +| k))) =
        &15 / &16 * inv (&16) pow k * inv (&16 pow n) [sufficient4]
        proof
          cases;
          suppose n +| k = 0 [case_hyp];
            &8 = &15 / &16 * inv (&16) pow k * inv (&16 pow n) [reduced] by ASM_MESON_TAC [ARITH_RULE `0<| k ==> (~(n+k = 0))`], hyp, case_hyp;
          qed by REWRITE_TAC, case_hyp, reduced;
          suppose ~(n +| k = 0) [case_hyp2];
            inv (&16 pow (n +| k)) = inv (&16) pow k * inv (&16 pow n) [sufficient5] by REWRITE_TAC [REAL_INV_MUL; REAL_POW_ADD; REAL_POW_INV; REAL_MUL_AC];
            &15 / &16 * inv (&16 pow (n +| k)) =
            &15 / &16 * inv (&16) pow k * inv (&16 pow n) [reduced2] by AP_TERM_TAC, sufficient5;
          qed by REWRITE_TAC, case_hyp2, reduced2;
        end;
        trig'pi_bound_fun (n +| k) =
        &15 / &16 * inv (&16) pow k * inv (&16 pow n) [sufficient3] by REWRITE_TAC [pi_bound_fun], sufficient4;
      qed by BETA_TAC, hyp, sufficient3;
    end;
    forall x.
        (\n. trig'pi_bound_fun (n +| k)) x =
        (\n. &15 / &16 * inv (&16) pow k * inv (&16 pow n)) x [sufficient] by X_GEN_TAC `n:num`, hyp, sufficient2;
  qed by MATCH_MP_TAC EQ_EXT, sufficient;
  (\n. &15 / &16 * inv (&16) pow k * inv (&16 pow n)) sums
  inv (&16 pow k) [second]
  proof
    (\n. &15 / &16 * inv (&16) pow k * inv (&16 pow n)) sums
    &15 / &16 * inv (&16 pow k) * &16 / &15 [fact]
    proof
      (\n. inv (&16 pow k) * inv (&16 pow n)) sums
      inv (&16 pow k) * &16 / &15 [sufficient12] by ACCEPT_TAC (SPEC `k:num` GP16), hyp;
      (\n. inv (&16) pow k * inv (&16 pow n)) sums
      inv (&16 pow k) * &16 / &15 [sufficient11] by REWRITE_TAC [REAL_POW_INV], sufficient12;
    qed by MATCH_MP_TAC SER_CMUL, sufficient11;
    &15 / &16 * &16 / &15 = &1 [sufficient10] by CONV_TAC REAL_RAT_REDUCE_CONV, hyp;
    inv (&16 pow k) * &15 / &16 * &16 / &15 = inv (&16 pow k) * &1 [sufficient9] by AP_TERM_TAC, sufficient10;
    (&15 / &16 * inv (&16 pow k)) * &16 / &15 = inv (&16 pow k) [sufficient8] by MATCH_MP_TAC
      (REAL_ARITH `(b*(a*c) = (b*(&.1))) ==> ((a*b)*c = b)`), sufficient9;
    (\n. (&15 / &16 * inv (&16) pow k) * inv (&16 pow n)) sums
    (&15 / &16 * inv (&16 pow k)) * &16 / &15
    ==> (\n. (&15 / &16 * inv (&16) pow k) * inv (&16 pow n)) sums
        inv (&16 pow k) [sufficient7] by MATCH_MP_TAC
      (prove
         (`(x=y) ==> ((a sums x) ==> (a sums y))`, (MESON_TAC []))), sufficient8;
    (\n. &15 / &16 * inv (&16) pow k * inv (&16 pow n)) sums
    &15 / &16 * inv (&16 pow k) * &16 / &15
    ==> (\n. &15 / &16 * inv (&16) pow k * inv (&16 pow n)) sums
        inv (&16 pow k) [sufficient6] by REWRITE_TAC [REAL_MUL_ASSOC], sufficient7;
  qed by MATCH_MP_TAC, sufficient6, fact;
qed by SUBGOAL_THEN
  `(\(n:num). (trig'pi_bound_fun:num->real) ((n:num) + (k:num))) =
(\(n:num).
     (real_mul:real->real->real)
     ((real_div:real->real->real) ((real_of_num:num->real)15)
     ((real_of_num:num->real)16))
     ((real_mul:real->real->real)
      ((real_pow:real->num->real)
       ((real_inv:real->real) ((real_of_num:num->real)16))
      (k:num))
     ((real_inv:real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)16) (n:num)))))`
  (fun th -> REWRITE_TAC [th]), hyp, first, second;
|miz}))]);;
  (* }}} *)

let PI_SER = prove_by_refinement(
  `!k. (0<|k) ==> (abs(pi - (sum(0,k) pi_fun)) <=. (inv(&.16 **. (k))))`,
  (* {{{ proof *)
   [(Miz3_inline.tactic ("@binding:Jordan/misc_defs_and_lemmas.ml:2223:4:PI_SER:0", {miz|!k. (0 <| k ==> abs (pi - sum (0,k) trig'pi_fun) <= inv (&16 pow k))
proof
  let k be num;
  assume 0 <| k [hyp];
  trig'pi_fun sums pi [fact] by MATCH_ACCEPT_TAC (ONCE_REWRITE_RULE [ETA_AX] (REWRITE_RULE [GSYM pi_fun] POLYLOG_THM));
  forall k. abs (trig'pi_fun k) <= trig'pi_bound_fun k [fact2] by MATCH_ACCEPT_TAC, PI_EST2;
  now [sufficient]
    assume (\n. trig'pi_bound_fun (n +| k)) sums inv (&16 pow k) [hyp2];
    thus abs (pi - sum (0,k) trig'pi_fun) <= inv (&16 pow k)
    proof
      now [sufficient2]
        assume summable (\n. trig'pi_bound_fun (n +| k)) [hyp3];
        assume summable trig'pi_fun [hyp4];
        thus abs (pi - sum (0,k) trig'pi_fun) <= inv (&16 pow k)
        proof
          now [sufficient3]
            assume trig'pi_bound_fun sums
            sum (0,k) trig'pi_bound_fun + suminf (\n. trig'pi_bound_fun (n +| k)) [hyp5];
            thus abs (pi - sum (0,k) trig'pi_fun) <= inv (&16 pow k)
            proof
              now [sufficient4]
                assume summable trig'pi_bound_fun [hyp6];
                thus abs (pi - sum (0,k) trig'pi_fun) <= inv (&16 pow k)
                proof
                  suminf (\n. trig'pi_bound_fun (n +| k)) = inv (&16 pow k) [sufficient8] by ASM_MESON_TAC [SUM_UNIQ], hyp, fact, fact2, hyp2, hyp3, hyp4, hyp5, hyp6, hyp3, hyp4;
                  abs (pi - sum (0,k) trig'pi_fun) <=
                  suminf (\n. trig'pi_bound_fun (n +| k))
                  ==> abs (pi - sum (0,k) trig'pi_fun) <= inv (&16 pow k) [sufficient7] by SUBGOAL_THEN
                    `(suminf:(num->real)->real)
                  (\(n:num). (trig'pi_bound_fun:num->real) ((n:num) + (k:num))) =
                  (real_inv:real->real)
                  ((real_pow:real->num->real) ((real_of_num:num->real)16) (k:num))`
                    (fun th -> MESON_TAC [th]), hyp, fact, fact2, hyp2, hyp3, hyp4, hyp5, hyp6, hyp3, hyp4, sufficient8;
                  (forall k.
                       abs (pi - sum (0,k) trig'pi_fun) <=
                       suminf (\n. trig'pi_bound_fun (n +| k)))
                  ==> abs (pi - sum (0,k) trig'pi_fun) <= inv (&16 pow k) [sufficient6] by DISCH_THEN (fun th -> MP_TAC (SPEC `k:num` th)), hyp, fact, fact2, hyp2, hyp3, hyp4, hyp5, hyp6, hyp3, hyp4, sufficient7;
                  (trig'pi_fun sums pi /\
                   (forall n. abs (trig'pi_fun n) <= trig'pi_bound_fun n) /\
                   summable trig'pi_bound_fun
                   ==> (forall k.
                            abs (pi - sum (0,k) trig'pi_fun) <=
                            suminf (\n. trig'pi_bound_fun (n +| k))))
                  ==> abs (pi - sum (0,k) trig'pi_fun) <= inv (&16 pow k) [sufficient5] by ASM_REWRITE_TAC [], hyp, fact, fact2, hyp2, hyp3, hyp4, hyp5, hyp6, hyp3, hyp4, sufficient6;
                qed by MP_TAC
                  (SPECL
                     [`pi`;
                     `(trig'pi_fun:num->real)`;
                     `(trig'pi_bound_fun:num->real)`] SER_APPROX), hyp, fact, fact2, hyp2, hyp3, hyp4, hyp5, hyp6, hyp3, hyp4, sufficient5;
              end;
            qed by IMP_RES_THEN ASSUME_TAC SUM_SUMMABLE, hyp, fact, fact2, hyp2, hyp3, hyp4, hyp5, sufficient4;
          end;
        qed by IMP_RES_THEN ASSUME_TAC SER_OFFSET_REV, hyp, fact, fact2, hyp2, hyp3, hyp4, sufficient3;
      end;
    qed by IMP_RES_THEN ASSUME_TAC SUM_SUMMABLE, hyp, fact, fact2, hyp2, sufficient2;
  end;
qed by IMP_RES_THEN ASSUME_TAC GP16a, hyp, fact, fact2, sufficient;
|miz}))]);;
  (* }}} *)

(* replace 3 by SUC (SUC (SUC 0)) *)
let SUC_EXPAND_CONV tm =
   let count = dest_numeral tm in
   let rec add_suc i r =
     if (i <=/ (num 0)) then r
     else add_suc (i -/ (num 1)) (mk_comb (`SUC`,r)) in
   let tm' = add_suc count `0` in
   REWRITE_RULE[] (ARITH_REWRITE_CONV[] (mk_eq (tm,tm')));;

let inv_twopow = Miz3_inline.prove(
  `!n. inv (&.16 **. n) = (twopow (--: (&:(4*n)))) `,
    ("@binding:Jordan/misc_defs_and_lemmas.ml:2251:4:inv_twopow:0", {miz|forall n. inv (&16 pow n) = twopow (--: (&:(4 *| n))) by REWRITE_TAC
  [TWOPOW_NEG;
  GSYM (NUM_RED_CONV (parse_term "2 EXP 4"));
  REAL_OF_NUM_POW;
  EXP_MULT];
|miz}));;

let PI_SERn n =
   let SUM_EXPAND_CONV =
           (ARITH_REWRITE_CONV[]) THENC
           (TOP_DEPTH_CONV SUC_EXPAND_CONV) THENC
           (REWRITE_CONV[sum]) THENC
           (ARITH_REWRITE_CONV[REAL_ADD_LID;GSYM REAL_ADD_ASSOC]) in
   let sum_thm = SUM_EXPAND_CONV (vsubst [n,`i:num`] `sum(0,i) f`) in
   let gt_thm = ARITH_RULE (vsubst [n,`i:num`] `0 <| i`) in
   ((* CONV_RULE REAL_RAT_REDUCE_CONV *)(CONV_RULE (ARITH_REWRITE_CONV[]) (BETA_RULE (REWRITE_RULE[sum_thm;pi_fun;inv_twopow] (MATCH_MP PI_SER gt_thm)))));;

(* abs(pi - u ) < e *)
let recompute_pi bprec =
   let n = (bprec /4) in
   let pi_ser = PI_SERn (mk_numeral (num n)) in
   let _ = remove_real_constant `pi` in
   (add_real_constant pi_ser; INTERVAL_OF_TERM bprec `pi`);;

(* ------------------------------------------------------------------ *)
(* restore defaults *)
(* ------------------------------------------------------------------ *)

reduce_local_interface("trig");;
pop_priority();;








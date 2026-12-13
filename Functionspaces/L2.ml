(* ========================================================================= *)
(*                                                                           *)
(*   Quantum optics library: single mode electromagnetic field.              *)
(*                                                                           *)
(*    (c) Copyright, Mohamed Yousri Mahmoud , 2012-2014                      *)
(*                   Hardware Verification Group,                            *)
(*                   Concordia University                                    *)
(*                                                                           *)
(*           Contact: <mo_solim@ece.concordia.ca>,                           *)
(*                                                                           *)
(* Last update: April 18, 2016                                               *)
(*                                                                           *)
(* ========================================================================= *)


needs "Functionspaces/cfunspace.ml";;

(*****************************************************************************)
(* SQUARE INTEGRABLE FUNCTIONS (L2)                                          *)
(*****************************************************************************)

parse_as_infix("complex_measurable_on",(12,"right"));;

let complex_measurable = new_definition
 `f complex_measurable_on s <=>  (\x. Re (f x)) real_measurable_on s /\
   (\x. Im (f x)) real_measurable_on s`;;

let sq_integrable = new_specification ["sq_integrable"]
  (Miz3_inline.prove(`?s. !f. f IN s <=> f complex_measurable_on (:real) /\ (\x. norm (f x) pow 2)
  real_integrable_on (:real)`, ("@binding:Functionspaces/L2.ml:29:2:__miz3_local_1591:0", {miz|exists s.
    forall f.
        f IN s <=>
        f complex_measurable_on (:real) /\
        (\x. norm (f x) pow 2) real_integrable_on (:real)
proof
  take {f | f complex_measurable_on (:real) /\
       (\x. norm (f x) pow 2) real_integrable_on (:real)};
qed by SIMP_TAC [IN_ELIM_THM];
|miz})));;

let r_inprod = new_definition
 `r_inprod f g = complex(real_integral (:real) (\x:real. Re (cnj (f x) * (g x))),
 real_integral (:real) (\x. Im (cnj (f x) * (g x))) )`;;

(*****************************************************************************)
(*We will prove each property of the  inner space      in the   following    *)
(*theorems. We will conclude all properties in one theorem at the very end   *)
(*****************************************************************************)

let FRECHET_REAL_DERIVATIVE_UNIQUE_WITHIN_CLOSED_INTERVAL = Miz3_inline.prove
(`!f f' f'' x a b.
     a < b /\ x IN real_interval[a,b] /\
     (f has_real_derivative f') (atreal x within (real_interval[a,b])) /\
     (f has_real_derivative f'') (atreal x within (real_interval[a,b]))
     ==> f' = f''`,
  ("@binding:Functionspaces/L2.ml:42:4:FRECHET_REAL_DERIVATIVE_UNIQUE_WITHIN_CLOSED_INTERVAL:0", {miz|!f f' f'' x a b.
     a < b /\ x IN real_interval[a,b] /\
     (f has_real_derivative f') (atreal x within (real_interval[a,b])) /\
     (f has_real_derivative f'') (atreal x within (real_interval[a,b]))
     ==> f' = f'' by exec_tactic "let tem = REWRITE_RULE[MESON[] `A/\\B/\\C ==> Q <=> C ==> A /\\ B ==> Q `]\n  FRECHET_DERIVATIVE_UNIQUE_WITHIN_CLOSED_INTERVAL in\n  REPEAT GEN_TAC THEN REWRITE_TAC[HAS_REAL_FRECHET_DERIVATIVE_WITHIN ]\n  THEN   REWRITE_TAC[MESON[] `A/\\B/\\C ==> Q <=> C ==> A /\\ B ==> Q `;\n  IMAGE_LIFT_REAL_INTERVAL ] THEN\n  DISCH_THEN  (ASSUME_TAC o (MATCH_MP tem)) THEN\n  POP_ASSUM(ASSUME_TAC o( SIMP_RULE[LIFT_IN_INTERVAL ;DIMINDEX_1;LIFT_DROP;\n  ARITH_RULE`x <= i /\\ i <= x <=> i=(x:num)`;lift;LAMBDA_BETA])) THEN\n  DISCH_THEN (fun th1 -> POP_ASSUM (MP_TAC o (SIMP_RULE[GSYM LIFT_EQ_CMUL;\n  LIFT_EQ])o(Pa.SPEC `vec 1:`)o (SIMP_RULE[th1;FUN_EQ_THM])))\n  THEN   REWRITE_TAC[]";
|miz}));;

let  cfun_almost_zero = new_specification ["cfun_almost_zero"]
(Miz3_inline.prove(`?f.(?k. real_negligible k /\ !x. ~(x IN k) ==> f x = Cx(&0))`,
  ("@binding:Functionspaces/L2.ml:61:0:__miz3_local_3352:0", {miz|exists f k.
    real_negligible k /\ (forall x. ~(x IN k) ==> f x = Cx (&0))
proof
  take (cfun_zero :real->real^2);
  exists k. real_negligible k [sufficient]
  proof
    take ({} :real->bool);
  qed by REWRITE_TAC [REAL_NEGLIGIBLE_EMPTY];
qed by REWRITE_TAC [cfun_zero; K_THM], sufficient;
|miz})));;
let is_almost_zero = new_definition
 `is_almost_zero1 f = !a b. (?k. real_negligible k /\ !x. x IN real_interval[a,b]
  DIFF k ==> f x = Cx(&0))`;;

let REAL_INTEGRA_ZERO_SUBINTERVALS = Miz3_inline.prove
(`!f. (!x. &0 <= f x) /\ (f has_real_integral &0) (:real) ==>
   !a b. (f has_real_integral &0) (real_interval[a,b])`,
        ("@binding:Functionspaces/L2.ml:68:4:REAL_INTEGRA_ZERO_SUBINTERVALS:0", {miz|!(f:real->real).
    (!(x:real).
         (real_le:real->real->bool) ((real_of_num:num->real)0)
         ((f:real->real) (x:real))) /\
    ((f:real->real) has_real_integral (real_of_num:num->real)0) (:real)
    ==> (!(a:real) (b:real).
             ((f:real->real) has_real_integral
              (real_of_num:num->real)0)
             ((closed_real_interval:(real#real)list->real->bool)
             [(a:real),(b:real)])) [1]
proof
  !(f:real->real) (a:real) (b:real).
      ((f:real->real) has_real_integral (real_of_num:num->real)0)
      (:real)
      ==> (!(x:real).
               (real_le:real->real->bool) ((real_of_num:num->real)0)
               ((f:real->real) (x:real)))
      ==> ((f:real->real) has_real_integral (real_of_num:num->real)0)
          ((closed_real_interval:(real#real)list->real->bool)
          [(a:real),(b:real)]) [2]
  proof
    let f be real->real;
    let a b be real;
    assume ((f:real->real) has_real_integral (real_of_num:num->real)0)
           (:real) [3];
    assume !(x:real).
               (real_le:real->real->bool) ((real_of_num:num->real)0)
               ((f:real->real) (x:real)) [4];
    (real_le:real->real->bool) (b:real) (a:real)
    ==> ((f:real->real) has_real_integral (real_of_num:num->real)0)
    ((closed_real_interval:(real#real)list->real->bool) [(a:real),(b:real)]) [5]
    proof
      assume (real_le:real->real->bool) (b:real) (a:real) [6];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [HAS_REAL_INTEGRAL_NULL]),4,3,6;
    ~(real_le:real->real->bool) (b:real) (a:real)
    ==> ((f:real->real) has_real_integral (real_of_num:num->real)0)
    ((closed_real_interval:(real#real)list->real->bool) [(a:real),(b:real)]) [7]
    proof
      assume ~(real_le:real->real->bool) (b:real) (a:real) [8];
      ~(real_le:real->real->bool) (b:real) (a:real)
      ==> (!(a:real) (b:real).
               (f:real->real) real_integrable_on
               (closed_real_interval:(real#real)list->real->bool)
               [(a:real),(b:real)]) /\
          (!(e:real).
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (e:real)
               ==> (?(B:real).
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        (B:real) /\
                        (!(a:real) (b:real).
                             (open_real_interval:real#real->real->bool)
                             ((real_neg:real->real) (B:real),(B:real)) SUBSET
                             (closed_real_interval:(real#real)list->real->bool)
                             [(a:real),(b:real)]
                             ==> (real_lt:real->real->bool)
                                 ((real_abs:real->real)
                                 ((real_sub:real->real->real)
                                  ((real_integral:(real->bool)->(real->real)->real)
                                   ((closed_real_interval:(real#real)list->real->bool)
                                   [(a:real),(b:real)])
                                  (f:real->real))
                                 ((real_of_num:num->real)0)))
                                 (e:real))))
      ==> (!(a:real) (b:real).
               (f:real->real) real_integrable_on
               (closed_real_interval:(real#real)list->real->bool)
               [(a:real),(b:real)]) [9]
      proof
        assume ~(real_le:real->real->bool) (b:real) (a:real) [10];
        assume (!(a:real) (b:real).
                    (f:real->real) real_integrable_on
                    (closed_real_interval:(real#real)list->real->bool)
                    [(a:real),(b:real)]) /\
               (!(e:real).
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    (e:real)
                    ==> (?(B:real).
                             (real_lt:real->real->bool)
                             ((real_of_num:num->real)0)
                             (B:real) /\
                             (!(a:real) (b:real).
                                  (open_real_interval:real#real->real->bool)
                                  ((real_neg:real->real) (B:real),
                                   (B:real)) SUBSET
                                  (closed_real_interval:(real#real)list->real->bool)
                                  [(a:real),(b:real)]
                                  ==> (real_lt:real->real->bool)
                                      ((real_abs:real->real)
                                      ((real_sub:real->real->real)
                                       ((real_integral:(real->bool)->(real->real)->real)
                                        ((closed_real_interval:(real#real)list->real->bool)
                                        [(a:real),(b:real)])
                                       (f:real->real))
                                      ((real_of_num:num->real)0)))
                                      (e:real)))) [11];
      qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),4,11,10;
      !(a:real) (b:real).
          (f:real->real) real_integrable_on
          (closed_real_interval:(real#real)list->real->bool)
          [(a:real),(b:real)] [12]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (RULE_ASSUM_TAC
  (REWRITE_RULE
     [HAS_REAL_INTEGRAL_ALT; SET_RULE (parse_term "x IN (:real)"); ETA_AX])),4,3,8,9;
      (!(a:real) (b:real).
           (f:real->real) real_integrable_on
           (closed_real_interval:(real#real)list->real->bool)
           [(a:real),(b:real)])
      ==> ((f:real->real) has_real_integral (real_of_num:num->real)0)
          ((closed_real_interval:(real#real)list->real->bool)
          [(a:real),(b:real)]) [13]
      proof
        assume !(a:real) (b:real).
                   (f:real->real) real_integrable_on
                   (closed_real_interval:(real#real)list->real->bool)
                   [(a:real),(b:real)] [14];
        (!(a:real) (b:real).
             (f:real->real) real_integrable_on
             (closed_real_interval:(real#real)list->real->bool)
             [(a:real),(b:real)])
        ==> ~(real_le:real->real->bool) (b:real) (a:real)
        ==> (f:real->real) real_integrable_on (:real) /\
            (real_integral:(real->bool)->(real->real)->real) (:real)
            (f:real->real) =
            (real_of_num:num->real)0
        ==> ((closed_real_interval:(real#real)list->real->bool)
             [(a:real),(b:real)] SUBSET
             (:real) /\
             (f:real->real) real_integrable_on
             (closed_real_interval:(real#real)list->real->bool)
             [(a:real),(b:real)] /\
             (f:real->real) real_integrable_on (:real) /\
             (!(x:real).
                  (x:real) IN (:real)
                  ==> (real_le:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((f:real->real) (x:real)))
             ==> (real_le:real->real->bool)
                 ((real_integral:(real->bool)->(real->real)->real)
                  ((closed_real_interval:(real#real)list->real->bool)
                  [(a:real),(b:real)])
                 (f:real->real))
                 ((real_integral:(real->bool)->(real->real)->real)
                  (:real)
                 (f:real->real)))
        ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
            ((real_integral:(real->bool)->(real->real)->real)
             ((closed_real_interval:(real#real)list->real->bool)
             [(a:real),(b:real)])
            (f:real->real))
        ==> ((f:real->real) has_real_integral (real_of_num:num->real)0)
            ((closed_real_interval:(real#real)list->real->bool)
            [(a:real),(b:real)]) [15]
        proof
          assume !(a:real) (b:real).
                     (f:real->real) real_integrable_on
                     (closed_real_interval:(real#real)list->real->bool)
                     [(a:real),(b:real)] [16];
          assume ~(real_le:real->real->bool) (b:real) (a:real) [17];
          assume (f:real->real) real_integrable_on (:real) /\
                 (real_integral:(real->bool)->(real->real)->real)
                 (:real)
                 (f:real->real) =
                 (real_of_num:num->real)0 [18];
          ((real_le:real->real->bool) (a:real) (b:real) /\
           (f:real->real) real_integrable_on (:real)
           ==> (real_le:real->real->bool)
               ((real_integral:(real->bool)->(real->real)->real)
                ((closed_real_interval:(real#real)list->real->bool)
                [(a:real),(b:real)])
               (f:real->real))
               ((real_integral:(real->bool)->(real->real)->real)
                (:real)
               (f:real->real)))
          ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
              ((real_integral:(real->bool)->(real->real)->real)
               ((closed_real_interval:(real#real)list->real->bool)
               [(a:real),(b:real)])
              (f:real->real))
          ==> (real_le:real->real->bool)
              ((real_integral:(real->bool)->(real->real)->real)
               ((closed_real_interval:(real#real)list->real->bool)
               [(a:real),(b:real)])
              (f:real->real))
              ((real_of_num:num->real)0) [19]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [REAL_ARITH (parse_term "~(b <= a) ==> a <= b")]),4,18,17,16;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (IMP_REWRITE_TAC
  [SET_RULE (parse_term "!s. ~(s={}) ==> s SUBSET (:real)");
  REAL_INTERVAL_NE_EMPTY;
  GSYM REAL_LE_ANTISYM;
  HAS_REAL_INTEGRAL_INTEGRABLE_INTEGRAL]),4,18,17,16,19;
        ((closed_real_interval:(real#real)list->real->bool)
         [(a:real),(b:real)] SUBSET
         (:real) /\
         (f:real->real) real_integrable_on
         (closed_real_interval:(real#real)list->real->bool)
         [(a:real),(b:real)] /\
         (f:real->real) real_integrable_on (:real) /\
         (!(x:real).
              (x:real) IN (:real)
              ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
                  ((f:real->real) (x:real)))
         ==> (real_le:real->real->bool)
             ((real_integral:(real->bool)->(real->real)->real)
              ((closed_real_interval:(real#real)list->real->bool)
              [(a:real),(b:real)])
             (f:real->real))
             ((real_integral:(real->bool)->(real->real)->real) (:real)
             (f:real->real)))
        ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
            ((real_integral:(real->bool)->(real->real)->real)
             ((closed_real_interval:(real#real)list->real->bool)
             [(a:real),(b:real)])
            (f:real->real))
        ==> ((f:real->real) has_real_integral (real_of_num:num->real)0)
            ((closed_real_interval:(real#real)list->real->bool)
            [(a:real),(b:real)]) [20]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [HAS_REAL_INTEGRAL_INTEGRABLE_INTEGRAL])),4,3,8,14,15;
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_integral:(real->bool)->(real->real)->real)
         ((closed_real_interval:(real#real)list->real->bool)
         [(a:real),(b:real)])
        (f:real->real))
        ==> ((f:real->real) has_real_integral (real_of_num:num->real)0)
            ((closed_real_interval:(real#real)list->real->bool)
            [(a:real),(b:real)]) [21]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC
  (Pa.SPECL ["f"; "real_interval[a,b]"; "(:real)"] REAL_INTEGRAL_SUBSET_LE)),4,3,8,14,20;
        ((f:real->real) real_integrable_on
         (closed_real_interval:(real#real)list->real->bool)
         [(a:real),(b:real)] /\
         (!(x:real).
              (x:real) IN
              (closed_real_interval:(real#real)list->real->bool)
              [(a:real),(b:real)]
              ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
                  ((f:real->real) (x:real)))
         ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
             ((real_integral:(real->bool)->(real->real)->real)
              ((closed_real_interval:(real#real)list->real->bool)
              [(a:real),(b:real)])
             (f:real->real)))
        ==> ((f:real->real) has_real_integral (real_of_num:num->real)0)
            ((closed_real_interval:(real#real)list->real->bool)
            [(a:real),(b:real)]) [22]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC []),4,3,8,14,21;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC (Pa.SPECL ["f"; "real_interval[a,b]"] REAL_INTEGRAL_POS)),4,3,8,14,22;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (Pa.SUBGOAL_THEN "!a b. f real_integrable_on (real_interval[a,b])" ASSUME_TAC),4,3,8,12,13;
  qed by MIZ3_HOL_BRANCHES [""; ""] 2 (Pa.ASM_CASES_TAC "b<=a"),4,3,5,7;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;


let REAL_POW2_0 = (Miz3_inline.theorem "@binding:Functionspaces/L2.ml:87:4:REAL_POW2_0:0" {miz|forall y. y pow 2 = &0 <=> y = &0 by REWRITE_RULE [REAL_ADD_LID; REAL_POW_ZERO; ARITH]
  (SPEC `&0` REAL_SOS_EQ_0);
|miz});;

let RINPROD_ALMOST_ZERO = Miz3_inline.prove(
 `!f. f IN sq_integrable ==> (r_inprod f f = Cx (&0) <=> is_almost_zero1  f)`,
 ("@binding:Functionspaces/L2.ml:90:4:RINPROD_ALMOST_ZERO:0", {miz|!f. f IN sq_integrable ==> (r_inprod f f = Cx (&0) <=> is_almost_zero1  f) by exec_tactic "REWRITE_TAC[sq_integrable;r_inprod;r_inprod;RE_CX;IM_CX;GSYM CX_DEF;\nCOMPLEX_MUL_CNJ;GSYM CX_POW;REAL_INTEGRAL_0; CX_INJ] THEN\nREPEAT STRIP_TAC THEN EQ_TAC THENL[\n POP_ASSUM MP_TAC THEN REWRITE_TAC[MESON[] `P==>Q==>A <=> P/\\Q ==>A`] THEN\n DISCH_THEN (fun thm -> ASSUME_TAC(REWRITE_RULE\n [GSYM HAS_REAL_INTEGRAL_INTEGRABLE_INTEGRAL] thm) THEN MP_TAC thm) THEN\nPa.SUBGOAL_THEN `!a b. (\\x. norm (f x) pow 2) real_integrable_on (real_interval[a,b]):`\n        ASSUME_TAC THENL[\n        RULE_ASSUM_TAC(REWRITE_RULE[HAS_REAL_INTEGRAL_ALT;SET_RULE `x IN (:real)`;ETA_AX])\n        THEN ASM_REWRITE_TAC[];ALL_TAC]\nTHEN MP_TAC (Pa.SPEC `(\\x. norm ((f:real->complex) x) pow 2):`\nHAS_REAL_DERIVATIVE_INDEFINITE_INTEGRAL) THEN ASM_REWRITE_TAC[] THEN\nMP_TAC (Pa.SPEC `(\\x. norm ((f:real->complex) x) pow 2):`\nREAL_INTEGRA_ZERO_SUBINTERVALS) THEN\nASM_SIMP_TAC[REAL_LE_POW_2;HAS_REAL_INTEGRAL_INTEGRABLE_INTEGRAL]\nTHEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN\nSUBGOAL_THEN `(!a b. ?k. real_negligible k /\\\n          (!x. x IN real_interval [a,b] DIFF k\n               ==> ((\\x. &0) has_real_derivative norm ((f:real->complex) x) pow 2)\n                   (atreal x within real_interval [a,b]))) ==>\n                (!a b.\n      ?k. real_negligible k /\\\n          (!x. x IN real_interval [a,b] DIFF k ==> norm (f x) pow 2 = &0))`\n                  ASSUME_TAC\n THENL[REPEAT STRIP_TAC THEN\n POP_ASSUM (MP_TAC o SPECL [`a:real`;`b:real`]) THEN REPEAT STRIP_TAC\n THEN Pa.ASM_CASES_TAC `a < b:` THENL[\n Pa.EXISTS_TAC `k:` THEN ASM_SIMP_TAC[] THEN\n ASSUME_TAC (Pa.SPECL [`&0:`;`atreal x within real_interval [a,b]:`] HAS_REAL_DERIVATIVE_CONST)\n  THEN REPEAT STRIP_TAC THEN\n  MATCH_MP_TAC FRECHET_REAL_DERIVATIVE_UNIQUE_WITHIN_CLOSED_INTERVAL\n  THEN MAP_EVERY Pa.EXISTS_TAC [`(\\x. &0):`;`x':`;`a:`;`b:`] THEN\n  ASM_SIMP_TAC[]  THEN ASM_MESON_TAC[IN_DIFF ];\n  Pa.EXISTS_TAC `{a}:`\n  THEN ASM_SIMP_TAC[REAL_NEGLIGIBLE_FINITE ;FINITE_SING;real_interval;IN_ELIM_THM;IN_DIFF;IN_SING]\n  THEN ASM_MESON_TAC[REAL_FIELD `~(a < b) /\\ (a <= x /\\ x <= b) /\\\n  ~(x = a) <=> F`]];ALL_TAC] THEN\n        DISCH_THEN (fun th -> POP_ASSUM (fun th1 -> ASSUME_TAC\n        (SIMP_RULE[REAL_POW2_0;COMPLEX_NORM_ZERO ](MATCH_MP th1 th))))\n  THEN ASM_SIMP_TAC[is_almost_zero];ALL_TAC] THEN\n  REWRITE_TAC[is_almost_zero] THEN REPEAT STRIP_TAC\n  THEN  MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN\n  REWRITE_TAC[HAS_REAL_INTEGRAL_ALT;SET_RULE `x IN (:real)`] THEN\n   Pa.SUBGOAL_THEN `!a b. ((\\x. norm (f x) pow 2) has_real_integral &0)\n     (real_interval [a,b]):` ASSUME_TAC\n   THENL[\n   IMP_REWRITE_TAC[HAS_REAL_INTEGRAL_NEGLIGIBLE;REAL_POW2_0;COMPLEX_NORM_ZERO ];\n   ALL_TAC] THEN REPEAT STRIP_TAC THENL\n   [ASM_MESON_TAC[HAS_REAL_INTEGRAL_INTEGRABLE];\n   EXISTS_TAC  `&1` THEN ASM_SIMP_TAC [REAL_ARITH `&0 < &1`] THEN\n   REPEAT STRIP_TAC THEN\n   IMP_REWRITE_TAC[REAL_INTEGRAL_UNIQUE] THEN EXISTS_TAC  `&0` THEN\n   ASM_SIMP_TAC [REAL_ARITH `&0 - &0 = &0`;REAL_ABS_NUM]]";
|miz}));;

let ALOMST_ZERO_ZERO = Miz3_inline.prove
 (`!f g. is_almost_zero1 f ==> r_inprod g f = Cx(&0)`,
 ("@binding:Functionspaces/L2.ml:146:4:ALOMST_ZERO_ZERO:0", {miz|!(f:real->real^2) (g:real->real^2).
    (is_almost_zero1:(real->real^2)->bool) (f:real->real^2)
    ==> (r_inprod:(real->real^2)->(real->real^2)->real^2)
        (g:real->real^2)
        (f:real->real^2) =
        (Cx:real->real^2) ((real_of_num:num->real)0) [1]
proof
  !(g:real->real^2) (f:real->real^2).
      (is_almost_zero1:(real->real^2)->bool) (f:real->real^2)
      ==> (real_integral:(real->bool)->(real->real)->real) (:real)
          (\(x:real).
               (Re:real^2->real)
               ((complex_mul:real^2->real^2->real^2)
                ((cnj:real^2->real^2) ((g:real->real^2) (x:real)))
               ((f:real->real^2) (x:real)))) =
          (real_of_num:num->real)0 [2]
  proof
    let g f be real->real^2;
    assume (is_almost_zero1:(real->real^2)->bool) (f:real->real^2) [3];
    (!(a:real) (b:real).
    ?(k:real->bool).
    (real_negligible:(real->bool)->bool) (k:real->bool) /\
    (!(x:real).
        (x:real) IN
        (closed_real_interval:(real#real)list->real->bool)
        [(a:real),(b:real)] DIFF
        (k:real->bool)
        ==> (f:real->real^2) (x:real) =
            (Cx:real->real^2) ((real_of_num:num->real)0)))
    ==> (!(a:real) (b:real).
    (\(x:real).
        (Re:real^2->real)
        ((complex_mul:real^2->real^2->real^2)
         ((cnj:real^2->real^2) ((g:real->real^2) (x:real)))
        ((f:real->real^2) (x:real)))) real_integrable_on
    (closed_real_interval:(real#real)list->real->bool)
    [(a:real),(b:real)]) /\
    (!(e:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
    ==> (?(B:real).
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (B:real) /\
            (!(a:real) (b:real).
                 (open_real_interval:real#real->real->bool)
                 ((real_neg:real->real) (B:real),(B:real)) SUBSET
                 (closed_real_interval:(real#real)list->real->bool)
                 [(a:real),(b:real)]
                 ==> (real_lt:real->real->bool)
                     ((real_abs:real->real)
                     ((real_sub:real->real->real)
                      ((real_integral:(real->bool)->(real->real)->real)
                       ((closed_real_interval:(real#real)list->real->bool)
                       [(a:real),(b:real)])
                      (\(x:real).
                           (Re:real^2->real)
                           ((complex_mul:real^2->real^2->real^2)
                            ((cnj:real^2->real^2)
                            ((g:real->real^2) (x:real)))
                           ((f:real->real^2) (x:real)))))
                     ((real_of_num:num->real)0)))
                     (e:real)))) [4]
    proof
      assume !(a:real) (b:real).
                 ?(k:real->bool).
                     (real_negligible:(real->bool)->bool)
                     (k:real->bool) /\
                     (!(x:real).
                          (x:real) IN
                          (closed_real_interval:(real#real)list->real->bool)
                          [(a:real),(b:real)] DIFF
                          (k:real->bool)
                          ==> (f:real->real^2) (x:real) =
                              (Cx:real->real^2)
                              ((real_of_num:num->real)0)) [5];
      !(a:real) (b:real).
          ((\(x:real).
                (Re:real^2->real)
                ((complex_mul:real^2->real^2->real^2)
                 ((cnj:real^2->real^2) ((g:real->real^2) (x:real)))
                ((f:real->real^2) (x:real)))) has_real_integral
           (real_of_num:num->real)0)
          ((closed_real_interval:(real#real)list->real->bool)
          [(a:real),(b:real)]) [6]
      proof
        let a b be real;
        !(s:real->bool).
            (real_negligible:(real->bool)->bool) (s:real->bool) /\
            (!(x:real).
                 (x:real) IN
                 (closed_real_interval:(real#real)list->real->bool)
                 [(a:real),(b:real)] DIFF
                 (s:real->bool)
                 ==> (f:real->real^2) (x:real) =
                     (Cx:real->real^2) ((real_of_num:num->real)0))
            ==> (?(s:real->bool).
                     (real_negligible:(real->bool)->bool)
                     (s:real->bool) /\
                     (!(x:real).
                          (x:real) IN
                          (closed_real_interval:(real#real)list->real->bool)
                          [(a:real),(b:real)] DIFF
                          (s:real->bool)
                          ==> (\(x:real).
                                   (Re:real^2->real)
                                   ((complex_mul:real^2->real^2->real^2)
                                    ((cnj:real^2->real^2)
                                    ((g:real->real^2) (x:real)))
                                   ((f:real->real^2) (x:real))))
                              (x:real) =
                              (real_of_num:num->real)0)) [7]
        proof
          let s be real->bool;
          assume (real_negligible:(real->bool)->bool) (s:real->bool) /\
                 (!(x:real).
                      (x:real) IN
                      (closed_real_interval:(real#real)list->real->bool)
                      [(a:real),(b:real)] DIFF
                      (s:real->bool)
                      ==> (f:real->real^2) (x:real) =
                          (Cx:real->real^2) ((real_of_num:num->real)0)) [8];
          (real_negligible:(real->bool)->bool) (s:real->bool) /\
          (!(x:real).
               (x:real) IN
               (closed_real_interval:(real#real)list->real->bool)
               [(a:real),(b:real)] DIFF
               (s:real->bool)
               ==> (\(x:real).
                        (Re:real^2->real)
                        ((complex_mul:real^2->real^2->real^2)
                         ((cnj:real^2->real^2)
                         ((g:real->real^2) (x:real)))
                        ((f:real->real^2) (x:real))))
                   (x:real) =
                   (real_of_num:num->real)0) [9]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [COMPLEX_MUL_RZERO; RE_CX; IM_CX])),8;
        qed
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (Pa.EXISTS_TAC "s")),8,9;
        ?(s:real->bool).
            (real_negligible:(real->bool)->bool) (s:real->bool) /\
            (!(x:real).
                 (x:real) IN
                 (closed_real_interval:(real#real)list->real->bool)
                 [(a:real),(b:real)] DIFF
                 (s:real->bool)
                 ==> (\(x:real).
                          (Re:real^2->real)
                          ((complex_mul:real^2->real^2->real^2)
                           ((cnj:real^2->real^2)
                           ((g:real->real^2) (x:real)))
                          ((f:real->real^2) (x:real))))
                     (x:real) =
                     (real_of_num:num->real)0) [10]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM ((o) (X_CHOOSE_TAC (parse_term "s:real->bool")) SPEC_ALL))),5,7;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC HAS_REAL_INTEGRAL_NEGLIGIBLE),5,10;
      (!(a:real) (b:real).
           ((\(x:real).
                 (Re:real^2->real)
                 ((complex_mul:real^2->real^2->real^2)
                  ((cnj:real^2->real^2) ((g:real->real^2) (x:real)))
                 ((f:real->real^2) (x:real)))) has_real_integral
            (real_of_num:num->real)0)
           ((closed_real_interval:(real#real)list->real->bool)
           [(a:real),(b:real)]))
      ==> (!(a:real) (b:real).
               (\(x:real).
                    (Re:real^2->real)
                    ((complex_mul:real^2->real^2->real^2)
                     ((cnj:real^2->real^2) ((g:real->real^2) (x:real)))
                    ((f:real->real^2) (x:real)))) real_integrable_on
               (closed_real_interval:(real#real)list->real->bool)
               [(a:real),(b:real)]) /\
          (!(e:real).
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (e:real)
               ==> (?(B:real).
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        (B:real) /\
                        (!(a:real) (b:real).
                             (open_real_interval:real#real->real->bool)
                             ((real_neg:real->real) (B:real),(B:real)) SUBSET
                             (closed_real_interval:(real#real)list->real->bool)
                             [(a:real),(b:real)]
                             ==> (real_lt:real->real->bool)
                                 ((real_abs:real->real)
                                 ((real_sub:real->real->real)
                                  ((real_integral:(real->bool)->(real->real)->real)
                                   ((closed_real_interval:(real#real)list->real->bool)
                                   [(a:real),(b:real)])
                                  (\(x:real).
                                       (Re:real^2->real)
                                       ((complex_mul:real^2->real^2->real^2)
                                        ((cnj:real^2->real^2)
                                        ((g:real->real^2) (x:real)))
                                       ((f:real->real^2) (x:real)))))
                                 ((real_of_num:num->real)0)))
                                 (e:real)))) [11]
      proof
        assume !(a:real) (b:real).
                   ((\(x:real).
                         (Re:real^2->real)
                         ((complex_mul:real^2->real^2->real^2)
                          ((cnj:real^2->real^2)
                          ((g:real->real^2) (x:real)))
                         ((f:real->real^2) (x:real)))) has_real_integral
                    (real_of_num:num->real)0)
                   ((closed_real_interval:(real#real)list->real->bool)
                   [(a:real),(b:real)]) [12];
      qed
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC
  [REAL_SUB_RZERO; HAS_REAL_INTEGRAL_INTEGRABLE_INTEGRAL; REAL_ABS_0]),5,12;
    qed by MIZ3_HOL_BRANCHES [""] 2 (Pa.SUBGOAL_THEN
  "!a b.  ((\\x. Re (cnj (g x) * f x)) has_real_integral &0)\n     (real_interval [a,b])"
  ASSUME_TAC),5,6,11;
    (!(a:real) (b:real).
    (\(x:real).
    (Re:real^2->real)
    ((complex_mul:real^2->real^2->real^2)
     ((cnj:real^2->real^2) ((g:real->real^2) (x:real)))
    ((f:real->real^2) (x:real)))) real_integrable_on
    (closed_real_interval:(real#real)list->real->bool) [(a:real),(b:real)]) /\
    (!(e:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
    ==> (?(B:real).
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (B:real) /\
        (!(a:real) (b:real).
             (open_real_interval:real#real->real->bool)
             ((real_neg:real->real) (B:real),(B:real)) SUBSET
             (closed_real_interval:(real#real)list->real->bool)
             [(a:real),(b:real)]
             ==> (real_lt:real->real->bool)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real)
                  ((real_integral:(real->bool)->(real->real)->real)
                   ((closed_real_interval:(real#real)list->real->bool)
                   [(a:real),(b:real)])
                  (\(x:real).
                       (Re:real^2->real)
                       ((complex_mul:real^2->real^2->real^2)
                        ((cnj:real^2->real^2)
                        ((g:real->real^2) (x:real)))
                       ((f:real->real^2) (x:real)))))
                 ((real_of_num:num->real)0)))
                 (e:real)))) [13]
      by MIZ3_HOL_BRANCHES [""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [is_almost_zero])),3,4;
    ((\(x:real).
    (Re:real^2->real)
    ((complex_mul:real^2->real^2->real^2)
    ((cnj:real^2->real^2) ((g:real->real^2) (x:real)))
    ((f:real->real^2) (x:real)))) has_real_integral
    (real_of_num:num->real)0)
    (:real) [14]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [HAS_REAL_INTEGRAL_ALT; SET_RULE (parse_term "x IN (:real)")]),3,13;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC REAL_INTEGRAL_UNIQUE),3,14;
  !(g:real->real^2) (f:real->real^2).
      (is_almost_zero1:(real->real^2)->bool) (f:real->real^2)
      ==> (real_integral:(real->bool)->(real->real)->real) (:real)
          (\(x:real).
               (Im:real^2->real)
               ((complex_mul:real^2->real^2->real^2)
                ((cnj:real^2->real^2) ((g:real->real^2) (x:real)))
               ((f:real->real^2) (x:real)))) =
          (real_of_num:num->real)0 [15]
  proof
    let g f be real->real^2;
    assume (is_almost_zero1:(real->real^2)->bool) (f:real->real^2) [16];
    (!(a:real) (b:real).
    ?(k:real->bool).
    (real_negligible:(real->bool)->bool) (k:real->bool) /\
    (!(x:real).
        (x:real) IN
        (closed_real_interval:(real#real)list->real->bool)
        [(a:real),(b:real)] DIFF
        (k:real->bool)
        ==> (f:real->real^2) (x:real) =
            (Cx:real->real^2) ((real_of_num:num->real)0)))
    ==> (!(a:real) (b:real).
    (\(x:real).
        (Im:real^2->real)
        ((complex_mul:real^2->real^2->real^2)
         ((cnj:real^2->real^2) ((g:real->real^2) (x:real)))
        ((f:real->real^2) (x:real)))) real_integrable_on
    (closed_real_interval:(real#real)list->real->bool)
    [(a:real),(b:real)]) /\
    (!(e:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
    ==> (?(B:real).
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (B:real) /\
            (!(a:real) (b:real).
                 (open_real_interval:real#real->real->bool)
                 ((real_neg:real->real) (B:real),(B:real)) SUBSET
                 (closed_real_interval:(real#real)list->real->bool)
                 [(a:real),(b:real)]
                 ==> (real_lt:real->real->bool)
                     ((real_abs:real->real)
                     ((real_sub:real->real->real)
                      ((real_integral:(real->bool)->(real->real)->real)
                       ((closed_real_interval:(real#real)list->real->bool)
                       [(a:real),(b:real)])
                      (\(x:real).
                           (Im:real^2->real)
                           ((complex_mul:real^2->real^2->real^2)
                            ((cnj:real^2->real^2)
                            ((g:real->real^2) (x:real)))
                           ((f:real->real^2) (x:real)))))
                     ((real_of_num:num->real)0)))
                     (e:real)))) [17]
    proof
      assume !(a:real) (b:real).
                 ?(k:real->bool).
                     (real_negligible:(real->bool)->bool)
                     (k:real->bool) /\
                     (!(x:real).
                          (x:real) IN
                          (closed_real_interval:(real#real)list->real->bool)
                          [(a:real),(b:real)] DIFF
                          (k:real->bool)
                          ==> (f:real->real^2) (x:real) =
                              (Cx:real->real^2)
                              ((real_of_num:num->real)0)) [18];
      !(a:real) (b:real).
          ((\(x:real).
                (Im:real^2->real)
                ((complex_mul:real^2->real^2->real^2)
                 ((cnj:real^2->real^2) ((g:real->real^2) (x:real)))
                ((f:real->real^2) (x:real)))) has_real_integral
           (real_of_num:num->real)0)
          ((closed_real_interval:(real#real)list->real->bool)
          [(a:real),(b:real)]) [19]
      proof
        let a b be real;
        !(s:real->bool).
            (real_negligible:(real->bool)->bool) (s:real->bool) /\
            (!(x:real).
                 (x:real) IN
                 (closed_real_interval:(real#real)list->real->bool)
                 [(a:real),(b:real)] DIFF
                 (s:real->bool)
                 ==> (f:real->real^2) (x:real) =
                     (Cx:real->real^2) ((real_of_num:num->real)0))
            ==> (?(s:real->bool).
                     (real_negligible:(real->bool)->bool)
                     (s:real->bool) /\
                     (!(x:real).
                          (x:real) IN
                          (closed_real_interval:(real#real)list->real->bool)
                          [(a:real),(b:real)] DIFF
                          (s:real->bool)
                          ==> (\(x:real).
                                   (Im:real^2->real)
                                   ((complex_mul:real^2->real^2->real^2)
                                    ((cnj:real^2->real^2)
                                    ((g:real->real^2) (x:real)))
                                   ((f:real->real^2) (x:real))))
                              (x:real) =
                              (real_of_num:num->real)0)) [20]
        proof
          let s be real->bool;
          assume (real_negligible:(real->bool)->bool) (s:real->bool) /\
                 (!(x:real).
                      (x:real) IN
                      (closed_real_interval:(real#real)list->real->bool)
                      [(a:real),(b:real)] DIFF
                      (s:real->bool)
                      ==> (f:real->real^2) (x:real) =
                          (Cx:real->real^2) ((real_of_num:num->real)0)) [21];
          (real_negligible:(real->bool)->bool) (s:real->bool) /\
          (!(x:real).
               (x:real) IN
               (closed_real_interval:(real#real)list->real->bool)
               [(a:real),(b:real)] DIFF
               (s:real->bool)
               ==> (\(x:real).
                        (Im:real^2->real)
                        ((complex_mul:real^2->real^2->real^2)
                         ((cnj:real^2->real^2)
                         ((g:real->real^2) (x:real)))
                        ((f:real->real^2) (x:real))))
                   (x:real) =
                   (real_of_num:num->real)0) [22]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [COMPLEX_MUL_RZERO; RE_CX; IM_CX])),21;
        qed
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (Pa.EXISTS_TAC "s")),21,22;
        ?(s:real->bool).
            (real_negligible:(real->bool)->bool) (s:real->bool) /\
            (!(x:real).
                 (x:real) IN
                 (closed_real_interval:(real#real)list->real->bool)
                 [(a:real),(b:real)] DIFF
                 (s:real->bool)
                 ==> (\(x:real).
                          (Im:real^2->real)
                          ((complex_mul:real^2->real^2->real^2)
                           ((cnj:real^2->real^2)
                           ((g:real->real^2) (x:real)))
                          ((f:real->real^2) (x:real))))
                     (x:real) =
                     (real_of_num:num->real)0) [23]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM ((o) (X_CHOOSE_TAC (parse_term "s:real->bool")) SPEC_ALL))),18,20;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC HAS_REAL_INTEGRAL_NEGLIGIBLE),18,23;
      (!(a:real) (b:real).
           ((\(x:real).
                 (Im:real^2->real)
                 ((complex_mul:real^2->real^2->real^2)
                  ((cnj:real^2->real^2) ((g:real->real^2) (x:real)))
                 ((f:real->real^2) (x:real)))) has_real_integral
            (real_of_num:num->real)0)
           ((closed_real_interval:(real#real)list->real->bool)
           [(a:real),(b:real)]))
      ==> (!(a:real) (b:real).
               (\(x:real).
                    (Im:real^2->real)
                    ((complex_mul:real^2->real^2->real^2)
                     ((cnj:real^2->real^2) ((g:real->real^2) (x:real)))
                    ((f:real->real^2) (x:real)))) real_integrable_on
               (closed_real_interval:(real#real)list->real->bool)
               [(a:real),(b:real)]) /\
          (!(e:real).
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (e:real)
               ==> (?(B:real).
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        (B:real) /\
                        (!(a:real) (b:real).
                             (open_real_interval:real#real->real->bool)
                             ((real_neg:real->real) (B:real),(B:real)) SUBSET
                             (closed_real_interval:(real#real)list->real->bool)
                             [(a:real),(b:real)]
                             ==> (real_lt:real->real->bool)
                                 ((real_abs:real->real)
                                 ((real_sub:real->real->real)
                                  ((real_integral:(real->bool)->(real->real)->real)
                                   ((closed_real_interval:(real#real)list->real->bool)
                                   [(a:real),(b:real)])
                                  (\(x:real).
                                       (Im:real^2->real)
                                       ((complex_mul:real^2->real^2->real^2)
                                        ((cnj:real^2->real^2)
                                        ((g:real->real^2) (x:real)))
                                       ((f:real->real^2) (x:real)))))
                                 ((real_of_num:num->real)0)))
                                 (e:real)))) [24]
      proof
        assume !(a:real) (b:real).
                   ((\(x:real).
                         (Im:real^2->real)
                         ((complex_mul:real^2->real^2->real^2)
                          ((cnj:real^2->real^2)
                          ((g:real->real^2) (x:real)))
                         ((f:real->real^2) (x:real)))) has_real_integral
                    (real_of_num:num->real)0)
                   ((closed_real_interval:(real#real)list->real->bool)
                   [(a:real),(b:real)]) [25];
      qed
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC
  [REAL_SUB_RZERO; HAS_REAL_INTEGRAL_INTEGRABLE_INTEGRAL; REAL_ABS_0]),18,25;
    qed by MIZ3_HOL_BRANCHES [""] 2 (Pa.SUBGOAL_THEN
  "!a b.  ((\\x. Im (cnj (g x) * f x)) has_real_integral &0)\n     (real_interval [a,b])"
  ASSUME_TAC),18,19,24;
    (!(a:real) (b:real).
    (\(x:real).
    (Im:real^2->real)
    ((complex_mul:real^2->real^2->real^2)
     ((cnj:real^2->real^2) ((g:real->real^2) (x:real)))
    ((f:real->real^2) (x:real)))) real_integrable_on
    (closed_real_interval:(real#real)list->real->bool) [(a:real),(b:real)]) /\
    (!(e:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
    ==> (?(B:real).
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (B:real) /\
        (!(a:real) (b:real).
             (open_real_interval:real#real->real->bool)
             ((real_neg:real->real) (B:real),(B:real)) SUBSET
             (closed_real_interval:(real#real)list->real->bool)
             [(a:real),(b:real)]
             ==> (real_lt:real->real->bool)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real)
                  ((real_integral:(real->bool)->(real->real)->real)
                   ((closed_real_interval:(real#real)list->real->bool)
                   [(a:real),(b:real)])
                  (\(x:real).
                       (Im:real^2->real)
                       ((complex_mul:real^2->real^2->real^2)
                        ((cnj:real^2->real^2)
                        ((g:real->real^2) (x:real)))
                       ((f:real->real^2) (x:real)))))
                 ((real_of_num:num->real)0)))
                 (e:real)))) [26]
      by MIZ3_HOL_BRANCHES [""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [is_almost_zero])),16,17;
    ((\(x:real).
    (Im:real^2->real)
    ((complex_mul:real^2->real^2->real^2)
    ((cnj:real^2->real^2) ((g:real->real^2) (x:real)))
    ((f:real->real^2) (x:real)))) has_real_integral
    (real_of_num:num->real)0)
    (:real) [27]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [HAS_REAL_INTEGRAL_ALT; SET_RULE (parse_term "x IN (:real)")]),16,26;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC REAL_INTEGRAL_UNIQUE),16,27;
  !(f:real->real^2) (g:real->real^2).
      (is_almost_zero1:(real->real^2)->bool) (f:real->real^2)
      ==> (real_integral:(real->bool)->(real->real)->real) (:real)
          (\(x:real).
               (Re:real^2->real)
               ((complex_mul:real^2->real^2->real^2)
                ((cnj:real^2->real^2) ((g:real->real^2) (x:real)))
               ((f:real->real^2) (x:real)))) =
          (real_of_num:num->real)0 /\
          (real_integral:(real->bool)->(real->real)->real) (:real)
          (\(x:real).
               (Im:real^2->real)
               ((complex_mul:real^2->real^2->real^2)
                ((cnj:real^2->real^2) ((g:real->real^2) (x:real)))
               ((f:real->real^2) (x:real)))) =
          (real_of_num:num->real)0 [28]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,15;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [r_inprod; COMPLEX_EQ; CX_DEF; RE; IM]),28;
|miz}));;

let RINPROD_ZERO_EQ = Miz3_inline.prove
(`!x y. x IN sq_integrable  /\ r_inprod x x = Cx(&0)
     ==> r_inprod y x = Cx(&0)`,
 ("@binding:Functionspaces/L2.ml:164:4:RINPROD_ZERO_EQ:0", {miz|forall x y.
    x IN sq_integrable /\ r_inprod x x = Cx (&0)
    ==> r_inprod y x = Cx (&0) by MESON_TAC [ALOMST_ZERO_ZERO; RINPROD_ALMOST_ZERO];
|miz}));;

let SQ_RULE = (Miz3_inline.theorem "@binding:Functionspaces/L2.ml:169:4:SQ_RULE:0" {miz|parameter a b be real;
(a + b) pow 2 = a pow 2 + b pow 2 + &2 * a * b by REAL_FIELD;
|miz});;
let SQ_RULE_SUB = (Miz3_inline.theorem "@binding:Functionspaces/L2.ml:170:4:SQ_RULE_SUB:0" {miz|parameter a b be real;
(a - b) pow 2 = a pow 2 + b pow 2 - &2 * a * b by REAL_FIELD;
|miz});;

let ABS_POW_2 = (Miz3_inline.theorem "@binding:Functionspaces/L2.ml:172:4:ABS_POW_2:0" {miz|forall x. abs (x pow 2) = x pow 2 by MESON [REAL_ABS_REFL; REAL_LE_POW_2];
|miz});;

let SQ_INTEGRABLE_SUBSPACE = Miz3_inline.prove(
`is_cfun_subspace sq_integrable`,
("@binding:Functionspaces/L2.ml:174:4:SQ_INTEGRABLE_SUBSPACE:0", {miz|(is_cfun_subspace:((real->real^2)->bool)->bool)
(sq_integrable:(real->real^2)->bool) [1]
proof
  !(a:real^2) (x:real->real^2).
      (\(x':real).
           (real_pow:real->num->real)
           ((vector_norm:real^2->real) ((x:real->real^2) (x':real)))
           2) real_integrable_on
      (:real)
      ==> (\(x':real). (Im:real^2->real) ((x:real->real^2) (x':real))) real_measurable_on
          (:real)
      ==> (\(x':real). (Re:real^2->real) ((x:real->real^2) (x':real))) real_measurable_on
          (:real)
      ==> (\(x':real).
               (Re:real^2->real)
               ((cfun_smul:real^2->(real->real^2)->real->real^2)
                (a:real^2)
                (x:real->real^2)
               (x':real))) real_measurable_on
          (:real) [2]
  proof
    let a be real^2;
    let x be real->real^2;
    assume (\(x':real).
                (real_pow:real->num->real)
                ((vector_norm:real^2->real)
                ((x:real->real^2) (x':real)))
                2) real_integrable_on
           (:real) [3];
    assume (\(x':real). (Im:real^2->real) ((x:real->real^2) (x':real))) real_measurable_on
           (:real) [4];
    assume (\(x':real). (Re:real^2->real) ((x:real->real^2) (x':real))) real_measurable_on
           (:real) [5];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC
  [CFUN_SMUL;
  REAL_MEASURABLE_ON_LMUL;
  RE;
  complex_mul;
  REAL_MEASURABLE_ON_SUB]),5,4,3;
  !(a:real^2) (x:real->real^2).
      (\(x':real).
           (real_pow:real->num->real)
           ((vector_norm:real^2->real) ((x:real->real^2) (x':real)))
           2) real_integrable_on
      (:real)
      ==> (\(x':real). (Im:real^2->real) ((x:real->real^2) (x':real))) real_measurable_on
          (:real)
      ==> (\(x':real). (Re:real^2->real) ((x:real->real^2) (x':real))) real_measurable_on
          (:real)
      ==> (\(x':real).
               (Im:real^2->real)
               ((cfun_smul:real^2->(real->real^2)->real->real^2)
                (a:real^2)
                (x:real->real^2)
               (x':real))) real_measurable_on
          (:real) [6]
  proof
    let a be real^2;
    let x be real->real^2;
    assume (\(x':real).
                (real_pow:real->num->real)
                ((vector_norm:real^2->real)
                ((x:real->real^2) (x':real)))
                2) real_integrable_on
           (:real) [7];
    assume (\(x':real). (Im:real^2->real) ((x:real->real^2) (x':real))) real_measurable_on
           (:real) [8];
    assume (\(x':real). (Re:real^2->real) ((x:real->real^2) (x':real))) real_measurable_on
           (:real) [9];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC
  [CFUN_SMUL;
  REAL_MEASURABLE_ON_LMUL;
  IM;
  complex_mul;
  REAL_MEASURABLE_ON_ADD]),9,8,7;
  !(a:real^2) (x:real->real^2).
      (\(x':real).
           (real_pow:real->num->real)
           ((vector_norm:real^2->real) ((x:real->real^2) (x':real)))
           2) real_integrable_on
      (:real)
      ==> (\(x':real). (Im:real^2->real) ((x:real->real^2) (x':real))) real_measurable_on
          (:real)
      ==> (\(x':real). (Re:real^2->real) ((x:real->real^2) (x':real))) real_measurable_on
          (:real)
      ==> (\(x':real).
               (real_pow:real->num->real)
               ((vector_norm:real^2->real)
               ((cfun_smul:real^2->(real->real^2)->real->real^2)
                (a:real^2)
                (x:real->real^2)
               (x':real)))
               2) real_integrable_on
          (:real) [10]
  proof
    let a be real^2;
    let x be real->real^2;
    assume (\(x':real).
                (real_pow:real->num->real)
                ((vector_norm:real^2->real)
                ((x:real->real^2) (x':real)))
                2) real_integrable_on
           (:real) [11];
    assume (\(x':real). (Im:real^2->real) ((x:real->real^2) (x':real))) real_measurable_on
           (:real) [12];
    assume (\(x':real). (Re:real^2->real) ((x:real->real^2) (x':real))) real_measurable_on
           (:real) [13];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC
  [CFUN_SMUL; COMPLEX_NORM_MUL; REAL_POW_MUL; REAL_INTEGRABLE_LMUL]),13,12,11;
  !(x:real->real^2) (y:real->real^2).
      (\(x:real).
           (real_pow:real->num->real)
           ((vector_norm:real^2->real) ((y:real->real^2) (x:real)))
           2) real_integrable_on
      (:real)
      ==> (\(x:real). (Im:real^2->real) ((y:real->real^2) (x:real))) real_measurable_on
          (:real)
      ==> (\(x:real). (Re:real^2->real) ((y:real->real^2) (x:real))) real_measurable_on
          (:real)
      ==> (\(x':real).
               (real_pow:real->num->real)
               ((vector_norm:real^2->real)
               ((x:real->real^2) (x':real)))
               2) real_integrable_on
          (:real)
      ==> (\(x':real). (Im:real^2->real) ((x:real->real^2) (x':real))) real_measurable_on
          (:real)
      ==> (\(x':real). (Re:real^2->real) ((x:real->real^2) (x':real))) real_measurable_on
          (:real)
      ==> (\(x':real).
               (Re:real^2->real)
               ((cfun_add:(real->real^2)->(real->real^2)->real->real^2)
                (x:real->real^2)
                (y:real->real^2)
               (x':real))) real_measurable_on
          (:real) [14]
  proof
    let x y be real->real^2;
    assume (\(x:real).
                (real_pow:real->num->real)
                ((vector_norm:real^2->real)
                ((y:real->real^2) (x:real)))
                2) real_integrable_on
           (:real) [15];
    assume (\(x:real). (Im:real^2->real) ((y:real->real^2) (x:real))) real_measurable_on
           (:real) [16];
    assume (\(x:real). (Re:real^2->real) ((y:real->real^2) (x:real))) real_measurable_on
           (:real) [17];
    assume (\(x':real).
                (real_pow:real->num->real)
                ((vector_norm:real^2->real)
                ((x:real->real^2) (x':real)))
                2) real_integrable_on
           (:real) [18];
    assume (\(x':real). (Im:real^2->real) ((x:real->real^2) (x':real))) real_measurable_on
           (:real) [19];
    assume (\(x':real). (Re:real^2->real) ((x:real->real^2) (x':real))) real_measurable_on
           (:real) [20];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [CFUN_ADD_THM; RE_ADD; REAL_MEASURABLE_ON_ADD]),20,19,18,17,16,15;
  !(x:real->real^2) (y:real->real^2).
      (\(x:real).
           (real_pow:real->num->real)
           ((vector_norm:real^2->real) ((y:real->real^2) (x:real)))
           2) real_integrable_on
      (:real)
      ==> (\(x:real). (Im:real^2->real) ((y:real->real^2) (x:real))) real_measurable_on
          (:real)
      ==> (\(x:real). (Re:real^2->real) ((y:real->real^2) (x:real))) real_measurable_on
          (:real)
      ==> (\(x':real).
               (real_pow:real->num->real)
               ((vector_norm:real^2->real)
               ((x:real->real^2) (x':real)))
               2) real_integrable_on
          (:real)
      ==> (\(x':real). (Im:real^2->real) ((x:real->real^2) (x':real))) real_measurable_on
          (:real)
      ==> (\(x':real). (Re:real^2->real) ((x:real->real^2) (x':real))) real_measurable_on
          (:real)
      ==> (\(x':real).
               (Im:real^2->real)
               ((cfun_add:(real->real^2)->(real->real^2)->real->real^2)
                (x:real->real^2)
                (y:real->real^2)
               (x':real))) real_measurable_on
          (:real) [21]
  proof
    let x y be real->real^2;
    assume (\(x:real).
                (real_pow:real->num->real)
                ((vector_norm:real^2->real)
                ((y:real->real^2) (x:real)))
                2) real_integrable_on
           (:real) [22];
    assume (\(x:real). (Im:real^2->real) ((y:real->real^2) (x:real))) real_measurable_on
           (:real) [23];
    assume (\(x:real). (Re:real^2->real) ((y:real->real^2) (x:real))) real_measurable_on
           (:real) [24];
    assume (\(x':real).
                (real_pow:real->num->real)
                ((vector_norm:real^2->real)
                ((x:real->real^2) (x':real)))
                2) real_integrable_on
           (:real) [25];
    assume (\(x':real). (Im:real^2->real) ((x:real->real^2) (x':real))) real_measurable_on
           (:real) [26];
    assume (\(x':real). (Re:real^2->real) ((x:real->real^2) (x':real))) real_measurable_on
           (:real) [27];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [CFUN_ADD_THM; IM_ADD; REAL_MEASURABLE_ON_ADD]),27,26,25,24,23,22;
  !(x:real->real^2) (y:real->real^2).
      (\(x:real).
           (real_pow:real->num->real)
           ((vector_norm:real^2->real) ((y:real->real^2) (x:real)))
           2) real_integrable_on
      (:real)
      ==> (\(x:real). (Im:real^2->real) ((y:real->real^2) (x:real))) real_measurable_on
          (:real)
      ==> (\(x:real). (Re:real^2->real) ((y:real->real^2) (x:real))) real_measurable_on
          (:real)
      ==> (\(x':real).
               (real_pow:real->num->real)
               ((vector_norm:real^2->real)
               ((x:real->real^2) (x':real)))
               2) real_integrable_on
          (:real)
      ==> (\(x':real). (Im:real^2->real) ((x:real->real^2) (x':real))) real_measurable_on
          (:real)
      ==> (\(x':real). (Re:real^2->real) ((x:real->real^2) (x':real))) real_measurable_on
          (:real)
      ==> (\(x':real).
               (real_pow:real->num->real)
               ((vector_norm:real^2->real)
               ((cfun_add:(real->real^2)->(real->real^2)->real->real^2)
                (x:real->real^2)
                (y:real->real^2)
               (x':real)))
               2) real_integrable_on
          (:real) [28]
  proof
    let x y be real->real^2;
    assume (\(x:real).
                (real_pow:real->num->real)
                ((vector_norm:real^2->real)
                ((y:real->real^2) (x:real)))
                2) real_integrable_on
           (:real) [29];
    assume (\(x:real). (Im:real^2->real) ((y:real->real^2) (x:real))) real_measurable_on
           (:real) [30];
    assume (\(x:real). (Re:real^2->real) ((y:real->real^2) (x:real))) real_measurable_on
           (:real) [31];
    assume (\(x':real).
                (real_pow:real->num->real)
                ((vector_norm:real^2->real)
                ((x:real->real^2) (x':real)))
                2) real_integrable_on
           (:real) [32];
    assume (\(x':real). (Im:real^2->real) ((x:real->real^2) (x':real))) real_measurable_on
           (:real) [33];
    assume (\(x':real). (Re:real^2->real) ((x:real->real^2) (x':real))) real_measurable_on
           (:real) [34];
    (\(x:real).
    (real_add:real->real->real)
    ((real_pow:real->num->real)
    ((Re:real^2->real) ((y:real->real^2) (x:real)))
    2)
    ((real_pow:real->num->real)
    ((Im:real^2->real) ((y:real->real^2) (x:real)))
    2)) real_integrable_on
    (:real)
    ==> (\(x:real). (Im:real^2->real) ((y:real->real^2) (x:real))) real_measurable_on
    (:real)
    ==> (\(x:real). (Re:real^2->real) ((y:real->real^2) (x:real))) real_measurable_on
    (:real)
    ==> (\(x':real).
    (real_add:real->real->real)
    ((real_pow:real->num->real)
    ((Re:real^2->real) ((x:real->real^2) (x':real)))
    2)
    ((real_pow:real->num->real)
    ((Im:real^2->real) ((x:real->real^2) (x':real)))
    2)) real_integrable_on
    (:real)
    ==> (\(x':real).
    (real_pow:real->num->real)
    ((vector_norm:real^2->real)
    ((cfun_add:(real->real^2)->(real->real^2)->real->real^2)
    (x:real->real^2)
    (y:real->real^2)
    (x':real)))
    2) real_integrable_on
    (:real) [35]
    proof
      assume (\(x:real).
                  (real_add:real->real->real)
                  ((real_pow:real->num->real)
                   ((Re:real^2->real) ((y:real->real^2) (x:real)))
                  2)
                  ((real_pow:real->num->real)
                   ((Im:real^2->real) ((y:real->real^2) (x:real)))
                  2)) real_integrable_on
             (:real) [36];
      assume (\(x:real). (Im:real^2->real) ((y:real->real^2) (x:real))) real_measurable_on
             (:real) [37];
      assume (\(x:real). (Re:real^2->real) ((y:real->real^2) (x:real))) real_measurable_on
             (:real) [38];
      assume (\(x':real).
                  (real_add:real->real->real)
                  ((real_pow:real->num->real)
                   ((Re:real^2->real) ((x:real->real^2) (x':real)))
                  2)
                  ((real_pow:real->num->real)
                   ((Im:real^2->real) ((x:real->real^2) (x':real)))
                  2)) real_integrable_on
             (:real) [39];
      !(x':real).
          (x':real) IN (:real)
          ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
              ((real_add:real->real->real)
               ((real_pow:real->num->real)
                ((real_sub:real->real->real)
                 ((real_abs:real->real)
                 ((Re:real^2->real) ((x:real->real^2) (x':real))))
                ((real_abs:real->real)
                ((Re:real^2->real) ((y:real->real^2) (x':real)))))
               2)
              ((real_add:real->real->real)
               ((real_pow:real->num->real)
                ((real_abs:real->real)
                ((Im:real^2->real) ((x:real->real^2) (x':real))))
               2)
              ((real_pow:real->num->real)
               ((real_abs:real->real)
               ((Im:real^2->real) ((y:real->real^2) (x':real))))
              2))) [40]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (MESON_TAC [REAL_LE_ADD; REAL_LE_POW_2]),34,33,39,38,37,36;
      !(x':real).
          (x':real) IN (:real)
          ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
              ((real_sub:real->real->real)
               ((real_add:real->real->real)
                ((real_add:real->real->real)
                 ((real_abs:real->real)
                 ((real_pow:real->num->real)
                  ((Re:real^2->real) ((x:real->real^2) (x':real)))
                 2))
                ((real_abs:real->real)
                ((real_pow:real->num->real)
                 ((Im:real^2->real) ((x:real->real^2) (x':real)))
                2)))
               ((real_add:real->real->real)
                ((real_abs:real->real)
                ((real_pow:real->num->real)
                 ((Re:real^2->real) ((y:real->real^2) (x':real)))
                2))
               ((real_abs:real->real)
               ((real_pow:real->num->real)
                ((Im:real^2->real) ((y:real->real^2) (x':real)))
               2))))
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              ((real_mul:real->real->real)
               ((real_abs:real->real)
               ((Re:real^2->real) ((x:real->real^2) (x':real))))
              ((real_abs:real->real)
              ((Re:real^2->real) ((y:real->real^2) (x':real))))))) [41] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [REAL_ARITH (parse_term "(((a1:real)+b1)+a2+b2)-c1 = (a1+a2-c1)+b1+b2");
  GSYM SQ_RULE_SUB;
  REAL_ABS_POW]),34,33,39,38,37,36,40;
      !(x':real).
          (x':real) IN (:real)
          ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
              ((real_sub:real->real->real)
               ((real_add:real->real->real)
                ((real_add:real->real->real)
                 ((real_pow:real->num->real)
                  ((Re:real^2->real) ((x:real->real^2) (x':real)))
                 2)
                ((real_pow:real->num->real)
                 ((Im:real^2->real) ((x:real->real^2) (x':real)))
                2))
               ((real_add:real->real->real)
                ((real_pow:real->num->real)
                 ((Re:real^2->real) ((y:real->real^2) (x':real)))
                2)
               ((real_pow:real->num->real)
                ((Im:real^2->real) ((y:real->real^2) (x':real)))
               2)))
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              ((real_mul:real->real->real)
               ((real_abs:real->real)
               ((Re:real^2->real) ((x:real->real^2) (x':real))))
              ((real_abs:real->real)
              ((Re:real^2->real) ((y:real->real^2) (x':real))))))) [42]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM ABS_POW_2]),34,33,39,38,37,36,41;
      !(x':real).
          (x':real) IN (:real)
          ==> (real_le:real->real->bool)
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              ((real_mul:real->real->real)
               ((real_abs:real->real)
               ((Re:real^2->real) ((x:real->real^2) (x':real))))
              ((real_abs:real->real)
              ((Re:real^2->real) ((y:real->real^2) (x':real))))))
              ((real_add:real->real->real)
               ((real_add:real->real->real)
                ((real_pow:real->num->real)
                 ((Re:real^2->real) ((x:real->real^2) (x':real)))
                2)
               ((real_pow:real->num->real)
                ((Im:real^2->real) ((x:real->real^2) (x':real)))
               2))
              ((real_add:real->real->real)
               ((real_pow:real->num->real)
                ((Re:real^2->real) ((y:real->real^2) (x':real)))
               2)
              ((real_pow:real->num->real)
               ((Im:real^2->real) ((y:real->real^2) (x':real)))
              2))) [43]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM REAL_SUB_LE]),34,33,39,38,37,36,42;
      (\(x':real).
           (real_mul:real->real->real) ((real_of_num:num->real)2)
           ((real_mul:real->real->real)
            ((Re:real^2->real) ((x:real->real^2) (x':real)))
           ((Re:real^2->real) ((y:real->real^2) (x':real))))) real_measurable_on
      (:real) /\
      (\(x':real).
           (real_add:real->real->real)
           ((real_add:real->real->real)
            ((real_pow:real->num->real)
             ((Re:real^2->real) ((x:real->real^2) (x':real)))
            2)
           ((real_pow:real->num->real)
            ((Im:real^2->real) ((x:real->real^2) (x':real)))
           2))
           ((real_add:real->real->real)
            ((real_pow:real->num->real)
             ((Re:real^2->real) ((y:real->real^2) (x':real)))
            2)
           ((real_pow:real->num->real)
            ((Im:real^2->real) ((y:real->real^2) (x':real)))
           2))) real_integrable_on
      (:real) /\
      (!(x':real).
           (x':real) IN (:real)
           ==> (real_le:real->real->bool)
               ((real_abs:real->real)
               ((\(x':real).
                     (real_mul:real->real->real)
                     ((real_of_num:num->real)2)
                     ((real_mul:real->real->real)
                      ((Re:real^2->real) ((x:real->real^2) (x':real)))
                     ((Re:real^2->real) ((y:real->real^2) (x':real)))))
               (x':real)))
               ((\(x':real).
                     (real_add:real->real->real)
                     ((real_add:real->real->real)
                      ((real_pow:real->num->real)
                       ((Re:real^2->real) ((x:real->real^2) (x':real)))
                      2)
                     ((real_pow:real->num->real)
                      ((Im:real^2->real) ((x:real->real^2) (x':real)))
                     2))
                     ((real_add:real->real->real)
                      ((real_pow:real->num->real)
                       ((Re:real^2->real) ((y:real->real^2) (x':real)))
                      2)
                     ((real_pow:real->num->real)
                      ((Im:real^2->real) ((y:real->real^2) (x':real)))
                     2)))
               (x':real))) [44] by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [REAL_MEASURABLE_ON_LMUL;
  REAL_MEASURABLE_ON_MUL;
  REAL_INTEGRABLE_ADD;
  REAL_ABS_MUL;
  REAL_ABS_NUM])),34,33,39,38,37,36,43;
      ?(g:real->real).
          (\(x':real).
               (real_mul:real->real->real) ((real_of_num:num->real)2)
               ((real_mul:real->real->real)
                ((Re:real^2->real) ((x:real->real^2) (x':real)))
               ((Re:real^2->real) ((y:real->real^2) (x':real))))) real_measurable_on
          (:real) /\
          (g:real->real) real_integrable_on (:real) /\
          (!(x':real).
               (x':real) IN (:real)
               ==> (real_le:real->real->bool)
                   ((real_abs:real->real)
                   ((\(x':real).
                         (real_mul:real->real->real)
                         ((real_of_num:num->real)2)
                         ((real_mul:real->real->real)
                          ((Re:real^2->real)
                          ((x:real->real^2) (x':real)))
                         ((Re:real^2->real)
                         ((y:real->real^2) (x':real)))))
                   (x':real)))
                   ((g:real->real) (x':real))) [45]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (Pa.EXISTS_TAC
  "\\x'.( Re (x x') pow 2 + Im (x x') pow 2) +\n   (Re (y x') pow 2 + Im (y x') pow 2)")),34,33,39,38,37,36,44;
      (\(x':real).
           (real_mul:real->real->real) ((real_of_num:num->real)2)
           ((real_mul:real->real->real)
            ((Re:real^2->real) ((x:real->real^2) (x':real)))
           ((Re:real^2->real) ((y:real->real^2) (x':real))))) real_integrable_on
      (:real) [46]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE),34,33,39,38,37,36,45;
      !(x':real).
          (x':real) IN (:real)
          ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
              ((real_add:real->real->real)
               ((real_add:real->real->real)
                ((real_pow:real->num->real)
                 ((real_abs:real->real)
                 ((Re:real^2->real) ((x:real->real^2) (x':real))))
                2)
               ((real_pow:real->num->real)
                ((real_abs:real->real)
                ((Re:real^2->real) ((y:real->real^2) (x':real))))
               2))
              ((real_pow:real->num->real)
               ((real_sub:real->real->real)
                ((real_abs:real->real)
                ((Im:real^2->real) ((x:real->real^2) (x':real))))
               ((real_abs:real->real)
               ((Im:real^2->real) ((y:real->real^2) (x':real)))))
              2)) [47]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (MESON_TAC [REAL_LE_ADD; REAL_LE_POW_2]),34,33,39,38,37,36;
      !(x':real).
          (x':real) IN (:real)
          ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
              ((real_sub:real->real->real)
               ((real_add:real->real->real)
                ((real_add:real->real->real)
                 ((real_abs:real->real)
                 ((real_pow:real->num->real)
                  ((Re:real^2->real) ((x:real->real^2) (x':real)))
                 2))
                ((real_abs:real->real)
                ((real_pow:real->num->real)
                 ((Im:real^2->real) ((x:real->real^2) (x':real)))
                2)))
               ((real_add:real->real->real)
                ((real_abs:real->real)
                ((real_pow:real->num->real)
                 ((Re:real^2->real) ((y:real->real^2) (x':real)))
                2))
               ((real_abs:real->real)
               ((real_pow:real->num->real)
                ((Im:real^2->real) ((y:real->real^2) (x':real)))
               2))))
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              ((real_mul:real->real->real)
               ((real_abs:real->real)
               ((Im:real^2->real) ((x:real->real^2) (x':real))))
              ((real_abs:real->real)
              ((Im:real^2->real) ((y:real->real^2) (x':real))))))) [48] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [REAL_ARITH (parse_term "(((a1:real)+b1)+a2+b2)-c1 = (a1+a2)+(b1+b2-c1)");
  GSYM SQ_RULE_SUB;
  REAL_ABS_POW]),34,33,39,38,37,36,47;
      !(x':real).
          (x':real) IN (:real)
          ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
              ((real_sub:real->real->real)
               ((real_add:real->real->real)
                ((real_add:real->real->real)
                 ((real_pow:real->num->real)
                  ((Re:real^2->real) ((x:real->real^2) (x':real)))
                 2)
                ((real_pow:real->num->real)
                 ((Im:real^2->real) ((x:real->real^2) (x':real)))
                2))
               ((real_add:real->real->real)
                ((real_pow:real->num->real)
                 ((Re:real^2->real) ((y:real->real^2) (x':real)))
                2)
               ((real_pow:real->num->real)
                ((Im:real^2->real) ((y:real->real^2) (x':real)))
               2)))
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              ((real_mul:real->real->real)
               ((real_abs:real->real)
               ((Im:real^2->real) ((x:real->real^2) (x':real))))
              ((real_abs:real->real)
              ((Im:real^2->real) ((y:real->real^2) (x':real))))))) [49]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM ABS_POW_2]),34,33,39,38,37,36,48;
      !(x':real).
          (x':real) IN (:real)
          ==> (real_le:real->real->bool)
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              ((real_mul:real->real->real)
               ((real_abs:real->real)
               ((Im:real^2->real) ((x:real->real^2) (x':real))))
              ((real_abs:real->real)
              ((Im:real^2->real) ((y:real->real^2) (x':real))))))
              ((real_add:real->real->real)
               ((real_add:real->real->real)
                ((real_pow:real->num->real)
                 ((Re:real^2->real) ((x:real->real^2) (x':real)))
                2)
               ((real_pow:real->num->real)
                ((Im:real^2->real) ((x:real->real^2) (x':real)))
               2))
              ((real_add:real->real->real)
               ((real_pow:real->num->real)
                ((Re:real^2->real) ((y:real->real^2) (x':real)))
               2)
              ((real_pow:real->num->real)
               ((Im:real^2->real) ((y:real->real^2) (x':real)))
              2))) [50]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM REAL_SUB_LE]),34,33,39,38,37,36,49;
      (\(x':real).
           (real_mul:real->real->real) ((real_of_num:num->real)2)
           ((real_mul:real->real->real)
            ((Im:real^2->real) ((x:real->real^2) (x':real)))
           ((Im:real^2->real) ((y:real->real^2) (x':real))))) real_measurable_on
      (:real) /\
      (\(x':real).
           (real_add:real->real->real)
           ((real_add:real->real->real)
            ((real_pow:real->num->real)
             ((Re:real^2->real) ((x:real->real^2) (x':real)))
            2)
           ((real_pow:real->num->real)
            ((Im:real^2->real) ((x:real->real^2) (x':real)))
           2))
           ((real_add:real->real->real)
            ((real_pow:real->num->real)
             ((Re:real^2->real) ((y:real->real^2) (x':real)))
            2)
           ((real_pow:real->num->real)
            ((Im:real^2->real) ((y:real->real^2) (x':real)))
           2))) real_integrable_on
      (:real) /\
      (!(x':real).
           (x':real) IN (:real)
           ==> (real_le:real->real->bool)
               ((real_abs:real->real)
               ((\(x':real).
                     (real_mul:real->real->real)
                     ((real_of_num:num->real)2)
                     ((real_mul:real->real->real)
                      ((Im:real^2->real) ((x:real->real^2) (x':real)))
                     ((Im:real^2->real) ((y:real->real^2) (x':real)))))
               (x':real)))
               ((\(x':real).
                     (real_add:real->real->real)
                     ((real_add:real->real->real)
                      ((real_pow:real->num->real)
                       ((Re:real^2->real) ((x:real->real^2) (x':real)))
                      2)
                     ((real_pow:real->num->real)
                      ((Im:real^2->real) ((x:real->real^2) (x':real)))
                     2))
                     ((real_add:real->real->real)
                      ((real_pow:real->num->real)
                       ((Re:real^2->real) ((y:real->real^2) (x':real)))
                      2)
                     ((real_pow:real->num->real)
                      ((Im:real^2->real) ((y:real->real^2) (x':real)))
                     2)))
               (x':real))) [51] by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [REAL_MEASURABLE_ON_LMUL;
  REAL_MEASURABLE_ON_MUL;
  REAL_INTEGRABLE_ADD;
  REAL_ABS_MUL;
  REAL_ABS_NUM])),34,33,39,38,37,36,50;
      ?(g:real->real).
          (\(x':real).
               (real_mul:real->real->real) ((real_of_num:num->real)2)
               ((real_mul:real->real->real)
                ((Im:real^2->real) ((x:real->real^2) (x':real)))
               ((Im:real^2->real) ((y:real->real^2) (x':real))))) real_measurable_on
          (:real) /\
          (g:real->real) real_integrable_on (:real) /\
          (!(x':real).
               (x':real) IN (:real)
               ==> (real_le:real->real->bool)
                   ((real_abs:real->real)
                   ((\(x':real).
                         (real_mul:real->real->real)
                         ((real_of_num:num->real)2)
                         ((real_mul:real->real->real)
                          ((Im:real^2->real)
                          ((x:real->real^2) (x':real)))
                         ((Im:real^2->real)
                         ((y:real->real^2) (x':real)))))
                   (x':real)))
                   ((g:real->real) (x':real))) [52]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (Pa.EXISTS_TAC
  "\\x'.( Re (x x') pow 2 + Im (x x') pow 2) +\n   (Re (y x') pow 2 + Im (y x') pow 2)")),34,33,39,38,37,36,51;
      (\(x':real).
           (real_mul:real->real->real) ((real_of_num:num->real)2)
           ((real_mul:real->real->real)
            ((Im:real^2->real) ((x:real->real^2) (x':real)))
           ((Im:real^2->real) ((y:real->real^2) (x':real))))) real_integrable_on
      (:real) [53]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE),34,33,39,38,37,36,52;
      (\(x':real).
           (real_mul:real->real->real) ((real_of_num:num->real)2)
           ((real_mul:real->real->real)
            ((Re:real^2->real) ((x:real->real^2) (x':real)))
           ((Re:real^2->real) ((y:real->real^2) (x':real))))) real_integrable_on
      (:real) /\
      (\(x':real).
           (real_mul:real->real->real) ((real_of_num:num->real)2)
           ((real_mul:real->real->real)
            ((Im:real^2->real) ((x:real->real^2) (x':real)))
           ((Im:real^2->real) ((y:real->real^2) (x':real))))) real_integrable_on
      (:real) [54]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),34,33,39,38,37,36,46,53;
      (\(x':real).
           (real_add:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)2)
           ((real_mul:real->real->real)
            ((Re:real^2->real) ((x:real->real^2) (x':real)))
           ((Re:real^2->real) ((y:real->real^2) (x':real)))))
           ((real_mul:real->real->real) ((real_of_num:num->real)2)
           ((real_mul:real->real->real)
            ((Im:real^2->real) ((x:real->real^2) (x':real)))
           ((Im:real^2->real) ((y:real->real^2) (x':real)))))) real_integrable_on
      (:real) [55]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_INTEGRABLE_ADD),34,33,39,38,37,36,54;
      (\(x:real).
           (real_add:real->real->real)
           ((real_pow:real->num->real)
            ((Re:real^2->real) ((y:real->real^2) (x:real)))
           2)
           ((real_pow:real->num->real)
            ((Im:real^2->real) ((y:real->real^2) (x:real)))
           2)) real_integrable_on
      (:real) /\
      (\(x':real).
           (real_add:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)2)
           ((real_mul:real->real->real)
            ((Re:real^2->real) ((x:real->real^2) (x':real)))
           ((Re:real^2->real) ((y:real->real^2) (x':real)))))
           ((real_mul:real->real->real) ((real_of_num:num->real)2)
           ((real_mul:real->real->real)
            ((Im:real^2->real) ((x:real->real^2) (x':real)))
           ((Im:real^2->real) ((y:real->real^2) (x':real)))))) real_integrable_on
      (:real) [56]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),34,33,39,38,37,36,55;
      (\(x':real).
           (real_add:real->real->real)
           ((real_add:real->real->real)
            ((real_pow:real->num->real)
             ((Re:real^2->real) ((y:real->real^2) (x':real)))
            2)
           ((real_pow:real->num->real)
            ((Im:real^2->real) ((y:real->real^2) (x':real)))
           2))
           ((real_add:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            ((real_mul:real->real->real)
             ((Re:real^2->real) ((x:real->real^2) (x':real)))
            ((Re:real^2->real) ((y:real->real^2) (x':real)))))
           ((real_mul:real->real->real) ((real_of_num:num->real)2)
           ((real_mul:real->real->real)
            ((Im:real^2->real) ((x:real->real^2) (x':real)))
           ((Im:real^2->real) ((y:real->real^2) (x':real))))))) real_integrable_on
      (:real) [57]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_INTEGRABLE_ADD),34,33,39,38,37,36,56;
      (\(x':real).
           (real_add:real->real->real)
           ((real_pow:real->num->real)
            ((Re:real^2->real) ((x:real->real^2) (x':real)))
           2)
           ((real_pow:real->num->real)
            ((Im:real^2->real) ((x:real->real^2) (x':real)))
           2)) real_integrable_on
      (:real) /\
      (\(x':real).
           (real_add:real->real->real)
           ((real_add:real->real->real)
            ((real_pow:real->num->real)
             ((Re:real^2->real) ((y:real->real^2) (x':real)))
            2)
           ((real_pow:real->num->real)
            ((Im:real^2->real) ((y:real->real^2) (x':real)))
           2))
           ((real_add:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            ((real_mul:real->real->real)
             ((Re:real^2->real) ((x:real->real^2) (x':real)))
            ((Re:real^2->real) ((y:real->real^2) (x':real)))))
           ((real_mul:real->real->real) ((real_of_num:num->real)2)
           ((real_mul:real->real->real)
            ((Im:real^2->real) ((x:real->real^2) (x':real)))
           ((Im:real^2->real) ((y:real->real^2) (x':real))))))) real_integrable_on
      (:real) [58]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),34,33,39,38,37,36,57;
      (\(x':real).
           (real_add:real->real->real)
           ((real_add:real->real->real)
            ((real_pow:real->num->real)
             ((Re:real^2->real) ((x:real->real^2) (x':real)))
            2)
           ((real_pow:real->num->real)
            ((Im:real^2->real) ((x:real->real^2) (x':real)))
           2))
           ((real_add:real->real->real)
            ((real_add:real->real->real)
             ((real_pow:real->num->real)
              ((Re:real^2->real) ((y:real->real^2) (x':real)))
             2)
            ((real_pow:real->num->real)
             ((Im:real^2->real) ((y:real->real^2) (x':real)))
            2))
           ((real_add:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            ((real_mul:real->real->real)
             ((Re:real^2->real) ((x:real->real^2) (x':real)))
            ((Re:real^2->real) ((y:real->real^2) (x':real)))))
           ((real_mul:real->real->real) ((real_of_num:num->real)2)
           ((real_mul:real->real->real)
            ((Im:real^2->real) ((x:real->real^2) (x':real)))
           ((Im:real^2->real) ((y:real->real^2) (x':real)))))))) real_integrable_on
      (:real) [59]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_INTEGRABLE_ADD),34,33,39,38,37,36,58;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [CFUN_ADD_THM;
  complex_add;
  COMPLEX_SQNORM;
  RE;
  IM;
  SQ_RULE;
  REAL_FIELD
    (parse_term
       "((a1:real)+b1+c1) + a2 + b2 + c2 = (a1+a2) + (b1+b2) + c1+ c2")]),34,33,39,38,37,36,59;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [SQ_RULE; COMPLEX_SQNORM])),34,33,32,31,30,29,35;
  !(x:real->real^2).
      ((\(x':real). (Re:real^2->real) ((x:real->real^2) (x':real))) real_measurable_on
       (:real) /\
       (\(x':real). (Im:real^2->real) ((x:real->real^2) (x':real))) real_measurable_on
       (:real)) /\
      (\(x':real).
           (real_pow:real->num->real)
           ((vector_norm:real^2->real) ((x:real->real^2) (x':real)))
           2) real_integrable_on
      (:real)
      ==> (!(a:real^2).
               ((\(x':real).
                     (Re:real^2->real)
                     ((cfun_smul:real^2->(real->real^2)->real->real^2)
                      (a:real^2)
                      (x:real->real^2)
                     (x':real))) real_measurable_on
                (:real) /\
                (\(x':real).
                     (Im:real^2->real)
                     ((cfun_smul:real^2->(real->real^2)->real->real^2)
                      (a:real^2)
                      (x:real->real^2)
                     (x':real))) real_measurable_on
                (:real)) /\
               (\(x':real).
                    (real_pow:real->num->real)
                    ((vector_norm:real^2->real)
                    ((cfun_smul:real^2->(real->real^2)->real->real^2)
                     (a:real^2)
                     (x:real->real^2)
                    (x':real)))
                    2) real_integrable_on
               (:real)) /\
          (!(y:real->real^2).
               ((\(x:real).
                     (Re:real^2->real) ((y:real->real^2) (x:real))) real_measurable_on
                (:real) /\
                (\(x:real).
                     (Im:real^2->real) ((y:real->real^2) (x:real))) real_measurable_on
                (:real)) /\
               (\(x:real).
                    (real_pow:real->num->real)
                    ((vector_norm:real^2->real)
                    ((y:real->real^2) (x:real)))
                    2) real_integrable_on
               (:real)
               ==> ((\(x':real).
                         (Re:real^2->real)
                         ((cfun_add:(real->real^2)->(real->real^2)->real->real^2)
                          (x:real->real^2)
                          (y:real->real^2)
                         (x':real))) real_measurable_on
                    (:real) /\
                    (\(x':real).
                         (Im:real^2->real)
                         ((cfun_add:(real->real^2)->(real->real^2)->real->real^2)
                          (x:real->real^2)
                          (y:real->real^2)
                         (x':real))) real_measurable_on
                    (:real)) /\
                   (\(x':real).
                        (real_pow:real->num->real)
                        ((vector_norm:real^2->real)
                        ((cfun_add:(real->real^2)->(real->real^2)->real->real^2)
                         (x:real->real^2)
                         (y:real->real^2)
                        (x':real)))
                        2) real_integrable_on
                   (:real)) [60]
    by MIZ3_HOL_BRANCHES [] 6 (REPEAT STRIP_TAC),2,6,10,14,21,28;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [is_cfun_subspace;
  sq_integrable;
  complex_measurable;
  cfun_zero;
  K_THM;
  RE_CX;
  IM_CX;
  REAL_MEASURABLE_ON_0;
  COMPLEX_NORM_0;
  REAL_POW_ZERO;
  ARITH;
  REAL_INTEGRABLE_0]),60;
|miz}));;

let RINPROD_SELF_POS = Miz3_inline.prove(
 `!f. f IN sq_integrable
       ==> real (r_inprod f f) /\
                &0 <= real_of_complex (r_inprod f f)`,
 ("@binding:Functionspaces/L2.ml:213:4:RINPROD_SELF_POS:0", {miz|forall f.
    f IN sq_integrable
    ==> real (r_inprod f f) /\ &0 <= real_of_complex (r_inprod f f)
proof
  forall f.
      f complex_measurable_on (:real) /\
      (\x. norm (f x) pow 2) real_integrable_on (:real)
      ==> &0 <= real_integral (:real) (\x. norm (f x) pow 2) [sufficient]
  proof
    let f be real->real^2;
    assume f complex_measurable_on (:real) /\
    (\x. norm (f x) pow 2) real_integrable_on (:real) [hyp];
    (\x. norm (f x) pow 2) real_integrable_on (:real) /\
    (forall x. x IN (:real) ==> &0 <= (\x. norm (f x) pow 2) x) [sufficient2] by ASM_REWRITE_TAC [REAL_LE_POW_2], hyp;
  qed by MATCH_MP_TAC REAL_INTEGRAL_POS, sufficient2;
qed by REWRITE_TAC
  [sq_integrable;
  REAL;
  r_inprod;
  COMPLEX_MUL_CNJ;
  RE_CX;
  IM_CX;
  GSYM CX_POW;
  RE;
  IM;
  REAL_INTEGRAL_0;
  GSYM CX_DEF;
  REAL_OF_COMPLEX_CX], sufficient;
|miz}));;

let RINPROD_CNJ = Miz3_inline.prove(
 `!f g. f IN sq_integrable /\ g IN sq_integrable
    ==> cnj (r_inprod f g) = r_inprod g f`,
         ("@binding:Functionspaces/L2.ml:222:4:RINPROD_CNJ:0", {miz|forall f g.
    f IN sq_integrable /\ g IN sq_integrable
    ==> cnj (r_inprod f g) = r_inprod g f
proof
  forall f g.
      (((\x. Re (f x)) real_measurable_on (:real) /\
        (\x. Im (f x)) real_measurable_on (:real)) /\
       (\x. Re (f x) pow 2 + Im (f x) pow 2) real_integrable_on (:real)) /\
      ((\x. Re (g x)) real_measurable_on (:real) /\
       (\x. Im (g x)) real_measurable_on (:real)) /\
      (\x. Re (g x) pow 2 + Im (g x) pow 2) real_integrable_on (:real)
      ==> complex
          (real_integral (:real)
           (\x. Re (f x) * Re (g x) - --Im (f x) * Im (g x)),
           --real_integral (:real)
             (\x. Re (f x) * Im (g x) + --Im (f x) * Re (g x))) =
          complex
          (real_integral (:real)
           (\x. Re (g x) * Re (f x) - --Im (g x) * Im (f x)),
           real_integral (:real)
           (\x. Re (g x) * Im (f x) + --Im (g x) * Re (f x))) [sufficient]
  proof
    let f g be real->real^2;
    assume (((\x. Re (f x)) real_measurable_on (:real) /\
      (\x. Im (f x)) real_measurable_on (:real)) /\
     (\x. Re (f x) pow 2 + Im (f x) pow 2) real_integrable_on (:real)) /\
    ((\x. Re (g x)) real_measurable_on (:real) /\
     (\x. Im (g x)) real_measurable_on (:real)) /\
    (\x. Re (g x) pow 2 + Im (g x) pow 2) real_integrable_on (:real) [hyp];
    real_integral (:real) (\x. Re (f x) * Re (g x) - --Im (f x) * Im (g x)) =
    real_integral (:real) (\x. Re (g x) * Re (f x) - --Im (g x) * Im (f x)) /\
    --real_integral (:real)
      (\x. Re (f x) * Im (g x) + --Im (f x) * Re (g x)) =
    real_integral (:real) (\x. Re (g x) * Im (f x) + --Im (g x) * Re (f x)) [sufficient3]
    proof
      thus real_integral (:real) (\x. Re (f x) * Re (g x) - --Im (f x) * Im (g x)) =
      real_integral (:real) (\x. Re (g x) * Re (f x) - --Im (g x) * Im (f x))
      proof
        (\x. Re (f x) * Re (g x) - --Im (f x) * Im (g x)) =
        (\x. Re (g x) * Re (f x) - --Im (g x) * Im (f x)) [sufficient16] by (REWRITE_TAC [FUN_EQ_THM] THEN REAL_ARITH_TAC), hyp;
      qed by AP_TERM_TAC, sufficient16;
      thus --real_integral (:real)
        (\x. Re (f x) * Im (g x) + --Im (f x) * Re (g x)) =
      real_integral (:real) (\x. Re (g x) * Im (f x) + --Im (g x) * Re (f x))
      proof
        (\x. Re (f x) * Im (g x)) real_integrable_on (:real) [fact]
        proof
          exists g'.
              (\x. Re (f x) * Im (g x)) real_measurable_on (:real) /\
              g' real_integrable_on (:real) /\
              (forall x.
                   x IN (:real) ==> abs ((\x. Re (f x) * Im (g x)) x) <= g' x) [sufficient11]
          proof
            take \x'.
                inv (&2) *
                ((Re (f x') pow 2 + Im (f x') pow 2) +
                 Re (g x') pow 2 +
                 Im (g x') pow 2);
            forall x.
                x IN (:real)
                ==> &0 <=
                    (abs (Re (f x)) - abs (Im (g x))) pow 2 +
                    abs (Im (f x)) pow 2 +
                    abs (Re (g x)) pow 2 [sufficient15] by MESON_TAC [REAL_LE_ADD; REAL_LE_POW_2], hyp;
            forall x.
                x IN (:real)
                ==> &0 <=
                    ((abs (Re (f x) pow 2) + abs (Im (f x) pow 2)) +
                     abs (Re (g x) pow 2) +
                     abs (Im (g x) pow 2)) -
                    &2 * abs (Re (f x)) * abs (Im (g x)) [sufficient14] by REWRITE_TAC
              [REAL_ARITH `(((a1:real)+b1)+a2+b2)-c1 = (a1+b2-c1)+(b1+a2)`;
              GSYM SQ_RULE_SUB;
              REAL_ABS_POW], sufficient15;
            forall x.
                x IN (:real)
                ==> &0 <=
                    ((Re (f x) pow 2 + Im (f x) pow 2) +
                     Re (g x) pow 2 +
                     Im (g x) pow 2) -
                    &2 * abs (Re (f x)) * abs (Im (g x)) [sufficient13] by ONCE_REWRITE_TAC [GSYM ABS_POW_2], sufficient14;
            forall x.
                x IN (:real)
                ==> &2 * abs (Re (f x)) * abs (Im (g x)) <=
                    (Re (f x) pow 2 + Im (f x) pow 2) +
                    Re (g x) pow 2 +
                    Im (g x) pow 2 [sufficient12] by ONCE_REWRITE_TAC [GSYM REAL_SUB_LE], sufficient13;
          qed by ASM_SIMP_TAC
            [REAL_MEASURABLE_ON_LMUL;
            REAL_MEASURABLE_ON_MUL;
            REAL_INTEGRABLE_ADD;
            REAL_INTEGRABLE_LMUL;
            REAL_ABS_MUL;
            REAL_ABS_NUM;
            REAL_FIELD `x <=  inv (&2) * y <=> &2 * x  <= y`], hyp, sufficient12;
        qed by MATCH_MP_TAC REAL_MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE, sufficient11;
        (\x. Im (f x) * Re (g x)) real_integrable_on (:real) [fact2]
        proof
          exists g'.
              (\x. Im (f x) * Re (g x)) real_measurable_on (:real) /\
              g' real_integrable_on (:real) /\
              (forall x.
                   x IN (:real) ==> abs ((\x. Im (f x) * Re (g x)) x) <= g' x) [sufficient6]
          proof
            take \x'.
                inv (&2) *
                ((Re (f x') pow 2 + Im (f x') pow 2) +
                 Re (g x') pow 2 +
                 Im (g x') pow 2);
            forall x.
                x IN (:real)
                ==> &0 <=
                    (abs (Im (f x)) - abs (Re (g x))) pow 2 +
                    abs (Im (g x)) pow 2 +
                    abs (Re (f x)) pow 2 [sufficient10] by MESON_TAC [REAL_LE_ADD; REAL_LE_POW_2], hyp, fact;
            forall x.
                x IN (:real)
                ==> &0 <=
                    ((abs (Re (f x) pow 2) + abs (Im (f x) pow 2)) +
                     abs (Re (g x) pow 2) +
                     abs (Im (g x) pow 2)) -
                    &2 * abs (Im (f x)) * abs (Re (g x)) [sufficient9] by REWRITE_TAC
              [REAL_ARITH `(((a1:real)+b1)+a2+b2)-c1 = (b1+a2-c1)+(b2+a1)`;
              GSYM SQ_RULE_SUB;
              REAL_ABS_POW], sufficient10;
            forall x.
                x IN (:real)
                ==> &0 <=
                    ((Re (f x) pow 2 + Im (f x) pow 2) +
                     Re (g x) pow 2 +
                     Im (g x) pow 2) -
                    &2 * abs (Im (f x)) * abs (Re (g x)) [sufficient8] by ONCE_REWRITE_TAC [GSYM ABS_POW_2], sufficient9;
            forall x.
                x IN (:real)
                ==> &2 * abs (Im (f x)) * abs (Re (g x)) <=
                    (Re (f x) pow 2 + Im (f x) pow 2) +
                    Re (g x) pow 2 +
                    Im (g x) pow 2 [sufficient7] by ONCE_REWRITE_TAC [GSYM REAL_SUB_LE], sufficient8;
          qed by ASM_SIMP_TAC
            [REAL_MEASURABLE_ON_LMUL;
            REAL_MEASURABLE_ON_MUL;
            REAL_INTEGRABLE_ADD;
            REAL_INTEGRABLE_LMUL;
            REAL_ABS_MUL;
            REAL_ABS_NUM;
            REAL_FIELD `x <=  inv (&2) * y <=> &2 * x  <= y`], hyp, fact, sufficient7;
        qed by MATCH_MP_TAC REAL_MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE, sufficient6;
        (\x. --(Re (f x) * Im (g x) + --(Im (f x) * Re (g x)))) =
        (\x. Re (g x) * Im (f x) + --(Im (g x) * Re (f x))) [sufficient5] by (REWRITE_TAC [FUN_EQ_THM] THEN REAL_ARITH_TAC), hyp, fact, fact2;
        real_integral (:real)
        (\x. --(Re (f x) * Im (g x) + --(Im (f x) * Re (g x)))) =
        real_integral (:real)
        (\x. Re (g x) * Im (f x) + --(Im (g x) * Re (f x))) [sufficient4] by AP_TERM_TAC, sufficient5;
      qed by ASM_SIMP_TAC
        [GSYM REAL_NEG_LMUL;
        REAL_INTEGRABLE_SUB;
        REAL_INTEGRABLE_NEG;
        REAL_INTEGRABLE_ADD;
        GSYM REAL_INTEGRAL_NEG], hyp, fact, fact2, sufficient4;
    end;
    real_integral (:real) (\x. Re (f x) * Re (g x) - --Im (f x) * Im (g x)),
    --real_integral (:real)
      (\x. Re (f x) * Im (g x) + --Im (f x) * Re (g x)) =
    real_integral (:real) (\x. Re (g x) * Re (f x) - --Im (g x) * Im (f x)),
    real_integral (:real) (\x. Re (g x) * Im (f x) + --Im (g x) * Re (f x)) [sufficient2] by REWRITE_TAC [PAIR_EQ], sufficient3;
  qed by AP_TERM_TAC, sufficient2;
qed by REWRITE_TAC
  [sq_integrable;
  complex_measurable;
  RE;
  IM;
  cnj;
  COMPLEX_SQNORM;
  r_inprod;
  complex_mul], sufficient;
|miz}));;

let RINPROD_RSMUL = Miz3_inline.prove(
 `!f g a. f IN sq_integrable /\ g IN sq_integrable
    ==> r_inprod f (a%g) = a * r_inprod f g`,
        ("@binding:Functionspaces/L2.ml:261:4:RINPROD_RSMUL:0", {miz|forall f g a.
    f IN sq_integrable /\ g IN sq_integrable
    ==> r_inprod f (a % g) = a * r_inprod f g
proof
  forall f g a.
      (((\x. Re (f x)) real_measurable_on (:real) /\
        (\x. Im (f x)) real_measurable_on (:real)) /\
       (\x. Re (f x) pow 2 + Im (f x) pow 2) real_integrable_on (:real)) /\
      ((\x. Re (g x)) real_measurable_on (:real) /\
       (\x. Im (g x)) real_measurable_on (:real)) /\
      (\x. Re (g x) pow 2 + Im (g x) pow 2) real_integrable_on (:real)
      ==> complex
          (real_integral (:real)
           (\x.
                Re (f x) * (Re a * Re (g x) - Im a * Im (g x)) -
                --Im (f x) * (Re a * Im (g x) + Im a * Re (g x))),
           real_integral (:real)
           (\x.
                Re (f x) * (Re a * Im (g x) + Im a * Re (g x)) +
                --Im (f x) * (Re a * Re (g x) - Im a * Im (g x)))) =
          complex
          (Re a *
           real_integral (:real)
           (\x. Re (f x) * Re (g x) - --Im (f x) * Im (g x)) -
           Im a *
           real_integral (:real)
           (\x. Re (f x) * Im (g x) + --Im (f x) * Re (g x)),
           Re a *
           real_integral (:real)
           (\x. Re (f x) * Im (g x) + --Im (f x) * Re (g x)) +
           Im a *
           real_integral (:real)
           (\x. Re (f x) * Re (g x) - --Im (f x) * Im (g x))) [sufficient]
  proof
    let f g be real->real^2;
    let a be real^2;
    assume (((\x. Re (f x)) real_measurable_on (:real) /\
      (\x. Im (f x)) real_measurable_on (:real)) /\
     (\x. Re (f x) pow 2 + Im (f x) pow 2) real_integrable_on (:real)) /\
    ((\x. Re (g x)) real_measurable_on (:real) /\
     (\x. Im (g x)) real_measurable_on (:real)) /\
    (\x. Re (g x) pow 2 + Im (g x) pow 2) real_integrable_on (:real) [hyp];
    (\x. Re (f x) * Im (g x)) real_integrable_on (:real) [fact]
    proof
      exists g'.
          (\x. Re (f x) * Im (g x)) real_measurable_on (:real) /\
          g' real_integrable_on (:real) /\
          (forall x.
               x IN (:real) ==> abs ((\x. Re (f x) * Im (g x)) x) <= g' x) [sufficient22]
      proof
        take \x'.
            inv (&2) *
            ((Re (f x') pow 2 + Im (f x') pow 2) +
             Re (g x') pow 2 +
             Im (g x') pow 2);
        forall x.
            x IN (:real)
            ==> &0 <=
                (abs (Re (f x)) - abs (Im (g x))) pow 2 +
                abs (Im (f x)) pow 2 +
                abs (Re (g x)) pow 2 [sufficient26] by MESON_TAC [REAL_LE_ADD; REAL_LE_POW_2], hyp;
        forall x.
            x IN (:real)
            ==> &0 <=
                ((abs (Re (f x) pow 2) + abs (Im (f x) pow 2)) +
                 abs (Re (g x) pow 2) +
                 abs (Im (g x) pow 2)) -
                &2 * abs (Re (f x)) * abs (Im (g x)) [sufficient25] by REWRITE_TAC
          [REAL_ARITH `(((a1:real)+b1)+a2+b2)-c1 = (a1+b2-c1)+(b1+a2)`;
          GSYM SQ_RULE_SUB;
          REAL_ABS_POW], sufficient26;
        forall x.
            x IN (:real)
            ==> &0 <=
                ((Re (f x) pow 2 + Im (f x) pow 2) +
                 Re (g x) pow 2 +
                 Im (g x) pow 2) -
                &2 * abs (Re (f x)) * abs (Im (g x)) [sufficient24] by ONCE_REWRITE_TAC [GSYM ABS_POW_2], sufficient25;
        forall x.
            x IN (:real)
            ==> &2 * abs (Re (f x)) * abs (Im (g x)) <=
                (Re (f x) pow 2 + Im (f x) pow 2) +
                Re (g x) pow 2 +
                Im (g x) pow 2 [sufficient23] by ONCE_REWRITE_TAC [GSYM REAL_SUB_LE], sufficient24;
      qed by ASM_SIMP_TAC
        [REAL_MEASURABLE_ON_LMUL;
        REAL_MEASURABLE_ON_MUL;
        REAL_INTEGRABLE_ADD;
        REAL_INTEGRABLE_LMUL;
        REAL_ABS_MUL;
        REAL_ABS_NUM;
        REAL_FIELD `x <=  inv (&2) * y <=> &2 * x  <= y`], hyp, sufficient23;
    qed by MATCH_MP_TAC REAL_MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE, sufficient22;
    (\x. Im (f x) * Re (g x)) real_integrable_on (:real) [fact2]
    proof
      exists g'.
          (\x. Im (f x) * Re (g x)) real_measurable_on (:real) /\
          g' real_integrable_on (:real) /\
          (forall x.
               x IN (:real) ==> abs ((\x. Im (f x) * Re (g x)) x) <= g' x) [sufficient17]
      proof
        take \x'.
            inv (&2) *
            ((Re (f x') pow 2 + Im (f x') pow 2) +
             Re (g x') pow 2 +
             Im (g x') pow 2);
        forall x.
            x IN (:real)
            ==> &0 <=
                (abs (Im (f x)) - abs (Re (g x))) pow 2 +
                abs (Im (g x)) pow 2 +
                abs (Re (f x)) pow 2 [sufficient21] by MESON_TAC [REAL_LE_ADD; REAL_LE_POW_2], hyp, fact;
        forall x.
            x IN (:real)
            ==> &0 <=
                ((abs (Re (f x) pow 2) + abs (Im (f x) pow 2)) +
                 abs (Re (g x) pow 2) +
                 abs (Im (g x) pow 2)) -
                &2 * abs (Im (f x)) * abs (Re (g x)) [sufficient20] by REWRITE_TAC
          [REAL_ARITH `(((a1:real)+b1)+a2+b2)-c1 = (b1+a2-c1)+(b2+a1)`;
          GSYM SQ_RULE_SUB;
          REAL_ABS_POW], sufficient21;
        forall x.
            x IN (:real)
            ==> &0 <=
                ((Re (f x) pow 2 + Im (f x) pow 2) +
                 Re (g x) pow 2 +
                 Im (g x) pow 2) -
                &2 * abs (Im (f x)) * abs (Re (g x)) [sufficient19] by ONCE_REWRITE_TAC [GSYM ABS_POW_2], sufficient20;
        forall x.
            x IN (:real)
            ==> &2 * abs (Im (f x)) * abs (Re (g x)) <=
                (Re (f x) pow 2 + Im (f x) pow 2) +
                Re (g x) pow 2 +
                Im (g x) pow 2 [sufficient18] by ONCE_REWRITE_TAC [GSYM REAL_SUB_LE], sufficient19;
      qed by ASM_SIMP_TAC
        [REAL_MEASURABLE_ON_LMUL;
        REAL_MEASURABLE_ON_MUL;
        REAL_INTEGRABLE_ADD;
        REAL_INTEGRABLE_LMUL;
        REAL_ABS_MUL;
        REAL_ABS_NUM;
        REAL_FIELD `x <=  inv (&2) * y <=> &2 * x  <= y`], hyp, fact, sufficient18;
    qed by MATCH_MP_TAC REAL_MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE, sufficient17;
    (\x. Re (f x) * Re (g x)) real_integrable_on (:real) [fact3]
    proof
      exists g'.
          (\x. Re (f x) * Re (g x)) real_measurable_on (:real) /\
          g' real_integrable_on (:real) /\
          (forall x.
               x IN (:real) ==> abs ((\x. Re (f x) * Re (g x)) x) <= g' x) [sufficient12]
      proof
        take \x'.
            inv (&2) *
            ((Re (f x') pow 2 + Im (f x') pow 2) +
             Re (g x') pow 2 +
             Im (g x') pow 2);
        forall x.
            x IN (:real)
            ==> &0 <=
                (abs (Re (f x)) - abs (Re (g x))) pow 2 +
                abs (Im (g x)) pow 2 +
                abs (Im (f x)) pow 2 [sufficient16] by MESON_TAC [REAL_LE_ADD; REAL_LE_POW_2], hyp, fact, fact2;
        forall x.
            x IN (:real)
            ==> &0 <=
                ((abs (Re (f x) pow 2) + abs (Im (f x) pow 2)) +
                 abs (Re (g x) pow 2) +
                 abs (Im (g x) pow 2)) -
                &2 * abs (Re (f x)) * abs (Re (g x)) [sufficient15] by REWRITE_TAC
          [REAL_ARITH `(((a1:real)+b1)+a2+b2)-c1 = (a1+a2-c1)+(b2+b1)`;
          GSYM SQ_RULE_SUB;
          REAL_ABS_POW], sufficient16;
        forall x.
            x IN (:real)
            ==> &0 <=
                ((Re (f x) pow 2 + Im (f x) pow 2) +
                 Re (g x) pow 2 +
                 Im (g x) pow 2) -
                &2 * abs (Re (f x)) * abs (Re (g x)) [sufficient14] by ONCE_REWRITE_TAC [GSYM ABS_POW_2], sufficient15;
        forall x.
            x IN (:real)
            ==> &2 * abs (Re (f x)) * abs (Re (g x)) <=
                (Re (f x) pow 2 + Im (f x) pow 2) +
                Re (g x) pow 2 +
                Im (g x) pow 2 [sufficient13] by ONCE_REWRITE_TAC [GSYM REAL_SUB_LE], sufficient14;
      qed by ASM_SIMP_TAC
        [REAL_MEASURABLE_ON_LMUL;
        REAL_MEASURABLE_ON_MUL;
        REAL_INTEGRABLE_ADD;
        REAL_INTEGRABLE_LMUL;
        REAL_ABS_MUL;
        REAL_ABS_NUM;
        REAL_FIELD `x <=  inv (&2) * y <=> &2 * x  <= y`], hyp, fact, fact2, sufficient13;
    qed by MATCH_MP_TAC REAL_MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE, sufficient12;
    (\x. Im (f x) * Im (g x)) real_integrable_on (:real) [fact4]
    proof
      exists g'.
          (\x. Im (f x) * Im (g x)) real_measurable_on (:real) /\
          g' real_integrable_on (:real) /\
          (forall x.
               x IN (:real) ==> abs ((\x. Im (f x) * Im (g x)) x) <= g' x) [sufficient7]
      proof
        take \x'.
            inv (&2) *
            ((Re (f x') pow 2 + Im (f x') pow 2) +
             Re (g x') pow 2 +
             Im (g x') pow 2);
        forall x.
            x IN (:real)
            ==> &0 <=
                (abs (Im (f x)) - abs (Im (g x))) pow 2 +
                abs (Re (g x)) pow 2 +
                abs (Re (f x)) pow 2 [sufficient11] by MESON_TAC [REAL_LE_ADD; REAL_LE_POW_2], hyp, fact, fact2, fact3;
        forall x.
            x IN (:real)
            ==> &0 <=
                ((abs (Re (f x) pow 2) + abs (Im (f x) pow 2)) +
                 abs (Re (g x) pow 2) +
                 abs (Im (g x) pow 2)) -
                &2 * abs (Im (f x)) * abs (Im (g x)) [sufficient10] by REWRITE_TAC
          [REAL_ARITH `(((a1:real)+b1)+a2+b2)-c1 = (b1+b2-c1)+(a2+a1)`;
          GSYM SQ_RULE_SUB;
          REAL_ABS_POW], sufficient11;
        forall x.
            x IN (:real)
            ==> &0 <=
                ((Re (f x) pow 2 + Im (f x) pow 2) +
                 Re (g x) pow 2 +
                 Im (g x) pow 2) -
                &2 * abs (Im (f x)) * abs (Im (g x)) [sufficient9] by ONCE_REWRITE_TAC [GSYM ABS_POW_2], sufficient10;
        forall x.
            x IN (:real)
            ==> &2 * abs (Im (f x)) * abs (Im (g x)) <=
                (Re (f x) pow 2 + Im (f x) pow 2) +
                Re (g x) pow 2 +
                Im (g x) pow 2 [sufficient8] by ONCE_REWRITE_TAC [GSYM REAL_SUB_LE], sufficient9;
      qed by ASM_SIMP_TAC
        [REAL_MEASURABLE_ON_LMUL;
        REAL_MEASURABLE_ON_MUL;
        REAL_INTEGRABLE_ADD;
        REAL_INTEGRABLE_LMUL;
        REAL_ABS_MUL;
        REAL_ABS_NUM;
        REAL_FIELD `x <=  inv (&2) * y <=> &2 * x  <= y`], hyp, fact, fact2, fact3, sufficient8;
    qed by MATCH_MP_TAC REAL_MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE, sufficient7;
    real_integral (:real)
    (\x.
         Re (f x) * (Re a * Re (g x) - Im a * Im (g x)) -
         --(Im (f x) * (Re a * Im (g x) + Im a * Re (g x)))) =
    real_integral (:real)
    (\x.
         Re a * (Re (f x) * Re (g x) - --(Im (f x) * Im (g x))) -
         Im a * (Re (f x) * Im (g x) + --(Im (f x) * Re (g x)))) [branch] by orelse_ (then_ (then_ AP_TERM_TAC (REWRITE_TAC [FUN_EQ_THM])) REAL_ARITH_TAC)
      (orelse_ (MATCH_MP_TAC REAL_INTEGRABLE_LMUL) ALL_TAC), hyp, fact, fact2, fact3, fact4;
    (\x. Re a * (Re (f x) * Re (g x) - --(Im (f x) * Im (g x)))) real_integrable_on
    (:real) [branch2]
    proof
      (\x. Re (f x) * Re (g x) - --(Im (f x) * Im (g x))) real_integrable_on
      (:real) [sufficient5] by (orelse_ (MATCH_MP_TAC REAL_INTEGRABLE_SUB) (MATCH_MP_TAC REAL_INTEGRABLE_ADD) THEN ASM_SIMP_TAC [REAL_INTEGRABLE_NEG]), hyp, fact, fact2, fact3, fact4;
    qed by orelse_ (then_ (then_ AP_TERM_TAC (REWRITE_TAC [FUN_EQ_THM])) REAL_ARITH_TAC)
      (orelse_ (MATCH_MP_TAC REAL_INTEGRABLE_LMUL) ALL_TAC), hyp, fact, fact2, fact3, fact4, sufficient5;
    (\x. Re (f x) * Im (g x) + --(Im (f x) * Re (g x))) real_integrable_on
    (:real) [branch3] by (orelse_ (MATCH_MP_TAC REAL_INTEGRABLE_SUB) (MATCH_MP_TAC REAL_INTEGRABLE_ADD) THEN ASM_SIMP_TAC [REAL_INTEGRABLE_NEG]), hyp, fact, fact2, fact3, fact4;
    (\x. Re (f x) * Re (g x) - --(Im (f x) * Im (g x))) real_integrable_on
    (:real) [branch4] by (orelse_ (MATCH_MP_TAC REAL_INTEGRABLE_SUB) (MATCH_MP_TAC REAL_INTEGRABLE_ADD) THEN ASM_SIMP_TAC [REAL_INTEGRABLE_NEG]), hyp, fact, fact2, fact3, fact4;
    real_integral (:real)
    (\x.
         Re (f x) * (Re a * Im (g x) + Im a * Re (g x)) +
         --(Im (f x) * (Re a * Re (g x) - Im a * Im (g x)))) =
    real_integral (:real)
    (\x.
         Re a * (Re (f x) * Im (g x) + --(Im (f x) * Re (g x))) +
         Im a * (Re (f x) * Re (g x) - --(Im (f x) * Im (g x)))) [branch5] by orelse_ (then_ (then_ AP_TERM_TAC (REWRITE_TAC [FUN_EQ_THM])) REAL_ARITH_TAC)
      (orelse_ (MATCH_MP_TAC REAL_INTEGRABLE_LMUL) ALL_TAC), hyp, fact, fact2, fact3, fact4;
    (\x. Re a * (Re (f x) * Im (g x) + --(Im (f x) * Re (g x)))) real_integrable_on
    (:real) [branch6]
    proof
      (\x. Re (f x) * Im (g x) + --(Im (f x) * Re (g x))) real_integrable_on
      (:real) [sufficient6] by (orelse_ (MATCH_MP_TAC REAL_INTEGRABLE_SUB) (MATCH_MP_TAC REAL_INTEGRABLE_ADD) THEN ASM_SIMP_TAC [REAL_INTEGRABLE_NEG]), hyp, fact, fact2, fact3, fact4;
    qed by orelse_ (then_ (then_ AP_TERM_TAC (REWRITE_TAC [FUN_EQ_THM])) REAL_ARITH_TAC)
      (orelse_ (MATCH_MP_TAC REAL_INTEGRABLE_LMUL) ALL_TAC), hyp, fact, fact2, fact3, fact4, sufficient6;
    ((real_integral (:real)
      (\x.
           Re (f x) * (Re a * Re (g x) - Im a * Im (g x)) -
           --(Im (f x) * (Re a * Im (g x) + Im a * Re (g x)))) =
      real_integral (:real)
      (\x.
           Re a * (Re (f x) * Re (g x) - --(Im (f x) * Im (g x))) -
           Im a * (Re (f x) * Im (g x) + --(Im (f x) * Re (g x)))) /\
      (\x. Re a * (Re (f x) * Re (g x) - --(Im (f x) * Im (g x)))) real_integrable_on
      (:real) /\
      (\x. Re (f x) * Im (g x) + --(Im (f x) * Re (g x))) real_integrable_on
      (:real)) /\
     (\x. Re (f x) * Re (g x) - --(Im (f x) * Im (g x))) real_integrable_on
     (:real)) /\
    real_integral (:real)
    (\x.
         Re (f x) * (Re a * Im (g x) + Im a * Re (g x)) +
         --(Im (f x) * (Re a * Re (g x) - Im a * Im (g x)))) =
    real_integral (:real)
    (\x.
         Re a * (Re (f x) * Im (g x) + --(Im (f x) * Re (g x))) +
         Im a * (Re (f x) * Re (g x) - --(Im (f x) * Im (g x)))) /\
    (\x. Re a * (Re (f x) * Im (g x) + --(Im (f x) * Re (g x)))) real_integrable_on
    (:real) [sufficient4] by REPEAT STRIP_TAC, hyp, fact, fact2, fact3, fact4, branch, branch2, branch3, branch4, branch5, branch6;
    real_integral (:real)
    (\x.
         Re (f x) * (Re a * Re (g x) - Im a * Im (g x)) -
         --Im (f x) * (Re a * Im (g x) + Im a * Re (g x))) =
    Re a *
    real_integral (:real) (\x. Re (f x) * Re (g x) - --Im (f x) * Im (g x)) -
    Im a *
    real_integral (:real) (\x. Re (f x) * Im (g x) + --Im (f x) * Re (g x)) /\
    real_integral (:real)
    (\x.
         Re (f x) * (Re a * Im (g x) + Im a * Re (g x)) +
         --Im (f x) * (Re a * Re (g x) - Im a * Im (g x))) =
    Re a *
    real_integral (:real) (\x. Re (f x) * Im (g x) + --Im (f x) * Re (g x)) +
    Im a *
    real_integral (:real) (\x. Re (f x) * Re (g x) - --Im (f x) * Im (g x)) [sufficient3] by IMP_REWRITE_TAC
      [GSYM REAL_NEG_LMUL;
      REAL_INTEGRABLE_SUB;
      REAL_INTEGRABLE_NEG;
      REAL_INTEGRABLE_ADD;
      GSYM REAL_INTEGRAL_LMUL;
      REAL_INTEGRABLE_LMUL;
      GSYM REAL_INTEGRAL_SUB;
      GSYM REAL_INTEGRAL_ADD], hyp, fact, fact2, fact3, fact4, sufficient4;
    real_integral (:real)
    (\x.
         Re (f x) * (Re a * Re (g x) - Im a * Im (g x)) -
         --Im (f x) * (Re a * Im (g x) + Im a * Re (g x))),
    real_integral (:real)
    (\x.
         Re (f x) * (Re a * Im (g x) + Im a * Re (g x)) +
         --Im (f x) * (Re a * Re (g x) - Im a * Im (g x))) =
    Re a *
    real_integral (:real) (\x. Re (f x) * Re (g x) - --Im (f x) * Im (g x)) -
    Im a *
    real_integral (:real) (\x. Re (f x) * Im (g x) + --Im (f x) * Re (g x)),
    Re a *
    real_integral (:real) (\x. Re (f x) * Im (g x) + --Im (f x) * Re (g x)) +
    Im a *
    real_integral (:real) (\x. Re (f x) * Re (g x) - --Im (f x) * Im (g x)) [sufficient2] by REWRITE_TAC [PAIR_EQ], sufficient3;
  qed by AP_TERM_TAC, sufficient2;
qed by REWRITE_TAC
  [sq_integrable;
  complex_measurable;
  CFUN_SMUL;
  RE;
  IM;
  cnj;
  COMPLEX_SQNORM;
  r_inprod;
  complex_mul], sufficient;
|miz}));;
let RINPROD_LADD = Miz3_inline.prove
(`!f g z. f IN sq_integrable /\ g IN sq_integrable /\ z IN sq_integrable
    ==> r_inprod (f+g) z= r_inprod f z + r_inprod g z`,
        ("@binding:Functionspaces/L2.ml:329:4:RINPROD_LADD:0", {miz|forall f g z.
    f IN sq_integrable /\ g IN sq_integrable /\ z IN sq_integrable
    ==> r_inprod (f + g) z = r_inprod f z + r_inprod g z
proof
  forall f g z.
      (((\x. Re (f x)) real_measurable_on (:real) /\
        (\x. Im (f x)) real_measurable_on (:real)) /\
       (\x. Re (f x) pow 2 + Im (f x) pow 2) real_integrable_on (:real)) /\
      (((\x. Re (g x)) real_measurable_on (:real) /\
        (\x. Im (g x)) real_measurable_on (:real)) /\
       (\x. Re (g x) pow 2 + Im (g x) pow 2) real_integrable_on (:real)) /\
      ((\x. Re (z x)) real_measurable_on (:real) /\
       (\x. Im (z x)) real_measurable_on (:real)) /\
      (\x. Re (z x) pow 2 + Im (z x) pow 2) real_integrable_on (:real)
      ==> complex
          (real_integral (:real)
           (\x.
                (Re (f x) * Re (z x) + Re (g x) * Re (z x)) +
                Im (f x) * Im (z x) +
                Im (g x) * Im (z x)),
           real_integral (:real)
           (\x.
                (Re (f x) * Im (z x) + Re (g x) * Im (z x)) -
                (Im (f x) * Re (z x) + Im (g x) * Re (z x)))) =
          complex
          (real_integral (:real)
           (\x. Re (f x) * Re (z x) + Im (f x) * Im (z x)) +
           real_integral (:real)
           (\x. Re (g x) * Re (z x) + Im (g x) * Im (z x)),
           real_integral (:real)
           (\x. Re (f x) * Im (z x) - Im (f x) * Re (z x)) +
           real_integral (:real)
           (\x. Re (g x) * Im (z x) - Im (g x) * Re (z x))) [sufficient]
  proof
    let f g z be real->real^2;
    assume (((\x. Re (f x)) real_measurable_on (:real) /\
      (\x. Im (f x)) real_measurable_on (:real)) /\
     (\x. Re (f x) pow 2 + Im (f x) pow 2) real_integrable_on (:real)) /\
    (((\x. Re (g x)) real_measurable_on (:real) /\
      (\x. Im (g x)) real_measurable_on (:real)) /\
     (\x. Re (g x) pow 2 + Im (g x) pow 2) real_integrable_on (:real)) /\
    ((\x. Re (z x)) real_measurable_on (:real) /\
     (\x. Im (z x)) real_measurable_on (:real)) /\
    (\x. Re (z x) pow 2 + Im (z x) pow 2) real_integrable_on (:real) [hyp];
    (\x. Re (f x) * Im (z x)) real_integrable_on (:real) [fact]
    proof
      exists g.
          (\x. Re (f x) * Im (z x)) real_measurable_on (:real) /\
          g real_integrable_on (:real) /\
          (forall x.
               x IN (:real) ==> abs ((\x. Re (f x) * Im (z x)) x) <= g x) [sufficient40]
      proof
        take \x'.
            inv (&2) *
            ((Re (f x') pow 2 + Im (f x') pow 2) +
             Re (z x') pow 2 +
             Im (z x') pow 2);
        forall x.
            x IN (:real)
            ==> &0 <=
                (abs (Re (f x)) - abs (Im (z x))) pow 2 +
                abs (Im (f x)) pow 2 +
                abs (Re (z x)) pow 2 [sufficient44] by MESON_TAC [REAL_LE_ADD; REAL_LE_POW_2], hyp;
        forall x.
            x IN (:real)
            ==> &0 <=
                ((abs (Re (f x) pow 2) + abs (Im (f x) pow 2)) +
                 abs (Re (z x) pow 2) +
                 abs (Im (z x) pow 2)) -
                &2 * abs (Re (f x)) * abs (Im (z x)) [sufficient43] by REWRITE_TAC
          [REAL_ARITH `(((a1:real)+b1)+a2+b2)-c1 = (a1+b2-c1)+(b1+a2)`;
          GSYM SQ_RULE_SUB;
          REAL_ABS_POW], sufficient44;
        forall x.
            x IN (:real)
            ==> &0 <=
                ((Re (f x) pow 2 + Im (f x) pow 2) +
                 Re (z x) pow 2 +
                 Im (z x) pow 2) -
                &2 * abs (Re (f x)) * abs (Im (z x)) [sufficient42] by ONCE_REWRITE_TAC [GSYM ABS_POW_2], sufficient43;
        forall x.
            x IN (:real)
            ==> &2 * abs (Re (f x)) * abs (Im (z x)) <=
                (Re (f x) pow 2 + Im (f x) pow 2) +
                Re (z x) pow 2 +
                Im (z x) pow 2 [sufficient41] by ONCE_REWRITE_TAC [GSYM REAL_SUB_LE], sufficient42;
      qed by ASM_SIMP_TAC
        [REAL_MEASURABLE_ON_LMUL;
        REAL_MEASURABLE_ON_MUL;
        REAL_INTEGRABLE_ADD;
        REAL_INTEGRABLE_LMUL;
        REAL_ABS_MUL;
        REAL_ABS_NUM;
        REAL_FIELD `x <=  inv (&2) * y <=> &2 * x  <= y`], hyp, sufficient41;
    qed by MATCH_MP_TAC REAL_MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE, sufficient40;
    (\x. Im (f x) * Re (z x)) real_integrable_on (:real) [fact2]
    proof
      exists g.
          (\x. Im (f x) * Re (z x)) real_measurable_on (:real) /\
          g real_integrable_on (:real) /\
          (forall x.
               x IN (:real) ==> abs ((\x. Im (f x) * Re (z x)) x) <= g x) [sufficient35]
      proof
        take \x'.
            inv (&2) *
            ((Re (f x') pow 2 + Im (f x') pow 2) +
             Re (z x') pow 2 +
             Im (z x') pow 2);
        forall x.
            x IN (:real)
            ==> &0 <=
                (abs (Im (f x)) - abs (Re (z x))) pow 2 +
                abs (Im (z x)) pow 2 +
                abs (Re (f x)) pow 2 [sufficient39] by MESON_TAC [REAL_LE_ADD; REAL_LE_POW_2], hyp, fact;
        forall x.
            x IN (:real)
            ==> &0 <=
                ((abs (Re (f x) pow 2) + abs (Im (f x) pow 2)) +
                 abs (Re (z x) pow 2) +
                 abs (Im (z x) pow 2)) -
                &2 * abs (Im (f x)) * abs (Re (z x)) [sufficient38] by REWRITE_TAC
          [REAL_ARITH `(((a1:real)+b1)+a2+b2)-c1 = (b1+a2-c1)+(b2+a1)`;
          GSYM SQ_RULE_SUB;
          REAL_ABS_POW], sufficient39;
        forall x.
            x IN (:real)
            ==> &0 <=
                ((Re (f x) pow 2 + Im (f x) pow 2) +
                 Re (z x) pow 2 +
                 Im (z x) pow 2) -
                &2 * abs (Im (f x)) * abs (Re (z x)) [sufficient37] by ONCE_REWRITE_TAC [GSYM ABS_POW_2], sufficient38;
        forall x.
            x IN (:real)
            ==> &2 * abs (Im (f x)) * abs (Re (z x)) <=
                (Re (f x) pow 2 + Im (f x) pow 2) +
                Re (z x) pow 2 +
                Im (z x) pow 2 [sufficient36] by ONCE_REWRITE_TAC [GSYM REAL_SUB_LE], sufficient37;
      qed by ASM_SIMP_TAC
        [REAL_MEASURABLE_ON_LMUL;
        REAL_MEASURABLE_ON_MUL;
        REAL_INTEGRABLE_ADD;
        REAL_INTEGRABLE_LMUL;
        REAL_ABS_MUL;
        REAL_ABS_NUM;
        REAL_FIELD `x <=  inv (&2) * y <=> &2 * x  <= y`], hyp, fact, sufficient36;
    qed by MATCH_MP_TAC REAL_MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE, sufficient35;
    (\x. Re (g x) * Im (z x)) real_integrable_on (:real) [fact3]
    proof
      exists g'.
          (\x. Re (g x) * Im (z x)) real_measurable_on (:real) /\
          g' real_integrable_on (:real) /\
          (forall x.
               x IN (:real) ==> abs ((\x. Re (g x) * Im (z x)) x) <= g' x) [sufficient30]
      proof
        take \x'.
            inv (&2) *
            ((Re (g x') pow 2 + Im (g x') pow 2) +
             Re (z x') pow 2 +
             Im (z x') pow 2);
        forall x.
            x IN (:real)
            ==> &0 <=
                (abs (Re (g x)) - abs (Im (z x))) pow 2 +
                abs (Im (g x)) pow 2 +
                abs (Re (z x)) pow 2 [sufficient34] by MESON_TAC [REAL_LE_ADD; REAL_LE_POW_2], hyp, fact, fact2;
        forall x.
            x IN (:real)
            ==> &0 <=
                ((abs (Re (g x) pow 2) + abs (Im (g x) pow 2)) +
                 abs (Re (z x) pow 2) +
                 abs (Im (z x) pow 2)) -
                &2 * abs (Re (g x)) * abs (Im (z x)) [sufficient33] by REWRITE_TAC
          [REAL_ARITH `(((a1:real)+b1)+a2+b2)-c1 = (a1+b2-c1)+(b1+a2)`;
          GSYM SQ_RULE_SUB;
          REAL_ABS_POW], sufficient34;
        forall x.
            x IN (:real)
            ==> &0 <=
                ((Re (g x) pow 2 + Im (g x) pow 2) +
                 Re (z x) pow 2 +
                 Im (z x) pow 2) -
                &2 * abs (Re (g x)) * abs (Im (z x)) [sufficient32] by ONCE_REWRITE_TAC [GSYM ABS_POW_2], sufficient33;
        forall x.
            x IN (:real)
            ==> &2 * abs (Re (g x)) * abs (Im (z x)) <=
                (Re (g x) pow 2 + Im (g x) pow 2) +
                Re (z x) pow 2 +
                Im (z x) pow 2 [sufficient31] by ONCE_REWRITE_TAC [GSYM REAL_SUB_LE], sufficient32;
      qed by ASM_SIMP_TAC
        [REAL_MEASURABLE_ON_LMUL;
        REAL_MEASURABLE_ON_MUL;
        REAL_INTEGRABLE_ADD;
        REAL_INTEGRABLE_LMUL;
        REAL_ABS_MUL;
        REAL_ABS_NUM;
        REAL_FIELD `x <=  inv (&2) * y <=> &2 * x  <= y`], hyp, fact, fact2, sufficient31;
    qed by MATCH_MP_TAC REAL_MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE, sufficient30;
    (\x. Im (g x) * Re (z x)) real_integrable_on (:real) [fact4]
    proof
      exists g'.
          (\x. Im (g x) * Re (z x)) real_measurable_on (:real) /\
          g' real_integrable_on (:real) /\
          (forall x.
               x IN (:real) ==> abs ((\x. Im (g x) * Re (z x)) x) <= g' x) [sufficient25]
      proof
        take \x'.
            inv (&2) *
            ((Re (g x') pow 2 + Im (g x') pow 2) +
             Re (z x') pow 2 +
             Im (z x') pow 2);
        forall x.
            x IN (:real)
            ==> &0 <=
                (abs (Im (g x)) - abs (Re (z x))) pow 2 +
                abs (Im (z x)) pow 2 +
                abs (Re (g x)) pow 2 [sufficient29] by MESON_TAC [REAL_LE_ADD; REAL_LE_POW_2], hyp, fact, fact2, fact3;
        forall x.
            x IN (:real)
            ==> &0 <=
                ((abs (Re (g x) pow 2) + abs (Im (g x) pow 2)) +
                 abs (Re (z x) pow 2) +
                 abs (Im (z x) pow 2)) -
                &2 * abs (Im (g x)) * abs (Re (z x)) [sufficient28] by REWRITE_TAC
          [REAL_ARITH `(((a1:real)+b1)+a2+b2)-c1 = (b1+a2-c1)+(b2+a1)`;
          GSYM SQ_RULE_SUB;
          REAL_ABS_POW], sufficient29;
        forall x.
            x IN (:real)
            ==> &0 <=
                ((Re (g x) pow 2 + Im (g x) pow 2) +
                 Re (z x) pow 2 +
                 Im (z x) pow 2) -
                &2 * abs (Im (g x)) * abs (Re (z x)) [sufficient27] by ONCE_REWRITE_TAC [GSYM ABS_POW_2], sufficient28;
        forall x.
            x IN (:real)
            ==> &2 * abs (Im (g x)) * abs (Re (z x)) <=
                (Re (g x) pow 2 + Im (g x) pow 2) +
                Re (z x) pow 2 +
                Im (z x) pow 2 [sufficient26] by ONCE_REWRITE_TAC [GSYM REAL_SUB_LE], sufficient27;
      qed by ASM_SIMP_TAC
        [REAL_MEASURABLE_ON_LMUL;
        REAL_MEASURABLE_ON_MUL;
        REAL_INTEGRABLE_ADD;
        REAL_INTEGRABLE_LMUL;
        REAL_ABS_MUL;
        REAL_ABS_NUM;
        REAL_FIELD `x <=  inv (&2) * y <=> &2 * x  <= y`], hyp, fact, fact2, fact3, sufficient26;
    qed by MATCH_MP_TAC REAL_MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE, sufficient25;
    (\x. Re (f x) * Re (z x)) real_integrable_on (:real) [fact5]
    proof
      exists g.
          (\x. Re (f x) * Re (z x)) real_measurable_on (:real) /\
          g real_integrable_on (:real) /\
          (forall x.
               x IN (:real) ==> abs ((\x. Re (f x) * Re (z x)) x) <= g x) [sufficient20]
      proof
        take \x'.
            inv (&2) *
            ((Re (f x') pow 2 + Im (f x') pow 2) +
             Re (z x') pow 2 +
             Im (z x') pow 2);
        forall x.
            x IN (:real)
            ==> &0 <=
                (abs (Re (f x)) - abs (Re (z x))) pow 2 +
                abs (Im (z x)) pow 2 +
                abs (Im (f x)) pow 2 [sufficient24] by MESON_TAC [REAL_LE_ADD; REAL_LE_POW_2], hyp, fact, fact2, fact3, fact4;
        forall x.
            x IN (:real)
            ==> &0 <=
                ((abs (Re (f x) pow 2) + abs (Im (f x) pow 2)) +
                 abs (Re (z x) pow 2) +
                 abs (Im (z x) pow 2)) -
                &2 * abs (Re (f x)) * abs (Re (z x)) [sufficient23] by REWRITE_TAC
          [REAL_ARITH `(((a1:real)+b1)+a2+b2)-c1 = (a1+a2-c1)+(b2+b1)`;
          GSYM SQ_RULE_SUB;
          REAL_ABS_POW], sufficient24;
        forall x.
            x IN (:real)
            ==> &0 <=
                ((Re (f x) pow 2 + Im (f x) pow 2) +
                 Re (z x) pow 2 +
                 Im (z x) pow 2) -
                &2 * abs (Re (f x)) * abs (Re (z x)) [sufficient22] by ONCE_REWRITE_TAC [GSYM ABS_POW_2], sufficient23;
        forall x.
            x IN (:real)
            ==> &2 * abs (Re (f x)) * abs (Re (z x)) <=
                (Re (f x) pow 2 + Im (f x) pow 2) +
                Re (z x) pow 2 +
                Im (z x) pow 2 [sufficient21] by ONCE_REWRITE_TAC [GSYM REAL_SUB_LE], sufficient22;
      qed by ASM_SIMP_TAC
        [REAL_MEASURABLE_ON_LMUL;
        REAL_MEASURABLE_ON_MUL;
        REAL_INTEGRABLE_ADD;
        REAL_INTEGRABLE_LMUL;
        REAL_ABS_MUL;
        REAL_ABS_NUM;
        REAL_FIELD `x <=  inv (&2) * y <=> &2 * x  <= y`], hyp, fact, fact2, fact3, fact4, sufficient21;
    qed by MATCH_MP_TAC REAL_MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE, sufficient20;
    (\x. Im (f x) * Im (z x)) real_integrable_on (:real) [fact6]
    proof
      exists g.
          (\x. Im (f x) * Im (z x)) real_measurable_on (:real) /\
          g real_integrable_on (:real) /\
          (forall x.
               x IN (:real) ==> abs ((\x. Im (f x) * Im (z x)) x) <= g x) [sufficient15]
      proof
        take \x'.
            inv (&2) *
            ((Re (f x') pow 2 + Im (f x') pow 2) +
             Re (z x') pow 2 +
             Im (z x') pow 2);
        forall x.
            x IN (:real)
            ==> &0 <=
                (abs (Im (f x)) - abs (Im (z x))) pow 2 +
                abs (Re (z x)) pow 2 +
                abs (Re (f x)) pow 2 [sufficient19] by MESON_TAC [REAL_LE_ADD; REAL_LE_POW_2], hyp, fact, fact2, fact3, fact4, fact5;
        forall x.
            x IN (:real)
            ==> &0 <=
                ((abs (Re (f x) pow 2) + abs (Im (f x) pow 2)) +
                 abs (Re (z x) pow 2) +
                 abs (Im (z x) pow 2)) -
                &2 * abs (Im (f x)) * abs (Im (z x)) [sufficient18] by REWRITE_TAC
          [REAL_ARITH `(((a1:real)+b1)+a2+b2)-c1 = (b1+b2-c1)+(a2+a1)`;
          GSYM SQ_RULE_SUB;
          REAL_ABS_POW], sufficient19;
        forall x.
            x IN (:real)
            ==> &0 <=
                ((Re (f x) pow 2 + Im (f x) pow 2) +
                 Re (z x) pow 2 +
                 Im (z x) pow 2) -
                &2 * abs (Im (f x)) * abs (Im (z x)) [sufficient17] by ONCE_REWRITE_TAC [GSYM ABS_POW_2], sufficient18;
        forall x.
            x IN (:real)
            ==> &2 * abs (Im (f x)) * abs (Im (z x)) <=
                (Re (f x) pow 2 + Im (f x) pow 2) +
                Re (z x) pow 2 +
                Im (z x) pow 2 [sufficient16] by ONCE_REWRITE_TAC [GSYM REAL_SUB_LE], sufficient17;
      qed by ASM_SIMP_TAC
        [REAL_MEASURABLE_ON_LMUL;
        REAL_MEASURABLE_ON_MUL;
        REAL_INTEGRABLE_ADD;
        REAL_INTEGRABLE_LMUL;
        REAL_ABS_MUL;
        REAL_ABS_NUM;
        REAL_FIELD `x <=  inv (&2) * y <=> &2 * x  <= y`], hyp, fact, fact2, fact3, fact4, fact5, sufficient16;
    qed by MATCH_MP_TAC REAL_MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE, sufficient15;
    (\x. Re (g x) * Re (z x)) real_integrable_on (:real) [fact7]
    proof
      exists g'.
          (\x. Re (g x) * Re (z x)) real_measurable_on (:real) /\
          g' real_integrable_on (:real) /\
          (forall x.
               x IN (:real) ==> abs ((\x. Re (g x) * Re (z x)) x) <= g' x) [sufficient10]
      proof
        take \x'.
            inv (&2) *
            ((Re (g x') pow 2 + Im (g x') pow 2) +
             Re (z x') pow 2 +
             Im (z x') pow 2);
        forall x.
            x IN (:real)
            ==> &0 <=
                (abs (Re (g x)) - abs (Re (z x))) pow 2 +
                abs (Im (z x)) pow 2 +
                abs (Im (g x)) pow 2 [sufficient14] by MESON_TAC [REAL_LE_ADD; REAL_LE_POW_2], hyp, fact, fact2, fact3, fact4, fact5, fact6;
        forall x.
            x IN (:real)
            ==> &0 <=
                ((abs (Re (g x) pow 2) + abs (Im (g x) pow 2)) +
                 abs (Re (z x) pow 2) +
                 abs (Im (z x) pow 2)) -
                &2 * abs (Re (g x)) * abs (Re (z x)) [sufficient13] by REWRITE_TAC
          [REAL_ARITH `(((a1:real)+b1)+a2+b2)-c1 = (a1+a2-c1)+(b2+b1)`;
          GSYM SQ_RULE_SUB;
          REAL_ABS_POW], sufficient14;
        forall x.
            x IN (:real)
            ==> &0 <=
                ((Re (g x) pow 2 + Im (g x) pow 2) +
                 Re (z x) pow 2 +
                 Im (z x) pow 2) -
                &2 * abs (Re (g x)) * abs (Re (z x)) [sufficient12] by ONCE_REWRITE_TAC [GSYM ABS_POW_2], sufficient13;
        forall x.
            x IN (:real)
            ==> &2 * abs (Re (g x)) * abs (Re (z x)) <=
                (Re (g x) pow 2 + Im (g x) pow 2) +
                Re (z x) pow 2 +
                Im (z x) pow 2 [sufficient11] by ONCE_REWRITE_TAC [GSYM REAL_SUB_LE], sufficient12;
      qed by ASM_SIMP_TAC
        [REAL_MEASURABLE_ON_LMUL;
        REAL_MEASURABLE_ON_MUL;
        REAL_INTEGRABLE_ADD;
        REAL_INTEGRABLE_LMUL;
        REAL_ABS_MUL;
        REAL_ABS_NUM;
        REAL_FIELD `x <=  inv (&2) * y <=> &2 * x  <= y`], hyp, fact, fact2, fact3, fact4, fact5, fact6, sufficient11;
    qed by MATCH_MP_TAC REAL_MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE, sufficient10;
    (\x. Im (g x) * Im (z x)) real_integrable_on (:real) [fact8]
    proof
      exists g'.
          (\x. Im (g x) * Im (z x)) real_measurable_on (:real) /\
          g' real_integrable_on (:real) /\
          (forall x.
               x IN (:real) ==> abs ((\x. Im (g x) * Im (z x)) x) <= g' x) [sufficient5]
      proof
        take \x'.
            inv (&2) *
            ((Re (g x') pow 2 + Im (g x') pow 2) +
             Re (z x') pow 2 +
             Im (z x') pow 2);
        forall x.
            x IN (:real)
            ==> &0 <=
                (abs (Im (g x)) - abs (Im (z x))) pow 2 +
                abs (Re (z x)) pow 2 +
                abs (Re (g x)) pow 2 [sufficient9] by MESON_TAC [REAL_LE_ADD; REAL_LE_POW_2], hyp, fact, fact2, fact3, fact4, fact5, fact6, fact7;
        forall x.
            x IN (:real)
            ==> &0 <=
                ((abs (Re (g x) pow 2) + abs (Im (g x) pow 2)) +
                 abs (Re (z x) pow 2) +
                 abs (Im (z x) pow 2)) -
                &2 * abs (Im (g x)) * abs (Im (z x)) [sufficient8] by REWRITE_TAC
          [REAL_ARITH `(((a1:real)+b1)+a2+b2)-c1 = (b1+b2-c1)+(a2+a1)`;
          GSYM SQ_RULE_SUB;
          REAL_ABS_POW], sufficient9;
        forall x.
            x IN (:real)
            ==> &0 <=
                ((Re (g x) pow 2 + Im (g x) pow 2) +
                 Re (z x) pow 2 +
                 Im (z x) pow 2) -
                &2 * abs (Im (g x)) * abs (Im (z x)) [sufficient7] by ONCE_REWRITE_TAC [GSYM ABS_POW_2], sufficient8;
        forall x.
            x IN (:real)
            ==> &2 * abs (Im (g x)) * abs (Im (z x)) <=
                (Re (g x) pow 2 + Im (g x) pow 2) +
                Re (z x) pow 2 +
                Im (z x) pow 2 [sufficient6] by ONCE_REWRITE_TAC [GSYM REAL_SUB_LE], sufficient7;
      qed by ASM_SIMP_TAC
        [REAL_MEASURABLE_ON_LMUL;
        REAL_MEASURABLE_ON_MUL;
        REAL_INTEGRABLE_ADD;
        REAL_INTEGRABLE_LMUL;
        REAL_ABS_MUL;
        REAL_ABS_NUM;
        REAL_FIELD `x <=  inv (&2) * y <=> &2 * x  <= y`], hyp, fact, fact2, fact3, fact4, fact5, fact6, fact7, sufficient6;
    qed by MATCH_MP_TAC REAL_MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE, sufficient5;
    real_integral (:real)
    (\x.
         (Re (f x) * Re (z x) + Re (g x) * Re (z x)) +
         Im (f x) * Im (z x) +
         Im (g x) * Im (z x)) =
    real_integral (:real)
    (\x.
         (Re (f x) * Re (z x) + Im (f x) * Im (z x)) +
         Re (g x) * Re (z x) +
         Im (g x) * Im (z x)) [branch] by orelse_ (then_ (then_ AP_TERM_TAC (REWRITE_TAC [FUN_EQ_THM])) REAL_ARITH_TAC)
      (orelse_ (MATCH_MP_TAC REAL_INTEGRABLE_LMUL) ALL_TAC), hyp, fact, fact2, fact3, fact4, fact5, fact6, fact7, fact8;
    (\x. Re (f x) * Re (z x) + Im (f x) * Im (z x)) real_integrable_on
    (:real) [branch2] by (orelse_ (MATCH_MP_TAC REAL_INTEGRABLE_SUB) (MATCH_MP_TAC REAL_INTEGRABLE_ADD) THEN ASM_SIMP_TAC [REAL_INTEGRABLE_NEG]), hyp, fact, fact2, fact3, fact4, fact5, fact6, fact7, fact8;
    (\x. Re (g x) * Re (z x) + Im (g x) * Im (z x)) real_integrable_on
    (:real) [branch3] by (orelse_ (MATCH_MP_TAC REAL_INTEGRABLE_SUB) (MATCH_MP_TAC REAL_INTEGRABLE_ADD) THEN ASM_SIMP_TAC [REAL_INTEGRABLE_NEG]), hyp, fact, fact2, fact3, fact4, fact5, fact6, fact7, fact8;
    real_integral (:real)
    (\x.
         (Re (f x) * Im (z x) + Re (g x) * Im (z x)) -
         (Im (f x) * Re (z x) + Im (g x) * Re (z x))) =
    real_integral (:real)
    (\x.
         Re (f x) * Im (z x) - Im (f x) * Re (z x) +
         Re (g x) * Im (z x) - Im (g x) * Re (z x)) [branch4] by orelse_ (then_ (then_ AP_TERM_TAC (REWRITE_TAC [FUN_EQ_THM])) REAL_ARITH_TAC)
      (orelse_ (MATCH_MP_TAC REAL_INTEGRABLE_LMUL) ALL_TAC), hyp, fact, fact2, fact3, fact4, fact5, fact6, fact7, fact8;
    (\x. Re (f x) * Im (z x) - Im (f x) * Re (z x)) real_integrable_on
    (:real) [branch5] by (orelse_ (MATCH_MP_TAC REAL_INTEGRABLE_SUB) (MATCH_MP_TAC REAL_INTEGRABLE_ADD) THEN ASM_SIMP_TAC [REAL_INTEGRABLE_NEG]), hyp, fact, fact2, fact3, fact4, fact5, fact6, fact7, fact8;
    (\x. Re (g x) * Im (z x) - Im (g x) * Re (z x)) real_integrable_on
    (:real) [branch6] by (orelse_ (MATCH_MP_TAC REAL_INTEGRABLE_SUB) (MATCH_MP_TAC REAL_INTEGRABLE_ADD) THEN ASM_SIMP_TAC [REAL_INTEGRABLE_NEG]), hyp, fact, fact2, fact3, fact4, fact5, fact6, fact7, fact8;
    (real_integral (:real)
     (\x.
          (Re (f x) * Re (z x) + Re (g x) * Re (z x)) +
          Im (f x) * Im (z x) +
          Im (g x) * Im (z x)) =
     real_integral (:real)
     (\x.
          (Re (f x) * Re (z x) + Im (f x) * Im (z x)) +
          Re (g x) * Re (z x) +
          Im (g x) * Im (z x)) /\
     (\x. Re (f x) * Re (z x) + Im (f x) * Im (z x)) real_integrable_on
     (:real) /\
     (\x. Re (g x) * Re (z x) + Im (g x) * Im (z x)) real_integrable_on
     (:real)) /\
    real_integral (:real)
    (\x.
         (Re (f x) * Im (z x) + Re (g x) * Im (z x)) -
         (Im (f x) * Re (z x) + Im (g x) * Re (z x))) =
    real_integral (:real)
    (\x.
         Re (f x) * Im (z x) - Im (f x) * Re (z x) +
         Re (g x) * Im (z x) - Im (g x) * Re (z x)) /\
    (\x. Re (f x) * Im (z x) - Im (f x) * Re (z x)) real_integrable_on
    (:real) /\
    (\x. Re (g x) * Im (z x) - Im (g x) * Re (z x)) real_integrable_on
    (:real) [sufficient4] by REPEAT STRIP_TAC, hyp, fact, fact2, fact3, fact4, fact5, fact6, fact7, fact8, branch, branch2, branch3, branch4, branch5, branch6;
    real_integral (:real)
    (\x.
         (Re (f x) * Re (z x) + Re (g x) * Re (z x)) +
         Im (f x) * Im (z x) +
         Im (g x) * Im (z x)) =
    real_integral (:real) (\x. Re (f x) * Re (z x) + Im (f x) * Im (z x)) +
    real_integral (:real) (\x. Re (g x) * Re (z x) + Im (g x) * Im (z x)) /\
    real_integral (:real)
    (\x.
         (Re (f x) * Im (z x) + Re (g x) * Im (z x)) -
         (Im (f x) * Re (z x) + Im (g x) * Re (z x))) =
    real_integral (:real) (\x. Re (f x) * Im (z x) - Im (f x) * Re (z x)) +
    real_integral (:real) (\x. Re (g x) * Im (z x) - Im (g x) * Re (z x)) [sufficient3] by IMP_REWRITE_TAC
      [GSYM REAL_NEG_LMUL;
      REAL_INTEGRABLE_SUB;
      REAL_INTEGRABLE_NEG;
      REAL_INTEGRABLE_ADD;
      GSYM REAL_INTEGRAL_LMUL;
      REAL_INTEGRABLE_LMUL;
      GSYM REAL_INTEGRAL_SUB;
      GSYM REAL_INTEGRAL_ADD], hyp, fact, fact2, fact3, fact4, fact5, fact6, fact7, fact8, sufficient4;
    real_integral (:real)
    (\x.
         (Re (f x) * Re (z x) + Re (g x) * Re (z x)) +
         Im (f x) * Im (z x) +
         Im (g x) * Im (z x)),
    real_integral (:real)
    (\x.
         (Re (f x) * Im (z x) + Re (g x) * Im (z x)) -
         (Im (f x) * Re (z x) + Im (g x) * Re (z x))) =
    real_integral (:real) (\x. Re (f x) * Re (z x) + Im (f x) * Im (z x)) +
    real_integral (:real) (\x. Re (g x) * Re (z x) + Im (g x) * Im (z x)),
    real_integral (:real) (\x. Re (f x) * Im (z x) - Im (f x) * Re (z x)) +
    real_integral (:real) (\x. Re (g x) * Im (z x) - Im (g x) * Re (z x)) [sufficient2] by REWRITE_TAC [PAIR_EQ], sufficient3;
  qed by AP_TERM_TAC, sufficient2;
qed by REWRITE_TAC
  [sq_integrable;
  complex_measurable;
  CFUN_ADD_THM;
  RE;
  IM;
  cnj;
  COMPLEX_SQNORM;
  r_inprod;
  complex_mul;
  RE_ADD;
  IM_ADD;
  GSYM REAL_NEG_LMUL;
  REAL_SUB_RNEG;
  REAL_ADD_RDISTRIB;
  GSYM real_sub;
  complex_add], sufficient;
|miz}));;



let SQ_INTEGRABLE_INNER_SPACE = Miz3_inline.prove
 (`is_inner_space (sq_integrable, r_inprod)`,
  ("@binding:Functionspaces/L2.ml:454:4:SQ_INTEGRABLE_INNER_SPACE:0", {miz|(is_inner_space:((real->real^2)->bool)#((real->real^2)->(real->real^2)->real^2)->bool)
((sq_integrable:(real->real^2)->bool),
 (r_inprod:(real->real^2)->(real->real^2)->real^2)) [1]
proof
  (is_cfun_subspace:((real->real^2)->bool)->bool)
  (sq_integrable:(real->real^2)->bool) [2] by ASM_SIMP_TAC
  [RINPROD_LADD;
  RINPROD_RSMUL;
  RINPROD_RSMUL;
  RINPROD_ZERO_EQ;
  RINPROD_CNJ;
  RINPROD_SELF_POS;
  SQ_INTEGRABLE_SUBSPACE];
  !(x:real->real^2).
      (x:real->real^2) IN (sq_integrable:(real->real^2)->bool)
      ==> (real:real^2->bool)
          ((r_inprod:(real->real^2)->(real->real^2)->real^2)
           (x:real->real^2)
          (x:real->real^2)) [3]
  proof
    let x be real->real^2;
    assume (x:real->real^2) IN (sq_integrable:(real->real^2)->bool) [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC
  [RINPROD_LADD;
  RINPROD_RSMUL;
  RINPROD_RSMUL;
  RINPROD_ZERO_EQ;
  RINPROD_CNJ;
  RINPROD_SELF_POS;
  SQ_INTEGRABLE_SUBSPACE]),4;
  !(x:real->real^2).
      (x:real->real^2) IN (sq_integrable:(real->real^2)->bool)
      ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_of_complex:real^2->real)
          ((r_inprod:(real->real^2)->(real->real^2)->real^2)
           (x:real->real^2)
          (x:real->real^2))) [5]
  proof
    let x be real->real^2;
    assume (x:real->real^2) IN (sq_integrable:(real->real^2)->bool) [6];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC
  [RINPROD_LADD;
  RINPROD_RSMUL;
  RINPROD_RSMUL;
  RINPROD_ZERO_EQ;
  RINPROD_CNJ;
  RINPROD_SELF_POS;
  SQ_INTEGRABLE_SUBSPACE]),6;
  !(y:real->real^2) (x:real->real^2).
      (r_inprod:(real->real^2)->(real->real^2)->real^2)
      (x:real->real^2)
      (x:real->real^2) =
      (Cx:real->real^2) ((real_of_num:num->real)0)
      ==> (y:real->real^2) IN (sq_integrable:(real->real^2)->bool)
      ==> (x:real->real^2) IN (sq_integrable:(real->real^2)->bool)
      ==> (r_inprod:(real->real^2)->(real->real^2)->real^2)
          (y:real->real^2)
          (x:real->real^2) =
          (Cx:real->real^2) ((real_of_num:num->real)0) [7]
  proof
    let y x be real->real^2;
    assume (r_inprod:(real->real^2)->(real->real^2)->real^2)
           (x:real->real^2)
           (x:real->real^2) =
           (Cx:real->real^2) ((real_of_num:num->real)0) [8];
    assume (y:real->real^2) IN (sq_integrable:(real->real^2)->bool) [9];
    assume (x:real->real^2) IN (sq_integrable:(real->real^2)->bool) [10];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC
  [RINPROD_LADD;
  RINPROD_RSMUL;
  RINPROD_RSMUL;
  RINPROD_ZERO_EQ;
  RINPROD_CNJ;
  RINPROD_SELF_POS;
  SQ_INTEGRABLE_SUBSPACE]),10,9,8;
  !(x:real->real^2) (y:real->real^2).
      (y:real->real^2) IN (sq_integrable:(real->real^2)->bool)
      ==> (x:real->real^2) IN (sq_integrable:(real->real^2)->bool)
      ==> (cnj:real^2->real^2)
          ((r_inprod:(real->real^2)->(real->real^2)->real^2)
           (y:real->real^2)
          (x:real->real^2)) =
          (r_inprod:(real->real^2)->(real->real^2)->real^2)
          (x:real->real^2)
          (y:real->real^2) [11]
  proof
    let x y be real->real^2;
    assume (y:real->real^2) IN (sq_integrable:(real->real^2)->bool) [12];
    assume (x:real->real^2) IN (sq_integrable:(real->real^2)->bool) [13];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC
  [RINPROD_LADD;
  RINPROD_RSMUL;
  RINPROD_RSMUL;
  RINPROD_ZERO_EQ;
  RINPROD_CNJ;
  RINPROD_SELF_POS;
  SQ_INTEGRABLE_SUBSPACE]),13,12;
  !(a:real^2) (x:real->real^2) (y:real->real^2).
      (y:real->real^2) IN (sq_integrable:(real->real^2)->bool)
      ==> (x:real->real^2) IN (sq_integrable:(real->real^2)->bool)
      ==> (r_inprod:(real->real^2)->(real->real^2)->real^2)
          (x:real->real^2)
          ((cfun_smul:real^2->(real->real^2)->real->real^2) (a:real^2)
          (y:real->real^2)) =
          (complex_mul:real^2->real^2->real^2) (a:real^2)
          ((r_inprod:(real->real^2)->(real->real^2)->real^2)
           (x:real->real^2)
          (y:real->real^2)) [14]
  proof
    let a be real^2;
    let x y be real->real^2;
    assume (y:real->real^2) IN (sq_integrable:(real->real^2)->bool) [15];
    assume (x:real->real^2) IN (sq_integrable:(real->real^2)->bool) [16];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC
  [RINPROD_LADD;
  RINPROD_RSMUL;
  RINPROD_RSMUL;
  RINPROD_ZERO_EQ;
  RINPROD_CNJ;
  RINPROD_SELF_POS;
  SQ_INTEGRABLE_SUBSPACE]),16,15;
  !(x:real->real^2) (y:real->real^2) (z:real->real^2).
      (z:real->real^2) IN (sq_integrable:(real->real^2)->bool)
      ==> (y:real->real^2) IN (sq_integrable:(real->real^2)->bool)
      ==> (x:real->real^2) IN (sq_integrable:(real->real^2)->bool)
      ==> (r_inprod:(real->real^2)->(real->real^2)->real^2)
          ((cfun_add:(real->real^2)->(real->real^2)->real->real^2)
           (x:real->real^2)
          (y:real->real^2))
          (z:real->real^2) =
          (vector_add:real^2->real^2->real^2)
          ((r_inprod:(real->real^2)->(real->real^2)->real^2)
           (x:real->real^2)
          (z:real->real^2))
          ((r_inprod:(real->real^2)->(real->real^2)->real^2)
           (y:real->real^2)
          (z:real->real^2)) [17]
  proof
    let x y z be real->real^2;
    assume (z:real->real^2) IN (sq_integrable:(real->real^2)->bool) [18];
    assume (y:real->real^2) IN (sq_integrable:(real->real^2)->bool) [19];
    assume (x:real->real^2) IN (sq_integrable:(real->real^2)->bool) [20];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC
  [RINPROD_LADD;
  RINPROD_RSMUL;
  RINPROD_RSMUL;
  RINPROD_ZERO_EQ;
  RINPROD_CNJ;
  RINPROD_SELF_POS;
  SQ_INTEGRABLE_SUBSPACE]),20,19,18;
  (is_cfun_subspace:((real->real^2)->bool)->bool)
  (sq_integrable:(real->real^2)->bool) /\
  (!(x:real->real^2).
       (x:real->real^2) IN (sq_integrable:(real->real^2)->bool)
       ==> (real:real^2->bool)
           ((r_inprod:(real->real^2)->(real->real^2)->real^2)
            (x:real->real^2)
           (x:real->real^2)) /\
           (real_le:real->real->bool) ((real_of_num:num->real)0)
           ((real_of_complex:real^2->real)
           ((r_inprod:(real->real^2)->(real->real^2)->real^2)
            (x:real->real^2)
           (x:real->real^2))) /\
           (!(y:real->real^2).
                (y:real->real^2) IN
                (sq_integrable:(real->real^2)->bool)
                ==> ((r_inprod:(real->real^2)->(real->real^2)->real^2)
                     (x:real->real^2)
                     (x:real->real^2) =
                     (Cx:real->real^2) ((real_of_num:num->real)0)
                     ==> (r_inprod:(real->real^2)->(real->real^2)->real^2)
                         (y:real->real^2)
                         (x:real->real^2) =
                         (Cx:real->real^2) ((real_of_num:num->real)0)) /\
                    (cnj:real^2->real^2)
                    ((r_inprod:(real->real^2)->(real->real^2)->real^2)
                     (y:real->real^2)
                    (x:real->real^2)) =
                    (r_inprod:(real->real^2)->(real->real^2)->real^2)
                    (x:real->real^2)
                    (y:real->real^2) /\
                    (!(a:real^2).
                         (r_inprod:(real->real^2)->(real->real^2)->real^2)
                         (x:real->real^2)
                         ((cfun_smul:real^2->(real->real^2)->real->real^2)
                          (a:real^2)
                         (y:real->real^2)) =
                         (complex_mul:real^2->real^2->real^2)
                         (a:real^2)
                         ((r_inprod:(real->real^2)->(real->real^2)->real^2)
                          (x:real->real^2)
                         (y:real->real^2))) /\
                    (!(z:real->real^2).
                         (z:real->real^2) IN
                         (sq_integrable:(real->real^2)->bool)
                         ==> (r_inprod:(real->real^2)->(real->real^2)->real^2)
                             ((cfun_add:(real->real^2)->(real->real^2)->real->real^2)
                              (x:real->real^2)
                             (y:real->real^2))
                             (z:real->real^2) =
                             (vector_add:real^2->real^2->real^2)
                             ((r_inprod:(real->real^2)->(real->real^2)->real^2)
                              (x:real->real^2)
                             (z:real->real^2))
                             ((r_inprod:(real->real^2)->(real->real^2)->real^2)
                              (y:real->real^2)
                             (z:real->real^2))))) [21]
    by MIZ3_HOL_BRANCHES [] 7 (REPEAT STRIP_TAC),2,3,5,7,11,14,17;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [is_inner_space]),21;
|miz})
   );;

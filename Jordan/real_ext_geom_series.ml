
prioritize_real();;

let (TRY_RULE:(thm->thm) -> (thm->thm)) =
        fun rl t -> try (rl t) with _ -> t;;


let REAL_MUL_RTIMES =
        Miz3_inline.prove ((`!x a b.
                (((~(x=(&0))==>(a*x = b*x)) /\ ~(x=(&0))) ==>  (a = b))`),
                ("@binding:Jordan/real_ext_geom_series.ml:8:4:REAL_MUL_RTIMES:0", {miz|forall x a b. (~(x = &0) ==> a * x = b * x) /\ ~(x = &0) ==> a = b by MESON_TAC [REAL_EQ_MUL_RCANCEL];
|miz}));;


let GEOMETRIC_SUM = Miz3_inline.prove(
        `!m n x.(~(x=(&1)) ==>
        (sum(m,n) (\k.(x pow k)) = ((x pow m) - (x pow (m+n)))/((&1)-x)))`,
        ("@binding:Jordan/real_ext_geom_series.ml:14:4:GEOMETRIC_SUM:0", {miz|!(m:num) (n:num) (x:real).
    ~((x:real) = (real_of_num:num->real)1)
    ==> (psum:num#num->(num->real)->real) ((m:num),(n:num))
        (\(k:num). (real_pow:real->num->real) (x:real) (k:num)) =
        (real_div:real->real->real)
        ((real_sub:real->real->real)
         ((real_pow:real->num->real) (x:real) (m:num))
        ((real_pow:real->num->real) (x:real) ((m:num) + (n:num))))
        ((real_sub:real->real->real) ((real_of_num:num->real)1)
        (x:real)) [1]
proof
  !(m:num) (n:num) (x:real).
      ~((x:real) = (real_of_num:num->real)1)
      ==> (!(x:real).
               ~((x:real) = (real_of_num:num->real)1)
               ==> (psum:num#num->(num->real)->real) ((m:num),(n:num))
                   (\(k:num).
                        (real_pow:real->num->real) (x:real) (k:num)) =
                   (real_div:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_pow:real->num->real) (x:real) (m:num))
                   ((real_pow:real->num->real) (x:real)
                   ((m:num) + (n:num))))
                   ((real_sub:real->real->real)
                    ((real_of_num:num->real)1)
                   (x:real)))
      ==> (real_add:real->real->real)
          ((psum:num#num->(num->real)->real) ((m:num),(n:num))
          (\(k:num). (real_pow:real->num->real) (x:real) (k:num)))
          ((real_pow:real->num->real) (x:real) ((m:num) + (n:num))) =
          (real_sub:real->real->real)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) (x:real) (m:num))
          ((real_inv:real->real)
          ((real_sub:real->real->real) ((real_of_num:num->real)1)
          (x:real))))
          ((real_mul:real->real->real)
           ((real_mul:real->real->real) (x:real)
           ((real_pow:real->num->real) (x:real) ((m:num) + (n:num))))
          ((real_inv:real->real)
          ((real_sub:real->real->real) ((real_of_num:num->real)1)
          (x:real)))) [2]
  proof
    let m n be num;
    let x be real;
    assume ~((x:real) = (real_of_num:num->real)1) [3];
    assume !(x:real).
               ~((x:real) = (real_of_num:num->real)1)
               ==> (psum:num#num->(num->real)->real) ((m:num),(n:num))
                   (\(k:num).
                        (real_pow:real->num->real) (x:real) (k:num)) =
                   (real_div:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_pow:real->num->real) (x:real) (m:num))
                   ((real_pow:real->num->real) (x:real)
                   ((m:num) + (n:num))))
                   ((real_sub:real->real->real)
                    ((real_of_num:num->real)1)
                   (x:real)) [4];
    !(a:real) (b:real).
        (real_pow:real->num->real) (x:real) ((m:num) + (n:num)) =
        (b:real)
        ==> (real_pow:real->num->real) (x:real) (m:num) = (a:real)
        ==> (psum:num#num->(num->real)->real) ((m:num),(n:num))
            (\(k:num). (real_pow:real->num->real) (x:real) (k:num)) =
            (real_div:real->real->real)
            ((real_sub:real->real->real) (a:real) (b:real))
            ((real_sub:real->real->real) ((real_of_num:num->real)1)
            (x:real))
        ==> (real_add:real->real->real)
            ((real_mul:real->real->real)
             ((real_sub:real->real->real) (a:real) (b:real))
            ((real_inv:real->real)
            ((real_sub:real->real->real) ((real_of_num:num->real)1)
            (x:real))))
            (b:real) =
            (real_sub:real->real->real)
            ((real_mul:real->real->real) (a:real)
            ((real_inv:real->real)
            ((real_sub:real->real->real) ((real_of_num:num->real)1)
            (x:real))))
            ((real_mul:real->real->real)
             ((real_mul:real->real->real) (x:real) (b:real))
            ((real_inv:real->real)
            ((real_sub:real->real->real) ((real_of_num:num->real)1)
            (x:real)))) [5]
    proof
      let a b be real;
      assume (real_pow:real->num->real) (x:real) ((m:num) + (n:num)) =
             (b:real) [6];
      assume (real_pow:real->num->real) (x:real) (m:num) = (a:real) [7];
      assume (psum:num#num->(num->real)->real) ((m:num),(n:num))
             (\(k:num). (real_pow:real->num->real) (x:real) (k:num)) =
             (real_div:real->real->real)
             ((real_sub:real->real->real) (a:real) (b:real))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
             (x:real)) [8];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (exec_tactic "let tac3 =\n  then_\n    (then_\n       (then_\n          (then_\n             (then_\n                (thenl_\n                   (then_\n                      (MATCH_MP_TAC\n                         (SPEC (parse_term \"&1 - x\")\n                            (Miz3_import_facts.get\n                               \"@binding:Jordan/real_ext_geom_series.ml:8:4:REAL_MUL_RTIMES:0\")))\n                      CONJ_TAC)\n                   [ALL_TAC;\n                   then_ (UNDISCH_TAC (parse_term \"~(x = (&1))\"))\n                     (ACCEPT_TAC\n                        (REAL_ARITH\n                           (parse_term \"~(x=(&1)) ==> ~((&1 - x = (&0)))\")))])\n                (REWRITE_TAC\n                   [GSYM REAL_MUL_ASSOC;\n                   REAL_ADD_RDISTRIB;\n                   REAL_SUB_RDISTRIB])) (SIMP_TAC [REAL_MUL_LINV])) DISCH_TAC)\n       (REWRITE_TAC\n          [REAL_SUB_LDISTRIB; REAL_MUL_LID; REAL_MUL_RID; REAL_MUL_ASSOC]))\n    (ACCEPT_TAC (REAL_ARITH (parse_term \"a - b + b - b*x = a - x*b\"))) in\ntac3"),3,8,7,6;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (exec_tactic "let tac2 =\n  then_\n    (then_\n       (then_\n          (then_\n             (then_\n                (then_\n                   (then_\n                      (RULE_ASSUM_TAC (TRY_RULE (SPEC (parse_term \"x:real\"))))\n                      (UNDISCH_EL_TAC 1)) (UNDISCH_EL_TAC 0))\n                (TAUT_TAC\n                   (parse_term \"(A==>(B==>C))    ==> (A ==> ((A==>B) ==>C))\")))\n             (REPEAT DISCH_TAC)) (ASM_REWRITE_TAC [real_div]))\n       (ABBREV_TAC (parse_term \"a:real = x pow m\")))\n    (ABBREV_TAC (parse_term \"b:real = x pow (m+n)\")) in\ntac2"),4,3,5;
qed
  by MIZ3_HOL_BRANCHES [] 1 (exec_tactic "let tac1 =\n  then_ (then_ (then_ (then_ GEN_TAC INDUCT_TAC) GEN_TAC) DISCH_TAC)\n    (REWRITE_TAC\n       [sum_DEF;\n       real_pow;\n       ADD_CLAUSES;\n       real_div;\n       REAL_SUB_RDISTRIB;\n       REAL_SUB_REFL]) in\ntac1"),2;
|miz}));;


pop_priority();;

(*
        Author: Thomas C. Hales, 2003

        GCD_CONV takes two HOL-light terms (NUMERALs) a and b and
        produces a theorem of the form
                |- GCD a b = g

        (In particular, the arguments cannot be negative.)

*)


prioritize_num();;

let DIVIDE = new_definition(`DIVIDE a b = ?m. (b = m*a )`);;

parse_as_infix("||",(16,"right"));;

override_interface("||",`DIVIDE:num->num->bool`);;

(* Now prove the lemmas *)

let DIV_TAC t =   EVERY[ REP_GEN_TAC;
   REWRITE_TAC[DIVIDE];
   DISCH_ALL_TAC;
   REPEAT (FIRST_X_ASSUM CHOOSE_TAC);
   TRY (EXISTS_TAC t)];;


let DIVIDE_DIVIDE = prove_by_refinement(
  `!a b c. (((a || b) /\ (b || c)) ==> (a || c))`,
   [(Miz3_inline.tactic ("@binding:Jordan/num_ext_gcd.ml:30:4:DIVIDE_DIVIDE:0", {miz|!(a:num) (b:num) (c:num).
    (DIVIDE:num->num->bool) (a:num) (b:num) /\
    (DIVIDE:num->num->bool) (b:num) (c:num)
    ==> (DIVIDE:num->num->bool) (a:num) (c:num) [1]
proof
  !(b:num) (c:num) (m':num) (m:num) (a:num).
      (c:num) = (m':num) * (b:num)
      ==> (b:num) = (m:num) * (a:num)
      ==> (c:num) = ((m':num) * (m:num)) * (a:num) [2]
  proof
    let b c m' m a be num;
    assume (c:num) = (m':num) * (b:num) [3];
    assume (b:num) = (m:num) * (a:num) [4];
    (c:num) = ((m':num) * (m:num)) * (a:num) [5]
      by MIZ3_HOL_CONTEXT ["Z-1"; "Z-0"] (ASM_REWRITE_TAC [MULT_ASSOC]),4,3;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (!EVERY_STEP_TAC),4,3,5;
qed
  by MIZ3_HOL_BRANCHES [] 1 (DIV_TAC (parse_term "(m':num) * (m:num)")),2;
|miz}))]);;

let DIVIDE_EQ = prove_by_refinement(
   `! a b. (((a || b) /\ (b || a)) ==> (a = b))`,
  [(Miz3_inline.tactic ("@binding:Jordan/num_ext_gcd.ml:37:4:DIVIDE_EQ:0", {miz|!(a:num) (b:num).
    (DIVIDE:num->num->bool) (a:num) (b:num) /\
    (DIVIDE:num->num->bool) (b:num) (a:num)
    ==> (a:num) = (b:num) [1]
proof
  !(m':num) (m:num) (a:num) (b:num).
      (a:num) = (m':num) * (b:num)
      ==> (b:num) = (m:num) * (a:num)
      ==> (a:num) = (b:num) [2]
  proof
    let m' m a b be num;
    assume (a:num) = (m':num) * (b:num) [3];
    assume (b:num) = (m:num) * (a:num) [4];
    (b:num) = 0
    ==> (b:num) = (m:num) * (m':num) * (b:num)
    ==> (m':num) * (b:num) = (b:num) [5]
    proof
      assume (b:num) = 0 [6];
      0 = (m:num) * (m':num) * 0 ==> (m':num) * 0 = 0 [7]
        by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),6;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),6,7;
    ~((b:num) = 0)
    ==> (b:num) = (m:num) * (m':num) * (b:num)
    ==> (m':num) * (b:num) = (b:num) [8]
    proof
      assume ~((b:num) = 0) [9];
      (m:num) = 1 /\ (m':num) = 1 ==> (m':num) * (b:num) = (b:num) [10]
        by MIZ3_HOL_CONTEXT [""] (DISCH_THEN (fun th -> then_ (REWRITE_TAC [CONJUNCT2 th]) ARITH_TAC)),9;
      1 = (m:num) * (m':num) ==> (m':num) * (b:num) = (b:num) [11]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (fun th -> MP_TAC (REWRITE_RULE [MULT_EQ_1] (GSYM th)))),9,10;
      1 * (b:num) = (m:num) * (m':num) * (b:num)
      ==> (m':num) * (b:num) = (b:num) [12]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [MULT_ASSOC; EQ_MULT_RCANCEL]),9,11;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "(b = m*m'*b) = (1*b = m*m'*b)")]),9,12;
    (b:num) = (m:num) * (m':num) * (b:num)
    ==> (m':num) * (b:num) = (b:num) [13]
      by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "b=0")),5,8;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM (fun th -> then_ (POP_ASSUM MP_TAC) (REWRITE_TAC [th]))),4,3,13;
qed by MIZ3_HOL_BRANCHES [] 1 (DIV_TAC (parse_term "1")),2;
|miz}))]);;

let DIVIDE_SUM = prove_by_refinement(
  `!a b h. (((h || a) /\ (h||b)) ==> (h || (a+b)))`,
  [(Miz3_inline.tactic ("@binding:Jordan/num_ext_gcd.ml:51:4:DIVIDE_SUM:0", {miz|!(a:num) (b:num) (h:num).
    (DIVIDE:num->num->bool) (h:num) (a:num) /\
    (DIVIDE:num->num->bool) (h:num) (b:num)
    ==> (DIVIDE:num->num->bool) (h:num) ((a:num) + (b:num)) [1]
proof
  !(a:num) (b:num) (m:num) (m':num) (h:num).
      (b:num) = (m':num) * (h:num)
      ==> (a:num) = (m:num) * (h:num)
      ==> (a:num) + (b:num) = ((m:num) + (m':num)) * (h:num) [2]
  proof
    let a b m m' h be num;
    assume (b:num) = (m':num) * (h:num) [3];
    assume (a:num) = (m:num) * (h:num) [4];
    (a:num) + (b:num) = ((m:num) + (m':num)) * (h:num) [5]
      by MIZ3_HOL_CONTEXT ["Z-1"; "Z-0"] (ASM_REWRITE_TAC [ARITH; RIGHT_ADD_DISTRIB]),4,3;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (!EVERY_STEP_TAC),4,3,5;
qed
  by MIZ3_HOL_BRANCHES [] 1 (DIV_TAC (parse_term "(m:num) + (m':num)")),2;
|miz}))]);;

let DIVIDE_SUMMAND = prove_by_refinement(
  `!a b h. (((h|| b) /\ (h || (a+b))) ==> (h|| a))`,
   [(Miz3_inline.tactic ("@binding:Jordan/num_ext_gcd.ml:58:4:DIVIDE_SUMMAND:0", {miz|!(a:num) (b:num) (h:num).
    (DIVIDE:num->num->bool) (h:num) (b:num) /\
    (DIVIDE:num->num->bool) (h:num) ((a:num) + (b:num))
    ==> (DIVIDE:num->num->bool) (h:num) (a:num) [1]
proof
  !(b:num) (a:num) (m':num) (m:num) (h:num).
      (a:num) + (b:num) = (m':num) * (h:num)
      ==> (b:num) = (m:num) * (h:num)
      ==> (a:num) = ((m':num) - (m:num)) * (h:num) [2]
  proof
    let b a m' m h be num;
    assume (a:num) + (b:num) = (m':num) * (h:num) [3];
    assume (b:num) = (m:num) * (h:num) [4];
    (a:num) = ((a:num) + (b:num)) - (b:num) [5] from ARITH_TAC;
    (a:num) = (m':num) * (h:num) - (m:num) * (h:num) [6]
      by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (REPEAT (FIRST_X_ASSUM (fun th -> REWRITE_TAC [GSYM th]))),4,3,5;
    (a:num) = ((m':num) - (m:num)) * (h:num) [7]
      by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (REWRITE_TAC [RIGHT_SUB_DISTRIB]),4,3,6;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (!EVERY_STEP_TAC),4,3,7;
qed
  by MIZ3_HOL_BRANCHES [] 1 (DIV_TAC (parse_term "(m':num) - (m:num)")),2;
|miz}))]);;

let DIVIDE_PROD = prove_by_refinement(
   `!a b h. (((h|| a) ==> (h || (b*a))))`,
   [(Miz3_inline.tactic ("@binding:Jordan/num_ext_gcd.ml:67:4:DIVIDE_PROD:0", {miz|!(a:num) (b:num) (h:num).
    (DIVIDE:num->num->bool) (h:num) (a:num)
    ==> (DIVIDE:num->num->bool) (h:num) ((b:num) * (a:num)) [1]
proof
  !(a:num) (b:num) (m:num) (h:num).
      (a:num) = (m:num) * (h:num)
      ==> (b:num) * (a:num) = ((b:num) * (m:num)) * (h:num) [2]
  proof
    let a b m h be num;
    assume (a:num) = (m:num) * (h:num) [3];
    (b:num) * (a:num) = ((b:num) * (m:num)) * (h:num) [4]
      by MIZ3_HOL_CONTEXT ["Z-0"] (ASM_REWRITE_TAC [MULT_ASSOC]),3;
  qed by MIZ3_HOL_BRANCHES [""] 1 (!EVERY_STEP_TAC),3,4;
qed
  by MIZ3_HOL_BRANCHES [] 1 (DIV_TAC (parse_term "(b:num) * (m:num)")),2;
|miz}))]);;

let DIVIDE_PROD2 = prove_by_refinement(
   `!a b h. (((h|| a) ==> (h || (a*b))))`,
   [(Miz3_inline.tactic ("@binding:Jordan/num_ext_gcd.ml:74:4:DIVIDE_PROD2:0", {miz|!(a:num) (b:num) (h:num).
    (DIVIDE:num->num->bool) (h:num) (a:num)
    ==> (DIVIDE:num->num->bool) (h:num) ((a:num) * (b:num)) [1]
proof
  !(a:num) (b:num) (m:num) (h:num).
      (a:num) = (m:num) * (h:num)
      ==> (a:num) * (b:num) = ((b:num) * (m:num)) * (h:num) [2]
  proof
    let a b m h be num;
    assume (a:num) = (m:num) * (h:num) [3];
    (a:num) * (b:num) = ((b:num) * (m:num)) * (h:num) [4]
      by MIZ3_HOL_CONTEXT ["Z-0"] (ASM_REWRITE_TAC [MULT_AC]),3;
  qed by MIZ3_HOL_BRANCHES [""] 1 (!EVERY_STEP_TAC),3,4;
qed
  by MIZ3_HOL_BRANCHES [] 1 (DIV_TAC (parse_term "(b:num) * (m:num)")),2;
|miz}))]);;

let GCD = new_definition(`GCD a b = @g.
        ((g || a) /\ (g || b) /\
        (!h. (((h || a) /\ (h || b)) ==> (h || g))))`);;

let gcd_certificate = Miz3_inline.prove(`!a b g. ((? r s r' s' a' b'.
        ((a = a'*g) /\ (b = b'*g) /\ (g +r'*a+s'*b= r*a + s*b)))
        ==> (GCD a b = g))`,
        ("@binding:Jordan/num_ext_gcd.ml:85:4:gcd_certificate:0", {miz|!(a:num) (b:num) (g:num).
    (?(r:num) (s:num) (r':num) (s':num) (a':num) (b':num).
         (a:num) = (a':num) * (g:num) /\
         (b:num) = (b':num) * (g:num) /\
         (g:num) + (r':num) * (a:num) + (s':num) * (b:num) =
         (r:num) * (a:num) + (s:num) * (b:num))
    ==> (GCD:num->num->num) (a:num) (b:num) = (g:num) [1]
proof
  !(a':num) (b':num) (r':num) (s':num) (r:num) (s:num) (a:num) 
      (b:num) (y:num) (g:num).
      (a:num) = (a':num) * (g:num) /\
      (b:num) = (b':num) * (g:num) /\
      (g:num) + (r':num) * (a:num) + (s':num) * (b:num) =
      (r:num) * (a:num) + (s:num) * (b:num)
      ==> (DIVIDE:num->num->bool) (y:num) (a:num) /\
          (DIVIDE:num->num->bool) (y:num) (b:num) /\
          (!(h:num).
               (DIVIDE:num->num->bool) (h:num) (a:num) /\
               (DIVIDE:num->num->bool) (h:num) (b:num)
               ==> (DIVIDE:num->num->bool) (h:num) (y:num))
      ==> (y:num) = (g:num) [2]
  proof
    let a' b' r' s' r s a b y g be num;
    assume (a:num) = (a':num) * (g:num) /\
           (b:num) = (b':num) * (g:num) /\
           (g:num) + (r':num) * (a:num) + (s':num) * (b:num) =
           (r:num) * (a:num) + (s:num) * (b:num) [3];
    (DIVIDE:num->num->bool) (y:num) (a:num) /\
    (DIVIDE:num->num->bool) (y:num) (b:num) /\
    (!(h:num).
         (DIVIDE:num->num->bool) (h:num) (a:num) /\
         (DIVIDE:num->num->bool) (h:num) (b:num)
         ==> (DIVIDE:num->num->bool) (h:num) (y:num))
    ==> (DIVIDE:num->num->bool) (y:num) (g:num) [4]
    proof
      assume (DIVIDE:num->num->bool) (y:num) (a:num) /\
             (DIVIDE:num->num->bool) (y:num) (b:num) /\
             (!(h:num).
                (DIVIDE:num->num->bool) (h:num) (a:num) /\
                (DIVIDE:num->num->bool) (h:num) (b:num)
                ==> (DIVIDE:num->num->bool) (h:num) (y:num)) [5];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (exec_tactic "let tac1 =\n  then_\n    (then_\n       (then_\n          (then_\n             (then_\n                (then_ (then_ (REPEAT GEN_TAC) DISCH_TAC)\n                   (REPEAT (POP_ASSUM CHOOSE_TAC))) (REWRITE_TAC [GCD]))\n             (MATCH_MP_TAC SELECT_UNIQUE)) BETA_TAC) GEN_TAC) EQ_TAC\nand ygbranch = then_ (then_ DISCH_TAC (MATCH_MP_TAC DIVIDE_EQ)) CONJ_TAC\nand ydivg_branch =\n  thenl_\n    (SUBGOAL_TAC\n       (parse_term\n          \"(DIVIDE:num->num->bool) (y:num) ((r:num) * (a:num) + (s:num) * (b:num)) /\\\\\\n(DIVIDE:num->num->bool) (y:num) ((r':num) * (a:num) + (s':num) * (b:num))\"))\n    [ASM MESON_TAC [DIVIDE_SUM; DIVIDE_PROD]; ASM MESON_TAC [DIVIDE_SUMMAND]]\nand gdivy_branch =\n  then_\n    (then_\n       (then_\n          (then_\n             (then_\n                (then_\n                   (UNDISCH_TAC\n                      (parse_term\n                         \"(DIVIDE:num->num->bool) (y:num) (a:num) /\\\\\\n(DIVIDE:num->num->bool) (y:num) (b:num) /\\\\\\n(!(h:num).\\n     (DIVIDE:num->num->bool) (h:num) (a:num) /\\\\\\n     (DIVIDE:num->num->bool) (h:num) (b:num)\\n     ==> (DIVIDE:num->num->bool) (h:num) (y:num))\"))\n                   (TAUT_TAC\n                      (parse_term \" (A ==> B) ==> ((C /\\\\ D/\\\\ A)==> B)\")))\n                DISCH_TAC) (POP_ASSUM MATCH_MP_TAC)) (REWRITE_TAC [DIVIDE]))\n       CONJ_TAC) (ASM MESON_TAC [])\nand yghyp_branch =\n  thenl_\n    (then_\n       (then_\n          (then_\n             (thenl_\n                (then_\n                   (thenl_\n                      (then_\n                         (then_ DISCH_TAC\n                            (let x t = REWRITE_TAC [t] in POP_ASSUM x))\n                         CONJ_TAC) [ASM MESON_TAC [DIVIDE]; ALL_TAC])\n                   CONJ_TAC) [ASM MESON_TAC [DIVIDE]; ALL_TAC]) GEN_TAC)\n          DISCH_TAC)\n       (SUBGOAL_TAC\n          (parse_term\n             \"(DIVIDE:num->num->bool) (h:num) ((r:num) * (a:num) + (s:num) * (b:num)) /\\\\\\n(DIVIDE:num->num->bool) (h:num) ((r':num) * (a:num) + (s':num) * (b:num))\")))\n    [ASM MESON_TAC [DIVIDE_SUM; DIVIDE_PROD]; ASM MESON_TAC [DIVIDE_SUMMAND]] in\nydivg_branch"),3,5;
    (DIVIDE:num->num->bool) (y:num) (a:num) /\
    (DIVIDE:num->num->bool) (y:num) (b:num) /\
    (!(h:num).
         (DIVIDE:num->num->bool) (h:num) (a:num) /\
         (DIVIDE:num->num->bool) (h:num) (b:num)
         ==> (DIVIDE:num->num->bool) (h:num) (y:num))
    ==> (DIVIDE:num->num->bool) (g:num) (y:num) [6]
    proof
      assume (DIVIDE:num->num->bool) (y:num) (a:num) /\
             (DIVIDE:num->num->bool) (y:num) (b:num) /\
             (!(h:num).
                  (DIVIDE:num->num->bool) (h:num) (a:num) /\
                  (DIVIDE:num->num->bool) (h:num) (b:num)
                  ==> (DIVIDE:num->num->bool) (h:num) (y:num)) [7];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (exec_tactic "let tac1 =\n  then_\n    (then_\n       (then_\n          (then_\n             (then_\n                (then_ (then_ (REPEAT GEN_TAC) DISCH_TAC)\n                   (REPEAT (POP_ASSUM CHOOSE_TAC))) (REWRITE_TAC [GCD]))\n             (MATCH_MP_TAC SELECT_UNIQUE)) BETA_TAC) GEN_TAC) EQ_TAC\nand ygbranch = then_ (then_ DISCH_TAC (MATCH_MP_TAC DIVIDE_EQ)) CONJ_TAC\nand ydivg_branch =\n  thenl_\n    (SUBGOAL_TAC\n       (parse_term\n          \"(DIVIDE:num->num->bool) (y:num) ((r:num) * (a:num) + (s:num) * (b:num)) /\\\\\\n(DIVIDE:num->num->bool) (y:num) ((r':num) * (a:num) + (s':num) * (b:num))\"))\n    [ASM MESON_TAC [DIVIDE_SUM; DIVIDE_PROD]; ASM MESON_TAC [DIVIDE_SUMMAND]]\nand gdivy_branch =\n  then_\n    (then_\n       (then_\n          (then_\n             (then_\n                (then_\n                   (UNDISCH_TAC\n                      (parse_term\n                         \"(DIVIDE:num->num->bool) (y:num) (a:num) /\\\\\\n(DIVIDE:num->num->bool) (y:num) (b:num) /\\\\\\n(!(h:num).\\n     (DIVIDE:num->num->bool) (h:num) (a:num) /\\\\\\n     (DIVIDE:num->num->bool) (h:num) (b:num)\\n     ==> (DIVIDE:num->num->bool) (h:num) (y:num))\"))\n                   (TAUT_TAC\n                      (parse_term \" (A ==> B) ==> ((C /\\\\ D/\\\\ A)==> B)\")))\n                DISCH_TAC) (POP_ASSUM MATCH_MP_TAC)) (REWRITE_TAC [DIVIDE]))\n       CONJ_TAC) (ASM MESON_TAC [])\nand yghyp_branch =\n  thenl_\n    (then_\n       (then_\n          (then_\n             (thenl_\n                (then_\n                   (thenl_\n                      (then_\n                         (then_ DISCH_TAC\n                            (let x t = REWRITE_TAC [t] in POP_ASSUM x))\n                         CONJ_TAC) [ASM MESON_TAC [DIVIDE]; ALL_TAC])\n                   CONJ_TAC) [ASM MESON_TAC [DIVIDE]; ALL_TAC]) GEN_TAC)\n          DISCH_TAC)\n       (SUBGOAL_TAC\n          (parse_term\n             \"(DIVIDE:num->num->bool) (h:num) ((r:num) * (a:num) + (s:num) * (b:num)) /\\\\\\n(DIVIDE:num->num->bool) (h:num) ((r':num) * (a:num) + (s':num) * (b:num))\")))\n    [ASM MESON_TAC [DIVIDE_SUM; DIVIDE_PROD]; ASM MESON_TAC [DIVIDE_SUMMAND]] in\ngdivy_branch"),3,7;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (exec_tactic "let tac1 =\n  then_\n    (then_\n       (then_\n          (then_\n             (then_\n                (then_ (then_ (REPEAT GEN_TAC) DISCH_TAC)\n                   (REPEAT (POP_ASSUM CHOOSE_TAC))) (REWRITE_TAC [GCD]))\n             (MATCH_MP_TAC SELECT_UNIQUE)) BETA_TAC) GEN_TAC) EQ_TAC\nand ygbranch = then_ (then_ DISCH_TAC (MATCH_MP_TAC DIVIDE_EQ)) CONJ_TAC\nand ydivg_branch =\n  thenl_\n    (SUBGOAL_TAC\n       (parse_term\n          \"(DIVIDE:num->num->bool) (y:num) ((r:num) * (a:num) + (s:num) * (b:num)) /\\\\\\n(DIVIDE:num->num->bool) (y:num) ((r':num) * (a:num) + (s':num) * (b:num))\"))\n    [ASM MESON_TAC [DIVIDE_SUM; DIVIDE_PROD]; ASM MESON_TAC [DIVIDE_SUMMAND]]\nand gdivy_branch =\n  then_\n    (then_\n       (then_\n          (then_\n             (then_\n                (then_\n                   (UNDISCH_TAC\n                      (parse_term\n                         \"(DIVIDE:num->num->bool) (y:num) (a:num) /\\\\\\n(DIVIDE:num->num->bool) (y:num) (b:num) /\\\\\\n(!(h:num).\\n     (DIVIDE:num->num->bool) (h:num) (a:num) /\\\\\\n     (DIVIDE:num->num->bool) (h:num) (b:num)\\n     ==> (DIVIDE:num->num->bool) (h:num) (y:num))\"))\n                   (TAUT_TAC\n                      (parse_term \" (A ==> B) ==> ((C /\\\\ D/\\\\ A)==> B)\")))\n                DISCH_TAC) (POP_ASSUM MATCH_MP_TAC)) (REWRITE_TAC [DIVIDE]))\n       CONJ_TAC) (ASM MESON_TAC [])\nand yghyp_branch =\n  thenl_\n    (then_\n       (then_\n          (then_\n             (thenl_\n                (then_\n                   (thenl_\n                      (then_\n                         (then_ DISCH_TAC\n                            (let x t = REWRITE_TAC [t] in POP_ASSUM x))\n                         CONJ_TAC) [ASM MESON_TAC [DIVIDE]; ALL_TAC])\n                   CONJ_TAC) [ASM MESON_TAC [DIVIDE]; ALL_TAC]) GEN_TAC)\n          DISCH_TAC)\n       (SUBGOAL_TAC\n          (parse_term\n             \"(DIVIDE:num->num->bool) (h:num) ((r:num) * (a:num) + (s:num) * (b:num)) /\\\\\\n(DIVIDE:num->num->bool) (h:num) ((r':num) * (a:num) + (s':num) * (b:num))\")))\n    [ASM MESON_TAC [DIVIDE_SUM; DIVIDE_PROD]; ASM MESON_TAC [DIVIDE_SUMMAND]] in\nygbranch"),3,4,6;
  !(a':num) (b':num) (r':num) (s':num) (r:num) (s:num) (g:num) 
      (a:num) (b:num) (y:num).
      (a:num) = (a':num) * (g:num) /\
      (b:num) = (b':num) * (g:num) /\
      (g:num) + (r':num) * (a:num) + (s':num) * (b:num) =
      (r:num) * (a:num) + (s:num) * (b:num)
      ==> (y:num) = (g:num)
      ==> (DIVIDE:num->num->bool) (y:num) (a:num) /\
          (DIVIDE:num->num->bool) (y:num) (b:num) /\
          (!(h:num).
               (DIVIDE:num->num->bool) (h:num) (a:num) /\
               (DIVIDE:num->num->bool) (h:num) (b:num)
               ==> (DIVIDE:num->num->bool) (h:num) (y:num)) [8]
  proof
    let a' b' r' s' r s g a b y be num;
    assume (a:num) = (a':num) * (g:num) /\
           (b:num) = (b':num) * (g:num) /\
           (g:num) + (r':num) * (a:num) + (s':num) * (b:num) =
           (r:num) * (a:num) + (s:num) * (b:num) [9];
  qed
    by MIZ3_HOL_CONTEXT [""] (exec_tactic "let tac1 =\n  then_\n    (then_\n       (then_\n          (then_\n             (then_\n                (then_ (then_ (REPEAT GEN_TAC) DISCH_TAC)\n                   (REPEAT (POP_ASSUM CHOOSE_TAC))) (REWRITE_TAC [GCD]))\n             (MATCH_MP_TAC SELECT_UNIQUE)) BETA_TAC) GEN_TAC) EQ_TAC\nand ygbranch = then_ (then_ DISCH_TAC (MATCH_MP_TAC DIVIDE_EQ)) CONJ_TAC\nand ydivg_branch =\n  thenl_\n    (SUBGOAL_TAC\n       (parse_term\n          \"(DIVIDE:num->num->bool) (y:num) ((r:num) * (a:num) + (s:num) * (b:num)) /\\\\\\n(DIVIDE:num->num->bool) (y:num) ((r':num) * (a:num) + (s':num) * (b:num))\"))\n    [ASM MESON_TAC [DIVIDE_SUM; DIVIDE_PROD]; ASM MESON_TAC [DIVIDE_SUMMAND]]\nand gdivy_branch =\n  then_\n    (then_\n       (then_\n          (then_\n             (then_\n                (then_\n                   (UNDISCH_TAC\n                      (parse_term\n                         \"(DIVIDE:num->num->bool) (y:num) (a:num) /\\\\\\n(DIVIDE:num->num->bool) (y:num) (b:num) /\\\\\\n(!(h:num).\\n     (DIVIDE:num->num->bool) (h:num) (a:num) /\\\\\\n     (DIVIDE:num->num->bool) (h:num) (b:num)\\n     ==> (DIVIDE:num->num->bool) (h:num) (y:num))\"))\n                   (TAUT_TAC\n                      (parse_term \" (A ==> B) ==> ((C /\\\\ D/\\\\ A)==> B)\")))\n                DISCH_TAC) (POP_ASSUM MATCH_MP_TAC)) (REWRITE_TAC [DIVIDE]))\n       CONJ_TAC) (ASM MESON_TAC [])\nand yghyp_branch =\n  thenl_\n    (then_\n       (then_\n          (then_\n             (thenl_\n                (then_\n                   (thenl_\n                      (then_\n                         (then_ DISCH_TAC\n                            (let x t = REWRITE_TAC [t] in POP_ASSUM x))\n                         CONJ_TAC) [ASM MESON_TAC [DIVIDE]; ALL_TAC])\n                   CONJ_TAC) [ASM MESON_TAC [DIVIDE]; ALL_TAC]) GEN_TAC)\n          DISCH_TAC)\n       (SUBGOAL_TAC\n          (parse_term\n             \"(DIVIDE:num->num->bool) (h:num) ((r:num) * (a:num) + (s:num) * (b:num)) /\\\\\\n(DIVIDE:num->num->bool) (h:num) ((r':num) * (a:num) + (s':num) * (b:num))\")))\n    [ASM MESON_TAC [DIVIDE_SUM; DIVIDE_PROD]; ASM MESON_TAC [DIVIDE_SUMMAND]] in\nyghyp_branch"),9;
qed
  by MIZ3_HOL_BRANCHES [] 2 (exec_tactic "let tac1 =\n  then_\n    (then_\n       (then_\n          (then_\n             (then_\n                (then_ (then_ (REPEAT GEN_TAC) DISCH_TAC)\n                   (REPEAT (POP_ASSUM CHOOSE_TAC))) (REWRITE_TAC [GCD]))\n             (MATCH_MP_TAC SELECT_UNIQUE)) BETA_TAC) GEN_TAC) EQ_TAC\nand ygbranch = then_ (then_ DISCH_TAC (MATCH_MP_TAC DIVIDE_EQ)) CONJ_TAC\nand ydivg_branch =\n  thenl_\n    (SUBGOAL_TAC\n       (parse_term\n          \"(DIVIDE:num->num->bool) (y:num) ((r:num) * (a:num) + (s:num) * (b:num)) /\\\\\\n(DIVIDE:num->num->bool) (y:num) ((r':num) * (a:num) + (s':num) * (b:num))\"))\n    [ASM MESON_TAC [DIVIDE_SUM; DIVIDE_PROD]; ASM MESON_TAC [DIVIDE_SUMMAND]]\nand gdivy_branch =\n  then_\n    (then_\n       (then_\n          (then_\n             (then_\n                (then_\n                   (UNDISCH_TAC\n                      (parse_term\n                         \"(DIVIDE:num->num->bool) (y:num) (a:num) /\\\\\\n(DIVIDE:num->num->bool) (y:num) (b:num) /\\\\\\n(!(h:num).\\n     (DIVIDE:num->num->bool) (h:num) (a:num) /\\\\\\n     (DIVIDE:num->num->bool) (h:num) (b:num)\\n     ==> (DIVIDE:num->num->bool) (h:num) (y:num))\"))\n                   (TAUT_TAC\n                      (parse_term \" (A ==> B) ==> ((C /\\\\ D/\\\\ A)==> B)\")))\n                DISCH_TAC) (POP_ASSUM MATCH_MP_TAC)) (REWRITE_TAC [DIVIDE]))\n       CONJ_TAC) (ASM MESON_TAC [])\nand yghyp_branch =\n  thenl_\n    (then_\n       (then_\n          (then_\n             (thenl_\n                (then_\n                   (thenl_\n                      (then_\n                         (then_ DISCH_TAC\n                            (let x t = REWRITE_TAC [t] in POP_ASSUM x))\n                         CONJ_TAC) [ASM MESON_TAC [DIVIDE]; ALL_TAC])\n                   CONJ_TAC) [ASM MESON_TAC [DIVIDE]; ALL_TAC]) GEN_TAC)\n          DISCH_TAC)\n       (SUBGOAL_TAC\n          (parse_term\n             \"(DIVIDE:num->num->bool) (h:num) ((r:num) * (a:num) + (s:num) * (b:num)) /\\\\\\n(DIVIDE:num->num->bool) (h:num) ((r':num) * (a:num) + (s':num) * (b:num))\")))\n    [ASM MESON_TAC [DIVIDE_SUM; DIVIDE_PROD]; ASM MESON_TAC [DIVIDE_SUMMAND]] in\ntac1"),2,8;
|miz}));;

(* Now compute gcd with CAML num calculations,
   then check the answer in HOL-light *)
let gcd_num x1 x2 =
        let rec gcd_data (a1,b1,x1,a2,b2,x2) =
        if (x1 < (num 0)) then
                gcd_data(minus_num a1,minus_num b1,minus_num x1,a2,b2,x2)
        else if (x2 < (num 0)) then gcd_data(a1,b1,x1,minus_num a2,minus_num
        b2,minus_num x2)
        else if (x1 = (num 0)) then (a2,b2,x2)
        else if (x1>x2) then gcd_data (a2,b2,x2,a1,b1,x1)
        else (
                let r = (quo_num x2 x1) in
                gcd_data (a1,b1,x1,a2 -/ r*/ a1,b2 -/ r*/ b1, x2 -/ r*/ x1)
             ) in
        gcd_data ((num 1),(num 0),x1,(num 0),(num 1),x2);;

let gcd_num x1 x2 =
        let rec gcd_data (a1,b1,x1,a2,b2,x2) =
        if (x1 < (num 0)) then
                gcd_data(minus_num a1,minus_num b1,minus_num x1,a2,b2,x2)
        else if (x2 < (num 0)) then gcd_data(a1,b1,x1,minus_num a2,minus_num
        b2,minus_num x2)
        else if (x1 = (num 0)) then (a2,b2,x2)
        else if (x1>x2) then gcd_data (a2,b2,x2,a1,b1,x1)
        else (
                let r = (quo_num x2 x1) in
                gcd_data (a1,b1,x1,a2 -/ r*/ a1,b2 -/ r*/ b1, x2 -/ r*/ x1)
             ) in
        gcd_data ((num 1),(num 0),x1,(num 0),(num 1),x2);;

        (* g = gcd, (a',b') = (a,b)/g, g +r1'*a+s1'*b = r1*a+s1*b *)
let gcd_numdata a b =
        let a = abs_num a in
        let b = abs_num b in
        let Z = num 0 in
        let (r,s,g) = gcd_num a b in
        let a' = if (g=Z) then Z else round_num(a//g) in
        let b' = if (g=Z) then Z else round_num(b//g) in
        let _ = if not(a=a'*/g) then failwith "GCD_CONV a" else 0 in
        let _ = if not(b=b'*/g) then failwith "GCD_CONV b" else 0 in
        let _ = if not(g=r*/a+/s*/b) then failwith "GCD_CONV g" else 0 in
        let (r1,r1') = if (r >/ Z) then (r,Z) else (Z,minus_num r) in
        let (s1,s1') = if (s >/ Z) then (s,Z) else (Z,minus_num s) in
        (g,a,b,a',b',r1',s1',r1,s1);;

(* Here is the conversion.
        Example:
                GCD_CONV (`66`) (`144`)

*)
let GCD_CONV at bt =
        let a = dest_numeral at in
        let b = dest_numeral bt in
        let (g,a,b,a',b',r1',s1',r1,s1) = gcd_numdata a b in
        prove(parse_term("GCD "^(string_of_num a)^" "^(string_of_num b)^" = "^
                (string_of_num g)),
                (MATCH_MP_TAC gcd_certificate)
                THEN (EXISTS_TAC (mk_numeral r1))
                THEN (EXISTS_TAC (mk_numeral s1))
                THEN (EXISTS_TAC (mk_numeral r1'))
                THEN (EXISTS_TAC (mk_numeral s1'))
                THEN (EXISTS_TAC (mk_numeral a'))
                THEN (EXISTS_TAC (mk_numeral b'))
                THEN (ARITH_TAC));;

(* Example:
        hol_gcd 66 144

   This version can overflow on CAML integers before it reaches hol-light.
   Example:
        hol_gcd 1000000000000000000 10000000000000000000000
        - : thm = |- GCD 660865024 843055104 = 262144
*)

let hol_gcd a b = GCD_CONV (mk_small_numeral a) (mk_small_numeral b);;

remove_interface ("||");;
pop_priority();;


(* test code *)

exception Test_suite_num_ext_gcd of string;;

(* For the tests we use integers a and b.  These can overflow if
   a and b are too large, so that we should confine ourselves to
   tests that are not too large.
*)

let test_num_ext_gcd (a, b) =
  let a1 = string_of_int (abs a) in
  let b1 = string_of_int (abs b) in
  let c = gcd a b in
  let c1 = string_of_int (abs c) in
  let th = GCD_CONV (mk_small_numeral a) (mk_small_numeral b) in
  if (not (hyp th = ([]:term list))) then raise
    (failwith ("num_ext_gcd test suite failure "^a1^" "^b1))
  else if (not (concl th = (parse_term ("GCD "^a1^" "^b1^"="^c1))))
    then raise (failwith ("num_ext_gcd test suite failure "^a1^" "^b1))
  else ();;


let test_suite_num_ext_gcd  =
  let _ =
    map test_num_ext_gcd
      [(0,0);(0,1);(1,0);(-0,-0);
       (2,3);(4,6);
       (0,2);(2,0);
       (10,100);(100,10);(17,100);(100,17)] in
   print_string "num_ext_gcd loaded\n";;

let divide = (Miz3_inline.theorem "@binding:Jordan/num_ext_gcd.ml:246:4:divide:0" {miz|!(b:num) (a:num).
    (DIVIDE:num->num->bool) (a:num) (b:num) =
    (?(m:num). (b:num) = (m:num) * (a:num)) [1] by ACCEPT_TAC (DIVIDE);
|miz}) and
    gcd = (Miz3_inline.theorem "@binding:Jordan/num_ext_gcd.ml:247:4:gcd:0" {miz|!(a:num) (b:num).
    (GCD:num->num->num) (a:num) (b:num) =
    (@(g:num).
         (DIVIDE:num->num->bool) (g:num) (a:num) /\
         (DIVIDE:num->num->bool) (g:num) (b:num) /\
         (!(h:num).
              (DIVIDE:num->num->bool) (h:num) (a:num) /\
              (DIVIDE:num->num->bool) (h:num) (b:num)
              ==> (DIVIDE:num->num->bool) (h:num) (g:num))) [1] by ACCEPT_TAC (GCD);
|miz}) and
    gcd_conv = GCD_CONV;;


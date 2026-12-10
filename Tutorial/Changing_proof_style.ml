let fix ts = MAP_EVERY X_GEN_TAC ts;;

let assume lab t =
  DISCH_THEN(fun th -> if concl th = t then LABEL_TAC lab th
                       else failwith "assume");;

let we're finished tac = tac;;

let suffices_to_prove q tac = SUBGOAL_THEN q (fun th -> MP_TAC th THEN tac);;

let note(lab,t) tac =
  SUBGOAL_THEN t MP_TAC THENL [tac; ALL_TAC] THEN
  DISCH_THEN(fun th -> LABEL_TAC lab th);;

let have t = note("",t);;

let cases (lab,t) tac =
  SUBGOAL_THEN t MP_TAC THENL [tac; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN (LABEL_TAC lab));;

let consider (x,lab,t) tac =
  let tm = mk_exists(x,t) in
  SUBGOAL_THEN tm (X_CHOOSE_THEN x (LABEL_TAC lab)) THENL [tac; ALL_TAC];;

let trivial = MESON_TAC[];;
let algebra = CONV_TAC NUM_RING;;
let arithmetic = ARITH_TAC;;

let by labs tac = MAP_EVERY (fun l -> USE_THEN l MP_TAC) labs THEN tac;;

let using ths tac = MAP_EVERY MP_TAC ths THEN tac;;

let so constr arg tac = constr arg (FIRST_ASSUM MP_TAC THEN tac);;

let NSQRT_2 = Miz3_inline.prove
 (`!p q. p * p = 2 * q * q ==> q = 0`,
  ("@binding:Tutorial/Changing_proof_style.ml:35:4:NSQRT_2:0", {miz|!(p:num) (q:num).
    (p:num) * (p:num) = 2 * (q:num) * (q:num) ==> (q:num) = 0 [1]
proof
  !(p:num).
      (!(m:num).
           (m:num) < (p:num)
           ==> (!(q:num).
                    (m:num) * (m:num) = 2 * (q:num) * (q:num)
                    ==> (q:num) = 0))
      ==> (!(q:num).
               (p:num) * (p:num) = 2 * (q:num) * (q:num)
               ==> (q:num) = 0) [2]
  proof
    let p be num;
    (!(m:num).
         (m:num) < (p:num)
         ==> (!(q:num).
                  (m:num) * (m:num) = 2 * (q:num) * (q:num)
                  ==> (q:num) = 0))
    ==> (!(q:num).
             (p:num) * (p:num) = 2 * (q:num) * (q:num) ==> (q:num) = 0) [3]
    proof
      assume !(m:num).
                 (m:num) < (p:num)
                 ==> (!(q:num).
                          (m:num) * (m:num) = 2 * (q:num) * (q:num)
                          ==> (q:num) = 0) [4];
      !(q:num).
          (p:num) * (p:num) = 2 * (q:num) * (q:num) ==> (q:num) = 0 [5]
      proof
        let q be num;
        (p:num) * (p:num) = 2 * (q:num) * (q:num) ==> (q:num) = 0 [6]
        proof
          assume (p:num) * (p:num) = 2 * (q:num) * (q:num) [7];
          (EVEN:num->bool) ((p:num) * (p:num)) =
          (EVEN:num->bool) (2 * (q:num) * (q:num))
          ==> (q:num) = 0 [8]
          proof
            assume (EVEN:num->bool) ((p:num) * (p:num)) =
                   (EVEN:num->bool) (2 * (q:num) * (q:num)) [9];
            (EVEN:num->bool) (p:num) ==> (q:num) = 0 [10]
            proof
              assume (EVEN:num->bool) (p:num) [11];
              !(m:num). (p:num) = 2 * (m:num) ==> (q:num) = 0 [12]
              proof
                let m be num;
                assume (p:num) = 2 * (m:num) [13];
                (q:num) < (p:num) ==> (q:num) = 0 [14]
                proof
                  assume (q:num) < (p:num) [15];
                  ((q:num) * (q:num) = 2 * (m:num) * (m:num)
                   ==> (m:num) = 0)
                  ==> (q:num) = 0 [16]
                  proof
                    assume (q:num) * (q:num) = 2 * (m:num) * (m:num)
                           ==> (m:num) = 0 [17];
                  qed
                    by MIZ3_HOL_CONTEXT ["A"; "B"; ""; ""; "C"; "D"; ""] (exec_tactic "so we're finished (by [\"B\"; \"C\"] algebra)"),4,7,9,11,13,15,17;
                qed
                  by MIZ3_HOL_BRANCHES ["A"; "B"; ""; ""; "C"; "D"] 1 (exec_tactic "so have (parse_term \"q * q = 2 * m * m ==> m = 0\") (by [\"A\"] trivial)"),4,7,9,11,13,15,16;
                (p:num) <= (q:num) ==> (q:num) = 0 [18]
                proof
                  assume (p:num) <= (q:num) [19];
                  (p:num) * (p:num) <= (q:num) * (q:num)
                  ==> (q:num) = 0 [20]
                  proof
                    assume (p:num) * (p:num) <= (q:num) * (q:num) [21];
                    (q:num) * (q:num) = 0 ==> (q:num) = 0 [22]
                    proof
                      assume (q:num) * (q:num) = 0 [23];
                    qed
                      by MIZ3_HOL_CONTEXT ["A"; "B"; ""; ""; "C"; "D"; ""; ""] (so we're finished algebra),4,7,9,11,13,19,21,23;
                  qed
                    by MIZ3_HOL_BRANCHES ["A"; "B"; ""; ""; "C"; "D"; ""] 1 (exec_tactic "so have (parse_term \"q * q = 0\") (by [\"B\"] arithmetic)"),4,7,9,11,13,19,21,22;
                qed
                  by MIZ3_HOL_BRANCHES ["A"; "B"; ""; ""; "C"; "D"] 1 (so have (parse_term "p * p <= q * q") (using [LE_MULT2] trivial)),4,7,9,11,13,19,20;
              qed
                by MIZ3_HOL_BRANCHES ["A"; "B"; ""; ""; "C"] 2 (exec_tactic "cases (\"D\", (parse_term \"q < p \\\\/ p <= q\")) arithmetic"),4,7,9,11,13,14,18;
            qed
              by MIZ3_HOL_BRANCHES ["A"; "B"; ""; ""] 1 (exec_tactic "so consider ((parse_term \"m:num\"), \"C\", (parse_term \"p = 2 * m\"))\n  (using [EVEN_EXISTS] trivial)"),4,7,9,11,12;
          qed
            by MIZ3_HOL_BRANCHES ["A"; "B"; ""] 1 (so have (parse_term "EVEN(p)") (using [ARITH; EVEN_MULT] trivial)),4,7,9,10;
        qed
          by MIZ3_HOL_BRANCHES ["A"; "B"] 1 (so have (parse_term "EVEN(p * p) <=> EVEN(2 * q * q)") trivial),4,7,8;
      qed
        by MIZ3_HOL_BRANCHES ["A"] 1 (exec_tactic "assume \"B\" (parse_term \"p * p = 2 * q * q\")"),4,6;
    qed by MIZ3_HOL_BRANCHES ["A"] 1 (fix [parse_term "q:num"]),4,5;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (exec_tactic "assume \"A\" (parse_term \"!m. m < p ==> !q. m * m = 2 * q * q ==> q = 0\")"),3;
qed by MIZ3_HOL_BRANCHES [] 1 (suffices_to_prove
  (parse_term
     "!p. (!m. m < p ==> (!q. m * m = 2 * q * q ==> q = 0))\n        ==> (!q. p * p = 2 * q * q ==> q = 0)")
  (MATCH_ACCEPT_TAC num_WF)),2;
|miz}));;


let aacons_tm = `CONS:A -> A list -> A list` ;;
let HD_CONV conv tm =
  let h::rest = dest_list tm in
  let ty = type_of h in
  let thm = conv h in
  let thm2 = REFL (mk_list(rest,ty)) in
  let cs = inst [ty,aty] aacons_tm in
    MK_COMB ((AP_TERM cs thm),thm2);;

let TL_CONV conv tm =
(*   try *)
    let h::t = dest_list tm in
    let lty = type_of h in
    let cs = inst [lty,aty] aacons_tm in
      MK_COMB ((AP_TERM cs (REFL h)), (LIST_CONV conv (mk_list(t,lty))))
(*   with _ -> failwith "TL_CONV" *)

let rec EL_CONV conv i tm =
  if i = 0 then HD_CONV conv tm
  else
    let h::t = dest_list tm in
    let lty = type_of h in
    let cs = inst [lty,aty] aacons_tm in
      MK_COMB ((AP_TERM cs (REFL h)), (EL_CONV conv (i - 1) (mk_list(t,lty))))


(*

  let conv = (REWRITE_CONV[ARITH_RULE `x + x = &2 * x`])
  let tm = `[&5 + &5; &6 + &6; &7 + &7]`
  HD_CONV conv tm
  TL_CONV conv tm
  HD_CONV(TL_CONV conv) tm
  CONS_CONV conv tm
  EL_CONV conv 0 tm
  EL_CONV conv 1 tm
  EL_CONV conv 2 tm

*)

let NOT_CONS = prove_by_refinement(
  `!l. (~ ?(h:A) t. (l = CONS h t)) ==> (l = [])`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/rqe_list.ml:42:4:NOT_CONS:0", {miz|!(l:(A)list). (~(exists h t. l = CONS h t) ==> l = []) by MESON_TAC [list_CASES];
|miz}))]);;

(* }}} *)

let REMOVE = new_recursive_definition list_RECURSION
  `(REMOVE x [] = []) /\
   (REMOVE x (CONS (h:A) t) =
     let rest = REMOVE x t in
       if x = h then rest else CONS h rest)`;;

let CHOP_LIST = new_recursive_definition num_RECURSION
  `(CHOP_LIST 0 l = [],l) /\
   (CHOP_LIST (SUC n) l =
     let a,b = CHOP_LIST n (TL l) in
      CONS (HD l) a,b)`;;

let REM_NIL = Miz3_inline.prove(
 `REMOVE x [] = []`,
 ("@binding:Rqe/rqe_list.ml:64:4:REM_NIL:0", {miz|parameter x be ?177602;
(REMOVE x [] = []) by MESON_TAC [REMOVE];
|miz}));;

let REM_FALSE = prove_by_refinement(
 `!x l. ~(MEM x (REMOVE x l))`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/rqe_list.ml:68:4:REM_FALSE:0", {miz|!(x:?177621) (l:(?177621)list). (~MEM x (REMOVE x l))
proof
  let x be ?177621;
  ~MEM x (REMOVE x []) [base] by ASM_MESON_TAC [MEM; REM_NIL];
  now [step]
    let h be ?177621;
    let t be (?177621)list;
    assume ~MEM x (REMOVE x t) [hyp];
    thus ~MEM x (REMOVE x (CONS h t))
    proof
      cases;
      suppose x = h [case_hyp];
        ~MEM h (REMOVE h (CONS h t)) [sufficient] by (ASM_REWRITE_TAC [REMOVE; LET_DEF; LET_END_DEF] THEN ASM_MESON_TAC []), hyp, case_hyp;
      qed by ASM_REWRITE_TAC [], hyp, case_hyp, sufficient;
      suppose ~(x = h) [case_hyp2];
      qed by (ASM_REWRITE_TAC [REMOVE; LET_DEF; LET_END_DEF] THEN ASM_MESON_TAC [MEM]), hyp, case_hyp2;
    end;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}))]);;
(* }}} *)

let MEM_REMOVE = prove_by_refinement(
  `!x y z l. MEM x (REMOVE y l) ==> MEM x (REMOVE y (CONS z l))`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/rqe_list.ml:84:4:MEM_REMOVE:0", {miz|forall (x :?177659) y z l.
    MEM (x :?177659) (REMOVE y l)
    ==> MEM (x :?177659) (REMOVE y (CONS z l))
proof
  let x y z be ?177659;
  cases;
  suppose y = z [case_hyp];
  qed by ASM_REWRITE_TAC [REMOVE; LET_DEF; LET_END_DEF], case_hyp;
  suppose ~(y = z) [case_hyp2];
  qed by (ASM_REWRITE_TAC [REMOVE; LET_DEF; LET_END_DEF] THEN ASM_MESON_TAC [MEM]), case_hyp2;
end;
|miz}))]);;
(* }}} *)

let REM_NEQ = prove_by_refinement(
  `!x x1 l. MEM x l /\ ~(x = x1) ==> MEM x (REMOVE x1 l)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/rqe_list.ml:96:4:REM_NEQ:0", {miz|!(x:?177704) (x1:?177704) (l:(?177704)list).
    (MEM:?177704->(?177704)list->bool) (x:?177704) (l:(?177704)list) /\
    ~((x:?177704) = (x1:?177704))
    ==> (MEM:?177704->(?177704)list->bool) (x:?177704)
        ((REMOVE:?177704->(?177704)list->(?177704)list) (x1:?177704)
        (l:(?177704)list)) [1]
proof
  let x be ?177704;
  !(x1:?177704) (l:(?177704)list).
      (MEM:?177704->(?177704)list->bool) (x:?177704) (l:(?177704)list) /\
      ~((x:?177704) = (x1:?177704))
      ==> (MEM:?177704->(?177704)list->bool) (x:?177704)
          ((REMOVE:?177704->(?177704)list->(?177704)list) (x1:?177704)
          (l:(?177704)list)) [2]
  proof
    let x1 be ?177704;
    (MEM:?177704->(?177704)list->bool) (x:?177704) [] /\
    ~((x:?177704) = (x1:?177704))
    ==> (MEM:?177704->(?177704)list->bool) (x:?177704)
        ((REMOVE:?177704->(?177704)list->(?177704)list) (x1:?177704)
        []) [3] by MESON_TAC [MEM];
    !(h:?177704) (t:(?177704)list).
        ((MEM:?177704->(?177704)list->bool) (x:?177704)
         (t:(?177704)list) /\
         ~((x:?177704) = (x1:?177704))
         ==> (MEM:?177704->(?177704)list->bool) (x:?177704)
             ((REMOVE:?177704->(?177704)list->(?177704)list)
              (x1:?177704)
             (t:(?177704)list)))
        ==> (MEM:?177704->(?177704)list->bool) (x:?177704)
            ((CONS:?177704->(?177704)list->(?177704)list) (h:?177704)
            (t:(?177704)list)) /\
            ~((x:?177704) = (x1:?177704))
        ==> (MEM:?177704->(?177704)list->bool) (x:?177704)
            ((REMOVE:?177704->(?177704)list->(?177704)list)
             (x1:?177704)
            ((CONS:?177704->(?177704)list->(?177704)list) (h:?177704)
            (t:(?177704)list))) [4]
    proof
      let h be ?177704;
      let t be (?177704)list;
      assume (MEM:?177704->(?177704)list->bool) (x:?177704)
             (t:(?177704)list) /\
             ~((x:?177704) = (x1:?177704))
             ==> (MEM:?177704->(?177704)list->bool) (x:?177704)
                 ((REMOVE:?177704->(?177704)list->(?177704)list)
                  (x1:?177704)
                 (t:(?177704)list)) [5];
      (x:?177704) = (h:?177704)
      ==> (MEM:?177704->(?177704)list->bool) (x:?177704)
          ((CONS:?177704->(?177704)list->(?177704)list) (h:?177704)
          (t:(?177704)list)) /\
          ~((x:?177704) = (x1:?177704))
      ==> (MEM:?177704->(?177704)list->bool) (x:?177704)
          ((REMOVE:?177704->(?177704)list->(?177704)list) (x1:?177704)
          ((CONS:?177704->(?177704)list->(?177704)list) (h:?177704)
          (t:(?177704)list))) [6]
      proof
        assume (x:?177704) = (h:?177704) [7];
        ~((h:?177704) = (x1:?177704))
        ==> (MEM:?177704->(?177704)list->bool) (h:?177704)
            ((CONS:?177704->(?177704)list->(?177704)list) (h:?177704)
            (t:(?177704)list))
        ==> (MEM:?177704->(?177704)list->bool) (h:?177704)
            ((REMOVE:?177704->(?177704)list->(?177704)list)
             (x1:?177704)
            ((CONS:?177704->(?177704)list->(?177704)list) (h:?177704)
            (t:(?177704)list))) [8]
        proof
          assume ~((h:?177704) = (x1:?177704)) [9];
          assume (MEM:?177704->(?177704)list->bool) (h:?177704)
                 ((CONS:?177704->(?177704)list->(?177704)list)
                 (h:?177704)
                 (t:(?177704)list)) [10];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [REMOVE; LET_DEF; LET_END_DEF; COND_CLAUSES; MEM]),5,10,9;
        (MEM:?177704->(?177704)list->bool) (h:?177704)
        ((CONS:?177704->(?177704)list->(?177704)list) (h:?177704)
        (t:(?177704)list)) /\
        ~((h:?177704) = (x1:?177704))
        ==> (MEM:?177704->(?177704)list->bool) (h:?177704)
            ((REMOVE:?177704->(?177704)list->(?177704)list)
             (x1:?177704)
            ((CONS:?177704->(?177704)list->(?177704)list) (h:?177704)
            (t:(?177704)list))) [11]
          by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),5,8;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM SUBST1_TAC),5,7,11;
      ~((x:?177704) = (h:?177704))
      ==> (MEM:?177704->(?177704)list->bool) (x:?177704)
          ((CONS:?177704->(?177704)list->(?177704)list) (h:?177704)
          (t:(?177704)list)) /\
          ~((x:?177704) = (x1:?177704))
      ==> (MEM:?177704->(?177704)list->bool) (x:?177704)
          ((REMOVE:?177704->(?177704)list->(?177704)list) (x1:?177704)
          ((CONS:?177704->(?177704)list->(?177704)list) (h:?177704)
          (t:(?177704)list))) [12]
      proof
        assume ~((x:?177704) = (h:?177704)) [13];
        ~((x:?177704) = (x1:?177704))
        ==> (MEM:?177704->(?177704)list->bool) (x:?177704)
            ((CONS:?177704->(?177704)list->(?177704)list) (h:?177704)
            (t:(?177704)list))
        ==> (MEM:?177704->(?177704)list->bool) (x:?177704)
            ((REMOVE:?177704->(?177704)list->(?177704)list)
             (x1:?177704)
            ((CONS:?177704->(?177704)list->(?177704)list) (h:?177704)
            (t:(?177704)list))) [14]
        proof
          assume ~((x:?177704) = (x1:?177704)) [15];
          assume (MEM:?177704->(?177704)list->bool) (x:?177704)
                 ((CONS:?177704->(?177704)list->(?177704)list)
                 (h:?177704)
                 (t:(?177704)list)) [16];
          (MEM:?177704->(?177704)list->bool) (x:?177704)
          (t:(?177704)list) [17]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [MEM]),5,13,16,15;
          (MEM:?177704->(?177704)list->bool) (x:?177704)
          (t:(?177704)list)
          ==> (MEM:?177704->(?177704)list->bool) (x:?177704)
              ((REMOVE:?177704->(?177704)list->(?177704)list)
               (x1:?177704)
              ((CONS:?177704->(?177704)list->(?177704)list) (h:?177704)
              (t:(?177704)list))) [18]
          proof
            assume (MEM:?177704->(?177704)list->bool) (x:?177704)
                   (t:(?177704)list) [19];
            (MEM:?177704->(?177704)list->bool) (x:?177704)
            ((REMOVE:?177704->(?177704)list->(?177704)list)
             (x1:?177704)
            (t:(?177704)list)) [20]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),5,13,16,15,19;
            (MEM:?177704->(?177704)list->bool) (x:?177704)
            ((REMOVE:?177704->(?177704)list->(?177704)list)
             (x1:?177704)
            (t:(?177704)list))
            ==> (MEM:?177704->(?177704)list->bool) (x:?177704)
                ((REMOVE:?177704->(?177704)list->(?177704)list)
                 (x1:?177704)
                ((CONS:?177704->(?177704)list->(?177704)list)
                 (h:?177704)
                (t:(?177704)list))) [21]
            proof
              assume (MEM:?177704->(?177704)list->bool) (x:?177704)
                     ((REMOVE:?177704->(?177704)list->(?177704)list)
                     (x1:?177704)
                     (t:(?177704)list)) [22];
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MEM_REMOVE),5,13,16,15,19,22,22;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CLAIM (parse_term "MEM x (REMOVE x1 t)")),5,13,16,15,19,20,21;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CLAIM (parse_term "MEM x t")),5,13,16,15,17,18;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),5,13,14;
    qed
      by MIZ3_HOL_BRANCHES [""] 2 (CASES_ON (parse_term "x = h")),5,6,12;
  qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}))]);;
(* }}} *)


let LAST_SING = prove_by_refinement(
  `!h. LAST [h] = h`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/rqe_list.ml:120:4:LAST_SING:0", {miz|!(h:?177719). (LAST [h] = h) by MESON_TAC [LAST];
|miz}))]);;

(* }}} *)

let LAST_CONS = prove_by_refinement(
  `!h t. ~(t = []) ==> (LAST (CONS h t) = LAST t)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/rqe_list.ml:130:4:LAST_CONS:0", {miz|!(h:?177735) (t:(?177735)list). (~(t = []) ==> LAST (CONS h t) = LAST t) by ASM_MESON_TAC [LAST];
|miz}))]);;
(* }}} *)


let LAST_CONS_CONS = prove_by_refinement(
  `!h1 h2 t. ~(t = []) ==> (LAST (CONS h1 (CONS h2 t)) = LAST (CONS h1 t))`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/rqe_list.ml:139:4:LAST_CONS_CONS:0", {miz|!(h1:?177780) (h2:?177780) (t:(?177780)list). (~(t = []) ==> LAST (CONS h1 (CONS h2 t)) = LAST (CONS h1 t)) by (REWRITE_TAC [LAST; NOT_CONS_NIL] THEN MESON_TAC [LAST; NOT_CONS_NIL; COND_CLAUSES]);
|miz}))]);;
(* }}} *)

let HD_APPEND = prove_by_refinement(
  `!h t l. HD (APPEND (CONS h t) l) = h`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/rqe_list.ml:148:4:HD_APPEND:0", {miz|forall (h :?177804) t l.
    HD (APPEND (CONS (h :?177804) t) l) = (h :?177804) by ASM_MESON_TAC [HD; APPEND];
|miz}))]);;
(* }}} *)

let LENGTH_0 = prove_by_refinement(
  `!l. (LENGTH l = 0) <=> (l = [])`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/rqe_list.ml:156:4:LENGTH_0:0", {miz|!(l:(?177827)list). (LENGTH l = 0 <=> l = [])
proof
  LENGTH ([] :(?177827)list) = 0 <=>
  ([] :(?177827)list) = ([] :(?177827)list) [base] by REWRITE_TAC [LENGTH];
  now [step]
    let h be ?177827;
    let t be (?177827)list;
    assume (LENGTH t = 0 <=> t = []) [hyp];
    thus (LENGTH (CONS h t) = 0 <=> CONS h t = []) by ASM_MESON_TAC [LENGTH; NOT_CONS_NIL; ARITH_RULE (parse_term "~(0 = SUC n)")], hyp;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}))]);;
(* }}} *)

let LENGTH_1 = prove_by_refinement(
  `!l. (LENGTH l = 1) <=> ?x. l = [x]`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/rqe_list.ml:166:4:LENGTH_1:0", {miz|!(l:(?177871)list).
    ((LENGTH:(?177871)list->num) (l:(?177871)list) = 1) =
    (?(x:?177871). (l:(?177871)list) = [(x:?177871)]) [1]
proof
  (LENGTH:(?177871)list->num) [] = 1
  ==> (?(x:?177871). [] = [(x:?177871)]) [2]
    by MESON_TAC [LENGTH; ARITH_RULE (parse_term "~(1 = 0)")];
  (?(x:?177871). [] = [(x:?177871)])
  ==> (LENGTH:(?177871)list->num) [] = 1 [3]
    from MESON_TAC [NOT_CONS_NIL];
  ((LENGTH:(?177871)list->num) [] = 1) =
  (?(x:?177871). [] = [(x:?177871)]) [4]
    by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,3;
  !(h:?177871) (t:(?177871)list).
      ((LENGTH:(?177871)list->num) (t:(?177871)list) = 1) =
      (?(x:?177871). (t:(?177871)list) = [(x:?177871)])
      ==> ((LENGTH:(?177871)list->num)
           ((CONS:?177871->(?177871)list->(?177871)list) (h:?177871)
           (t:(?177871)list)) =
           1) =
          (?(x:?177871).
               (CONS:?177871->(?177871)list->(?177871)list) (h:?177871)
               (t:(?177871)list) =
               [(x:?177871)]) [5]
  proof
    let h be ?177871;
    let t be (?177871)list;
    assume ((LENGTH:(?177871)list->num) (t:(?177871)list) = 1) =
           (?(x:?177871). (t:(?177871)list) = [(x:?177871)]) [6];
    (SUC:num->num) ((LENGTH:(?177871)list->num) (t:(?177871)list)) = 1
    ==> (?(x:?177871).
             (CONS:?177871->(?177871)list->(?177871)list) (h:?177871)
             (t:(?177871)list) =
             [(x:?177871)]) [7]
    proof
      assume (SUC:num->num)
             ((LENGTH:(?177871)list->num) (t:(?177871)list)) =
             1 [8];
      (SUC:num->num) ((LENGTH:(?177871)list->num) (t:(?177871)list)) =
      1
      ==> (LENGTH:(?177871)list->num) (t:(?177871)list) = 0 [9]
        by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),6;
      (LENGTH:(?177871)list->num) (t:(?177871)list) = 0 [10]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM MP_TAC),6,8,9;
      (LENGTH:(?177871)list->num) (t:(?177871)list) = 0
      ==> (?(x:?177871).
               (CONS:?177871->(?177871)list->(?177871)list) (h:?177871)
               (t:(?177871)list) =
               [(x:?177871)]) [11]
      proof
        assume (LENGTH:(?177871)list->num) (t:(?177871)list) = 0 [12];
        (t:(?177871)list) = [] [13]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [LENGTH_0]),6,8,12;
        (t:(?177871)list) = []
        ==> (?(x:?177871).
                 (CONS:?177871->(?177871)list->(?177871)list)
                 (h:?177871)
                 (t:(?177871)list) =
                 [(x:?177871)]) [14]
        proof
          assume (t:(?177871)list) = [] [15];
          ?(x:?177871). [(h:?177871)] = [(x:?177871)] [16]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),6,8,12,15;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,8,12,15,16;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CLAIM (parse_term "t = []")),6,8,12,13,14;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CLAIM (parse_term "LENGTH t = 0")),6,8,10,11;
    (LENGTH:(?177871)list->num)
    ((CONS:?177871->(?177871)list->(?177871)list) (h:?177871)
    (t:(?177871)list)) =
    1
    ==> (?(x:?177871).
             (CONS:?177871->(?177871)list->(?177871)list) (h:?177871)
             (t:(?177871)list) =
             [(x:?177871)]) [17]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LENGTH; ARITH_RULE (parse_term "~(0 = 1)")]),6,7;
    !(x:?177871).
        (CONS:?177871->(?177871)list->(?177871)list) (h:?177871)
        (t:(?177871)list) =
        [(x:?177871)]
        ==> (LENGTH:(?177871)list->num)
            ((CONS:?177871->(?177871)list->(?177871)list) (h:?177871)
            (t:(?177871)list)) =
            1 [18]
    proof
      let x be ?177871;
      assume (CONS:?177871->(?177871)list->(?177871)list) (h:?177871)
             (t:(?177871)list) =
             [(x:?177871)] [19];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [LENGTH; ONE]),6,19;
    (?(x:?177871).
         (CONS:?177871->(?177871)list->(?177871)list) (h:?177871)
         (t:(?177871)list) =
         [(x:?177871)])
    ==> (LENGTH:(?177871)list->num)
        ((CONS:?177871->(?177871)list->(?177871)list) (h:?177871)
        (t:(?177871)list)) =
        1 [20] by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),6,18;
  qed by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),6,17,20;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),4,5;
|miz}))]);;
(* }}} *)

let LIST_TRI = prove_by_refinement(
  `!p. (p = []) \/ (?x. p = [x:A]) \/ (?x y t. p = CONS x (CONS y t))`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/rqe_list.ml:191:4:LIST_TRI:0", {miz|!(p:(A)list).
    (p:(A)list) = [] \/
    (?(x:A). (p:(A)list) = [(x:A)]) \/
    (?(x:A) (y:A) (t:(A)list).
         (p:(A)list) =
         (CONS:A->(A)list->(A)list) (x:A)
         ((CONS:A->(A)list->(A)list) (y:A) (t:(A)list))) [1]
proof
  let p be (A)list;
  (p:(A)list) = []
  ==> (p:(A)list) = [] \/
      (?(x:A). (p:(A)list) = [(x:A)]) \/
      (?(x:A) (y:A) (t:(A)list).
           (p:(A)list) =
           (CONS:A->(A)list->(A)list) (x:A)
           ((CONS:A->(A)list->(A)list) (y:A) (t:(A)list))) [2]
  proof
    assume (p:(A)list) = [] [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),3;
  (?(h:A) (t:(A)list).
       (p:(A)list) = (CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
  ==> (p:(A)list) = [] \/
      (?(x:A). (p:(A)list) = [(x:A)]) \/
      (?(x:A) (y:A) (t:(A)list).
           (p:(A)list) =
           (CONS:A->(A)list->(A)list) (x:A)
           ((CONS:A->(A)list->(A)list) (y:A) (t:(A)list))) [4]
  proof
    assume ?(h:A) (t:(A)list).
               (p:(A)list) =
               (CONS:A->(A)list->(A)list) (h:A) (t:(A)list) [5];
    !(h:A) (t:(A)list).
        (p:(A)list) = (CONS:A->(A)list->(A)list) (h:A) (t:(A)list)
        ==> (p:(A)list) = [] \/
            (?(x:A). (p:(A)list) = [(x:A)]) \/
            (?(x:A) (y:A) (t:(A)list).
                 (p:(A)list) =
                 (CONS:A->(A)list->(A)list) (x:A)
                 ((CONS:A->(A)list->(A)list) (y:A) (t:(A)list))) [6]
    proof
      let h be A;
      let t be (A)list;
      assume (p:(A)list) = (CONS:A->(A)list->(A)list) (h:A) (t:(A)list) [7];
      (t:(A)list) = []
      ==> (p:(A)list) = [] \/
          (?(x:A). (p:(A)list) = [(x:A)]) \/
          (?(x:A) (y:A) (t:(A)list).
               (p:(A)list) =
               (CONS:A->(A)list->(A)list) (x:A)
               ((CONS:A->(A)list->(A)list) (y:A) (t:(A)list))) [8]
      proof
        assume (t:(A)list) = [] [9];
      qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),7,9;
      (?(h:A) (t':(A)list).
           (t:(A)list) = (CONS:A->(A)list->(A)list) (h:A) (t':(A)list))
      ==> (p:(A)list) = [] \/
          (?(x:A). (p:(A)list) = [(x:A)]) \/
          (?(x:A) (y:A) (t:(A)list).
               (p:(A)list) =
               (CONS:A->(A)list->(A)list) (x:A)
               ((CONS:A->(A)list->(A)list) (y:A) (t:(A)list))) [10]
      proof
        assume ?(h:A) (t':(A)list).
                   (t:(A)list) =
                   (CONS:A->(A)list->(A)list) (h:A) (t':(A)list) [11];
      qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),7,11;
    qed
      by MIZ3_HOL_BRANCHES [""] 2 (DISJ_CASES_TAC (ISPEC (parse_term "t:A list") list_CASES)),7,8,10;
    (?(h:A) (t:(A)list).
         (p:(A)list) = (CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
    ==> (p:(A)list) = [] \/
        (?(x:A). (p:(A)list) = [(x:A)]) \/
        (?(x:A) (y:A) (t:(A)list).
             (p:(A)list) =
             (CONS:A->(A)list->(A)list) (x:A)
             ((CONS:A->(A)list->(A)list) (y:A) (t:(A)list))) [12]
      by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),5,12;
qed
  by MIZ3_HOL_BRANCHES [] 2 (DISJ_CASES_TAC (ISPEC (parse_term "p:A list") list_CASES)),2,4;
|miz}))]);;
(* }}} *)

let LENGTH_PAIR = prove_by_refinement(
  `!p. (LENGTH p = 2) <=> ?h t. p = [h:A; t]`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/rqe_list.ml:205:4:LENGTH_PAIR:0", {miz|!(p:(A)list).
    ((LENGTH:(A)list->num) (p:(A)list) = 2) =
    (?(h:A) (t:A). (p:(A)list) = [(h:A); (t:A)]) [1]
proof
  let p be (A)list;
  (LENGTH:(A)list->num) (p:(A)list) = 2
  ==> (?(h:A) (t:A). (p:(A)list) = [(h:A); (t:A)]) [2]
  proof
    assume (LENGTH:(A)list->num) (p:(A)list) = 2 [3];
    (p:(A)list) = [] ==> (?(h:A) (t:A). (p:(A)list) = [(h:A); (t:A)]) [4]
    proof
      assume (p:(A)list) = [] [5];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [LENGTH_0; ARITH_RULE (parse_term "~(2 = 0)")]),3,5;
    !(h:A) (t:(A)list).
        (p:(A)list) = (CONS:A->(A)list->(A)list) (h:A) (t:(A)list)
        ==> (?(h:A) (t:A). (p:(A)list) = [(h:A); (t:A)]) [6]
    proof
      let h be A;
      let t be (A)list;
      assume (p:(A)list) = (CONS:A->(A)list->(A)list) (h:A) (t:(A)list) [7];
      (t:(A)list) = [] ==> (?(h:A) (t:A). (p:(A)list) = [(h:A); (t:A)]) [8]
      proof
        assume (t:(A)list) = [] [9];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [LENGTH_1; ARITH_RULE (parse_term "~(1 = 2)")]),3,7,9;
      !(h':A) (t':(A)list).
          (t:(A)list) = (CONS:A->(A)list->(A)list) (h':A) (t':(A)list)
          ==> (?(h:A) (t:A). (p:(A)list) = [(h:A); (t:A)]) [10]
      proof
        let h' be A;
        let t' be (A)list;
        assume (t:(A)list) =
               (CONS:A->(A)list->(A)list) (h':A) (t':(A)list) [11];
        (t':(A)list) = []
        ==> (?(h:A) (t:A). (p:(A)list) = [(h:A); (t:A)]) [12]
        proof
          assume (t':(A)list) = [] [13];
          (p:(A)list) = [(h:A); (h':A)] [14]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),3,7,11,13;
          ?(t:A). (p:(A)list) = [(h:A); (t:A)] [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "h':A")),3,7,11,13,14;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "h:A")),3,7,11,13,15;
        !(h'':A) (t'':(A)list).
            (t':(A)list) =
            (CONS:A->(A)list->(A)list) (h'':A) (t'':(A)list)
            ==> (?(h:A) (t:A). (p:(A)list) = [(h:A); (t:A)]) [16]
        proof
          let h'' be A;
          let t'' be (A)list;
          assume (t':(A)list) =
                 (CONS:A->(A)list->(A)list) (h'':A) (t'':(A)list) [17];
          (p:(A)list) =
          (CONS:A->(A)list->(A)list) (h:A)
          ((CONS:A->(A)list->(A)list) (h':A)
          ((CONS:A->(A)list->(A)list) (h'':A) (t'':(A)list))) [18]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),3,7,11,17;
          (p:(A)list) =
          (CONS:A->(A)list->(A)list) (h:A)
          ((CONS:A->(A)list->(A)list) (h':A)
          ((CONS:A->(A)list->(A)list) (h'':A) (t'':(A)list)))
          ==> (?(h:A) (t:A). (p:(A)list) = [(h:A); (t:A)]) [19]
          proof
            assume (p:(A)list) =
                   (CONS:A->(A)list->(A)list) (h:A)
                   ((CONS:A->(A)list->(A)list) (h':A)
                   ((CONS:A->(A)list->(A)list) (h'':A) (t'':(A)list))) [20];
            2 <
            (SUC:num->num)
            ((SUC:num->num)
            ((SUC:num->num) ((LENGTH:(A)list->num) (t'':(A)list)))) [21]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ARITH_TAC),3,7,11,17;
            2 <
            (LENGTH:(A)list->num)
            ((CONS:A->(A)list->(A)list) (h:A)
            ((CONS:A->(A)list->(A)list) (h':A)
            ((CONS:A->(A)list->(A)list) (h'':A) (t'':(A)list)))) [22]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [LENGTH]),3,7,11,17,21;
            2 < (LENGTH:(A)list->num) (p:(A)list) [23]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (POP_ASSUM SUBST1_TAC),3,7,11,17,20,22;
            2 < (LENGTH:(A)list->num) (p:(A)list)
            ==> (?(h:A) (t:A). (p:(A)list) = [(h:A); (t:A)]) [24]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [LT_REFL]),3,7,11,17,20;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CLAIM (parse_term "2 < LENGTH p")),3,7,11,17,20,23,24;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CLAIM (parse_term "p = CONS h (CONS h' (CONS h'' t''))")),3,7,11,17,18,19;
        (t':(A)list) = [] \/
        (?(h:A) (t:(A)list).
             (t':(A)list) =
             (CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
        ==> (?(h:A) (t:A). (p:(A)list) = [(h:A); (t:A)]) [25]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (STRIP_TAC),3,7,11,12,16;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (ISPEC (parse_term "t':A list") list_CASES)),3,7,11,25;
      (t:(A)list) = [] \/
      (?(h:A) (t':(A)list).
           (t:(A)list) = (CONS:A->(A)list->(A)list) (h:A) (t':(A)list))
      ==> (?(h:A) (t:A). (p:(A)list) = [(h:A); (t:A)]) [26]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (STRIP_TAC),3,7,8,10;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC (ISPEC (parse_term "t:A list") list_CASES)),3,7,26;
    (p:(A)list) = [] \/
    (?(h:A) (t:(A)list).
         (p:(A)list) = (CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
    ==> (?(h:A) (t:A). (p:(A)list) = [(h:A); (t:A)]) [27]
      by MIZ3_HOL_BRANCHES [""] 2 (STRIP_TAC),3,4,6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (ISPEC (parse_term "p:A list") list_CASES)),3,27;
  !(h:A) (t:A).
      (p:(A)list) = [(h:A); (t:A)]
      ==> (LENGTH:(A)list->num) (p:(A)list) = 2 [28]
  proof
    let h t be A;
    assume (p:(A)list) = [(h:A); (t:A)] [29];
    (SUC:num->num) ((SUC:num->num) 0) = 2 [30]
      by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),29;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [LENGTH]),29,30;
  (?(h:A) (t:A). (p:(A)list) = [(h:A); (t:A)])
  ==> (LENGTH:(A)list->num) (p:(A)list) = 2 [31]
    by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),28;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,31;
|miz}))]);;
(* }}} *)

let LENGTH_SING = prove_by_refinement(
  `!p. (LENGTH p = 1) <=> ?h. p = [h:A]`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/rqe_list.ml:236:4:LENGTH_SING:0", {miz|!(p:(A)list).
    ((LENGTH:(A)list->num) (p:(A)list) = 1) =
    (?(h:A). (p:(A)list) = [(h:A)]) [1]
proof
  let p be (A)list;
  (LENGTH:(A)list->num) (p:(A)list) = 1
  ==> (?(h:A). (p:(A)list) = [(h:A)]) [2]
  proof
    assume (LENGTH:(A)list->num) (p:(A)list) = 1 [3];
    (p:(A)list) = [] ==> (?(h:A). (p:(A)list) = [(h:A)]) [4]
    proof
      assume (p:(A)list) = [] [5];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [LENGTH_0; ARITH_RULE (parse_term "~(1 = 0)")]),3,5;
    !(h:A) (t:(A)list).
        (p:(A)list) = (CONS:A->(A)list->(A)list) (h:A) (t:(A)list)
        ==> (?(h:A). (p:(A)list) = [(h:A)]) [6]
    proof
      let h be A;
      let t be (A)list;
      assume (p:(A)list) = (CONS:A->(A)list->(A)list) (h:A) (t:(A)list) [7];
      (t:(A)list) = [] ==> (?(h:A). (p:(A)list) = [(h:A)]) [8]
      proof
        assume (t:(A)list) = [] [9];
        (p:(A)list) = [(h:A)] [10]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),3,7,9;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "h:A")),3,7,9,10;
      !(h':A) (t':(A)list).
          (t:(A)list) = (CONS:A->(A)list->(A)list) (h':A) (t':(A)list)
          ==> (?(h:A). (p:(A)list) = [(h:A)]) [11]
      proof
        let h' be A;
        let t' be (A)list;
        assume (t:(A)list) = (CONS:A->(A)list->(A)list) (h':A) (t':(A)list) [12];
        (p:(A)list) =
        (CONS:A->(A)list->(A)list) (h:A)
        ((CONS:A->(A)list->(A)list) (h':A) (t':(A)list)) [13]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),3,7,12;
        (p:(A)list) =
        (CONS:A->(A)list->(A)list) (h:A)
        ((CONS:A->(A)list->(A)list) (h':A) (t':(A)list))
        ==> (?(h:A). (p:(A)list) = [(h:A)]) [14]
        proof
          assume (p:(A)list) =
                 (CONS:A->(A)list->(A)list) (h:A)
                 ((CONS:A->(A)list->(A)list) (h':A) (t':(A)list)) [15];
          1 <
          (SUC:num->num)
          ((SUC:num->num) ((LENGTH:(A)list->num) (t':(A)list))) [16]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),3,7,12;
          1 <
          (LENGTH:(A)list->num)
          ((CONS:A->(A)list->(A)list) (h:A)
          ((CONS:A->(A)list->(A)list) (h':A) (t':(A)list))) [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [LENGTH]),3,7,12,16;
          1 < (LENGTH:(A)list->num) (p:(A)list) [18]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM SUBST1_TAC),3,7,12,15,17;
          1 < 1
          ==> (?(h'':A).
                   (CONS:A->(A)list->(A)list) (h:A)
                   ((CONS:A->(A)list->(A)list) (h':A) (t':(A)list)) =
                   [(h'':A)]) [19]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ARITH_TAC),3,7,12,15;
          1 < (LENGTH:(A)list->num) (p:(A)list)
          ==> (?(h:A). (p:(A)list) = [(h:A)]) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,7,12,15,19;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CLAIM (parse_term "1 < LENGTH p")),3,7,12,15,18,20;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CLAIM (parse_term "p = CONS h (CONS h' t')")),3,7,12,13,14;
      (t:(A)list) = [] \/
      (?(h:A) (t':(A)list).
           (t:(A)list) = (CONS:A->(A)list->(A)list) (h:A) (t':(A)list))
      ==> (?(h:A). (p:(A)list) = [(h:A)]) [21]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (STRIP_TAC),3,7,8,11;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC (ISPEC (parse_term "t:A list") list_CASES)),3,7,21;
    (p:(A)list) = [] \/
    (?(h:A) (t:(A)list).
         (p:(A)list) = (CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
    ==> (?(h:A). (p:(A)list) = [(h:A)]) [22]
      by MIZ3_HOL_BRANCHES [""] 2 (STRIP_TAC),3,4,6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (ISPEC (parse_term "p:A list") list_CASES)),3,22;
  !(h:A).
      (p:(A)list) = [(h:A)] ==> (LENGTH:(A)list->num) (p:(A)list) = 1 [23]
  proof
    let h be A;
    assume (p:(A)list) = [(h:A)] [24];
    (SUC:num->num) 0 = 1 [25] by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),24;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [LENGTH]),24,25;
  (?(h:A). (p:(A)list) = [(h:A)])
  ==> (LENGTH:(A)list->num) (p:(A)list) = 1 [26]
    by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),23;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,26;
|miz}))]);;
(* }}} *)

let TL_NIL = prove_by_refinement(
  `!l. ~(l = []) ==> ((TL l = []) <=> ?x. l = [x])`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/rqe_list.ml:264:4:TL_NIL:0", {miz|!(l:(?178075)list). (~(l = []) ==> (TL l = [] <=> (exists x. l = [x])))
proof
  let l be (?178075)list;
  assume ~(l = []) [hyp];
  TL l = [] ==> (exists x. l = [x]) [forward]
  proof
    exists h t. l = CONS h t [first] by ASM_MESON_TAC [list_CASES], hyp;
    (exists h t. l = CONS h t) ==> TL l = [] ==> (exists x. l = [x]) [second]
    proof
      assume exists h t. l = CONS h t [given];
      consider h t such that l = CONS h t [given_fact] by MESON_TAC, given;
    qed by (ASM_REWRITE_TAC [TL] THEN ASM_MESON_TAC (!LIST_REWRITES)), hyp, given_fact;
  qed by CLAIM (parse_term "?h t. l = CONS h t"), hyp, first, second;
  ((exists x. l = [x]) ==> TL l = []) [backward] by ASM_MESON_TAC (!LIST_REWRITES), hyp;
qed by EQ_TAC, forward, backward;
|miz}))]);;
(* }}} *)

let LAST_TL = prove_by_refinement(
  `!l. ~(l = []) /\  ~(TL l = []) ==> (LAST (TL l) = LAST l)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/rqe_list.ml:278:4:LAST_TL:0", {miz|!(l:(?178096)list). (~(l = []) /\ ~(TL l = []) ==> LAST (TL l) = LAST l)
proof
  set P = (\l:(?178096)list. ~(l = []) /\ ~(TL l = []) ==> LAST (TL l) = LAST l);
  (P []) [empty] by SIMP_TAC;
  now [step]
    let h be ?178096;
    let t be (?178096)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, LAST, TL, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
|miz}))]);;
(* }}} *)

let LENGTH_TL = prove_by_refinement(
  `!l. ~(l = []) /\  ~(TL l = []) ==> (LENGTH (TL l) = PRE(LENGTH l))`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/rqe_list.ml:289:4:LENGTH_TL:0", {miz|!(l:(?178126)list). (~(l = []) /\ ~(TL l = []) ==> LENGTH (TL l) = PRE (LENGTH l))
proof
  ~(([] :(?178126)list) = ([] :(?178126)list)) /\
  ~(TL ([] :(?178126)list) = ([] :(?178126)list))
  ==> LENGTH (TL ([] :(?178126)list)) = PRE (LENGTH ([] :(?178126)list)) [base] by REWRITE_TAC [];
  now [step]
    let h be ?178126;
    let t be (?178126)list;
    assume ~(t = []) /\ ~(TL t = []) ==> LENGTH (TL t) = PRE (LENGTH t) [hyp];
    thus ~(CONS h t = []) /\ ~(TL (CONS h t) = [])
    ==> LENGTH (TL (CONS h t)) = PRE (LENGTH (CONS h t))
    proof
      assume ~(CONS h t = []) /\ ~(TL (CONS h t) = []) [hyp2];
      ~(CONS h t = []) [part] by MESON_TAC, hyp2;
      ~(TL (CONS h t) = []) [part2] by MESON_TAC, hyp2;
    qed by (LIST_SIMP_TAC THEN NUM_SIMP_TAC), hyp, part, part2;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}))]);;
(* }}} *)

let LENGTH_NZ = prove_by_refinement(
 `!p. 0 < LENGTH p <=> ~(p = [])`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/rqe_list.ml:301:4:LENGTH_NZ:0", {miz|!(p:(?178153)list). (0 < LENGTH p <=> ~(p = []))
proof
  let p be (?178153)list;
  0 < LENGTH p ==> ~(p = []) [forward] by ASM_MESON_TAC [LENGTH; NOT_CONS_NIL; LT_REFL];
  ~(p = []) ==> 0 < LENGTH p [backward]
  proof
    (exists h t. p = CONS h t) ==> 0 < LENGTH p [sufficient]
    proof
      assume exists h t. p = CONS h t [given];
      consider h t such that p = CONS h t [given_fact] by MESON_TAC, given;
      0 < LENGTH (CONS h t) [sufficient2] by (REWRITE_TAC [LENGTH] THEN ARITH_TAC), given_fact;
    qed by ASM_REWRITE_TAC [], given_fact, sufficient2;
  qed by REWRITE_TAC [LENGTH; NOT_CONS_NIL; LT_REFL; NOT_NIL], sufficient;
qed by EQ_TAC, forward, backward;
|miz}))]);;
(* }}} *)

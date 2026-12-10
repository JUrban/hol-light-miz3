(* ---------------------------------------------------------------------- *)
(*  Util                                                                  *)
(* ---------------------------------------------------------------------- *)

(* ---------------------------------------------------------------------- *)
(*  Real Ordered Lists                                                    *)
(* ---------------------------------------------------------------------- *)

let real_ordered_list = new_recursive_definition list_RECURSION
  `(real_ordered_list [] <=> T) /\
   (real_ordered_list (CONS h t) <=>
      real_ordered_list t /\
      ((t = []) \/ (h < HD t)))`;;

let ROL_EMPTY = (Miz3_inline.theorem "@binding:Rqe/rol.ml:15:4:ROL_EMPTY:0" {miz|(real_ordered_list:(real)list->bool) [] [1] by ACCEPT_TAC (EQT_ELIM (CONJUNCT1 real_ordered_list));
|miz});;

let ROL_SING = prove_by_refinement(
  `!x. real_ordered_list [x]`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/rol.ml:17:4:ROL_SING:0", {miz|(forall x. real_ordered_list [x]) by REWRITE_TAC [real_ordered_list];
|miz}))]);;
(* }}} *)

let ROL_TAIL = Miz3_inline.prove(
  `!l. ~(l = []) /\ real_ordered_list l ==> real_ordered_list (TL l)`,
(* {{{ Proof *)
  ("@binding:Rqe/rol.ml:25:4:ROL_TAIL:0", {miz|forall l. ~(l = []) /\ real_ordered_list l ==> real_ordered_list (TL l)
proof
  ~(([] :(real)list) = ([] :(real)list)) /\
  real_ordered_list ([] :(real)list)
  ==> real_ordered_list (TL ([] :(real)list)) [base] by MESON_TAC [real_ordered_list; TL];
  now [step]
    let h be real;
    let t be (real)list;
    assume ~(t = []) /\ real_ordered_list t ==> real_ordered_list (TL t) [hyp];
    thus ~(CONS h t = []) /\ real_ordered_list (CONS h t)
    ==> real_ordered_list (TL (CONS h t)) by MESON_TAC [real_ordered_list; TL], hyp;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz});
);;
(* }}} *)

let EL_CONS = prove_by_refinement(
  `!l h n. EL n t = EL (SUC n) (CONS h t)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/rol.ml:33:4:EL_CONS:0", {miz|parameter t be (?185576)list;
!(l:?185556) (h:?185576) (n:num). (EL n t = EL (SUC n) (CONS h t)) by MESON_TAC [TL; EL];
|miz}))]);;
(* }}} *)

let NOT_ROL = prove_by_refinement(
  `!l. ~(real_ordered_list l) ==> ?n. EL n l >= EL (SUC n) l`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/rol.ml:41:4:NOT_ROL:0", {miz|!(l:(real)list).
    ~(real_ordered_list:(real)list->bool) (l:(real)list)
    ==> (?(n:num).
             (real_ge:real->real->bool)
             ((EL:num->(real)list->real) (n:num) (l:(real)list))
             ((EL:num->(real)list->real) ((SUC:num->num) (n:num))
             (l:(real)list))) [1]
proof
  ~(real_ordered_list:(real)list->bool) []
  ==> (?(n:num).
           (real_ge:real->real->bool)
           ((EL:num->(real)list->real) (n:num) [])
           ((EL:num->(real)list->real) ((SUC:num->num) (n:num)) [])) [2]
    by REWRITE_TAC [real_ordered_list];
  !(h:real) (t:(real)list).
      (~(real_ordered_list:(real)list->bool) (t:(real)list)
       ==> (?(n:num).
                (real_ge:real->real->bool)
                ((EL:num->(real)list->real) (n:num) (t:(real)list))
                ((EL:num->(real)list->real) ((SUC:num->num) (n:num))
                (t:(real)list))))
      ==> ~(real_ordered_list:(real)list->bool)
           ((CONS:real->(real)list->(real)list) (h:real)
           (t:(real)list))
      ==> (?(n:num).
               (real_ge:real->real->bool)
               ((EL:num->(real)list->real) (n:num)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list)))
               ((EL:num->(real)list->real) ((SUC:num->num) (n:num))
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list)))) [3]
  proof
    let h be real;
    let t be (real)list;
    assume ~(real_ordered_list:(real)list->bool) (t:(real)list)
           ==> (?(n:num).
                    (real_ge:real->real->bool)
                    ((EL:num->(real)list->real) (n:num) (t:(real)list))
                    ((EL:num->(real)list->real)
                     ((SUC:num->num) (n:num))
                    (t:(real)list))) [4];
    ~(real_ordered_list:(real)list->bool) (t:(real)list)
    ==> (?(n:num).
             (real_ge:real->real->bool)
             ((EL:num->(real)list->real) (n:num)
             ((CONS:real->(real)list->(real)list) (h:real)
             (t:(real)list)))
             ((EL:num->(real)list->real) ((SUC:num->num) (n:num))
             ((CONS:real->(real)list->(real)list) (h:real)
             (t:(real)list)))) [5]
    proof
      assume ~(real_ordered_list:(real)list->bool) (t:(real)list) [6];
      !(n:num).
          (real_ge:real->real->bool)
          ((EL:num->(real)list->real) (n:num) (t:(real)list))
          ((EL:num->(real)list->real) ((SUC:num->num) (n:num))
          (t:(real)list))
          ==> (?(n:num).
                   (real_ge:real->real->bool)
                   ((EL:num->(real)list->real) (n:num)
                   ((CONS:real->(real)list->(real)list) (h:real)
                   (t:(real)list)))
                   ((EL:num->(real)list->real) ((SUC:num->num) (n:num))
                   ((CONS:real->(real)list->(real)list) (h:real)
                   (t:(real)list)))) [7]
      proof
        let n be num;
        assume (real_ge:real->real->bool)
               ((EL:num->(real)list->real) (n:num) (t:(real)list))
               ((EL:num->(real)list->real) ((SUC:num->num) (n:num))
               (t:(real)list)) [8];
        (real_ge:real->real->bool)
        ((EL:num->(real)list->real) ((SUC:num->num) (n:num))
        ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)))
        ((EL:num->(real)list->real)
         ((SUC:num->num) ((SUC:num->num) (n:num)))
        ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))) [9]
          by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [EL_CONS]),8;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "SUC n")),8,9;
      (?(n:num).
           (real_ge:real->real->bool)
           ((EL:num->(real)list->real) (n:num) (t:(real)list))
           ((EL:num->(real)list->real) ((SUC:num->num) (n:num))
           (t:(real)list)))
      ==> (?(n:num).
               (real_ge:real->real->bool)
               ((EL:num->(real)list->real) (n:num)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list)))
               ((EL:num->(real)list->real) ((SUC:num->num) (n:num))
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list)))) [10]
        by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),7;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM (fun x -> POP_ASSUM (fun y -> MP_TAC (MATCH_MP y x)))),4,6,10;
    ~(real_lt:real->real->bool) (h:real)
     ((HD:(real)list->real) (t:(real)list))
    ==> ~((t:(real)list) = [])
    ==> (?(n:num).
             (real_ge:real->real->bool)
             ((EL:num->(real)list->real) (n:num)
             ((CONS:real->(real)list->(real)list) (h:real)
             (t:(real)list)))
             ((EL:num->(real)list->real) ((SUC:num->num) (n:num))
             ((CONS:real->(real)list->(real)list) (h:real)
             (t:(real)list)))) [11]
    proof
      assume ~(real_lt:real->real->bool) (h:real)
              ((HD:(real)list->real) (t:(real)list)) [12];
      assume ~((t:(real)list) = []) [13];
      ~(real_lt:real->real->bool) (h:real)
       ((HD:(real)list->real) (t:(real)list))
      ==> (real_le:real->real->bool)
          ((HD:(real)list->real) (t:(real)list))
          (h:real) [14]
        by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),4,13;
      (real_le:real->real->bool) ((HD:(real)list->real) (t:(real)list))
      (h:real) [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (POP_ASSUM MP_TAC),4,13,12,14;
      (real_ge:real->real->bool)
      ((EL:num->(real)list->real) 0
      ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)))
      ((EL:num->(real)list->real) ((SUC:num->num) 0)
      ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))) [16]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [EL; HD; TL; real_ge]),4,13,12,15;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "0")),4,13,12,16;
    ~(real_ordered_list:(real)list->bool) (t:(real)list) \/
    ~((t:(real)list) = []) /\
    ~(real_lt:real->real->bool) (h:real)
     ((HD:(real)list->real) (t:(real)list))
    ==> (?(n:num).
             (real_ge:real->real->bool)
             ((EL:num->(real)list->real) (n:num)
             ((CONS:real->(real)list->(real)list) (h:real)
             (t:(real)list)))
             ((EL:num->(real)list->real) ((SUC:num->num) (n:num))
             ((CONS:real->(real)list->(real)list) (h:real)
             (t:(real)list)))) [17]
      by MIZ3_HOL_BRANCHES [""] 2 (STRIP_TAC),4,5,11;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [real_ordered_list; DE_MORGAN_THM]),4,17;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}))]);;

(* }}} *)

let ROL_CONS = prove_by_refinement(
  `!h t. real_ordered_list (CONS h t) ==> real_ordered_list t`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/rol.ml:61:4:ROL_CONS:0", {miz|forall h t. real_ordered_list (CONS h t) ==> real_ordered_list t by (REWRITE_TAC [real_ordered_list] THEN REPEAT STRIP_TAC);
|miz}))]);;
(* }}} *)

let ROL_CONS_CONS = prove_by_refinement(
  `!h t. real_ordered_list (CONS h1 (CONS h2 t)) <=>
     real_ordered_list (CONS h2 t) /\ h1 < h2`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/rol.ml:70:4:ROL_CONS_CONS:0", {miz|parameter h1 h2 be real;
!(h:?185624) (t:(real)list).
    (real_ordered_list:(real)list->bool)
    ((CONS:real->(real)list->(real)list) (h1:real)
    ((CONS:real->(real)list->(real)list) (h2:real) (t:(real)list))) =
    ((real_ordered_list:(real)list->bool)
     ((CONS:real->(real)list->(real)list) (h2:real) (t:(real)list)) /\
     (real_lt:real->real->bool) (h1:real) (h2:real)) [1]
proof
  !(t:(real)list).
      (real_ordered_list:(real)list->bool)
      ((CONS:real->(real)list->(real)list) (h1:real)
      ((CONS:real->(real)list->(real)list) (h2:real) (t:(real)list))) =
      ((real_ordered_list:(real)list->bool)
       ((CONS:real->(real)list->(real)list) (h2:real) (t:(real)list)) /\
       (real_lt:real->real->bool) (h1:real) (h2:real)) [2]
  proof
    let t be (real)list;
    (CONS:real->(real)list->(real)list) (h2:real) (t:(real)list) = []
    ==> (t:(real)list) = []
    ==> (real_ordered_list:(real)list->bool) (t:(real)list)
    ==> (real_ordered_list:(real)list->bool) (t:(real)list) [3]
    proof
      assume (CONS:real->(real)list->(real)list) (h2:real)
             (t:(real)list) =
             [] [4];
      assume (t:(real)list) = [] [5];
      assume (real_ordered_list:(real)list->bool) (t:(real)list) [6];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [NOT_CONS_NIL; HD]),6,5,4;
    (CONS:real->(real)list->(real)list) (h2:real) (t:(real)list) = []
    ==> (t:(real)list) = []
    ==> (real_ordered_list:(real)list->bool) (t:(real)list)
    ==> (t:(real)list) = [] \/
        (real_lt:real->real->bool) (h2:real)
        ((HD:(real)list->real) (t:(real)list)) [7]
    proof
      assume (CONS:real->(real)list->(real)list) (h2:real)
             (t:(real)list) =
             [] [8];
      assume (t:(real)list) = [] [9];
      assume (real_ordered_list:(real)list->bool) (t:(real)list) [10];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [NOT_CONS_NIL; HD]),10,9,8;
    (CONS:real->(real)list->(real)list) (h2:real) (t:(real)list) = []
    ==> (t:(real)list) = []
    ==> (real_ordered_list:(real)list->bool) (t:(real)list)
    ==> (real_lt:real->real->bool) (h1:real) (h2:real) [11]
    proof
      assume (CONS:real->(real)list->(real)list) (h2:real)
             (t:(real)list) =
             [] [12];
      assume (t:(real)list) = [] [13];
      assume (real_ordered_list:(real)list->bool) (t:(real)list) [14];
      (real_lt:real->real->bool) (h1:real) (h2:real) [15]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [NOT_CONS_NIL]),14,13,12;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [NOT_CONS_NIL; HD]),14,13,12,15;
    (real_lt:real->real->bool) (h1:real)
    ((HD:(real)list->real)
    ((CONS:real->(real)list->(real)list) (h2:real) (t:(real)list)))
    ==> (t:(real)list) = []
    ==> (real_ordered_list:(real)list->bool) (t:(real)list)
    ==> (real_ordered_list:(real)list->bool) (t:(real)list) [16]
    proof
      assume (real_lt:real->real->bool) (h1:real)
             ((HD:(real)list->real)
             ((CONS:real->(real)list->(real)list) (h2:real)
             (t:(real)list))) [17];
      assume (t:(real)list) = [] [18];
      assume (real_ordered_list:(real)list->bool) (t:(real)list) [19];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [NOT_CONS_NIL; HD]),19,18,17;
    (real_lt:real->real->bool) (h1:real)
    ((HD:(real)list->real)
    ((CONS:real->(real)list->(real)list) (h2:real) (t:(real)list)))
    ==> (t:(real)list) = []
    ==> (real_ordered_list:(real)list->bool) (t:(real)list)
    ==> (t:(real)list) = [] \/
        (real_lt:real->real->bool) (h2:real)
        ((HD:(real)list->real) (t:(real)list)) [20]
    proof
      assume (real_lt:real->real->bool) (h1:real)
             ((HD:(real)list->real)
             ((CONS:real->(real)list->(real)list) (h2:real)
             (t:(real)list))) [21];
      assume (t:(real)list) = [] [22];
      assume (real_ordered_list:(real)list->bool) (t:(real)list) [23];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [NOT_CONS_NIL; HD]),23,22,21;
    (real_lt:real->real->bool) (h1:real)
    ((HD:(real)list->real)
    ((CONS:real->(real)list->(real)list) (h2:real) (t:(real)list)))
    ==> (t:(real)list) = []
    ==> (real_ordered_list:(real)list->bool) (t:(real)list)
    ==> (real_lt:real->real->bool) (h1:real) (h2:real) [24]
    proof
      assume (real_lt:real->real->bool) (h1:real)
             ((HD:(real)list->real)
             ((CONS:real->(real)list->(real)list) (h2:real)
             (t:(real)list))) [25];
      assume (t:(real)list) = [] [26];
      assume (real_ordered_list:(real)list->bool) (t:(real)list) [27];
      (real_lt:real->real->bool) (h1:real) (h2:real) [28]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [HD]),27,26,25;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [NOT_CONS_NIL; HD]),27,26,25,28;
    (CONS:real->(real)list->(real)list) (h2:real) (t:(real)list) = []
    ==> (real_lt:real->real->bool) (h2:real)
        ((HD:(real)list->real) (t:(real)list))
    ==> (real_ordered_list:(real)list->bool) (t:(real)list)
    ==> (real_ordered_list:(real)list->bool) (t:(real)list) [29]
    proof
      assume (CONS:real->(real)list->(real)list) (h2:real)
             (t:(real)list) =
             [] [30];
      assume (real_lt:real->real->bool) (h2:real)
             ((HD:(real)list->real) (t:(real)list)) [31];
      assume (real_ordered_list:(real)list->bool) (t:(real)list) [32];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [NOT_CONS_NIL; HD]),32,31,30;
    (CONS:real->(real)list->(real)list) (h2:real) (t:(real)list) = []
    ==> (real_lt:real->real->bool) (h2:real)
        ((HD:(real)list->real) (t:(real)list))
    ==> (real_ordered_list:(real)list->bool) (t:(real)list)
    ==> (t:(real)list) = [] \/
        (real_lt:real->real->bool) (h2:real)
        ((HD:(real)list->real) (t:(real)list)) [33]
    proof
      assume (CONS:real->(real)list->(real)list) (h2:real)
             (t:(real)list) =
             [] [34];
      assume (real_lt:real->real->bool) (h2:real)
             ((HD:(real)list->real) (t:(real)list)) [35];
      assume (real_ordered_list:(real)list->bool) (t:(real)list) [36];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [NOT_CONS_NIL; HD]),36,35,34;
    (CONS:real->(real)list->(real)list) (h2:real) (t:(real)list) = []
    ==> (real_lt:real->real->bool) (h2:real)
        ((HD:(real)list->real) (t:(real)list))
    ==> (real_ordered_list:(real)list->bool) (t:(real)list)
    ==> (real_lt:real->real->bool) (h1:real) (h2:real) [37]
    proof
      assume (CONS:real->(real)list->(real)list) (h2:real)
             (t:(real)list) =
             [] [38];
      assume (real_lt:real->real->bool) (h2:real)
             ((HD:(real)list->real) (t:(real)list)) [39];
      assume (real_ordered_list:(real)list->bool) (t:(real)list) [40];
      (real_lt:real->real->bool) (h1:real) (h2:real) [41]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [NOT_CONS_NIL]),40,39,38;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [NOT_CONS_NIL; HD]),40,39,38,41;
    (real_lt:real->real->bool) (h1:real)
    ((HD:(real)list->real)
    ((CONS:real->(real)list->(real)list) (h2:real) (t:(real)list)))
    ==> (real_lt:real->real->bool) (h2:real)
        ((HD:(real)list->real) (t:(real)list))
    ==> (real_ordered_list:(real)list->bool) (t:(real)list)
    ==> (real_ordered_list:(real)list->bool) (t:(real)list) [42]
    proof
      assume (real_lt:real->real->bool) (h1:real)
             ((HD:(real)list->real)
             ((CONS:real->(real)list->(real)list) (h2:real)
             (t:(real)list))) [43];
      assume (real_lt:real->real->bool) (h2:real)
             ((HD:(real)list->real) (t:(real)list)) [44];
      assume (real_ordered_list:(real)list->bool) (t:(real)list) [45];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [NOT_CONS_NIL; HD]),45,44,43;
    (real_lt:real->real->bool) (h1:real)
    ((HD:(real)list->real)
    ((CONS:real->(real)list->(real)list) (h2:real) (t:(real)list)))
    ==> (real_lt:real->real->bool) (h2:real)
        ((HD:(real)list->real) (t:(real)list))
    ==> (real_ordered_list:(real)list->bool) (t:(real)list)
    ==> (t:(real)list) = [] \/
        (real_lt:real->real->bool) (h2:real)
        ((HD:(real)list->real) (t:(real)list)) [46]
    proof
      assume (real_lt:real->real->bool) (h1:real)
             ((HD:(real)list->real)
             ((CONS:real->(real)list->(real)list) (h2:real)
             (t:(real)list))) [47];
      assume (real_lt:real->real->bool) (h2:real)
             ((HD:(real)list->real) (t:(real)list)) [48];
      assume (real_ordered_list:(real)list->bool) (t:(real)list) [49];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [NOT_CONS_NIL; HD]),49,48,47;
    (real_lt:real->real->bool) (h1:real)
    ((HD:(real)list->real)
    ((CONS:real->(real)list->(real)list) (h2:real) (t:(real)list)))
    ==> (real_lt:real->real->bool) (h2:real)
        ((HD:(real)list->real) (t:(real)list))
    ==> (real_ordered_list:(real)list->bool) (t:(real)list)
    ==> (real_lt:real->real->bool) (h1:real) (h2:real) [50]
    proof
      assume (real_lt:real->real->bool) (h1:real)
             ((HD:(real)list->real)
             ((CONS:real->(real)list->(real)list) (h2:real)
             (t:(real)list))) [51];
      assume (real_lt:real->real->bool) (h2:real)
             ((HD:(real)list->real) (t:(real)list)) [52];
      assume (real_ordered_list:(real)list->bool) (t:(real)list) [53];
      (real_lt:real->real->bool) (h1:real) (h2:real) [54]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [HD]),53,52,51;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [NOT_CONS_NIL; HD]),53,52,51,54;
    ((real_ordered_list:(real)list->bool) (t:(real)list) /\
     ((t:(real)list) = [] \/
      (real_lt:real->real->bool) (h2:real)
      ((HD:(real)list->real) (t:(real)list)))) /\
    ((CONS:real->(real)list->(real)list) (h2:real) (t:(real)list) = [] \/
     (real_lt:real->real->bool) (h1:real)
     ((HD:(real)list->real)
     ((CONS:real->(real)list->(real)list) (h2:real) (t:(real)list))))
    ==> ((real_ordered_list:(real)list->bool) (t:(real)list) /\
         ((t:(real)list) = [] \/
          (real_lt:real->real->bool) (h2:real)
          ((HD:(real)list->real) (t:(real)list)))) /\
        (real_lt:real->real->bool) (h1:real) (h2:real) [55]
      by MIZ3_HOL_BRANCHES [] 12 (REPEAT STRIP_TAC),3,7,11,16,20,24,29,33,37,42,46,50;
    (real_ordered_list:(real)list->bool)
    ((CONS:real->(real)list->(real)list) (h1:real)
    ((CONS:real->(real)list->(real)list) (h2:real) (t:(real)list)))
    ==> (real_ordered_list:(real)list->bool)
        ((CONS:real->(real)list->(real)list) (h2:real) (t:(real)list)) /\
        (real_lt:real->real->bool) (h1:real) (h2:real) [56]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [real_ordered_list]),55;
    (real_lt:real->real->bool) (h1:real) (h2:real)
    ==> (t:(real)list) = []
    ==> (real_ordered_list:(real)list->bool) (t:(real)list)
    ==> (real_ordered_list:(real)list->bool) (t:(real)list) [57]
    proof
      assume (real_lt:real->real->bool) (h1:real) (h2:real) [58];
      assume (t:(real)list) = [] [59];
      assume (real_ordered_list:(real)list->bool) (t:(real)list) [60];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [NOT_CONS_NIL; HD]),60,59,58;
    (real_lt:real->real->bool) (h1:real) (h2:real)
    ==> (t:(real)list) = []
    ==> (real_ordered_list:(real)list->bool) (t:(real)list)
    ==> (t:(real)list) = [] \/
        (real_lt:real->real->bool) (h2:real)
        ((HD:(real)list->real) (t:(real)list)) [61]
    proof
      assume (real_lt:real->real->bool) (h1:real) (h2:real) [62];
      assume (t:(real)list) = [] [63];
      assume (real_ordered_list:(real)list->bool) (t:(real)list) [64];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [NOT_CONS_NIL; HD]),64,63,62;
    (real_lt:real->real->bool) (h1:real) (h2:real)
    ==> (t:(real)list) = []
    ==> (real_ordered_list:(real)list->bool) (t:(real)list)
    ==> (CONS:real->(real)list->(real)list) (h2:real) (t:(real)list) =
        [] \/
        (real_lt:real->real->bool) (h1:real)
        ((HD:(real)list->real)
        ((CONS:real->(real)list->(real)list) (h2:real) (t:(real)list))) [65]
    proof
      assume (real_lt:real->real->bool) (h1:real) (h2:real) [66];
      assume (t:(real)list) = [] [67];
      assume (real_ordered_list:(real)list->bool) (t:(real)list) [68];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [NOT_CONS_NIL; HD]),68,67,66;
    (real_lt:real->real->bool) (h1:real) (h2:real)
    ==> (real_lt:real->real->bool) (h2:real)
        ((HD:(real)list->real) (t:(real)list))
    ==> (real_ordered_list:(real)list->bool) (t:(real)list)
    ==> (real_ordered_list:(real)list->bool) (t:(real)list) [69]
    proof
      assume (real_lt:real->real->bool) (h1:real) (h2:real) [70];
      assume (real_lt:real->real->bool) (h2:real)
             ((HD:(real)list->real) (t:(real)list)) [71];
      assume (real_ordered_list:(real)list->bool) (t:(real)list) [72];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [NOT_CONS_NIL; HD]),72,71,70;
    (real_lt:real->real->bool) (h1:real) (h2:real)
    ==> (real_lt:real->real->bool) (h2:real)
        ((HD:(real)list->real) (t:(real)list))
    ==> (real_ordered_list:(real)list->bool) (t:(real)list)
    ==> (t:(real)list) = [] \/
        (real_lt:real->real->bool) (h2:real)
        ((HD:(real)list->real) (t:(real)list)) [73]
    proof
      assume (real_lt:real->real->bool) (h1:real) (h2:real) [74];
      assume (real_lt:real->real->bool) (h2:real)
             ((HD:(real)list->real) (t:(real)list)) [75];
      assume (real_ordered_list:(real)list->bool) (t:(real)list) [76];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [NOT_CONS_NIL; HD]),76,75,74;
    (real_lt:real->real->bool) (h1:real) (h2:real)
    ==> (real_lt:real->real->bool) (h2:real)
        ((HD:(real)list->real) (t:(real)list))
    ==> (real_ordered_list:(real)list->bool) (t:(real)list)
    ==> (CONS:real->(real)list->(real)list) (h2:real) (t:(real)list) =
        [] \/
        (real_lt:real->real->bool) (h1:real)
        ((HD:(real)list->real)
        ((CONS:real->(real)list->(real)list) (h2:real) (t:(real)list))) [77]
    proof
      assume (real_lt:real->real->bool) (h1:real) (h2:real) [78];
      assume (real_lt:real->real->bool) (h2:real)
             ((HD:(real)list->real) (t:(real)list)) [79];
      assume (real_ordered_list:(real)list->bool) (t:(real)list) [80];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [NOT_CONS_NIL; HD]),80,79,78;
    ((real_ordered_list:(real)list->bool) (t:(real)list) /\
     ((t:(real)list) = [] \/
      (real_lt:real->real->bool) (h2:real)
      ((HD:(real)list->real) (t:(real)list)))) /\
    (real_lt:real->real->bool) (h1:real) (h2:real)
    ==> ((real_ordered_list:(real)list->bool) (t:(real)list) /\
         ((t:(real)list) = [] \/
          (real_lt:real->real->bool) (h2:real)
          ((HD:(real)list->real) (t:(real)list)))) /\
        ((CONS:real->(real)list->(real)list) (h2:real) (t:(real)list) =
         [] \/
         (real_lt:real->real->bool) (h1:real)
         ((HD:(real)list->real)
         ((CONS:real->(real)list->(real)list) (h2:real) (t:(real)list)))) [81]
      by MIZ3_HOL_BRANCHES [] 6 (REPEAT STRIP_TAC),57,61,65,69,73,77;
    (real_ordered_list:(real)list->bool)
    ((CONS:real->(real)list->(real)list) (h2:real) (t:(real)list)) /\
    (real_lt:real->real->bool) (h1:real) (h2:real)
    ==> (real_ordered_list:(real)list->bool)
        ((CONS:real->(real)list->(real)list) (h1:real)
        ((CONS:real->(real)list->(real)list) (h2:real) (t:(real)list))) [82]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [real_ordered_list]),81;
  qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),56,82;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}))]);;

(* }}} *)

let ROL_APPEND = prove_by_refinement(
  `!l1 l2. real_ordered_list (APPEND l1 l2) ==>
    real_ordered_list l1 /\ real_ordered_list l2`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/rol.ml:90:4:ROL_APPEND:0", {miz|!(l1:(real)list) (l2:(real)list).
    (real_ordered_list:(real)list->bool)
    ((APPEND:(real)list->(real)list->(real)list) (l1:(real)list)
    (l2:(real)list))
    ==> (real_ordered_list:(real)list->bool) (l1:(real)list) /\
        (real_ordered_list:(real)list->bool) (l2:(real)list) [1]
proof
  !(l2:(real)list).
      (real_ordered_list:(real)list->bool)
      ((APPEND:(real)list->(real)list->(real)list) [] (l2:(real)list))
      ==> (real_ordered_list:(real)list->bool) [] /\
          (real_ordered_list:(real)list->bool) (l2:(real)list) [2]
    by MESON_TAC [APPEND; real_ordered_list];
  !(h:real) (t:(real)list).
      (!(l2:(real)list).
           (real_ordered_list:(real)list->bool)
           ((APPEND:(real)list->(real)list->(real)list) (t:(real)list)
           (l2:(real)list))
           ==> (real_ordered_list:(real)list->bool) (t:(real)list) /\
               (real_ordered_list:(real)list->bool) (l2:(real)list))
      ==> (!(l2:(real)list).
               (real_ordered_list:(real)list->bool)
               ((APPEND:(real)list->(real)list->(real)list)
                ((CONS:real->(real)list->(real)list) (h:real)
                (t:(real)list))
               (l2:(real)list))
               ==> (real_ordered_list:(real)list->bool)
                   ((CONS:real->(real)list->(real)list) (h:real)
                   (t:(real)list)) /\
                   (real_ordered_list:(real)list->bool) (l2:(real)list)) [3]
  proof
    let h be real;
    let t be (real)list;
    assume !(l2:(real)list).
               (real_ordered_list:(real)list->bool)
               ((APPEND:(real)list->(real)list->(real)list)
                (t:(real)list)
               (l2:(real)list))
               ==> (real_ordered_list:(real)list->bool) (t:(real)list) /\
                   (real_ordered_list:(real)list->bool) (l2:(real)list) [4];
    !(l2:(real)list).
        (real_ordered_list:(real)list->bool)
        ((APPEND:(real)list->(real)list->(real)list)
         ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))
        (l2:(real)list))
        ==> (real_ordered_list:(real)list->bool)
            ((CONS:real->(real)list->(real)list) (h:real)
            (t:(real)list)) /\
            (real_ordered_list:(real)list->bool) (l2:(real)list) [5]
    proof
      let l2 be (real)list;
      (real_ordered_list:(real)list->bool)
      ((CONS:real->(real)list->(real)list) (h:real)
      ((APPEND:(real)list->(real)list->(real)list) (t:(real)list)
      (l2:(real)list)))
      ==> (real_ordered_list:(real)list->bool)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) /\
          (real_ordered_list:(real)list->bool) (l2:(real)list) [6]
      proof
        assume (real_ordered_list:(real)list->bool)
               ((CONS:real->(real)list->(real)list) (h:real)
               ((APPEND:(real)list->(real)list->(real)list)
                (t:(real)list)
               (l2:(real)list))) [7];
        (real_ordered_list:(real)list->bool)
        ((APPEND:(real)list->(real)list->(real)list) (t:(real)list)
        (l2:(real)list)) [8]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [ROL_CONS]),4,7;
        (real_ordered_list:(real)list->bool)
        ((APPEND:(real)list->(real)list->(real)list) (t:(real)list)
        (l2:(real)list))
        ==> (real_ordered_list:(real)list->bool)
            ((CONS:real->(real)list->(real)list) (h:real)
            (t:(real)list)) /\
            (real_ordered_list:(real)list->bool) (l2:(real)list) [9]
        proof
          assume (real_ordered_list:(real)list->bool)
                 ((APPEND:(real)list->(real)list->(real)list)
                  (t:(real)list)
                 (l2:(real)list)) [10];
          (real_ordered_list:(real)list->bool) (t:(real)list) /\
          (real_ordered_list:(real)list->bool) (l2:(real)list) [11]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),4,7,10;
          (real_ordered_list:(real)list->bool) (l2:(real)list)
          ==> (real_ordered_list:(real)list->bool) (t:(real)list)
          ==> (real_ordered_list:(real)list->bool)
              ((CONS:real->(real)list->(real)list) (h:real)
              (t:(real)list)) /\
              (real_ordered_list:(real)list->bool) (l2:(real)list) [12]
          proof
            assume (real_ordered_list:(real)list->bool) (l2:(real)list) [13];
            assume (real_ordered_list:(real)list->bool) (t:(real)list) [14];
            (t:(real)list) = []
            ==> (real_ordered_list:(real)list->bool)
                ((CONS:real->(real)list->(real)list) (h:real)
                (t:(real)list)) [15]
            proof
              assume (t:(real)list) = [] [16];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [real_ordered_list]),4,7,10,14,13,16;
            ~((t:(real)list) = [])
            ==> (real_ordered_list:(real)list->bool)
                ((CONS:real->(real)list->(real)list) (h:real)
                (t:(real)list)) [17]
            proof
              assume ~((t:(real)list) = []) [18];
              !(h':real) (t':(real)list).
                  (t:(real)list) =
                  (CONS:real->(real)list->(real)list) (h':real)
                  (t':(real)list)
                  ==> (real_ordered_list:(real)list->bool)
                      ((CONS:real->(real)list->(real)list) (h:real)
                      (t:(real)list)) [19]
              proof
                let h' be real;
                let t' be (real)list;
                assume (t:(real)list) =
                       (CONS:real->(real)list->(real)list) (h':real)
                       (t':(real)list) [20];
                (real_ordered_list:(real)list->bool)
                ((CONS:real->(real)list->(real)list) (h':real)
                (t':(real)list)) [21]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,7,10,14,13,20;
                (real_ordered_list:(real)list->bool)
                ((CONS:real->(real)list->(real)list) (h:real)
                ((CONS:real->(real)list->(real)list) (h':real)
                ((APPEND:(real)list->(real)list->(real)list)
                 (t':(real)list)
                (l2:(real)list))))
                ==> (real_lt:real->real->bool) (h:real) (h':real) [22]
                  by MIZ3_HOL_CONTEXT ["Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"] (ASM_MESON_TAC [ROL_CONS_CONS]),4,7,10,14,13;
                (real_ordered_list:(real)list->bool)
                ((CONS:real->(real)list->(real)list) (h:real)
                ((APPEND:(real)list->(real)list->(real)list)
                 ((CONS:real->(real)list->(real)list) (h':real)
                 (t':(real)list))
                (l2:(real)list)))
                ==> (real_lt:real->real->bool) (h:real) (h':real) [23]
                  by MIZ3_HOL_BRANCHES ["Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"] 1 (REWRITE_TAC [APPEND]),4,7,10,14,13,22;
                (real_ordered_list:(real)list->bool)
                ((CONS:real->(real)list->(real)list) (h:real)
                ((APPEND:(real)list->(real)list->(real)list)
                 (t:(real)list)
                (l2:(real)list)))
                ==> (real_lt:real->real->bool) (h:real) (h':real) [24]
                  by MIZ3_HOL_BRANCHES ["Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (POP_ASSUM SUBST1_TAC),4,7,10,14,13,20,23;
                (real_lt:real->real->bool) (h:real) (h':real) [25]
                  by MIZ3_HOL_BRANCHES ["Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-4" MP_TAC),4,7,10,14,13,20,24;
                (real_ordered_list:(real)list->bool)
                ((CONS:real->(real)list->(real)list) (h':real)
                (t':(real)list)) /\
                (real_lt:real->real->bool) (h:real) (h':real) [26]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,7,10,14,13,20,21,25;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ROL_CONS_CONS]),4,7,10,14,13,20,26;
              (?(h:real) (t':(real)list).
                   (t:(real)list) =
                   (CONS:real->(real)list->(real)list) (h:real)
                   (t':(real)list))
              ==> (real_ordered_list:(real)list->bool)
                  ((CONS:real->(real)list->(real)list) (h:real)
                  (t:(real)list)) [27]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),4,7,10,14,13,19;
              ~((t:(real)list) = [])
              ==> (real_ordered_list:(real)list->bool)
                  ((CONS:real->(real)list->(real)list) (h:real)
                  (t:(real)list)) [28]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_NIL]),4,7,10,14,13,27;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),4,7,10,14,13,18,28;
            (real_ordered_list:(real)list->bool)
            ((CONS:real->(real)list->(real)list) (h:real)
            (t:(real)list)) [29]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CASES_ON (parse_term "t = []")),4,7,10,14,13,15,17;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,7,10,14,13,29;
          (real_ordered_list:(real)list->bool) (t:(real)list) /\
          (real_ordered_list:(real)list->bool) (l2:(real)list)
          ==> (real_ordered_list:(real)list->bool)
              ((CONS:real->(real)list->(real)list) (h:real)
              (t:(real)list)) /\
              (real_ordered_list:(real)list->bool) (l2:(real)list) [30]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),4,7,10,12;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CLAIM (parse_term "real_ordered_list t /\\ real_ordered_list l2")),4,7,10,11,30;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 2 (CLAIM (parse_term "real_ordered_list (APPEND t l2)")),4,7,8,9;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [APPEND]),4,6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (GEN_TAC),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}))]);;

(* }}} *)

let ROL_CONS_CONS_LT = prove_by_refinement(
  `!h1 h2 t. real_ordered_list (CONS h1 (CONS h2 t)) ==> h1 < h2`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/rol.ml:125:4:ROL_CONS_CONS_LT:0", {miz|!(h1:real) (h2:real) (t:(real)list).
    (real_ordered_list:(real)list->bool)
    ((CONS:real->(real)list->(real)list) (h1:real)
    ((CONS:real->(real)list->(real)list) (h2:real) (t:(real)list)))
    ==> (real_lt:real->real->bool) (h1:real) (h2:real) [1]
proof
  !(t:(real)list) (h1:real) (h2:real).
      (CONS:real->(real)list->(real)list) (h2:real) (t:(real)list) = []
      ==> (t:(real)list) = []
      ==> (real_ordered_list:(real)list->bool) (t:(real)list)
      ==> (real_lt:real->real->bool) (h1:real) (h2:real) [2]
  proof
    let t be (real)list;
    let h1 h2 be real;
    assume (CONS:real->(real)list->(real)list) (h2:real) (t:(real)list) =
           [] [3];
    assume (t:(real)list) = [] [4];
    assume (real_ordered_list:(real)list->bool) (t:(real)list) [5];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [NOT_CONS_NIL; HD]),5,4,3;
  !(t:(real)list) (h1:real) (h2:real).
      (real_lt:real->real->bool) (h1:real)
      ((HD:(real)list->real)
      ((CONS:real->(real)list->(real)list) (h2:real) (t:(real)list)))
      ==> (t:(real)list) = []
      ==> (real_ordered_list:(real)list->bool) (t:(real)list)
      ==> (real_lt:real->real->bool) (h1:real) (h2:real) [6]
  proof
    let t be (real)list;
    let h1 h2 be real;
    assume (real_lt:real->real->bool) (h1:real)
           ((HD:(real)list->real)
           ((CONS:real->(real)list->(real)list) (h2:real)
           (t:(real)list))) [7];
    assume (t:(real)list) = [] [8];
    assume (real_ordered_list:(real)list->bool) (t:(real)list) [9];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [NOT_CONS_NIL; HD]),9,8,7;
  !(t:(real)list) (h1:real) (h2:real).
      (CONS:real->(real)list->(real)list) (h2:real) (t:(real)list) = []
      ==> (real_lt:real->real->bool) (h2:real)
          ((HD:(real)list->real) (t:(real)list))
      ==> (real_ordered_list:(real)list->bool) (t:(real)list)
      ==> (real_lt:real->real->bool) (h1:real) (h2:real) [10]
  proof
    let t be (real)list;
    let h1 h2 be real;
    assume (CONS:real->(real)list->(real)list) (h2:real) (t:(real)list) =
           [] [11];
    assume (real_lt:real->real->bool) (h2:real)
           ((HD:(real)list->real) (t:(real)list)) [12];
    assume (real_ordered_list:(real)list->bool) (t:(real)list) [13];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [NOT_CONS_NIL; HD]),13,12,11;
  !(t:(real)list) (h1:real) (h2:real).
      (real_lt:real->real->bool) (h1:real)
      ((HD:(real)list->real)
      ((CONS:real->(real)list->(real)list) (h2:real) (t:(real)list)))
      ==> (real_lt:real->real->bool) (h2:real)
          ((HD:(real)list->real) (t:(real)list))
      ==> (real_ordered_list:(real)list->bool) (t:(real)list)
      ==> (real_lt:real->real->bool) (h1:real) (h2:real) [14]
  proof
    let t be (real)list;
    let h1 h2 be real;
    assume (real_lt:real->real->bool) (h1:real)
           ((HD:(real)list->real)
           ((CONS:real->(real)list->(real)list) (h2:real)
           (t:(real)list))) [15];
    assume (real_lt:real->real->bool) (h2:real)
           ((HD:(real)list->real) (t:(real)list)) [16];
    assume (real_ordered_list:(real)list->bool) (t:(real)list) [17];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [NOT_CONS_NIL; HD]),17,16,15;
  !(h1:real) (h2:real) (t:(real)list).
      ((real_ordered_list:(real)list->bool) (t:(real)list) /\
       ((t:(real)list) = [] \/
        (real_lt:real->real->bool) (h2:real)
        ((HD:(real)list->real) (t:(real)list)))) /\
      ((CONS:real->(real)list->(real)list) (h2:real) (t:(real)list) =
       [] \/
       (real_lt:real->real->bool) (h1:real)
       ((HD:(real)list->real)
       ((CONS:real->(real)list->(real)list) (h2:real) (t:(real)list))))
      ==> (real_lt:real->real->bool) (h1:real) (h2:real) [18]
    by MIZ3_HOL_BRANCHES [] 4 (REPEAT STRIP_TAC),2,6,10,14;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [real_ordered_list]),18;
|miz}))]);;
(* }}} *)

let ROL_INSERT_THM = prove_by_refinement(
  `!x l1 l2.
    real_ordered_list l1 /\ real_ordered_list l2 /\
    ~(l1 = []) /\ ~(l2 = []) /\ LAST l1 < x /\ x < HD l2 ==>
      real_ordered_list (APPEND l1 (CONS x l2))`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/rol.ml:135:4:ROL_INSERT_THM:0", {miz|!(x:real) (l1:(real)list) (l2:(real)list).
    (real_ordered_list:(real)list->bool) (l1:(real)list) /\
    (real_ordered_list:(real)list->bool) (l2:(real)list) /\
    ~((l1:(real)list) = []) /\
    ~((l2:(real)list) = []) /\
    (real_lt:real->real->bool)
    ((LAST:(real)list->real) (l1:(real)list))
    (x:real) /\
    (real_lt:real->real->bool) (x:real)
    ((HD:(real)list->real) (l2:(real)list))
    ==> (real_ordered_list:(real)list->bool)
        ((APPEND:(real)list->(real)list->(real)list) (l1:(real)list)
        ((CONS:real->(real)list->(real)list) (x:real) (l2:(real)list))) [1]
proof
  let x be real;
  (((!) :((real)list->bool)->bool)
   (\(l2 :(real)list).
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        ((real_ordered_list :(real)list->bool) (NIL :(real)list)))
       ((((/\) :bool->bool->bool)
         ((real_ordered_list :(real)list->bool) (l2 :(real)list)))
        ((((/\) :bool->bool->bool)
          (((~) :bool->bool)
           ((((=) :(real)list->(real)list->bool) (NIL :(real)list))
            (NIL :(real)list))))
         ((((/\) :bool->bool->bool)
           (((~) :bool->bool)
            ((((=) :(real)list->(real)list->bool) (l2 :(real)list))
             (NIL :(real)list))))
          ((((/\) :bool->bool->bool)
            (((real_lt :real->real->bool)
              ((LAST :(real)list->real) (NIL :(real)list))) (x :real)))
           (((real_lt :real->real->bool) (x :real))
            ((HD :(real)list->real) (l2 :(real)list)))))))))
     ((real_ordered_list :(real)list->bool)
      (((APPEND :(real)list->(real)list->(real)list) (NIL :(real)list))
       (((CONS :real->(real)list->(real)list) (x :real))
        (l2 :(real)list))))))) [2] by REWRITE_TAC [APPEND];
  !(h:real) (t:(real)list).
      (!(l2:(real)list).
           (real_ordered_list:(real)list->bool) (t:(real)list) /\
           (real_ordered_list:(real)list->bool) (l2:(real)list) /\
           ~((t:(real)list) = []) /\
           ~((l2:(real)list) = []) /\
           (real_lt:real->real->bool)
           ((LAST:(real)list->real) (t:(real)list))
           (x:real) /\
           (real_lt:real->real->bool) (x:real)
           ((HD:(real)list->real) (l2:(real)list))
           ==> (real_ordered_list:(real)list->bool)
               ((APPEND:(real)list->(real)list->(real)list)
                (t:(real)list)
               ((CONS:real->(real)list->(real)list) (x:real)
               (l2:(real)list))))
      ==> (!(l2:(real)list).
               (real_ordered_list:(real)list->bool)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list)) /\
               (real_ordered_list:(real)list->bool) (l2:(real)list) /\
               ~((CONS:real->(real)list->(real)list) (h:real)
                 (t:(real)list) =
                 []) /\
               ~((l2:(real)list) = []) /\
               (real_lt:real->real->bool)
               ((LAST:(real)list->real)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list)))
               (x:real) /\
               (real_lt:real->real->bool) (x:real)
               ((HD:(real)list->real) (l2:(real)list))
               ==> (real_ordered_list:(real)list->bool)
                   ((APPEND:(real)list->(real)list->(real)list)
                    ((CONS:real->(real)list->(real)list) (h:real)
                    (t:(real)list))
                   ((CONS:real->(real)list->(real)list) (x:real)
                   (l2:(real)list)))) [3]
  proof
    let h be real;
    let t be (real)list;
    assume !(l2:(real)list).
               (real_ordered_list:(real)list->bool) (t:(real)list) /\
               (real_ordered_list:(real)list->bool) (l2:(real)list) /\
               ~((t:(real)list) = []) /\
               ~((l2:(real)list) = []) /\
               (real_lt:real->real->bool)
               ((LAST:(real)list->real) (t:(real)list))
               (x:real) /\
               (real_lt:real->real->bool) (x:real)
               ((HD:(real)list->real) (l2:(real)list))
               ==> (real_ordered_list:(real)list->bool)
                   ((APPEND:(real)list->(real)list->(real)list)
                    (t:(real)list)
                   ((CONS:real->(real)list->(real)list) (x:real)
                   (l2:(real)list))) [4];
    (t:(real)list) = []
    ==> (!(l2:(real)list).
             (real_ordered_list:(real)list->bool)
             ((CONS:real->(real)list->(real)list) (h:real)
             (t:(real)list)) /\
             (real_ordered_list:(real)list->bool) (l2:(real)list) /\
             ~((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list) =
               []) /\
             ~((l2:(real)list) = []) /\
             (real_lt:real->real->bool)
             ((LAST:(real)list->real)
             ((CONS:real->(real)list->(real)list) (h:real)
             (t:(real)list)))
             (x:real) /\
             (real_lt:real->real->bool) (x:real)
             ((HD:(real)list->real) (l2:(real)list))
             ==> (real_ordered_list:(real)list->bool)
                 ((APPEND:(real)list->(real)list->(real)list)
                  ((CONS:real->(real)list->(real)list) (h:real)
                  (t:(real)list))
                 ((CONS:real->(real)list->(real)list) (x:real)
                 (l2:(real)list)))) [5]
    proof
      assume (t:(real)list) = [] [6];
      !(l2:(real)list).
          (real_lt:real->real->bool) (x:real)
          ((HD:(real)list->real) (l2:(real)list))
          ==> (real_lt:real->real->bool) (h:real) (x:real)
          ==> ~((l2:(real)list) = [])
          ==> (real_ordered_list:(real)list->bool) (l2:(real)list)
          ==> (real_ordered_list:(real)list->bool) [(h:real)]
          ==> (real_ordered_list:(real)list->bool)
              ((CONS:real->(real)list->(real)list) (h:real)
              ((CONS:real->(real)list->(real)list) (x:real)
              (l2:(real)list))) [7]
      proof
        let l2 be (real)list;
        assume (real_lt:real->real->bool) (x:real)
               ((HD:(real)list->real) (l2:(real)list)) [8];
        assume (real_lt:real->real->bool) (h:real) (x:real) [9];
        assume ~((l2:(real)list) = []) [10];
        assume (real_ordered_list:(real)list->bool) (l2:(real)list) [11];
        assume (real_ordered_list:(real)list->bool) [(h:real)] [12];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [ROL_CONS_CONS; real_ordered_list]),4,6,12,11,10,9,8;
      !(l2:(real)list).
          (real_ordered_list:(real)list->bool) [(h:real)] /\
          (real_ordered_list:(real)list->bool) (l2:(real)list) /\
          ~((l2:(real)list) = []) /\
          (real_lt:real->real->bool) (h:real) (x:real) /\
          (real_lt:real->real->bool) (x:real)
          ((HD:(real)list->real) (l2:(real)list))
          ==> (real_ordered_list:(real)list->bool)
              ((CONS:real->(real)list->(real)list) (h:real)
              ((CONS:real->(real)list->(real)list) (x:real)
              (l2:(real)list))) [13]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT STRIP_TAC),4,6,7;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [APPEND; LAST_SING; NOT_CONS_NIL]),4,6,13;
    ~((t:(real)list) = [])
    ==> (!(l2:(real)list).
             (real_ordered_list:(real)list->bool)
             ((CONS:real->(real)list->(real)list) (h:real)
             (t:(real)list)) /\
             (real_ordered_list:(real)list->bool) (l2:(real)list) /\
             ~((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list) =
               []) /\
             ~((l2:(real)list) = []) /\
             (real_lt:real->real->bool)
             ((LAST:(real)list->real)
             ((CONS:real->(real)list->(real)list) (h:real)
             (t:(real)list)))
             (x:real) /\
             (real_lt:real->real->bool) (x:real)
             ((HD:(real)list->real) (l2:(real)list))
             ==> (real_ordered_list:(real)list->bool)
                 ((APPEND:(real)list->(real)list->(real)list)
                  ((CONS:real->(real)list->(real)list) (h:real)
                  (t:(real)list))
                 ((CONS:real->(real)list->(real)list) (x:real)
                 (l2:(real)list)))) [14]
    proof
      assume ~((t:(real)list) = []) [15];
      !(h':real) (t':(real)list).
          (t:(real)list) =
          (CONS:real->(real)list->(real)list) (h':real) (t':(real)list)
          ==> (!(l2:(real)list).
                   (real_ordered_list:(real)list->bool)
                   ((CONS:real->(real)list->(real)list) (h:real)
                   (t:(real)list)) /\
                   (real_ordered_list:(real)list->bool) (l2:(real)list) /\
                   (?(h':real) (t':(real)list).
                        (CONS:real->(real)list->(real)list) (h:real)
                        (t:(real)list) =
                        (CONS:real->(real)list->(real)list) (h':real)
                        (t':(real)list)) /\
                   (?(h:real) (t:(real)list).
                        (l2:(real)list) =
                        (CONS:real->(real)list->(real)list) (h:real)
                        (t:(real)list)) /\
                   (real_lt:real->real->bool)
                   ((LAST:(real)list->real)
                   ((CONS:real->(real)list->(real)list) (h:real)
                   (t:(real)list)))
                   (x:real) /\
                   (real_lt:real->real->bool) (x:real)
                   ((HD:(real)list->real) (l2:(real)list))
                   ==> (real_ordered_list:(real)list->bool)
                       ((APPEND:(real)list->(real)list->(real)list)
                        ((CONS:real->(real)list->(real)list) (h:real)
                        (t:(real)list))
                       ((CONS:real->(real)list->(real)list) (x:real)
                       (l2:(real)list)))) [16]
      proof
        let h' be real;
        let t' be (real)list;
        assume (t:(real)list) =
               (CONS:real->(real)list->(real)list) (h':real)
               (t':(real)list) [17];
        !(h''':real) (h'':real) (t''':(real)list) (t'':(real)list) 
            (l2:(real)list).
            (real_lt:real->real->bool) (x:real)
            ((HD:(real)list->real) (l2:(real)list))
            ==> (real_lt:real->real->bool)
                ((LAST:(real)list->real)
                ((CONS:real->(real)list->(real)list) (h:real)
                ((CONS:real->(real)list->(real)list) (h':real)
                (t':(real)list))))
                (x:real)
            ==> (l2:(real)list) =
                (CONS:real->(real)list->(real)list) (h''':real)
                (t''':(real)list)
            ==> (CONS:real->(real)list->(real)list) (h:real)
                ((CONS:real->(real)list->(real)list) (h':real)
                (t':(real)list)) =
                (CONS:real->(real)list->(real)list) (h'':real)
                (t'':(real)list)
            ==> (real_ordered_list:(real)list->bool) (l2:(real)list)
            ==> (real_ordered_list:(real)list->bool)
                ((CONS:real->(real)list->(real)list) (h:real)
                ((CONS:real->(real)list->(real)list) (h':real)
                (t':(real)list)))
            ==> (real_ordered_list:(real)list->bool)
                ((APPEND:(real)list->(real)list->(real)list)
                 ((CONS:real->(real)list->(real)list) (h:real)
                 ((CONS:real->(real)list->(real)list) (h':real)
                 (t':(real)list)))
                ((CONS:real->(real)list->(real)list) (x:real)
                (l2:(real)list))) [18]
        proof
          let h''' h'' be real;
          let t''' t'' l2 be (real)list;
          assume (real_lt:real->real->bool) (x:real)
                 ((HD:(real)list->real) (l2:(real)list)) [19];
          assume (real_lt:real->real->bool)
                 ((LAST:(real)list->real)
                 ((CONS:real->(real)list->(real)list) (h:real)
                 ((CONS:real->(real)list->(real)list) (h':real)
                 (t':(real)list))))
                 (x:real) [20];
          assume (l2:(real)list) =
                 (CONS:real->(real)list->(real)list) (h''':real)
                 (t''':(real)list) [21];
          assume (CONS:real->(real)list->(real)list) (h:real)
                 ((CONS:real->(real)list->(real)list) (h':real)
                 (t':(real)list)) =
                 (CONS:real->(real)list->(real)list) (h'':real)
                 (t'':(real)list) [22];
          assume (real_ordered_list:(real)list->bool) (l2:(real)list) [23];
          assume (real_ordered_list:(real)list->bool)
                 ((CONS:real->(real)list->(real)list) (h:real)
                 ((CONS:real->(real)list->(real)list) (h':real)
                 (t':(real)list))) [24];
          (real_ordered_list:(real)list->bool) (t:(real)list) [25]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ROL_CONS]),4,17,24,23,22,21,20,19;
          (t:(real)list) = [] ==> (F:bool) [26]
          proof
            assume (t:(real)list) = [] [27];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [NOT_CONS_NIL]),4,17,24,23,22,21,20,19,27;
          (l2:(real)list) = [] ==> (F:bool) [28]
          proof
            assume (l2:(real)list) = [] [29];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [NOT_CONS_NIL]),4,17,24,23,22,21,20,19,29;
          (real_lt:real->real->bool)
          ((LAST:(real)list->real) (t:(real)list))
          (x:real) [30]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [LAST_CONS; NOT_CONS_NIL]),4,17,24,23,22,21,20,19;
          (real_ordered_list:(real)list->bool) (t:(real)list) /\
          (real_ordered_list:(real)list->bool) (l2:(real)list) /\
          ~((t:(real)list) = []) /\
          ~((l2:(real)list) = []) /\
          (real_lt:real->real->bool)
          ((LAST:(real)list->real) (t:(real)list))
          (x:real) /\
          (real_lt:real->real->bool) (x:real)
          ((HD:(real)list->real) (l2:(real)list)) [31]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 6 (REPEAT STRIP_TAC),4,17,24,23,22,21,20,19,25,23,26,28,30,19;
          (real_ordered_list:(real)list->bool)
          ((APPEND:(real)list->(real)list->(real)list) (t:(real)list)
          ((CONS:real->(real)list->(real)list) (x:real)
          (l2:(real)list))) [32]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,17,24,23,22,21,20,19,31;
          (real_ordered_list:(real)list->bool)
          ((CONS:real->(real)list->(real)list) (h':real)
          ((APPEND:(real)list->(real)list->(real)list) (t':(real)list)
          ((CONS:real->(real)list->(real)list) (x:real)
          ((CONS:real->(real)list->(real)list) (h''':real)
          (t''':(real)list)))))
          ==> (real_ordered_list:(real)list->bool)
              ((CONS:real->(real)list->(real)list) (h:real)
              ((CONS:real->(real)list->(real)list) (h':real)
              ((APPEND:(real)list->(real)list->(real)list)
               (t':(real)list)
              ((CONS:real->(real)list->(real)list) (x:real)
              ((CONS:real->(real)list->(real)list) (h''':real)
              (t''':(real)list)))))) [33]
          proof
            assume (real_ordered_list:(real)list->bool)
                   ((CONS:real->(real)list->(real)list) (h':real)
                   ((APPEND:(real)list->(real)list->(real)list) (t':(real)list)
                   ((CONS:real->(real)list->(real)list) (x:real)
                   ((CONS:real->(real)list->(real)list) (h''':real)
                   (t''':(real)list))))) [34];
            (real_lt:real->real->bool) (h:real) (h':real) [35]
              by MIZ3_HOL_CONTEXT ["Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""] (ASM_MESON_TAC [ROL_CONS_CONS]),4,17,24,23,22,21,20,19,34;
            (real_ordered_list:(real)list->bool)
            ((CONS:real->(real)list->(real)list) (h':real)
            ((APPEND:(real)list->(real)list->(real)list)
             (t':(real)list)
            ((CONS:real->(real)list->(real)list) (x:real)
            ((CONS:real->(real)list->(real)list) (h''':real)
            (t''':(real)list))))) /\
            (real_lt:real->real->bool) (h:real) (h':real) [36]
              by MIZ3_HOL_BRANCHES ["Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""] 2 (STRIP_TAC),4,17,24,23,22,21,20,19,34,34,35;
          qed
            by MIZ3_HOL_BRANCHES ["Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""] 1 (REWRITE_TAC [ROL_CONS_CONS]),4,17,24,23,22,21,20,19,34,36;
          (real_ordered_list:(real)list->bool)
          ((APPEND:(real)list->(real)list->(real)list)
           ((CONS:real->(real)list->(real)list) (h':real)
           (t':(real)list))
          ((CONS:real->(real)list->(real)list) (x:real)
          ((CONS:real->(real)list->(real)list) (h''':real)
          (t''':(real)list))))
          ==> (real_ordered_list:(real)list->bool)
              ((APPEND:(real)list->(real)list->(real)list)
               ((CONS:real->(real)list->(real)list) (h:real)
               ((CONS:real->(real)list->(real)list) (h':real)
               (t':(real)list)))
              ((CONS:real->(real)list->(real)list) (x:real)
              ((CONS:real->(real)list->(real)list) (h''':real)
              (t''':(real)list)))) [37]
            by MIZ3_HOL_BRANCHES ["Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (REWRITE_TAC [APPEND]),4,17,24,23,22,21,20,19,33;
          (real_ordered_list:(real)list->bool)
          ((APPEND:(real)list->(real)list->(real)list)
           ((CONS:real->(real)list->(real)list) (h':real)
           (t':(real)list))
          ((CONS:real->(real)list->(real)list) (x:real)
          ((CONS:real->(real)list->(real)list) (h''':real)
          (t''':(real)list))))
          ==> (real_ordered_list:(real)list->bool)
              ((APPEND:(real)list->(real)list->(real)list)
               ((CONS:real->(real)list->(real)list) (h'':real)
               (t'':(real)list))
              ((CONS:real->(real)list->(real)list) (x:real)
              ((CONS:real->(real)list->(real)list) (h''':real)
              (t''':(real)list)))) [38]
            by MIZ3_HOL_BRANCHES ["Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-3" ((o) SUBST1_TAC GSYM)),4,17,24,23,22,21,20,19,37;
          (real_ordered_list:(real)list->bool)
          ((APPEND:(real)list->(real)list->(real)list) (t:(real)list)
          ((CONS:real->(real)list->(real)list) (x:real)
          (l2:(real)list)))
          ==> (real_ordered_list:(real)list->bool)
              ((APPEND:(real)list->(real)list->(real)list)
               ((CONS:real->(real)list->(real)list) (h:real)
               ((CONS:real->(real)list->(real)list) (h':real)
               (t':(real)list)))
              ((CONS:real->(real)list->(real)list) (x:real)
              (l2:(real)list))) [39]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,17,24,23,22,21,20,19,38;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "real_ordered_list (APPEND t (CONS x l2))")),4,17,24,23,22,21,20,19,32,39;
        !(l2:(real)list).
            (real_ordered_list:(real)list->bool)
            ((CONS:real->(real)list->(real)list) (h:real)
            ((CONS:real->(real)list->(real)list) (h':real)
            (t':(real)list))) /\
            (real_ordered_list:(real)list->bool) (l2:(real)list) /\
            (?(h'':real) (t'':(real)list).
                 (CONS:real->(real)list->(real)list) (h:real)
                 ((CONS:real->(real)list->(real)list) (h':real)
                 (t':(real)list)) =
                 (CONS:real->(real)list->(real)list) (h'':real)
                 (t'':(real)list)) /\
            (?(h:real) (t:(real)list).
                 (l2:(real)list) =
                 (CONS:real->(real)list->(real)list) (h:real)
                 (t:(real)list)) /\
            (real_lt:real->real->bool)
            ((LAST:(real)list->real)
            ((CONS:real->(real)list->(real)list) (h:real)
            ((CONS:real->(real)list->(real)list) (h':real)
            (t':(real)list))))
            (x:real) /\
            (real_lt:real->real->bool) (x:real)
            ((HD:(real)list->real) (l2:(real)list))
            ==> (real_ordered_list:(real)list->bool)
                ((APPEND:(real)list->(real)list->(real)list)
                 ((CONS:real->(real)list->(real)list) (h:real)
                 ((CONS:real->(real)list->(real)list) (h':real)
                 (t':(real)list)))
                ((CONS:real->(real)list->(real)list) (x:real)
                (l2:(real)list))) [40]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT STRIP_TAC),4,17,18;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,17,40;
      (?(h:real) (t':(real)list).
           (t:(real)list) =
           (CONS:real->(real)list->(real)list) (h:real) (t':(real)list))
      ==> (!(l2:(real)list).
               (real_ordered_list:(real)list->bool)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list)) /\
               (real_ordered_list:(real)list->bool) (l2:(real)list) /\
               (?(h':real) (t':(real)list).
                    (CONS:real->(real)list->(real)list) (h:real)
                    (t:(real)list) =
                    (CONS:real->(real)list->(real)list) (h':real)
                    (t':(real)list)) /\
               (?(h:real) (t:(real)list).
                    (l2:(real)list) =
                    (CONS:real->(real)list->(real)list) (h:real)
                    (t:(real)list)) /\
               (real_lt:real->real->bool)
               ((LAST:(real)list->real)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list)))
               (x:real) /\
               (real_lt:real->real->bool) (x:real)
               ((HD:(real)list->real) (l2:(real)list))
               ==> (real_ordered_list:(real)list->bool)
                   ((APPEND:(real)list->(real)list->(real)list)
                    ((CONS:real->(real)list->(real)list) (h:real)
                    (t:(real)list))
                   ((CONS:real->(real)list->(real)list) (x:real)
                   (l2:(real)list)))) [41]
        by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),4,16;
      ~((t:(real)list) = [])
      ==> (!(l2:(real)list).
               (real_ordered_list:(real)list->bool)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list)) /\
               (real_ordered_list:(real)list->bool) (l2:(real)list) /\
               ~((CONS:real->(real)list->(real)list) (h:real)
                 (t:(real)list) =
                 []) /\
               ~((l2:(real)list) = []) /\
               (real_lt:real->real->bool)
               ((LAST:(real)list->real)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list)))
               (x:real) /\
               (real_lt:real->real->bool) (x:real)
               ((HD:(real)list->real) (l2:(real)list))
               ==> (real_ordered_list:(real)list->bool)
                   ((APPEND:(real)list->(real)list->(real)list)
                    ((CONS:real->(real)list->(real)list) (h:real)
                    (t:(real)list))
                   ((CONS:real->(real)list->(real)list) (x:real)
                   (l2:(real)list)))) [42]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [NOT_NIL]),4,41;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM MP_TAC),4,15,42;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (CASES_ON (parse_term "t = []")),4,5,14;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}))]);;

(* }}} *)

let ROL_INSERT_FRONT_THM = prove_by_refinement(
  `!x l. real_ordered_list l /\ ~(l = []) /\ x < HD l ==>
    real_ordered_list (CONS x l)`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/rol.ml:178:4:ROL_INSERT_FRONT_THM:0", {miz|forall x l.
    real_ordered_list l /\ ~(l = []) /\ x < HD l
    ==> real_ordered_list (CONS x l)
proof
  forall x l.
      real_ordered_list l
      ==> (exists h t. l = CONS h t)
      ==> x < HD l
      ==> real_ordered_list (CONS x l) [sufficient]
  proof
    now [sufficient2]
      let h x be real;
      let t l be (real)list;
      assume real_ordered_list l [hyp];
      assume l = CONS h t [hyp2];
      assume x < HD l [hyp3];
      thus real_ordered_list (CONS x l) by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [ROL_CONS_CONS; HD]), hyp, hyp2, hyp3;
    end;
  qed by REPEAT STRIP_TAC, sufficient2;
qed by REWRITE_TAC [NOT_NIL; AND_IMP_THM], sufficient;
|miz}))]);;

(* }}} *)

let ROL_CONS_CONS_DELETE = prove_by_refinement(
  `!h1 h2 t. real_ordered_list (CONS h1 (CONS h2 t)) ==>
     real_ordered_list (CONS h1 t)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/rol.ml:192:4:ROL_CONS_CONS_DELETE:0", {miz|!(h1:real) (h2:real) (t:(real)list).
    (real_ordered_list:(real)list->bool)
    ((CONS:real->(real)list->(real)list) (h1:real)
    ((CONS:real->(real)list->(real)list) (h2:real) (t:(real)list)))
    ==> (real_ordered_list:(real)list->bool)
        ((CONS:real->(real)list->(real)list) (h1:real) (t:(real)list)) [1]
proof
  !(h2:real) (t:(real)list).
      (CONS:real->(real)list->(real)list) (h2:real) (t:(real)list) = []
      ==> (t:(real)list) = []
      ==> (real_ordered_list:(real)list->bool) (t:(real)list)
      ==> (real_ordered_list:(real)list->bool) (t:(real)list) [2]
  proof
    let h2 be real;
    let t be (real)list;
    assume (CONS:real->(real)list->(real)list) (h2:real) (t:(real)list) =
           [] [3];
    assume (t:(real)list) = [] [4];
    assume (real_ordered_list:(real)list->bool) (t:(real)list) [5];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),5,4,3;
  !(h2:real) (h1:real) (t:(real)list).
      (CONS:real->(real)list->(real)list) (h2:real) (t:(real)list) = []
      ==> (t:(real)list) = []
      ==> (real_ordered_list:(real)list->bool) (t:(real)list)
      ==> (t:(real)list) = [] \/
          (real_lt:real->real->bool) (h1:real)
          ((HD:(real)list->real) (t:(real)list)) [6]
  proof
    let h2 h1 be real;
    let t be (real)list;
    assume (CONS:real->(real)list->(real)list) (h2:real) (t:(real)list) =
           [] [7];
    assume (t:(real)list) = [] [8];
    assume (real_ordered_list:(real)list->bool) (t:(real)list) [9];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),9,8,7;
  !(h1:real) (h2:real) (t:(real)list).
      (real_lt:real->real->bool) (h1:real)
      ((HD:(real)list->real)
      ((CONS:real->(real)list->(real)list) (h2:real) (t:(real)list)))
      ==> (t:(real)list) = []
      ==> (real_ordered_list:(real)list->bool) (t:(real)list)
      ==> (real_ordered_list:(real)list->bool) (t:(real)list) [10]
  proof
    let h1 h2 be real;
    let t be (real)list;
    assume (real_lt:real->real->bool) (h1:real)
           ((HD:(real)list->real)
           ((CONS:real->(real)list->(real)list) (h2:real)
           (t:(real)list))) [11];
    assume (t:(real)list) = [] [12];
    assume (real_ordered_list:(real)list->bool) (t:(real)list) [13];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),13,12,11;
  !(h2:real) (h1:real) (t:(real)list).
      (real_lt:real->real->bool) (h1:real)
      ((HD:(real)list->real)
      ((CONS:real->(real)list->(real)list) (h2:real) (t:(real)list)))
      ==> (t:(real)list) = []
      ==> (real_ordered_list:(real)list->bool) (t:(real)list)
      ==> (t:(real)list) = [] \/
          (real_lt:real->real->bool) (h1:real)
          ((HD:(real)list->real) (t:(real)list)) [14]
  proof
    let h2 h1 be real;
    let t be (real)list;
    assume (real_lt:real->real->bool) (h1:real)
           ((HD:(real)list->real)
           ((CONS:real->(real)list->(real)list) (h2:real)
           (t:(real)list))) [15];
    assume (t:(real)list) = [] [16];
    assume (real_ordered_list:(real)list->bool) (t:(real)list) [17];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),17,16,15;
  !(h2:real) (t:(real)list).
      (CONS:real->(real)list->(real)list) (h2:real) (t:(real)list) = []
      ==> (real_lt:real->real->bool) (h2:real)
          ((HD:(real)list->real) (t:(real)list))
      ==> (real_ordered_list:(real)list->bool) (t:(real)list)
      ==> (real_ordered_list:(real)list->bool) (t:(real)list) [18]
  proof
    let h2 be real;
    let t be (real)list;
    assume (CONS:real->(real)list->(real)list) (h2:real) (t:(real)list) =
           [] [19];
    assume (real_lt:real->real->bool) (h2:real)
           ((HD:(real)list->real) (t:(real)list)) [20];
    assume (real_ordered_list:(real)list->bool) (t:(real)list) [21];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),21,20,19;
  !(h2:real) (h1:real) (t:(real)list).
      (CONS:real->(real)list->(real)list) (h2:real) (t:(real)list) = []
      ==> (real_lt:real->real->bool) (h2:real)
          ((HD:(real)list->real) (t:(real)list))
      ==> (real_ordered_list:(real)list->bool) (t:(real)list)
      ==> (t:(real)list) = [] \/
          (real_lt:real->real->bool) (h1:real)
          ((HD:(real)list->real) (t:(real)list)) [22]
  proof
    let h2 h1 be real;
    let t be (real)list;
    assume (CONS:real->(real)list->(real)list) (h2:real) (t:(real)list) =
           [] [23];
    assume (real_lt:real->real->bool) (h2:real)
           ((HD:(real)list->real) (t:(real)list)) [24];
    assume (real_ordered_list:(real)list->bool) (t:(real)list) [25];
    (t:(real)list) = [] \/
    (real_lt:real->real->bool) (h1:real)
    ((HD:(real)list->real) (t:(real)list)) [26]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [NOT_CONS_NIL]),25,24,23;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),25,24,23,26;
  !(h1:real) (h2:real) (t:(real)list).
      (real_lt:real->real->bool) (h1:real)
      ((HD:(real)list->real)
      ((CONS:real->(real)list->(real)list) (h2:real) (t:(real)list)))
      ==> (real_lt:real->real->bool) (h2:real)
          ((HD:(real)list->real) (t:(real)list))
      ==> (real_ordered_list:(real)list->bool) (t:(real)list)
      ==> (real_ordered_list:(real)list->bool) (t:(real)list) [27]
  proof
    let h1 h2 be real;
    let t be (real)list;
    assume (real_lt:real->real->bool) (h1:real)
           ((HD:(real)list->real)
           ((CONS:real->(real)list->(real)list) (h2:real)
           (t:(real)list))) [28];
    assume (real_lt:real->real->bool) (h2:real)
           ((HD:(real)list->real) (t:(real)list)) [29];
    assume (real_ordered_list:(real)list->bool) (t:(real)list) [30];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),30,29,28;
  !(h2:real) (h1:real) (t:(real)list).
      (real_lt:real->real->bool) (h1:real)
      ((HD:(real)list->real)
      ((CONS:real->(real)list->(real)list) (h2:real) (t:(real)list)))
      ==> (real_lt:real->real->bool) (h2:real)
          ((HD:(real)list->real) (t:(real)list))
      ==> (real_ordered_list:(real)list->bool) (t:(real)list)
      ==> (t:(real)list) = [] \/
          (real_lt:real->real->bool) (h1:real)
          ((HD:(real)list->real) (t:(real)list)) [31]
  proof
    let h2 h1 be real;
    let t be (real)list;
    assume (real_lt:real->real->bool) (h1:real)
           ((HD:(real)list->real)
           ((CONS:real->(real)list->(real)list) (h2:real)
           (t:(real)list))) [32];
    assume (real_lt:real->real->bool) (h2:real)
           ((HD:(real)list->real) (t:(real)list)) [33];
    assume (real_ordered_list:(real)list->bool) (t:(real)list) [34];
    (real_lt:real->real->bool) (h1:real) (h2:real)
    ==> (t:(real)list) = [] \/
        (real_lt:real->real->bool) (h1:real)
        ((HD:(real)list->real) (t:(real)list)) [35]
    proof
      assume (real_lt:real->real->bool) (h1:real) (h2:real) [36];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [REAL_LT_TRANS]),34,33,36;
    (t:(real)list) = [] \/
    (real_lt:real->real->bool) (h1:real)
    ((HD:(real)list->real) (t:(real)list)) [37]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_ASSUMS [HD]),34,33,32,35;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),34,33,32,37;
  !(h1:real) (h2:real) (t:(real)list).
      ((real_ordered_list:(real)list->bool) (t:(real)list) /\
       ((t:(real)list) = [] \/
        (real_lt:real->real->bool) (h2:real)
        ((HD:(real)list->real) (t:(real)list)))) /\
      ((CONS:real->(real)list->(real)list) (h2:real) (t:(real)list) =
       [] \/
       (real_lt:real->real->bool) (h1:real)
       ((HD:(real)list->real)
       ((CONS:real->(real)list->(real)list) (h2:real) (t:(real)list))))
      ==> (real_ordered_list:(real)list->bool) (t:(real)list) /\
          ((t:(real)list) = [] \/
           (real_lt:real->real->bool) (h1:real)
           ((HD:(real)list->real) (t:(real)list))) [38]
    by MIZ3_HOL_BRANCHES [] 8 (REPEAT STRIP_TAC),2,6,10,14,18,22,27,31;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [real_ordered_list]),38;
|miz}))]);;
(* }}} *)

let LAST_CONS_LT = prove_by_refinement(
  `!x t h. real_ordered_list (CONS h t) /\ LAST (CONS h t) < x ==> h < x`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/rol.ml:205:4:LAST_CONS_LT:0", {miz|!(x:real) (t:(real)list) (h:real).
    (real_ordered_list:(real)list->bool)
    ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) /\
    (real_lt:real->real->bool)
    ((LAST:(real)list->real)
    ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)))
    (x:real)
    ==> (real_lt:real->real->bool) (h:real) (x:real) [1]
proof
  let x be real;
  !(h:real).
      (real_ordered_list:(real)list->bool) [(h:real)] /\
      (real_lt:real->real->bool) (h:real) (x:real)
      ==> (real_lt:real->real->bool) (h:real) (x:real) [2]
    by REPEAT STRIP_TAC;
  !(h:real).
      (real_ordered_list:(real)list->bool) [(h:real)] /\
      (real_lt:real->real->bool) ((LAST:(real)list->real) [(h:real)])
      (x:real)
      ==> (real_lt:real->real->bool) (h:real) (x:real) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LAST]),2;
  !(h:real) (t:(real)list).
      (!(h:real).
           (real_ordered_list:(real)list->bool)
           ((CONS:real->(real)list->(real)list) (h:real)
           (t:(real)list)) /\
           (real_lt:real->real->bool)
           ((LAST:(real)list->real)
           ((CONS:real->(real)list->(real)list) (h:real)
           (t:(real)list)))
           (x:real)
           ==> (real_lt:real->real->bool) (h:real) (x:real))
      ==> (!(h':real).
               (real_ordered_list:(real)list->bool)
               ((CONS:real->(real)list->(real)list) (h':real)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list))) /\
               (real_lt:real->real->bool)
               ((LAST:(real)list->real)
               ((CONS:real->(real)list->(real)list) (h':real)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list))))
               (x:real)
               ==> (real_lt:real->real->bool) (h':real) (x:real)) [4]
  proof
    let h be real;
    let t be (real)list;
    assume !(h:real).
               (real_ordered_list:(real)list->bool)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list)) /\
               (real_lt:real->real->bool)
               ((LAST:(real)list->real)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list)))
               (x:real)
               ==> (real_lt:real->real->bool) (h:real) (x:real) [5];
    !(h':real).
        (real_lt:real->real->bool)
        ((LAST:(real)list->real)
        ((CONS:real->(real)list->(real)list) (h':real)
        ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))))
        (x:real)
        ==> (real_ordered_list:(real)list->bool)
            ((CONS:real->(real)list->(real)list) (h':real)
            ((CONS:real->(real)list->(real)list) (h:real)
            (t:(real)list)))
        ==> (real_lt:real->real->bool) (h':real) (x:real) [6]
    proof
      let h' be real;
      assume (real_lt:real->real->bool)
             ((LAST:(real)list->real)
             ((CONS:real->(real)list->(real)list) (h':real)
             ((CONS:real->(real)list->(real)list) (h:real)
             (t:(real)list))))
             (x:real) [7];
      assume (real_ordered_list:(real)list->bool)
             ((CONS:real->(real)list->(real)list) (h':real)
             ((CONS:real->(real)list->(real)list) (h:real)
             (t:(real)list))) [8];
      (real_ordered_list:(real)list->bool)
      ((CONS:real->(real)list->(real)list) (h':real) (t:(real)list)) [9]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [ROL_CONS_CONS_DELETE]),5,8,7;
      (t:(real)list) = []
      ==> (real_lt:real->real->bool)
          ((LAST:(real)list->real)
          ((CONS:real->(real)list->(real)list) (h':real)
          (t:(real)list)))
          (x:real) [10]
      proof
        assume (t:(real)list) = [] [11];
        (real_lt:real->real->bool) (h':real) (x:real) [12]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [LAST; ROL_CONS_CONS; REAL_LT_TRANS]),5,8,7,11;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LAST]),5,8,7,11,12;
      ~((t:(real)list) = [])
      ==> (real_lt:real->real->bool)
          ((LAST:(real)list->real)
          ((CONS:real->(real)list->(real)list) (h':real)
          (t:(real)list)))
          (x:real) [13]
      proof
        assume ~((t:(real)list) = []) [14];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [LAST_CONS; ROL_CONS_CONS_DELETE; LAST_CONS_CONS]),5,8,7,14;
      (real_lt:real->real->bool)
      ((LAST:(real)list->real)
      ((CONS:real->(real)list->(real)list) (h':real) (t:(real)list)))
      (x:real) [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CASES_ON (parse_term "t = []")),5,8,7,10,13;
      (real_ordered_list:(real)list->bool)
      ((CONS:real->(real)list->(real)list) (h':real) (t:(real)list)) /\
      (real_lt:real->real->bool)
      ((LAST:(real)list->real)
      ((CONS:real->(real)list->(real)list) (h':real) (t:(real)list)))
      (x:real) [16]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),5,8,7,9,15;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),5,8,7,16;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),5,6;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),3,4;
|miz}))]);;

(* }}} *)

let ROL_INSERT_BACK_THM = prove_by_refinement(
  `!x l. real_ordered_list l /\ ~(l = []) /\ LAST l < x ==>
    real_ordered_list (APPEND l [x])`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/rol.ml:226:4:ROL_INSERT_BACK_THM:0", {miz|!(x:real) (l:(real)list).
    (real_ordered_list:(real)list->bool) (l:(real)list) /\
    ~((l:(real)list) = []) /\
    (real_lt:real->real->bool) ((LAST:(real)list->real) (l:(real)list))
    (x:real)
    ==> (real_ordered_list:(real)list->bool)
        ((APPEND:(real)list->(real)list->(real)list) (l:(real)list)
        [(x:real)]) [1]
proof
  let x be real;
  ((((==>) :bool->bool->bool)
    ((((/\) :bool->bool->bool)
      ((real_ordered_list :(real)list->bool) (NIL :(real)list)))
     ((((/\) :bool->bool->bool)
       (((~) :bool->bool)
        ((((=) :(real)list->(real)list->bool) (NIL :(real)list))
         (NIL :(real)list))))
      (((real_lt :real->real->bool)
        ((LAST :(real)list->real) (NIL :(real)list))) (x :real)))))
   ((real_ordered_list :(real)list->bool)
    (((APPEND :(real)list->(real)list->(real)list) (NIL :(real)list))
     (((CONS :real->(real)list->(real)list) (x :real))
      (NIL :(real)list))))) [2] by REWRITE_TAC [APPEND; ROL_SING];
  !(h:real) (t:(real)list).
      ((real_ordered_list:(real)list->bool) (t:(real)list) /\
       ~((t:(real)list) = []) /\
       (real_lt:real->real->bool)
       ((LAST:(real)list->real) (t:(real)list))
       (x:real)
       ==> (real_ordered_list:(real)list->bool)
           ((APPEND:(real)list->(real)list->(real)list) (t:(real)list)
           [(x:real)]))
      ==> (real_ordered_list:(real)list->bool)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) /\
          ~((CONS:real->(real)list->(real)list) (h:real) (t:(real)list) =
            []) /\
          (real_lt:real->real->bool)
          ((LAST:(real)list->real)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)))
          (x:real)
      ==> (real_ordered_list:(real)list->bool)
          ((APPEND:(real)list->(real)list->(real)list)
           ((CONS:real->(real)list->(real)list) (h:real)
           (t:(real)list))
          [(x:real)]) [3]
  proof
    let h be real;
    let t be (real)list;
    assume (real_ordered_list:(real)list->bool) (t:(real)list) /\
           ~((t:(real)list) = []) /\
           (real_lt:real->real->bool)
           ((LAST:(real)list->real) (t:(real)list))
           (x:real)
           ==> (real_ordered_list:(real)list->bool)
               ((APPEND:(real)list->(real)list->(real)list)
                (t:(real)list)
               [(x:real)]) [4];
    (real_lt:real->real->bool)
    ((LAST:(real)list->real)
    ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)))
    (x:real)
    ==> ~((CONS:real->(real)list->(real)list) (h:real) (t:(real)list) =
          [])
    ==> (real_ordered_list:(real)list->bool)
        ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))
    ==> (real_ordered_list:(real)list->bool)
        ((APPEND:(real)list->(real)list->(real)list)
         ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))
        [(x:real)]) [5]
    proof
      assume (real_lt:real->real->bool)
             ((LAST:(real)list->real)
             ((CONS:real->(real)list->(real)list) (h:real)
             (t:(real)list)))
             (x:real) [6];
      assume ~((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list) =
               []) [7];
      assume (real_ordered_list:(real)list->bool)
             ((CONS:real->(real)list->(real)list) (h:real)
             (t:(real)list)) [8];
      (t:(real)list) = []
      ==> (real_ordered_list:(real)list->bool)
          ((APPEND:(real)list->(real)list->(real)list)
           ((CONS:real->(real)list->(real)list) (h:real)
           (t:(real)list))
          [(x:real)]) [9]
      proof
        assume (t:(real)list) = [] [10];
        (real_lt:real->real->bool) (h:real) (x:real) [11]
          by MIZ3_HOL_CONTEXT ["Z-0"; ""; ""; ""; ""] (ASM_MESON_TAC [LAST; COND_CLAUSES]),4,8,7,6,10;
      qed
        by MIZ3_HOL_BRANCHES ["Z-0"; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [APPEND; ROL_CONS_CONS; ROL_SING]),4,8,7,6,10,11;
      ~((t:(real)list) = [])
      ==> (real_ordered_list:(real)list->bool)
          ((APPEND:(real)list->(real)list->(real)list)
           ((CONS:real->(real)list->(real)list) (h:real)
           (t:(real)list))
          [(x:real)]) [12]
      proof
        assume ~((t:(real)list) = []) [13];
        (real_ordered_list:(real)list->bool) (t:(real)list) [14]
          by MIZ3_HOL_CONTEXT ["Z-0"; ""; ""; ""; ""] (ASM_MESON_TAC [ROL_CONS]),4,8,7,6,13;
        (t:(real)list) = [] ==> (F:bool) [15]
        proof
          assume (t:(real)list) = [] [16];
        qed
          by MIZ3_HOL_CONTEXT ["Z-0"; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,8,7,6,13,16;
        (real_lt:real->real->bool)
        ((LAST:(real)list->real) (t:(real)list))
        (x:real) [17]
          by MIZ3_HOL_CONTEXT ["Z-0"; ""; ""; ""; ""] (ASM_MESON_TAC [LAST_CONS]),4,8,7,6,13;
        (real_ordered_list:(real)list->bool) (t:(real)list) /\
        ~((t:(real)list) = []) /\
        (real_lt:real->real->bool)
        ((LAST:(real)list->real) (t:(real)list))
        (x:real) [18]
          by MIZ3_HOL_BRANCHES ["Z-0"; ""; ""; ""; ""] 3 (REPEAT STRIP_TAC),4,8,7,6,13,14,15,17;
        (real_ordered_list:(real)list->bool)
        ((APPEND:(real)list->(real)list->(real)list) (t:(real)list)
        [(x:real)])
        ==> (real_ordered_list:(real)list->bool)
            ((APPEND:(real)list->(real)list->(real)list)
             ((CONS:real->(real)list->(real)list) (h:real)
             (t:(real)list))
            [(x:real)]) [19]
        proof
          assume (real_ordered_list:(real)list->bool)
                 ((APPEND:(real)list->(real)list->(real)list)
                  (t:(real)list)
                 [(x:real)]) [20];
          (real_ordered_list:(real)list->bool)
          ((APPEND:(real)list->(real)list->(real)list) (t:(real)list)
          [(x:real)])
          ==> (?(h:real) (t':(real)list).
                   (t:(real)list) =
                   (CONS:real->(real)list->(real)list) (h:real)
                   (t':(real)list))
          ==> (real_lt:real->real->bool)
              ((LAST:(real)list->real)
              ((CONS:real->(real)list->(real)list) (h:real)
              (t:(real)list)))
              (x:real)
          ==> (?(h':real) (t':(real)list).
                   (CONS:real->(real)list->(real)list) (h:real)
                   (t:(real)list) =
                   (CONS:real->(real)list->(real)list) (h':real)
                   (t':(real)list))
          ==> (real_ordered_list:(real)list->bool)
              ((CONS:real->(real)list->(real)list) (h:real)
              (t:(real)list))
          ==> ((real_ordered_list:(real)list->bool) (t:(real)list) /\
               (?(h:real) (t':(real)list).
                    (t:(real)list) =
                    (CONS:real->(real)list->(real)list) (h:real)
                    (t':(real)list)) /\
               (real_lt:real->real->bool)
               ((LAST:(real)list->real) (t:(real)list))
               (x:real)
               ==> (real_ordered_list:(real)list->bool)
                   ((APPEND:(real)list->(real)list->(real)list)
                    (t:(real)list)
                   [(x:real)]))
          ==> (real_lt:real->real->bool) (h:real)
              ((HD:(real)list->real)
              ((APPEND:(real)list->(real)list->(real)list)
               (t:(real)list)
              [(x:real)])) [21]
          proof
            assume (real_ordered_list:(real)list->bool)
                   ((APPEND:(real)list->(real)list->(real)list)
                    (t:(real)list)
                   [(x:real)]) [22];
            assume ?(h:real) (t':(real)list).
                       (t:(real)list) =
                       (CONS:real->(real)list->(real)list) (h:real)
                       (t':(real)list) [23];
            assume (real_lt:real->real->bool)
                   ((LAST:(real)list->real)
                   ((CONS:real->(real)list->(real)list) (h:real)
                   (t:(real)list)))
                   (x:real) [24];
            assume ?(h':real) (t':(real)list).
                       (CONS:real->(real)list->(real)list) (h:real)
                       (t:(real)list) =
                       (CONS:real->(real)list->(real)list) (h':real)
                       (t':(real)list) [25];
            assume (real_ordered_list:(real)list->bool)
                   ((CONS:real->(real)list->(real)list) (h:real)
                   (t:(real)list)) [26];
            assume (real_ordered_list:(real)list->bool) (t:(real)list) /\
                   (?(h:real) (t':(real)list).
                        (t:(real)list) =
                        (CONS:real->(real)list->(real)list) (h:real)
                        (t':(real)list)) /\
                   (real_lt:real->real->bool)
                   ((LAST:(real)list->real) (t:(real)list))
                   (x:real)
                   ==> (real_ordered_list:(real)list->bool)
                       ((APPEND:(real)list->(real)list->(real)list)
                        (t:(real)list)
                       [(x:real)]) [27];
            !(h':real) (t':(real)list).
                (t:(real)list) =
                (CONS:real->(real)list->(real)list) (h':real)
                (t':(real)list)
                ==> (real_lt:real->real->bool) (h:real)
                    ((HD:(real)list->real)
                    ((APPEND:(real)list->(real)list->(real)list)
                     (t:(real)list)
                    [(x:real)])) [28]
            proof
              let h' be real;
              let t' be (real)list;
              assume (t:(real)list) =
                     (CONS:real->(real)list->(real)list) (h':real)
                     (t':(real)list) [29];
              (real_lt:real->real->bool) (h:real) (h':real) [30]
                by MIZ3_HOL_CONTEXT ["Z-0"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; ""] (ASM_MESON_TAC [ROL_CONS_CONS]),27,26,25,24,23,22,29;
            qed
              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; ""] 1 (ASM_REWRITE_TAC [HD_APPEND]),27,26,25,24,23,22,29,30;
            (?(h:real) (t':(real)list).
                 (t:(real)list) =
                 (CONS:real->(real)list->(real)list) (h:real)
                 (t':(real)list))
            ==> (real_lt:real->real->bool) (h:real)
                ((HD:(real)list->real)
                ((APPEND:(real)list->(real)list->(real)list)
                 (t:(real)list)
                [(x:real)])) [31]
              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"] 1 (STRIP_TAC),27,26,25,24,23,22,28;
            (real_lt:real->real->bool) (h:real)
            ((HD:(real)list->real)
            ((APPEND:(real)list->(real)list->(real)list) (t:(real)list)
            [(x:real)])) [32]
              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"] 1 (USE_IASSUM 2 MP_TAC),27,26,25,24,23,22,31;
          qed
            by MIZ3_HOL_BRANCHES ["Z-0"; ""; ""; ""; ""; ""] 1 (LABEL_ALL_TAC),27,26,25,24,23,22,32;
          (real_lt:real->real->bool) (h:real)
          ((HD:(real)list->real)
          ((APPEND:(real)list->(real)list->(real)list) (t:(real)list)
          [(x:real)])) [33]
            by MIZ3_HOL_BRANCHES ["Z-0"; ""; ""; ""; ""; ""] 1 (REWRITE_ASSUMS [NOT_NIL]),4,8,7,6,13,20,21;
          (APPEND:(real)list->(real)list->(real)list) (t:(real)list)
          [(x:real)] =
          [] \/
          (real_lt:real->real->bool) (h:real)
          ((HD:(real)list->real)
          ((APPEND:(real)list->(real)list->(real)list) (t:(real)list)
          [(x:real)])) [34]
            by MIZ3_HOL_BRANCHES ["Z-0"; ""; ""; ""; ""; ""] 1 (DISJ2_TAC),4,8,7,6,13,20,33;
          (real_ordered_list:(real)list->bool)
          ((APPEND:(real)list->(real)list->(real)list) (t:(real)list)
          [(x:real)]) /\
          ((APPEND:(real)list->(real)list->(real)list) (t:(real)list)
           [(x:real)] =
           [] \/
           (real_lt:real->real->bool) (h:real)
           ((HD:(real)list->real)
           ((APPEND:(real)list->(real)list->(real)list) (t:(real)list)
           [(x:real)]))) [35]
            by MIZ3_HOL_BRANCHES ["Z-0"; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),4,8,7,6,13,20,20,34;
          (real_ordered_list:(real)list->bool)
          ((CONS:real->(real)list->(real)list) (h:real)
          ((APPEND:(real)list->(real)list->(real)list) (t:(real)list)
          [(x:real)])) [36]
            by MIZ3_HOL_BRANCHES ["Z-0"; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_ordered_list]),4,8,7,6,13,20,35;
        qed
          by MIZ3_HOL_BRANCHES ["Z-0"; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [APPEND]),4,8,7,6,13,20,36;
      qed
        by MIZ3_HOL_BRANCHES ["Z-0"; ""; ""; ""; ""] 2 (PROVE_ASSUM_ANTECEDENT_TAC 0),4,8,7,6,13,18,19;
    qed
      by MIZ3_HOL_BRANCHES ["Z-0"; ""; ""; ""] 2 (CASES_ON (parse_term "t = []")),4,8,7,6,9,12;
    (real_ordered_list:(real)list->bool)
    ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) /\
    ~((CONS:real->(real)list->(real)list) (h:real) (t:(real)list) = []) /\
    (real_lt:real->real->bool)
    ((LAST:(real)list->real)
    ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)))
    (x:real)
    ==> (real_ordered_list:(real)list->bool)
        ((APPEND:(real)list->(real)list->(real)list)
         ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))
        [(x:real)]) [37] by MIZ3_HOL_BRANCHES ["Z-0"] 1 (STRIP_TAC),4,5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (LABEL_ALL_TAC),4,37;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}))]);;

(* }}} *)

(*
  CHOP_REAL_LIST 1 `[&1; &2; &3]` --> |- [&1; &2; &3] = APPEND [&1; &2] [&3]
  let n,l = 1,`[&1; &2; &3]`
*)
let CHOP_REAL_LIST n l =
  let l' = dest_list l in
  let l1',l2' = chop_list n l' in
  let l1,l2 = mk_list (l1',real_ty),mk_list (l2',real_ty) in
  let tm = mk_binop rappend l1 l2 in
    GSYM (REWRITE_CONV [APPEND] tm);;


(*
  ROL_CHOP_LT 2
  let n = 1
*)
let ROL_CHOP_LT n thm =
  let thm' = funpow (n - 1) (MATCH_MP ROL_CONS) thm in
    CONJUNCT2 (PURE_REWRITE_RULE[ROL_CONS_CONS] thm');;

let t1 = prove_by_refinement(
  `real_ordered_list [&1; &2; &3; &4]`,
[(Miz3_inline.tactic ("@binding:Rqe/rol.ml:280:4:t1:0", {miz|(real_ordered_list [&1; &2; &3; &4]) by (REWRITE_TAC [HD; real_ordered_list] THEN REAL_ARITH_TAC);
|miz}))]);;

(*
ROL_CHOP_LIST 2 |- real_ordered_list [&1; &2; &3; &4] -->
                   |- real_ordered_list [&1; &2; &3],
                   |- real_ordered_list [&4],
                   |- &3 < &4
let thm = ASSUME `real_ordered_list [&1; &2; &3; &4]`
let n = 2
ROL_CHOP_LIST 2 thm
*)
let ROL_CHOP_LIST n thm =
  let _,l = dest_comb (concl thm) in
  let lthm = CHOP_REAL_LIST n l in
  let thm' = REWRITE_RULE[lthm] thm in
  let thm'' = MATCH_MP ROL_APPEND thm' in
  let [lthm;rthm] = CONJUNCTS thm'' in
  let lt_thm = ROL_CHOP_LT n thm in
    lthm,rthm,lt_thm;;

(*
rol_insert (|- x1 < x4 /\ x4 < x2)
           (|- real_ordered_list [x1; x2; x3]) -->
  (|- real_ordered_list [x1; x4; x2; x3]);

rol_insert (|- &2 < &5 /\ &5 < &6) (|- real_ordered_list [&1; &2; &6]) -->
  (|- real_ordered_list [&1; &2; &5; &6]);

rol_insert (|- x4 < x1)
           (|- real_ordered_list [x1; x2; x3]) -->
  (|- real_ordered_list [x4; x1; x2; x3]);

rol_insert (|- x1 < x4)
           (|- real_ordered_list [x1; x2; x3]) -->
  (|- real_ordered_list [x1; x2; x3; x4]);
*)

let lem1 = Miz3_inline.prove(
  `!e x l. e < x /\ (LAST l = e) ==> LAST l < x`,
  ("@binding:Rqe/rol.ml:322:4:lem1:0", {miz|forall e x l. e < x /\ LAST l = e ==> LAST l < x by MESON_TAC [];
|miz}));;

let ROL_INSERT_MIDDLE place_thm rol_thm =
  let [pl1;pl2] = CONJUNCTS place_thm in
  let list = snd(dest_comb(concl rol_thm)) in
  let new_x,slot =
    let ltl,ltr = dest_conj (concl place_thm) in
    let x1,x4 = dest_binop rlt ltl in
    let _,x2 = dest_binop rlt ltr in
    let n = (index x1 (dest_list list)) + 1 in
      x4,n in
  let lthm,rthm,lt_thm = ROL_CHOP_LIST slot rol_thm in
  let llist = snd(dest_comb(concl lthm)) in
  let hllist = hd (dest_list llist) in
  let tllist = mk_rlist (tl (dest_list llist)) in
  let rlist = snd(dest_comb(concl rthm)) in
  let hrlist = hd (dest_list rlist) in
  let trlist = mk_rlist (tl (dest_list rlist)) in
  let gthm = REWRITE_RULE[AND_IMP_THM] ROL_INSERT_THM in
  let a1 = lthm in
  let a2 = rthm in
  let a3 = ISPECL [hllist;tllist] NOT_CONS_NIL in
  let a4 = ISPECL [hrlist;trlist] NOT_CONS_NIL in
  let l,r = dest_binop rlt (concl pl1) in
  let a5_aux = prove(mk_eq (mk_comb(rlast,llist),l),REWRITE_TAC[LAST;COND_CLAUSES;NOT_CONS_NIL]) in
  let a5 = MATCH_MPL [ISPECL [l;r;llist] (REWRITE_RULE[AND_IMP_THM] lem1);pl1;a5_aux] in
  let a6_aux = ISPECL [trlist;hrlist] (GEN_ALL HD) in
  let a6 = CONV_RULE (RAND_CONV (ONCE_REWRITE_CONV[GSYM a6_aux])) pl2 in
  let thm = MATCH_MPL [gthm;a1;a2;a3;a4;a5;a6] in
    REWRITE_RULE[APPEND] thm;;

(*
ROL_INSERT_MIDDLE (ASSUME `x1 < x4 /\ x4 < x2`)
                      (ASSUME `real_ordered_list [x1; x2; x3]`);;

ROL_INSERT_MIDDLE (ASSUME `x1 < x6 /\ x6 < x2`)
                      (ASSUME `real_ordered_list [x1; x2; x3; x4; x5]`);;

ROL_INSERT_MIDDLE (ASSUME `x2 < x6 /\ x6 < x3`)
                      (ASSUME `real_ordered_list [x1; x2; x3; x4; x5]`);;

ROL_INSERT_MIDDLE (ASSUME `x4 < x6 /\ x6 < x5`)
                      (ASSUME `real_ordered_list [x1; x2; x3; x4; x5]`);;

ROL_INSERT_MIDDLE (ASSUME `x2 < x4 /\ x4 < x3`)
                      (ASSUME `real_ordered_list [x1; x2; x3]`);;

*)


let ROL_INSERT_FRONT place_thm rol_thm =
  let _,rlist = dest_comb (concl rol_thm) in
  let h,t = hd (dest_list rlist),mk_rlist (tl (dest_list rlist)) in
  let imp_thm = ISPECL [h;t] (GSYM ROL_CONS_CONS) in
  let imp_thm' = REWRITE_RULE[AND_IMP_THM] (fst (EQ_IMP_RULE imp_thm)) in
    MATCH_MPL[imp_thm';rol_thm;place_thm];;

(*
ROL_INSERT_FRONT (ASSUME `x4 < x1`)
                     (ASSUME `real_ordered_list [x1; x2; x3]`);;
ROL_INSERT_FRONT (ASSUME `x4 < x1`)
                     (ASSUME `real_ordered_list [x1]`);;
*)

let ROL_INSERT_BACK place_thm rol_thm =
  let _,rlist = dest_comb (concl rol_thm) in
  let rlist' = dest_list rlist in
  let h,t = hd rlist',mk_rlist (tl rlist') in
  let lst = last rlist' in
  let b,x = dest_binop rlt (concl place_thm) in
  let imp_thm = REWRITE_RULE[AND_IMP_THM]
                  (ISPECL [x;rlist]  ROL_INSERT_BACK_THM) in
  let a1 = rol_thm in
  let a2 = ISPECL [h;t] NOT_CONS_NIL in
  let a3_aux = prove(mk_eq (mk_comb(rlast,rlist),lst),
                     REWRITE_TAC[LAST;COND_CLAUSES;NOT_CONS_NIL]) in
  let a3 = MATCH_MPL [ISPECL [lst;x;rlist]
                        (REWRITE_RULE[AND_IMP_THM] lem1);place_thm;a3_aux] in
    REWRITE_RULE[APPEND] (MATCH_MPL[imp_thm;a1;a2;a3]);;

(*
ROL_INSERT_BACK (ASSUME `x3 < x4`)
                (ASSUME `real_ordered_list [x1; x2; x3]`);;
*)

let ROL_INSERT place_thm rol_thm =
  let place_thm' = REWRITE_RULE[real_gt] place_thm in
  if is_conj (concl place_thm') then ROL_INSERT_MIDDLE place_thm' rol_thm
  else
    let _,rlist = dest_comb (concl rol_thm) in
    let rlist' = dest_list rlist in
    let h = hd rlist' in
    let l,r = dest_binop rlt (concl place_thm') in
      if r = h then ROL_INSERT_FRONT place_thm' rol_thm
      else ROL_INSERT_BACK place_thm' rol_thm;;

(*
let k00 = ROL_INSERT (ASSUME `x1 < x4 /\ x4 < x2`)
           (ASSUME `real_ordered_list [x1; x2; x3]`);;

rol_thms k00

PARTITION_LINE_CONV `[x1; x4; x2; x3:real]`

ROL_INSERT (ASSUME `x4 < x1`)
           (ASSUME `real_ordered_list [x1]`);;

ROL_INSERT (ASSUME `x3 < x4`)
           (ASSUME `real_ordered_list [x1; x2; x3]`);;

*)


(*
  rol_thms |- real_ordered_list [x;y;z]

  --->

  |- x < y; |- y < z

*)
let rol_thms rol_thm =
  let thm = REWRITE_RULE[real_ordered_list;NOT_CONS_NIL;HD] rol_thm in
    rev(CONJUNCTS thm);;
(*
let rol_thm = ASSUME `real_ordered_list [x;y;z]`
rol_thms rol_thm
*)

let lem = Miz3_inline.prove(`!x. ?y. y = x`,("@binding:Rqe/rol.ml:453:4:lem:0", {miz|!(x:?185978). (exists y. y = x) by MESON_TAC [];
|miz}));;

let rec interleave l1 l2 =
  match l1 with
      [] -> l2
    | h::t ->
        match l2 with
            [] -> l1
          | h1::t1 -> h::h1::(interleave t t1);;


let lem0 = Miz3_inline.prove(`?x:real. T`,("@binding:Rqe/rol.ml:464:4:lem0:0", {miz|(((?) :(real->bool)->bool) (\(x :real). (T :bool))) by MESON_TAC [];
|miz}));;

let lem1 = prove_by_refinement(
  `!x. (?y. y < x) /\ (?y. y = x) /\ (?y. x < y)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/rol.ml:466:4:lem1:0", {miz|!(x:real).
    (?(y:real). (real_lt:real->real->bool) (y:real) (x:real)) /\
    (?(y:real). (y:real) = (x:real)) /\
    (?(y:real). (real_lt:real->real->bool) (x:real) (y:real)) [1]
proof
  !(x:real). ?(y:real). (real_lt:real->real->bool) (y:real) (x:real) [2]
  proof
    let x be real;
    (real_lt:real->real->bool)
    ((real_sub:real->real->real) (x:real) ((real_of_num:num->real)1))
    (x:real) [3] by REAL_ARITH_TAC;
  qed by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "x - &1")),3;
  !(x:real). ?(y:real). (y:real) = (x:real) [4]
  proof
    let x be real;
  qed from MESON_TAC [];
  !(x:real). ?(y:real). (real_lt:real->real->bool) (x:real) (y:real) [5]
  proof
    let x be real;
    (real_lt:real->real->bool) (x:real)
    ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1)) [6]
      from REAL_ARITH_TAC;
  qed by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "x + &1")),6;
qed by MIZ3_HOL_BRANCHES [] 3 (REPEAT STRIP_TAC),2,4,5;
|miz}))]);;
(* }}} *)

let rol_nonempty_thms rol_thm =
  let pts = dest_list (snd(dest_comb(concl rol_thm))) in
  if length pts = 0 then [lem0] else
  if length pts = 1 then CONJUNCTS (ISPEC (hd pts) lem1) else
  let rthms = rol_thms rol_thm in
  let pt_thms = map (C ISPEC lem) pts in
  let left_thm = ISPEC (hd pts) REAL_GT_EXISTS in
  let right_thm = ISPEC (last pts) REAL_LT_EXISTS in
  let int_thms = map (MATCH_MP REAL_DENSE) rthms in
  let thms = interleave pt_thms int_thms in
    left_thm::thms @ [right_thm];;


(*
  rol_nonempty_thms (ASSUME `real_ordered_list [y]`)
*)

let lem0 = prove_by_refinement(
  `real_ordered_list []`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/rol.ml:496:4:lem0:0", {miz|(real_ordered_list []) by REWRITE_TAC [real_ordered_list];
|miz}))]);;
(* }}} *)

let lem1 = prove_by_refinement(
  `!x y. x < y ==> real_ordered_list [x; y]`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/rol.ml:502:4:lem1:0", {miz|(forall x y. x < y ==> real_ordered_list [x; y]) by REWRITE_TAC [real_ordered_list; NOT_CONS_NIL; HD];
|miz}))]);;
(* }}} *)

let lem2 = prove_by_refinement(
  `!x y. x < y ==> real_ordered_list (CONS y t) ==>
     real_ordered_list (CONS x (CONS y t))`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/rol.ml:510:4:lem2:0", {miz|parameter t be (real)list;
!(x:real) (y:real). (x < y
==> real_ordered_list (CONS y t)
==> real_ordered_list (CONS x (CONS y t))) by ASM_MESON_TAC [real_ordered_list; NOT_CONS_NIL; HD; TL];
|miz}))]);;
(* }}} *)

let mk_rol ord_thms =
  match ord_thms with
      [] -> lem0
    | [x] -> MATCH_MP lem1 x
    | h1::h2::rest ->
        itlist (fun x y -> MATCH_MPL[lem2;x;y]) (butlast ord_thms) (MATCH_MP lem1 (last ord_thms));;

(*
let k0 = rol_thms (ASSUME `real_ordered_list [x1; x2; x3; x4; x5]`)
mk_rol k0
*)

let real_nil = `[]:real list`;;
let ROL_NIL = Miz3_inline.prove
  (`real_ordered_list ([]:real list)`,
   ("@binding:Rqe/rol.ml:532:4:ROL_NIL:0", {miz|(real_ordered_list []) by REWRITE_TAC [real_ordered_list];
|miz}));;

let ROL_REMOVE x rol_thm =
  let list = dest_list (snd (dest_comb (concl rol_thm))) in
  if length list = 0 then failwith "ROL_REMOVE: 0"
  else if length list = 1 then
    if x = hd list then ROL_NIL
    else failwith "ROL_REMOVE: Not an elem"
  else if length list = 2 then
    let l::r::[] = list in
      if l = x then ISPEC r ROL_SING
      else if r = x then ISPEC l ROL_SING
      else failwith "ROL_REMOVE: Not an elem"
  else
  let ord_thms = rol_thms rol_thm in
  let partition_fun thm =
    let l,r = dest_binop rlt (concl thm) in
      not (x = l) && not (x = r) in
  let ord_thms',elim_thms = partition partition_fun ord_thms in
  if length elim_thms = 1 then mk_rol ord_thms' else
  let [xy_thm; yz_thm] = elim_thms in
  let connect_thm = MATCH_MP REAL_LT_TRANS (CONJ xy_thm yz_thm) in
  let rec insert xz_thm thms =
    match thms with
        [] -> [connect_thm]
      | h::t ->
          let l,r = dest_binop rlt (concl h) in
          let l1,r1 = dest_binop rlt (concl xz_thm) in
          if (r1 = l) then xz_thm::h::t else h::insert xz_thm t in
  let ord_thms'' = insert connect_thm ord_thms' in
    mk_rol ord_thms'';;


(*
ROL_REMOVE `x1:real` (ASSUME `real_ordered_list [x1]`)
ROL_REMOVE `x1:real` (ASSUME `real_ordered_list [x1; x3]`)
ROL_REMOVE `x3:real` (ASSUME `real_ordered_list [x1; x3]`)
ROL_REMOVE `x3:real` (ASSUME `real_ordered_list [x1; x2; x3; x4; x5]`)
ROL_REMOVE `x1:real` (ASSUME `real_ordered_list [x1; x2; x3; x4; x5]`)
ROL_REMOVE `x5:real` (ASSUME `real_ordered_list [x1; x2; x3; x4; x5]`)

ROL_REMOVE `-- &1` (ASSUME `real_ordered_list [-- &1; &0; &1]`)
let rol_thm =  (ASSUME `real_ordered_list [-- &1; &0; &1]`)
let x = `&0`
*)

let lem = Miz3_inline.prove(
  `!y x. x < y \/ (x = y) \/ y < x`,
(* {{{ Proof *)
("@binding:Rqe/rol.ml:580:4:lem:0", {miz|forall y x. x < y \/ x = y \/ y < x by REAL_ARITH_TAC;
|miz}));;
(* }}} *)

let lem2 = Miz3_inline.prove(
  `!x y z. y < z ==> (y < x <=> (y < x /\ x < z) \/ (x = z) \/ z < x)`,
(* {{{ Proof *)
  ("@binding:Rqe/rol.ml:586:4:lem2:0", {miz|forall x y z. y < z ==> (y < x <=> y < x /\ x < z \/ x = z \/ z < x) by REAL_ARITH_TAC;
|miz}));;
(* }}} *)


let ROL_COVERS rol_thm =
  let pts = dest_list (snd(dest_comb(concl rol_thm))) in
  if length pts = 1 then ISPEC (hd pts) lem else
  let thms = rol_thms rol_thm in
  let thms' = map (MATCH_MP lem2) thms in
  let base = ISPEC (hd pts) lem in
    itlist (fun x y -> ONCE_REWRITE_RULE[MATCH_MP lem2 x] y) (rev thms) base;;

(*
ROL_COVERS (ASSUME `real_ordered_list [x; y; z]`)
ROL_COVERS (ASSUME `real_ordered_list [x; y]`)
ROL_COVERS (ASSUME `real_ordered_list [x]`)

*)

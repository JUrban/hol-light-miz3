let le_lem = prove_by_refinement(
 `(!y. y <= Y ==> P y) ==>
  (!y. y < Y ==> P y) /\
  (!y. (y = Y) ==> P y)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/dedmatrix_thms.ml:1:4:le_lem:0", {miz|parameter Y be real;
parameter P be real->bool;
(!(y:real).
     (real_le:real->real->bool) (y:real) (Y:real)
     ==> (P:real->bool) (y:real))
==> (!(y:real).
         (real_lt:real->real->bool) (y:real) (Y:real)
         ==> (P:real->bool) (y:real)) /\
    (!(y:real). (y:real) = (Y:real) ==> (P:real->bool) (y:real)) [1]
proof
  !(y:real).
      (real_lt:real->real->bool) (y:real) (Y:real)
      ==> (!(y:real).
               (real_le:real->real->bool) (y:real) (Y:real)
               ==> (P:real->bool) (y:real))
      ==> (P:real->bool) (y:real) [2]
  proof
    let y be real;
    assume (real_lt:real->real->bool) (y:real) (Y:real) [3];
    assume !(y:real).
               (real_le:real->real->bool) (y:real) (Y:real)
               ==> (P:real->bool) (y:real) [4];
    (real_lt:real->real->bool) (y:real) (Y:real)
    ==> (real_le:real->real->bool) (y:real) (Y:real) [5]
      by MIZ3_HOL_CONTEXT [""] (REAL_ARITH_TAC),4;
    (real_le:real->real->bool) (y:real) (Y:real) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM MP_TAC),4,3,5;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,3,6;
  !(y:real).
      (y:real) = (Y:real)
      ==> (!(y:real).
               (real_le:real->real->bool) (y:real) (Y:real)
               ==> (P:real->bool) (y:real))
      ==> (P:real->bool) (y:real) [7]
  proof
    let y be real;
    assume (y:real) = (Y:real) [8];
    assume !(y:real).
               (real_le:real->real->bool) (y:real) (Y:real)
               ==> (P:real->bool) (y:real) [9];
    (y:real) = (Y:real)
    ==> (real_le:real->real->bool) (y:real) (Y:real) [10]
      by MIZ3_HOL_CONTEXT [""] (REAL_ARITH_TAC),9;
    (real_le:real->real->bool) (y:real) (Y:real) [11]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM MP_TAC),9,8,10;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),9,8,11;
qed by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,7;
|miz}))]);;
(* }}} *)


let lt_int_lem = prove_by_refinement(
 `(!y. y < Y ==> P y) ==> X < Y ==>
  (!y. X < y /\ y < Y ==> P y)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/dedmatrix_thms.ml:16:4:lt_int_lem:0", {miz|parameter X Y be real;
parameter P be real->bool;
(forall y. y < Y ==> P y)
==> X < Y
==> (forall y. X < y /\ y < Y ==> P y)
proof
  assume forall y. y < Y ==> P y [hyp];
  assume X < Y [hyp2];
  let y be real;
  assume X < y /\ y < Y [hyp3];
  X < y [part] by MESON_TAC, hyp3;
  y < Y [part2] by MESON_TAC, hyp3;
qed by (FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC), hyp, hyp2, part, part2;
|miz}))]);;
(* }}} *)

let ge_lem = prove_by_refinement(
 `(!y. Y <= y ==> P y) ==>
  (!y. Y < y ==> P y) /\
  (!y. (y = Y) ==> P y)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/dedmatrix_thms.ml:27:4:ge_lem:0", {miz|parameter Y be real;
parameter P be real->bool;
(!(y:real).
     (real_le:real->real->bool) (Y:real) (y:real)
     ==> (P:real->bool) (y:real))
==> (!(y:real).
         (real_lt:real->real->bool) (Y:real) (y:real)
         ==> (P:real->bool) (y:real)) /\
    (!(y:real). (y:real) = (Y:real) ==> (P:real->bool) (y:real)) [1]
proof
  !(y:real).
      (real_lt:real->real->bool) (Y:real) (y:real)
      ==> (!(y:real).
               (real_le:real->real->bool) (Y:real) (y:real)
               ==> (P:real->bool) (y:real))
      ==> (P:real->bool) (y:real) [2]
  proof
    let y be real;
    assume (real_lt:real->real->bool) (Y:real) (y:real) [3];
    assume !(y:real).
               (real_le:real->real->bool) (Y:real) (y:real)
               ==> (P:real->bool) (y:real) [4];
    (real_lt:real->real->bool) (Y:real) (y:real)
    ==> (real_le:real->real->bool) (Y:real) (y:real) [5]
      by MIZ3_HOL_CONTEXT [""] (REAL_ARITH_TAC),4;
    (real_le:real->real->bool) (Y:real) (y:real) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM MP_TAC),4,3,5;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,3,6;
  !(y:real).
      (y:real) = (Y:real)
      ==> (!(y:real).
               (real_le:real->real->bool) (Y:real) (y:real)
               ==> (P:real->bool) (y:real))
      ==> (P:real->bool) (y:real) [7]
  proof
    let y be real;
    assume (y:real) = (Y:real) [8];
    assume !(y:real).
               (real_le:real->real->bool) (Y:real) (y:real)
               ==> (P:real->bool) (y:real) [9];
    (y:real) = (Y:real)
    ==> (real_le:real->real->bool) (Y:real) (y:real) [10]
      by MIZ3_HOL_CONTEXT [""] (REAL_ARITH_TAC),9;
    (real_le:real->real->bool) (Y:real) (y:real) [11]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM MP_TAC),9,8,10;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),9,8,11;
qed by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,7;
|miz}))]);;
(* }}} *)

let gt_int_lem = prove_by_refinement(
 `(!y. Y < y ==> P y) ==> Y < X ==>
  (!y. Y < y /\ y < X ==> P y)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/dedmatrix_thms.ml:41:4:gt_int_lem:0", {miz|parameter Y X be real;
parameter P be real->bool;
(forall y. Y < y ==> P y)
==> Y < X
==> (forall y. Y < y /\ y < X ==> P y)
proof
  assume forall y. Y < y ==> P y [hyp];
  assume Y < X [hyp2];
  let y be real;
  assume Y < y /\ y < X [hyp3];
  Y < y [part] by MESON_TAC, hyp3;
  y < X [part2] by MESON_TAC, hyp3;
qed by (FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC), hyp, hyp2, part, part2;
|miz}))]);;
(* }}} *)

let rest_lt_lem = prove_by_refinement(
  `Y < X ==> (!x. x < X ==> P x) ==> (!x. x < Y ==> P x)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/dedmatrix_thms.ml:52:4:rest_lt_lem:0", {miz|parameter X Y be real;
parameter P be real->bool;
Y < X ==> (forall x. x < X ==> P x) ==> (forall x. x < Y ==> P x)
proof
  assume Y < X [hyp];
  assume forall x. x < X ==> P x [hyp2];
  let x be real;
  assume x < Y [hyp3];
qed by (FIRST_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC [REAL_LT_TRANS; real_gt]), hyp, hyp2, hyp3;
|miz}))]);;
(* }}} *)

let rest_gt_lem = prove_by_refinement(
  `X < Y ==> (!x. X < x ==> P x) ==> (!x. Y < x ==> P x)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/dedmatrix_thms.ml:62:4:rest_gt_lem:0", {miz|parameter X Y be real;
parameter P be real->bool;
X < Y ==> (forall x. X < x ==> P x) ==> (forall x. Y < x ==> P x)
proof
  assume X < Y [hyp];
  assume forall x. X < x ==> P x [hyp2];
  let x be real;
  assume Y < x [hyp3];
qed by (FIRST_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC [REAL_LT_TRANS; real_gt]), hyp, hyp2, hyp3;
|miz}))]);;
(* }}} *)

let rest_eq_lt_lem = prove_by_refinement(
  `Y < X ==> (!x. x < X ==> P x) ==> (!x. (x = Y) ==> P x)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/dedmatrix_thms.ml:72:4:rest_eq_lt_lem:0", {miz|parameter X Y be real;
parameter P be real->bool;
Y < X ==> (forall x. x < X ==> P x) ==> (forall x. x = Y ==> P x)
proof
  assume Y < X [hyp];
  assume forall x. x < X ==> P x [hyp2];
  let x be real;
  assume x = Y [hyp3];
qed by (FIRST_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC [REAL_LT_TRANS]), hyp, hyp2, hyp3;
|miz}))]);;
(* }}} *)

let rest_eq_gt_lem = prove_by_refinement(
  `X < Y ==> (!x. X < x ==> P x) ==> (!x. (x = Y) ==> P x)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/dedmatrix_thms.ml:82:4:rest_eq_gt_lem:0", {miz|parameter X Y be real;
parameter P be real->bool;
X < Y ==> (forall x. X < x ==> P x) ==> (forall x. x = Y ==> P x)
proof
  assume X < Y [hyp];
  assume forall x. X < x ==> P x [hyp2];
  let x be real;
  assume x = Y [hyp3];
qed by (FIRST_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC [REAL_LT_TRANS]), hyp, hyp2, hyp3;
|miz}))]);;
(* }}} *)

let rest_int_lt_lem = prove_by_refinement(
  `Y < X ==> (!x. x < X ==> P x) ==> (!x. Y < x /\ x < X ==> P x)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/dedmatrix_thms.ml:92:4:rest_int_lt_lem:0", {miz|parameter Y X be real;
parameter P be real->bool;
Y < X
==> (forall x. x < X ==> P x)
==> (forall x. Y < x /\ x < X ==> P x)
proof
  assume Y < X [hyp];
  assume forall x. x < X ==> P x [hyp2];
  let x be real;
  assume Y < x /\ x < X [hyp3];
  Y < x [part] by MESON_TAC, hyp3;
  x < X [part2] by MESON_TAC, hyp3;
qed by (FIRST_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC [REAL_LT_TRANS]), hyp, hyp2, part, part2;
|miz}))]);;
(* }}} *)

let rest_int_gt_lem = prove_by_refinement(
  `X < Y ==> (!x. X < x ==> P x) ==> (!x. X < x /\ x < Y ==> P x)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/dedmatrix_thms.ml:102:4:rest_int_gt_lem:0", {miz|parameter X Y be real;
parameter P be real->bool;
X < Y
==> (forall x. X < x ==> P x)
==> (forall x. X < x /\ x < Y ==> P x)
proof
  assume X < Y [hyp];
  assume forall x. X < x ==> P x [hyp2];
  let x be real;
  assume X < x /\ x < Y [hyp3];
  X < x [part] by MESON_TAC, hyp3;
  x < Y [part2] by MESON_TAC, hyp3;
qed by (FIRST_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC [REAL_LT_TRANS]), hyp, hyp2, part, part2;
|miz}))]);;
(* }}} *)


let INTERPSIGN_SUBSET = prove_by_refinement(
  `!P Q p s. interpsign P p s  /\ Q SUBSET P ==> interpsign Q p s`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/dedmatrix_thms.ml:113:4:INTERPSIGN_SUBSET:0", {miz|!(P:real->bool) (Q:real->bool) (p:real->real) (s:sign).
    (interpsign:(real->bool)->(real->real)->sign->bool) (P:real->bool)
    (p:real->real)
    (s:sign) /\
    (Q:real->bool) SUBSET (P:real->bool)
    ==> (interpsign:(real->bool)->(real->real)->sign->bool)
        (Q:real->bool)
        (p:real->real)
        (s:sign) [1]
proof
  !(P:real->bool) (Q:real->bool) (p:real->real) (s:sign).
      (interpsign:(real->bool)->(real->real)->sign->bool)
      (P:real->bool)
      (p:real->real)
      (s:sign) /\
      (!(x:real). (Q:real->bool) (x:real) ==> (P:real->bool) (x:real))
      ==> (interpsign:(real->bool)->(real->real)->sign->bool)
          (Q:real->bool)
          (p:real->real)
          (s:sign) [2]
  proof
    let P Q be real->bool;
    let p be real->real;
    let s be sign;
    (!(x:real).
     (P:real->bool) (x:real)
     ==> (real_gt:real->real->bool) ((p:real->real) (x:real))
         ((real_of_num:num->real)0)) /\
    (!(x:real). (Q:real->bool) (x:real) ==> (P:real->bool) (x:real))
    ==> (!(x:real).
         (Q:real->bool) (x:real)
         ==> (real_gt:real->real->bool) ((p:real->real) (x:real))
             ((real_of_num:num->real)0)) [3] by MESON_TAC [];
    (interpsign:(real->bool)->(real->real)->sign->bool) (P:real->bool)
    (p:real->real)
    (Pos:sign) /\
    (!(x:real). (Q:real->bool) (x:real) ==> (P:real->bool) (x:real))
    ==> (interpsign:(real->bool)->(real->real)->sign->bool)
        (Q:real->bool)
        (p:real->real)
        (Pos:sign) [4]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [interpsign]),3;
    (!(x:real).
         (P:real->bool) (x:real)
         ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
             ((real_of_num:num->real)0)) /\
    (!(x:real). (Q:real->bool) (x:real) ==> (P:real->bool) (x:real))
    ==> (!(x:real).
             (Q:real->bool) (x:real)
             ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
                 ((real_of_num:num->real)0)) [5] from MESON_TAC [];
    (interpsign:(real->bool)->(real->real)->sign->bool) (P:real->bool)
    (p:real->real)
    (Neg:sign) /\
    (!(x:real). (Q:real->bool) (x:real) ==> (P:real->bool) (x:real))
    ==> (interpsign:(real->bool)->(real->real)->sign->bool)
        (Q:real->bool)
        (p:real->real)
        (Neg:sign) [6]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [interpsign]),5;
    (!(x:real).
         (P:real->bool) (x:real)
         ==> (p:real->real) (x:real) = (real_of_num:num->real)0) /\
    (!(x:real). (Q:real->bool) (x:real) ==> (P:real->bool) (x:real))
    ==> (!(x:real).
             (Q:real->bool) (x:real)
             ==> (p:real->real) (x:real) = (real_of_num:num->real)0) [7]
      from MESON_TAC [];
    (interpsign:(real->bool)->(real->real)->sign->bool) (P:real->bool)
    (p:real->real)
    (Zero:sign) /\
    (!(x:real). (Q:real->bool) (x:real) ==> (P:real->bool) (x:real))
    ==> (interpsign:(real->bool)->(real->real)->sign->bool)
        (Q:real->bool)
        (p:real->real)
        (Zero:sign) [8]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [interpsign]),7;
    (!(x:real).
         (P:real->bool) (x:real)
         ==> (p:real->real) (x:real) <> (real_of_num:num->real)0) /\
    (!(x:real). (Q:real->bool) (x:real) ==> (P:real->bool) (x:real))
    ==> (!(x:real).
             (Q:real->bool) (x:real)
             ==> (p:real->real) (x:real) <> (real_of_num:num->real)0) [9]
      from MESON_TAC [];
    (interpsign:(real->bool)->(real->real)->sign->bool) (P:real->bool)
    (p:real->real)
    (Nonzero:sign) /\
    (!(x:real). (Q:real->bool) (x:real) ==> (P:real->bool) (x:real))
    ==> (interpsign:(real->bool)->(real->real)->sign->bool)
        (Q:real->bool)
        (p:real->real)
        (Nonzero:sign) [10]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [interpsign]),9;
    (interpsign:(real->bool)->(real->real)->sign->bool) (P:real->bool)
    (p:real->real)
    (Unknown:sign) /\
    (!(x:real). (Q:real->bool) (x:real) ==> (P:real->bool) (x:real))
    ==> (interpsign:(real->bool)->(real->real)->sign->bool)
        (Q:real->bool)
        (p:real->real)
        (Unknown:sign) [11] from REWRITE_TAC [interpsign];
  qed
    by MIZ3_HOL_BRANCHES [] 5 (STRUCT_CASES_TAC (ISPEC (parse_term "s:sign") SIGN_CASES)),4,6,8,10,11;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SUBSET; IN]),2;
|miz}))]);;
(* }}} *)

let INTERPSIGNS_SUBSET = prove_by_refinement(
  `!P Q ps ss. interpsigns ps P ss  /\ Q SUBSET P ==> interpsigns ps Q ss`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/dedmatrix_thms.ml:124:4:INTERPSIGNS_SUBSET:0", {miz|!(P:real->bool) (Q:real->bool) (ps:(real->real)list) 
    (ss:(sign)list).
    (interpsigns:(real->real)list->(real->bool)->(sign)list->bool)
    (ps:(real->real)list)
    (P:real->bool)
    (ss:(sign)list) /\
    (Q:real->bool) SUBSET (P:real->bool)
    ==> (interpsigns:(real->real)list->(real->bool)->(sign)list->bool)
        (ps:(real->real)list)
        (Q:real->bool)
        (ss:(sign)list) [1]
proof
  !(P:real->bool) (Q:real->bool) (ps:(real->real)list) 
      (ss:(sign)list).
      (interpsigns:(real->real)list->(real->bool)->(sign)list->bool)
      (ps:(real->real)list)
      (P:real->bool)
      (ss:(sign)list) /\
      (!(x:real). (Q:real->bool) (x:real) ==> (P:real->bool) (x:real))
      ==> (interpsigns:(real->real)list->(real->bool)->(sign)list->bool)
          (ps:(real->real)list)
          (Q:real->bool)
          (ss:(sign)list) [2]
  proof
    let P Q be real->bool;
    (interpsigns:(real->real)list->(real->bool)->(sign)list->bool) []
    (P:real->bool)
    [] /\
    (!(x:real). (Q:real->bool) (x:real) ==> (P:real->bool) (x:real))
    ==> (interpsigns:(real->real)list->(real->bool)->(sign)list->bool)
        []
        (Q:real->bool)
        [] [3] by REWRITE_TAC [ALL2; interpsigns; interpsign];
    !(h:sign) (t:(sign)list).
        ((interpsigns:(real->real)list->(real->bool)->(sign)list->bool)
         []
         (P:real->bool)
         (t:(sign)list) /\
         (!(x:real).
              (Q:real->bool) (x:real) ==> (P:real->bool) (x:real))
         ==> (interpsigns:(real->real)list->(real->bool)->(sign)list->bool)
             []
             (Q:real->bool)
             (t:(sign)list))
        ==> (interpsigns:(real->real)list->(real->bool)->(sign)list->bool)
            []
            (P:real->bool)
            ((CONS:sign->(sign)list->(sign)list) (h:sign)
            (t:(sign)list)) /\
            (!(x:real).
                 (Q:real->bool) (x:real) ==> (P:real->bool) (x:real))
        ==> (interpsigns:(real->real)list->(real->bool)->(sign)list->bool)
            []
            (Q:real->bool)
            ((CONS:sign->(sign)list->(sign)list) (h:sign)
            (t:(sign)list)) [4]
    proof
      let h be sign;
      let t be (sign)list;
      assume (interpsigns:(real->real)list->(real->bool)->(sign)list->bool)
             []
             (P:real->bool)
             (t:(sign)list) /\
             (!(x:real).
                  (Q:real->bool) (x:real) ==> (P:real->bool) (x:real))
             ==> (interpsigns:(real->real)list->(real->bool)->(sign)list->bool)
                 []
                 (Q:real->bool)
                 (t:(sign)list) [5];
    qed
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [ALL2; interpsigns; interpsign]),5;
    !(ss:(sign)list).
        (interpsigns:(real->real)list->(real->bool)->(sign)list->bool)
        []
        (P:real->bool)
        (ss:(sign)list) /\
        (!(x:real).
             (Q:real->bool) (x:real) ==> (P:real->bool) (x:real))
        ==> (interpsigns:(real->real)list->(real->bool)->(sign)list->bool)
            []
            (Q:real->bool)
            (ss:(sign)list) [6]
      by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),3,4;
    !(h:real->real) (t:(real->real)list).
        (!(ss:(sign)list).
             (interpsigns:(real->real)list->(real->bool)->(sign)list->bool)
             (t:(real->real)list)
             (P:real->bool)
             (ss:(sign)list) /\
             (!(x:real).
                  (Q:real->bool) (x:real) ==> (P:real->bool) (x:real))
             ==> (interpsigns:(real->real)list->(real->bool)->(sign)list->bool)
                 (t:(real->real)list)
                 (Q:real->bool)
                 (ss:(sign)list))
        ==> (!(ss:(sign)list).
                 (interpsigns:(real->real)list->(real->bool)->(sign)list->bool)
                 ((CONS:(real->real)->(real->real)list->(real->real)list)
                  (h:real->real)
                 (t:(real->real)list))
                 (P:real->bool)
                 (ss:(sign)list) /\
                 (!(x:real).
                      (Q:real->bool) (x:real)
                      ==> (P:real->bool) (x:real))
                 ==> (interpsigns:(real->real)list->(real->bool)->(sign)list->bool)
                     ((CONS:(real->real)->(real->real)list->(real->real)list)
                      (h:real->real)
                     (t:(real->real)list))
                     (Q:real->bool)
                     (ss:(sign)list)) [7]
    proof
      let h be real->real;
      let t be (real->real)list;
      assume !(ss:(sign)list).
                 (interpsigns:(real->real)list->(real->bool)->(sign)list->bool)
                 (t:(real->real)list)
                 (P:real->bool)
                 (ss:(sign)list) /\
                 (!(x:real).
                      (Q:real->bool) (x:real)
                      ==> (P:real->bool) (x:real))
                 ==> (interpsigns:(real->real)list->(real->bool)->(sign)list->bool)
                     (t:(real->real)list)
                     (Q:real->bool)
                     (ss:(sign)list) [8];
      (interpsigns:(real->real)list->(real->bool)->(sign)list->bool)
      ((CONS:(real->real)->(real->real)list->(real->real)list)
       (h:real->real)
      (t:(real->real)list))
      (P:real->bool)
      [] /\
      (!(x:real). (Q:real->bool) (x:real) ==> (P:real->bool) (x:real))
      ==> (interpsigns:(real->real)list->(real->bool)->(sign)list->bool)
          ((CONS:(real->real)->(real->real)list->(real->real)list)
           (h:real->real)
          (t:(real->real)list))
          (Q:real->bool)
          [] [9]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [ALL2; interpsigns; interpsign]),8;
      !(h':sign) (t':(sign)list).
          ((interpsigns:(real->real)list->(real->bool)->(sign)list->bool)
           ((CONS:(real->real)->(real->real)list->(real->real)list)
            (h:real->real)
           (t:(real->real)list))
           (P:real->bool)
           (t':(sign)list) /\
           (!(x:real).
                (Q:real->bool) (x:real) ==> (P:real->bool) (x:real))
           ==> (interpsigns:(real->real)list->(real->bool)->(sign)list->bool)
               ((CONS:(real->real)->(real->real)list->(real->real)list)
                (h:real->real)
               (t:(real->real)list))
               (Q:real->bool)
               (t':(sign)list))
          ==> (interpsigns:(real->real)list->(real->bool)->(sign)list->bool)
              ((CONS:(real->real)->(real->real)list->(real->real)list)
               (h:real->real)
              (t:(real->real)list))
              (P:real->bool)
              ((CONS:sign->(sign)list->(sign)list) (h':sign)
              (t':(sign)list)) /\
              (!(x:real).
                   (Q:real->bool) (x:real) ==> (P:real->bool) (x:real))
          ==> (interpsigns:(real->real)list->(real->bool)->(sign)list->bool)
              ((CONS:(real->real)->(real->real)list->(real->real)list)
               (h:real->real)
              (t:(real->real)list))
              (Q:real->bool)
              ((CONS:sign->(sign)list->(sign)list) (h':sign)
              (t':(sign)list)) [10]
      proof
        let h' be sign;
        let t' be (sign)list;
        assume (interpsigns:(real->real)list->(real->bool)->(sign)list->bool)
               ((CONS:(real->real)->(real->real)list->(real->real)list)
                (h:real->real)
               (t:(real->real)list))
               (P:real->bool)
               (t':(sign)list) /\
               (!(x:real).
                    (Q:real->bool) (x:real) ==> (P:real->bool) (x:real))
               ==> (interpsigns:(real->real)list->(real->bool)->(sign)list->bool)
                   ((CONS:(real->real)->(real->real)list->(real->real)list)
                    (h:real->real)
                   (t:(real->real)list))
                   (Q:real->bool)
                   (t':(sign)list) [11];
        (!(x:real).
             (Q:real->bool) (x:real) ==> (P:real->bool) (x:real))
        ==> (ALL2:((real->real)->sign->bool)->(real->real)list->(sign)list->bool)
            ((interpsign:(real->bool)->(real->real)->sign->bool)
            (P:real->bool))
            (t:(real->real)list)
            (t':(sign)list)
        ==> (interpsign:(real->bool)->(real->real)->sign->bool)
            (P:real->bool)
            (h:real->real)
            (h':sign)
        ==> (interpsign:(real->bool)->(real->real)->sign->bool)
            (Q:real->bool)
            (h:real->real)
            (h':sign) [12]
        proof
          assume !(x:real).
                     (Q:real->bool) (x:real)
                     ==> (P:real->bool) (x:real) [13];
          assume (ALL2:((real->real)->sign->bool)->(real->real)list->(sign)list->bool)
                 ((interpsign:(real->bool)->(real->real)->sign->bool)
                 (P:real->bool))
                 (t:(real->real)list)
                 (t':(sign)list) [14];
          assume (interpsign:(real->bool)->(real->real)->sign->bool)
                 (P:real->bool)
                 (h:real->real)
                 (h':sign) [15];
          ?(P:real->bool).
              (interpsign:(real->bool)->(real->real)->sign->bool)
              (P:real->bool)
              (h:real->real)
              (h':sign) /\
              (Q:real->bool) SUBSET (P:real->bool) [16]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [SUBSET; IN]),8,11,15,14,13;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTERPSIGN_SUBSET),8,11,15,14,13,16;
        (!(x:real).
             (Q:real->bool) (x:real) ==> (P:real->bool) (x:real))
        ==> (ALL2:((real->real)->sign->bool)->(real->real)list->(sign)list->bool)
            ((interpsign:(real->bool)->(real->real)->sign->bool)
            (P:real->bool))
            (t:(real->real)list)
            (t':(sign)list)
        ==> (interpsign:(real->bool)->(real->real)->sign->bool)
            (P:real->bool)
            (h:real->real)
            (h':sign)
        ==> (ALL2:((real->real)->sign->bool)->(real->real)list->(sign)list->bool)
            ((interpsign:(real->bool)->(real->real)->sign->bool)
            (Q:real->bool))
            (t:(real->real)list)
            (t':(sign)list) [17]
        proof
          assume !(x:real).
                     (Q:real->bool) (x:real)
                     ==> (P:real->bool) (x:real) [18];
          assume (ALL2:((real->real)->sign->bool)->(real->real)list->(sign)list->bool)
                 ((interpsign:(real->bool)->(real->real)->sign->bool)
                 (P:real->bool))
                 (t:(real->real)list)
                 (t':(sign)list) [19];
          assume (interpsign:(real->bool)->(real->real)->sign->bool)
                 (P:real->bool)
                 (h:real->real)
                 (h':sign) [20];
          (!(x:real).
               (Q:real->bool) (x:real) ==> (P:real->bool) (x:real))
          ==> (ALL2:((real->real)->sign->bool)->(real->real)list->(sign)list->bool)
              ((interpsign:(real->bool)->(real->real)->sign->bool)
              (P:real->bool))
              (t:(real->real)list)
              (t':(sign)list)
          ==> (interpsign:(real->bool)->(real->real)->sign->bool)
              (P:real->bool)
              (h:real->real)
              (h':sign)
          ==> ((ALL2:((real->real)->sign->bool)->(real->real)list->(sign)list->bool)
               ((interpsign:(real->bool)->(real->real)->sign->bool)
               (P:real->bool))
               ((CONS:(real->real)->(real->real)list->(real->real)list)
                (h:real->real)
               (t:(real->real)list))
               (t':(sign)list) /\
               (!(x:real).
                    (Q:real->bool) (x:real) ==> (P:real->bool) (x:real))
               ==> (ALL2:((real->real)->sign->bool)->(real->real)list->(sign)list->bool)
                   ((interpsign:(real->bool)->(real->real)->sign->bool)
                   (Q:real->bool))
                   ((CONS:(real->real)->(real->real)list->(real->real)list)
                    (h:real->real)
                   (t:(real->real)list))
                   (t':(sign)list))
          ==> (!(ss:(sign)list).
                   (ALL2:((real->real)->sign->bool)->(real->real)list->(sign)list->bool)
                   ((interpsign:(real->bool)->(real->real)->sign->bool)
                   (P:real->bool))
                   (t:(real->real)list)
                   (ss:(sign)list) /\
                   (!(x:real).
                        (Q:real->bool) (x:real)
                        ==> (P:real->bool) (x:real))
                   ==> (ALL2:((real->real)->sign->bool)->(real->real)list->(sign)list->bool)
                       ((interpsign:(real->bool)->(real->real)->sign->bool)
                       (Q:real->bool))
                       (t:(real->real)list)
                       (ss:(sign)list))
          ==> (ALL2:((real->real)->sign->bool)->(real->real)list->(sign)list->bool)
              ((interpsign:(real->bool)->(real->real)->sign->bool)
              (Q:real->bool))
              (t:(real->real)list)
              (t':(sign)list) [21]
          proof
            assume !(x:real).
                       (Q:real->bool) (x:real)
                       ==> (P:real->bool) (x:real) [22];
            assume (ALL2:((real->real)->sign->bool)->(real->real)list->(sign)list->bool)
                   ((interpsign:(real->bool)->(real->real)->sign->bool)
                   (P:real->bool))
                   (t:(real->real)list)
                   (t':(sign)list) [23];
            assume (interpsign:(real->bool)->(real->real)->sign->bool)
                   (P:real->bool)
                   (h:real->real)
                   (h':sign) [24];
            assume (ALL2:((real->real)->sign->bool)->(real->real)list->(sign)list->bool)
                   ((interpsign:(real->bool)->(real->real)->sign->bool)
                   (P:real->bool))
                   ((CONS:(real->real)->(real->real)list->(real->real)list)
                    (h:real->real)
                   (t:(real->real)list))
                   (t':(sign)list) /\
                   (!(x:real).
                        (Q:real->bool) (x:real)
                        ==> (P:real->bool) (x:real))
                   ==> (ALL2:((real->real)->sign->bool)->(real->real)list->(sign)list->bool)
                       ((interpsign:(real->bool)->(real->real)->sign->bool)
                       (Q:real->bool))
                       ((CONS:(real->real)->(real->real)list->(real->real)list)
                        (h:real->real)
                       (t:(real->real)list))
                       (t':(sign)list) [25];
            assume !(ss:(sign)list).
                       (ALL2:((real->real)->sign->bool)->(real->real)list->(sign)list->bool)
                       ((interpsign:(real->bool)->(real->real)->sign->bool)
                       (P:real->bool))
                       (t:(real->real)list)
                       (ss:(sign)list) /\
                       (!(x:real).
                            (Q:real->bool) (x:real)
                            ==> (P:real->bool) (x:real))
                       ==> (ALL2:((real->real)->sign->bool)->(real->real)list->(sign)list->bool)
                           ((interpsign:(real->bool)->(real->real)->sign->bool)
                           (Q:real->bool))
                           (t:(real->real)list)
                           (ss:(sign)list) [26];
            (ALL2:((real->real)->sign->bool)->(real->real)list->(sign)list->bool)
            ((interpsign:(real->bool)->(real->real)->sign->bool)
            (P:real->bool))
            (t:(real->real)list)
            (t':(sign)list) /\
            (!(x:real).
                 (Q:real->bool) (x:real) ==> (P:real->bool) (x:real)) [27]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),26,25,24,23,22;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),26,25,24,23,22,27;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_ASSUMS [ALL2; interpsigns; interpsign]),8,11,20,19,18,21;
        ((interpsign:(real->bool)->(real->real)->sign->bool)
         (P:real->bool)
         (h:real->real)
         (h':sign) /\
         (ALL2:((real->real)->sign->bool)->(real->real)list->(sign)list->bool)
         ((interpsign:(real->bool)->(real->real)->sign->bool)
         (P:real->bool))
         (t:(real->real)list)
         (t':(sign)list)) /\
        (!(x:real).
             (Q:real->bool) (x:real) ==> (P:real->bool) (x:real))
        ==> (interpsign:(real->bool)->(real->real)->sign->bool)
            (Q:real->bool)
            (h:real->real)
            (h':sign) /\
            (ALL2:((real->real)->sign->bool)->(real->real)list->(sign)list->bool)
            ((interpsign:(real->bool)->(real->real)->sign->bool)
            (Q:real->bool))
            (t:(real->real)list)
            (t':(sign)list) [28]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (REPEAT STRIP_TAC),8,11,12,17;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ALL2; interpsigns; interpsign]),8,11,28;
    qed by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),8,9,10;
  qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),6,7;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SUBSET; IN]),2;
|miz}))]);;
(* }}} *)

let NOPOINT_LEM = prove_by_refinement(
  `!pl sl. interpsigns pl (\x. T) sl  ==>
   (interpsigns pl (\x. x < &0) sl  /\
    interpsigns pl (\x. x = &0) sl  /\
    interpsigns pl (\x. &0 < x) sl)`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/dedmatrix_thms.ml:147:4:NOPOINT_LEM:0", {miz|!(pl:(real->real)list) (sl:(sign)list).
    (interpsigns:(real->real)list->(real->bool)->(sign)list->bool)
    (pl:(real->real)list)
    (\(x:real). (T:bool))
    (sl:(sign)list)
    ==> (interpsigns:(real->real)list->(real->bool)->(sign)list->bool)
        (pl:(real->real)list)
        (\(x:real).
             (real_lt:real->real->bool) (x:real)
             ((real_of_num:num->real)0))
        (sl:(sign)list) /\
        (interpsigns:(real->real)list->(real->bool)->(sign)list->bool)
        (pl:(real->real)list)
        (\(x:real). (x:real) = (real_of_num:num->real)0)
        (sl:(sign)list) /\
        (interpsigns:(real->real)list->(real->bool)->(sign)list->bool)
        (pl:(real->real)list)
        (\(x:real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (x:real))
        (sl:(sign)list) [1]
proof
  !(pl:(real->real)list) (sl:(sign)list).
      (interpsigns:(real->real)list->(real->bool)->(sign)list->bool)
      (pl:(real->real)list)
      (\(x:real). (T:bool))
      (sl:(sign)list)
      ==> (interpsigns:(real->real)list->(real->bool)->(sign)list->bool)
          (pl:(real->real)list)
          (\(x:real).
               (real_lt:real->real->bool) (x:real)
               ((real_of_num:num->real)0))
          (sl:(sign)list) [2]
  proof
    let pl be (real->real)list;
    let sl be (sign)list;
    assume (interpsigns:(real->real)list->(real->bool)->(sign)list->bool)
           (pl:(real->real)list)
           (\(x:real). (T:bool))
           (sl:(sign)list) [3];
    ?(P:real->bool).
        (interpsigns:(real->real)list->(real->bool)->(sign)list->bool)
        (pl:(real->real)list)
        (P:real->bool)
        (sl:(sign)list) /\
        (\(x:real).
             (real_lt:real->real->bool) (x:real)
             ((real_of_num:num->real)0)) SUBSET
        (P:real->bool) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [SUBSET; IN]),3;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC INTERPSIGNS_SUBSET),3,4;
  !(pl:(real->real)list) (sl:(sign)list).
      (interpsigns:(real->real)list->(real->bool)->(sign)list->bool)
      (pl:(real->real)list)
      (\(x:real). (T:bool))
      (sl:(sign)list)
      ==> (interpsigns:(real->real)list->(real->bool)->(sign)list->bool)
          (pl:(real->real)list)
          (\(x:real). (x:real) = (real_of_num:num->real)0)
          (sl:(sign)list) [5]
  proof
    let pl be (real->real)list;
    let sl be (sign)list;
    assume (interpsigns:(real->real)list->(real->bool)->(sign)list->bool)
           (pl:(real->real)list)
           (\(x:real). (T:bool))
           (sl:(sign)list) [6];
    ?(P:real->bool).
        (interpsigns:(real->real)list->(real->bool)->(sign)list->bool)
        (pl:(real->real)list)
        (P:real->bool)
        (sl:(sign)list) /\
        (\(x:real). (x:real) = (real_of_num:num->real)0) SUBSET
        (P:real->bool) [7]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [SUBSET; IN]),6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC INTERPSIGNS_SUBSET),6,7;
  !(pl:(real->real)list) (sl:(sign)list).
      (interpsigns:(real->real)list->(real->bool)->(sign)list->bool)
      (pl:(real->real)list)
      (\(x:real). (T:bool))
      (sl:(sign)list)
      ==> (interpsigns:(real->real)list->(real->bool)->(sign)list->bool)
          (pl:(real->real)list)
          (\(x:real).
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (x:real))
          (sl:(sign)list) [8]
  proof
    let pl be (real->real)list;
    let sl be (sign)list;
    assume (interpsigns:(real->real)list->(real->bool)->(sign)list->bool)
           (pl:(real->real)list)
           (\(x:real). (T:bool))
           (sl:(sign)list) [9];
    ?(P:real->bool).
        (interpsigns:(real->real)list->(real->bool)->(sign)list->bool)
        (pl:(real->real)list)
        (P:real->bool)
        (sl:(sign)list) /\
        (\(x:real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (x:real)) SUBSET
        (P:real->bool) [10]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [SUBSET; IN]),9;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC INTERPSIGNS_SUBSET),9,10;
qed by MIZ3_HOL_BRANCHES [] 3 (REPEAT STRIP_TAC),2,5,8;
|miz}))]);;

(* }}} *)

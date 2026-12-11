(* ========================================================================= *)
(* #61: Ceva's theorem.                                                      *)
(* ========================================================================= *)

needs "Multivariate/convex.ml";;
needs "Examples/sos.ml";;

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* We use the notion of "betweenness".                                       *)
(* ------------------------------------------------------------------------- *)

let BETWEEN_THM = Miz3_inline.prove
 (`between x (a,b) <=>
       ?u. &0 <= u /\ u <= &1 /\ x = u % a + (&1 - u) % b`,
  ("@binding:100/ceva.ml:14:4:BETWEEN_THM:0", {miz|parameter x a b be real^?906322;
between x (a,b) <=>
(exists u. &0 <= u /\ u <= &1 /\ x = u % a + (&1 - u) % b)
proof
  now [sufficient5]
    let u be real;
    thus (&0 <= u /\ u <= &1) /\ x = b + u % (a - b) <=>
    &0 <= u /\ u <= &1 /\ x = u % a + (&1 - u) % b
    proof
      (&0 <= u /\ u <= &1) /\ x = b + u % (a - b) <=>
      (&0 <= u /\ u <= &1) /\ x = u % a + (&1 - u) % b [sufficient6] by (AP_TERM_TAC THEN VECTOR_ARITH_TAC);
    qed by REWRITE_TAC [CONJ_ASSOC], sufficient6;
  end;
  (\u. (&0 <= u /\ u <= &1) /\ x = b + u % (a - b)) =
  (\u. &0 <= u /\ u <= &1 /\ x = u % a + (&1 - u) % b) [sufficient4] by ABS_TAC, sufficient5;
  (exists u. (&0 <= u /\ u <= &1) /\ x = b + u % (a - b)) <=>
  (exists u. &0 <= u /\ u <= &1 /\ x = u % a + (&1 - u) % b) [sufficient3] by AP_TERM_TAC, sufficient4;
  x IN convex hull {b, a} <=>
  (exists u. &0 <= u /\ u <= &1 /\ x = u % a + (&1 - u) % b) [sufficient2] by REWRITE_TAC [CONVEX_HULL_2_ALT; IN_ELIM_THM], sufficient3;
  x IN convex hull {a, b} <=>
  (exists u. &0 <= u /\ u <= &1 /\ x = u % a + (&1 - u) % b) [sufficient] by ONCE_REWRITE_TAC [SET_RULE `{a,b} = {b,a}`], sufficient2;
qed by REWRITE_TAC [BETWEEN_IN_CONVEX_HULL], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Lemmas to reduce geometric concepts to more convenient forms.             *)
(* ------------------------------------------------------------------------- *)

let NORM_CROSS = Miz3_inline.prove
 (`norm(a) * norm(b) * norm(c) = norm(d) * norm(e) * norm(f) <=>
   (a dot a) * (b dot b) * (c dot c) = (d dot d) * (e dot e) * (f dot f)`,
  ("@binding:100/ceva.ml:27:4:NORM_CROSS:0", {miz|parameter a be real^?906375;
parameter b be real^?906380;
parameter c be real^?906382;
parameter d be real^?906387;
parameter e be real^?906392;
parameter f be real^?906394;
((real_mul:real->real->real)
 ((vector_norm:real^?906375->real) (a:real^?906375))
 ((real_mul:real->real->real)
  ((vector_norm:real^?906380->real) (b:real^?906380))
 ((vector_norm:real^?906382->real) (c:real^?906382))) =
 (real_mul:real->real->real)
 ((vector_norm:real^?906387->real) (d:real^?906387))
 ((real_mul:real->real->real)
  ((vector_norm:real^?906392->real) (e:real^?906392))
 ((vector_norm:real^?906394->real) (f:real^?906394)))) =
(real_mul:real->real->real) ((a:real^?906375) dot (a:real^?906375))
((real_mul:real->real->real) ((b:real^?906380) dot (b:real^?906380))
((c:real^?906382) dot (c:real^?906382))) =
(real_mul:real->real->real) ((d:real^?906387) dot (d:real^?906387))
((real_mul:real->real->real) ((e:real^?906392) dot (e:real^?906392))
((f:real^?906394) dot (f:real^?906394))) [1]
proof
  (real_le:real->real->bool) ((real_of_num:num->real)0)
  ((real_mul:real->real->real)
   ((vector_norm:real^?906375->real) (a:real^?906375))
  ((real_mul:real->real->real)
   ((vector_norm:real^?906380->real) (b:real^?906380))
  ((vector_norm:real^?906382->real) (c:real^?906382)))) /\
  (real_le:real->real->bool) ((real_of_num:num->real)0)
  ((real_mul:real->real->real)
   ((vector_norm:real^?906387->real) (d:real^?906387))
  ((real_mul:real->real->real)
   ((vector_norm:real^?906392->real) (e:real^?906392))
  ((vector_norm:real^?906394->real) (f:real^?906394)))) [2]
    by SIMP_TAC [NORM_POS_LE; REAL_LE_MUL];
  ((real_mul:real->real->real)
   ((vector_norm:real^?906375->real) (a:real^?906375))
   ((real_mul:real->real->real)
    ((vector_norm:real^?906380->real) (b:real^?906380))
   ((vector_norm:real^?906382->real) (c:real^?906382))) =
   (real_mul:real->real->real)
   ((vector_norm:real^?906387->real) (d:real^?906387))
   ((real_mul:real->real->real)
    ((vector_norm:real^?906392->real) (e:real^?906392))
   ((vector_norm:real^?906394->real) (f:real^?906394)))) =
  (real_pow:real->num->real)
  ((real_mul:real->real->real)
   ((vector_norm:real^?906375->real) (a:real^?906375))
  ((real_mul:real->real->real)
   ((vector_norm:real^?906380->real) (b:real^?906380))
  ((vector_norm:real^?906382->real) (c:real^?906382))))
  2 =
  (real_pow:real->num->real)
  ((real_mul:real->real->real)
   ((vector_norm:real^?906387->real) (d:real^?906387))
  ((real_mul:real->real->real)
   ((vector_norm:real^?906392->real) (e:real^?906392))
  ((vector_norm:real^?906394->real) (f:real^?906394))))
  2 [3]
    by MIZ3_HOL_BRANCHES [] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"!x y. &0 <= x /\\\\ &0 <= y ==> (x pow 2 = y pow 2 <=> x = y)\"),\n      (then_\n         (then_\n            (then_ (then_ (REPEAT STRIP_TAC) EQ_TAC) (SIMP_TAC [REAL_POW_2]))\n            (REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC\n               (SPECL [parse_term \"x:real\"; parse_term \"y:real\"]\n                  REAL_LT_TOTAL)))\n         (ASM_MESON_TAC [REAL_LT_MUL2; REAL_LT_REFL]))) in\nMATCH_MP_TAC (GSYM lemma)"),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM NORM_POW_2; GSYM REAL_POW_MUL]),3;
|miz}));;

let COLLINEAR = Miz3_inline.prove
 (`!a b c:real^2.
        collinear {a:real^2,b,c} <=>
        ((a$1 - b$1) * (b$2 - c$2) = (a$2 - b$2) * (b$1 - c$1))`,
  ("@binding:100/ceva.ml:39:4:COLLINEAR:0", {miz|!(a:real^2) (b:real^2) (c:real^2).
    (collinear:(real^2->bool)->bool)
    {(a:real^2), (b:real^2), (c:real^2)} =
    (real_mul:real->real->real)
    ((real_sub:real->real->real) ((a:real^2)$1) ((b:real^2)$1))
    ((real_sub:real->real->real) ((b:real^2)$2) ((c:real^2)$2)) =
    (real_mul:real->real->real)
    ((real_sub:real->real->real) ((a:real^2)$2) ((b:real^2)$2))
    ((real_sub:real->real->real) ((b:real^2)$1) ((c:real^2)$1)) [1]
proof
  let a b c be real^2;
  (a:real^2) = (b:real^2)
  ==> (collinear:(real^2->bool)->bool)
      {(a:real^2), (b:real^2), (c:real^2)} =
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((a:real^2)$1) ((b:real^2)$1))
      ((real_sub:real->real->real) ((b:real^2)$2) ((c:real^2)$2)) =
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((a:real^2)$2) ((b:real^2)$2))
      ((real_sub:real->real->real) ((b:real^2)$1) ((c:real^2)$1)) [2]
  proof
    assume (a:real^2) = (b:real^2) [3];
    (collinear:(real^2->bool)->bool) {(b:real^2), (b:real^2), (c:real^2)} [4]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [COLLINEAR_SING; COLLINEAR_2; INSERT_AC]),3;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [REAL_SUB_REFL; REAL_MUL_RZERO; REAL_MUL_LZERO]),3,4;
  ~((a:real^2) = (b:real^2))
  ==> (collinear:(real^2->bool)->bool)
      {(a:real^2), (b:real^2), (c:real^2)} =
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((a:real^2)$1) ((b:real^2)$1))
      ((real_sub:real->real->real) ((b:real^2)$2) ((c:real^2)$2)) =
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((a:real^2)$2) ((b:real^2)$2))
      ((real_sub:real->real->real) ((b:real^2)$1) ((c:real^2)$1)) [5]
  proof
    assume ~((a:real^2) = (b:real^2)) [6];
    !(u:real^2).
    ((b:real^2) IN {(a:real^2), (b:real^2), (c:real^2)} /\
    (c:real^2) IN {(a:real^2), (b:real^2), (c:real^2)}
    ==> (?(c':real).
        (vector_sub:real^2->real^2->real^2) (b:real^2) (c:real^2) =
        (c':real) % (u:real^2)))
    ==> ((a:real^2) IN {(a:real^2), (b:real^2), (c:real^2)} /\
    (b:real^2) IN {(a:real^2), (b:real^2), (c:real^2)}
    ==> (?(c:real).
            (vector_sub:real^2->real^2->real^2) (a:real^2) (b:real^2) =
            (c:real) % (u:real^2)))
    ==> (real_mul:real->real->real)
    ((real_sub:real->real->real) ((a:real^2)$1) ((b:real^2)$1))
    ((real_sub:real->real->real) ((b:real^2)$2) ((c:real^2)$2)) =
    (real_mul:real->real->real)
    ((real_sub:real->real->real) ((a:real^2)$2) ((b:real^2)$2))
    ((real_sub:real->real->real) ((b:real^2)$1) ((c:real^2)$1)) [7]
    proof
      let u be real^2;
      !(c'':real) (c':real).
          (vector_sub:real^2->real^2->real^2) (a:real^2) (b:real^2) =
          (c'':real) % (u:real^2)
          ==> (vector_sub:real^2->real^2->real^2) (b:real^2) (c:real^2) =
              (c':real) % (u:real^2)
          ==> (real_mul:real->real->real)
              ((real_sub:real->real->real) ((a:real^2)$1)
              ((b:real^2)$1))
              ((real_sub:real->real->real) ((b:real^2)$2)
              ((c:real^2)$2)) =
              (real_mul:real->real->real)
              ((real_sub:real->real->real) ((a:real^2)$2)
              ((b:real^2)$2))
              ((real_sub:real->real->real) ((b:real^2)$1)
              ((c:real^2)$1)) [8]
      proof
        let c'' c' be real;
        assume (vector_sub:real^2->real^2->real^2) (a:real^2)
               (b:real^2) =
               (c'':real) % (u:real^2) [9];
        assume (vector_sub:real^2->real^2->real^2) (b:real^2)
               (c:real^2) =
               (c':real) % (u:real^2) [10];
        (real_mul:real->real->real)
        ((real_mul:real->real->real) (c'':real) ((u:real^2)$1))
        ((real_mul:real->real->real) (c':real) ((u:real^2)$2)) =
        (real_mul:real->real->real)
        ((real_mul:real->real->real) (c'':real) ((u:real^2)$2))
        ((real_mul:real->real->real) (c':real) ((u:real^2)$1)) [11]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (REAL_ARITH_TAC),6,10,9;
        (real_mul:real->real->real) (((c'':real) % (u:real^2))$1)
        (((c':real) % (u:real^2))$2) =
        (real_mul:real->real->real) (((c'':real) % (u:real^2))$2)
        (((c':real) % (u:real^2))$1) [12]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [VECTOR_MUL_COMPONENT; DIMINDEX_2; ARITH]),6,10,9,11;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [GSYM VECTOR_SUB_COMPONENT; DIMINDEX_2; ARITH]),6,10,9,12;
      (?(c':real).
           (vector_sub:real^2->real^2->real^2) (b:real^2) (c:real^2) =
           (c':real) % (u:real^2))
      ==> (?(c:real).
               (vector_sub:real^2->real^2->real^2) (a:real^2)
               (b:real^2) =
               (c:real) % (u:real^2))
      ==> (real_mul:real->real->real)
          ((real_sub:real->real->real) ((a:real^2)$1) ((b:real^2)$1))
          ((real_sub:real->real->real) ((b:real^2)$2) ((c:real^2)$2)) =
          (real_mul:real->real->real)
          ((real_sub:real->real->real) ((a:real^2)$2) ((b:real^2)$2))
          ((real_sub:real->real->real) ((b:real^2)$1) ((c:real^2)$1)) [13]
        by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),6,8;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY]),6,13;
    (?(u:real^2).
    !(x:real^2) (y:real^2).
    (x:real^2) IN {(a:real^2), (b:real^2), (c:real^2)} /\
    (y:real^2) IN {(a:real^2), (b:real^2), (c:real^2)}
    ==> (?(c:real).
            (vector_sub:real^2->real^2->real^2) (x:real^2) (y:real^2) =
            (c:real) % (u:real^2)))
    ==> (real_mul:real->real->real)
    ((real_sub:real->real->real) ((a:real^2)$1) ((b:real^2)$1))
    ((real_sub:real->real->real) ((b:real^2)$2) ((c:real^2)$2)) =
    (real_mul:real->real->real)
    ((real_sub:real->real->real) ((a:real^2)$2) ((b:real^2)$2))
    ((real_sub:real->real->real) ((b:real^2)$1) ((c:real^2)$1)) [14]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  (CHOOSE_THEN
     (fun th ->
        then_
          (MP_TAC (SPECL [parse_term "a:real^2"; parse_term "b:real^2"] th))
          (MP_TAC (SPECL [parse_term "b:real^2"; parse_term "c:real^2"] th))))),6,7;
    (real_mul:real->real->real)
    ((real_sub:real->real->real) ((a:real^2)$1) ((b:real^2)$1))
    ((real_sub:real->real->real) ((b:real^2)$2) ((c:real^2)$2)) =
    (real_mul:real->real->real)
    ((real_sub:real->real->real) ((a:real^2)$2) ((b:real^2)$2))
    ((real_sub:real->real->real) ((b:real^2)$1) ((c:real^2)$1))
    ==> (?(u:real^2).
    !(x:real^2) (y:real^2).
       (x:real^2) IN {(a:real^2), (b:real^2), (c:real^2)} /\
       (y:real^2) IN {(a:real^2), (b:real^2), (c:real^2)}
       ==> (?(c:real).
                (vector_sub:real^2->real^2->real^2) (x:real^2)
                (y:real^2) =
                (c:real) % (u:real^2))) [15]
    proof
      assume (real_mul:real->real->real)
             ((real_sub:real->real->real) ((a:real^2)$1)
             ((b:real^2)$1))
             ((real_sub:real->real->real) ((b:real^2)$2)
             ((c:real^2)$2)) =
             (real_mul:real->real->real)
             ((real_sub:real->real->real) ((a:real^2)$2)
             ((b:real^2)$2))
             ((real_sub:real->real->real) ((b:real^2)$1)
             ((c:real^2)$1)) [16];
      !(x:real^2) (y:real^2).
          ((x:real^2) = (a:real^2) \/
           (x:real^2) = (b:real^2) \/
           (x:real^2) = (c:real^2)) /\
          ((y:real^2) = (a:real^2) \/
           (y:real^2) = (b:real^2) \/
           (y:real^2) = (c:real^2))
          ==> (?(c:real).
                   (vector_sub:real^2->real^2->real^2) (x:real^2)
                   (y:real^2) =
                   (c:real) %
                   (vector_sub:real^2->real^2->real^2) (a:real^2)
                   (b:real^2)) [17]
      proof
        let x y be real^2;
        ((x:real^2) = (a:real^2) \/
         (x:real^2) = (b:real^2) \/
         (x:real^2) = (c:real^2)) /\
        ((y:real^2) = (a:real^2) \/
         (y:real^2) = (b:real^2) \/
         (y:real^2) = (c:real^2))
        ==> (?(c:real).
                 (vector_sub:real^2->real^2->real^2) (x:real^2)
                 (y:real^2) =
                 (c:real) %
                 (vector_sub:real^2->real^2->real^2) (a:real^2)
                 (b:real^2)) [18]
        proof
          assume ((x:real^2) = (a:real^2) \/
                  (x:real^2) = (b:real^2) \/
                  (x:real^2) = (c:real^2)) /\
                 ((y:real^2) = (a:real^2) \/
                  (y:real^2) = (b:real^2) \/
                  (y:real^2) = (c:real^2)) [19];
          ~((a:real^2)$1 = (b:real^2)$1)
          ==> (?(c:real).
                   (vector_sub:real^2->real^2->real^2) (x:real^2)
                   (y:real^2) =
                   (c:real) %
                   (vector_sub:real^2->real^2->real^2) (a:real^2)
                   (b:real^2)) [20]
          proof
            assume ~((a:real^2)$1 = (b:real^2)$1) [21];
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((a:real^2)$1) ((b:real^2)$1))
            ((real_sub:real->real->real) ((b:real^2)$2) ((c:real^2)$2)) =
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((a:real^2)$2) ((b:real^2)$2))
            ((real_sub:real->real->real) ((b:real^2)$1) ((c:real^2)$1))
            ==> ~((a:real^2)$1 = (b:real^2)$1)
            ==> ~((real_sub:real->real->real) ((a:real^2)$1)
                  ((b:real^2)$1) =
                  (real_of_num:num->real)0) /\
                (real_mul:real->real->real)
                ((real_sub:real->real->real) ((a:real^2)$2)
                ((a:real^2)$2))
                ((real_sub:real->real->real) ((a:real^2)$1)
                ((b:real^2)$1)) =
                (real_mul:real->real->real)
                ((real_sub:real->real->real) ((a:real^2)$1)
                ((a:real^2)$1))
                ((real_sub:real->real->real) ((a:real^2)$2)
                ((b:real^2)$2)) [22] from CONV_TAC REAL_FIELD;
            ~((real_sub:real->real->real) ((a:real^2)$1) ((b:real^2)$1) =
              (real_of_num:num->real)0) /\
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((a:real^2)$2) ((a:real^2)$2))
            ((real_sub:real->real->real) ((a:real^2)$1) ((b:real^2)$1)) =
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((a:real^2)$1) ((a:real^2)$1))
            ((real_sub:real->real->real) ((a:real^2)$2) ((b:real^2)$2)) [23]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),16,21,22;
            ?(c:real).
                (real_sub:real->real->real) ((a:real^2)$1)
                ((a:real^2)$1) =
                (real_mul:real->real->real) (c:real)
                ((real_sub:real->real->real) ((a:real^2)$1)
                ((b:real^2)$1)) /\
                (real_sub:real->real->real) ((a:real^2)$2)
                ((a:real^2)$2) =
                (real_mul:real->real->real) (c:real)
                ((real_sub:real->real->real) ((a:real^2)$2)
                ((b:real^2)$2)) [24]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"~(y1 = &0) /\\\\ x2 * y1 = x1 * y2 ==> ?c. x1 = c * y1 /\\\\ x2 = c * y2\"),\n      (then_\n         (then_ (then_ STRIP_TAC (EXISTS_TAC (parse_term \"x1 / y1\")))\n            (REPEAT (POP_ASSUM MP_TAC))) (CONV_TAC REAL_FIELD))) in\nMATCH_MP_TAC lemma"),16,21,23;
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((a:real^2)$1) ((b:real^2)$1))
            ((real_sub:real->real->real) ((b:real^2)$2) ((c:real^2)$2)) =
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((a:real^2)$2) ((b:real^2)$2))
            ((real_sub:real->real->real) ((b:real^2)$1) ((c:real^2)$1))
            ==> ~((a:real^2)$1 = (b:real^2)$1)
            ==> ~((real_sub:real->real->real) ((a:real^2)$1)
                  ((b:real^2)$1) =
                  (real_of_num:num->real)0) /\
                (real_mul:real->real->real)
                ((real_sub:real->real->real) ((a:real^2)$2)
                ((b:real^2)$2))
                ((real_sub:real->real->real) ((a:real^2)$1)
                ((b:real^2)$1)) =
                (real_mul:real->real->real)
                ((real_sub:real->real->real) ((a:real^2)$1)
                ((b:real^2)$1))
                ((real_sub:real->real->real) ((a:real^2)$2)
                ((b:real^2)$2)) [25] from CONV_TAC REAL_FIELD;
            ~((real_sub:real->real->real) ((a:real^2)$1) ((b:real^2)$1) =
              (real_of_num:num->real)0) /\
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((a:real^2)$2) ((b:real^2)$2))
            ((real_sub:real->real->real) ((a:real^2)$1) ((b:real^2)$1)) =
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((a:real^2)$1) ((b:real^2)$1))
            ((real_sub:real->real->real) ((a:real^2)$2) ((b:real^2)$2)) [26]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),16,21,25;
            ?(c:real).
                (real_sub:real->real->real) ((a:real^2)$1)
                ((b:real^2)$1) =
                (real_mul:real->real->real) (c:real)
                ((real_sub:real->real->real) ((a:real^2)$1)
                ((b:real^2)$1)) /\
                (real_sub:real->real->real) ((a:real^2)$2)
                ((b:real^2)$2) =
                (real_mul:real->real->real) (c:real)
                ((real_sub:real->real->real) ((a:real^2)$2)
                ((b:real^2)$2)) [27]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"~(y1 = &0) /\\\\ x2 * y1 = x1 * y2 ==> ?c. x1 = c * y1 /\\\\ x2 = c * y2\"),\n      (then_\n         (then_ (then_ STRIP_TAC (EXISTS_TAC (parse_term \"x1 / y1\")))\n            (REPEAT (POP_ASSUM MP_TAC))) (CONV_TAC REAL_FIELD))) in\nMATCH_MP_TAC lemma"),16,21,26;
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((a:real^2)$1) ((b:real^2)$1))
            ((real_sub:real->real->real) ((b:real^2)$2) ((c:real^2)$2)) =
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((a:real^2)$2) ((b:real^2)$2))
            ((real_sub:real->real->real) ((b:real^2)$1) ((c:real^2)$1))
            ==> ~((a:real^2)$1 = (b:real^2)$1)
            ==> ~((real_sub:real->real->real) ((a:real^2)$1)
                  ((b:real^2)$1) =
                  (real_of_num:num->real)0) /\
                (real_mul:real->real->real)
                ((real_sub:real->real->real) ((a:real^2)$2)
                ((c:real^2)$2))
                ((real_sub:real->real->real) ((a:real^2)$1)
                ((b:real^2)$1)) =
                (real_mul:real->real->real)
                ((real_sub:real->real->real) ((a:real^2)$1)
                ((c:real^2)$1))
                ((real_sub:real->real->real) ((a:real^2)$2)
                ((b:real^2)$2)) [28] from CONV_TAC REAL_FIELD;
            ~((real_sub:real->real->real) ((a:real^2)$1) ((b:real^2)$1) =
              (real_of_num:num->real)0) /\
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((a:real^2)$2) ((c:real^2)$2))
            ((real_sub:real->real->real) ((a:real^2)$1) ((b:real^2)$1)) =
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((a:real^2)$1) ((c:real^2)$1))
            ((real_sub:real->real->real) ((a:real^2)$2) ((b:real^2)$2)) [29]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),16,21,28;
            ?(c':real).
                (real_sub:real->real->real) ((a:real^2)$1)
                ((c:real^2)$1) =
                (real_mul:real->real->real) (c':real)
                ((real_sub:real->real->real) ((a:real^2)$1)
                ((b:real^2)$1)) /\
                (real_sub:real->real->real) ((a:real^2)$2)
                ((c:real^2)$2) =
                (real_mul:real->real->real) (c':real)
                ((real_sub:real->real->real) ((a:real^2)$2)
                ((b:real^2)$2)) [30]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"~(y1 = &0) /\\\\ x2 * y1 = x1 * y2 ==> ?c. x1 = c * y1 /\\\\ x2 = c * y2\"),\n      (then_\n         (then_ (then_ STRIP_TAC (EXISTS_TAC (parse_term \"x1 / y1\")))\n            (REPEAT (POP_ASSUM MP_TAC))) (CONV_TAC REAL_FIELD))) in\nMATCH_MP_TAC lemma"),16,21,29;
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((a:real^2)$1) ((b:real^2)$1))
            ((real_sub:real->real->real) ((b:real^2)$2) ((c:real^2)$2)) =
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((a:real^2)$2) ((b:real^2)$2))
            ((real_sub:real->real->real) ((b:real^2)$1) ((c:real^2)$1))
            ==> ~((a:real^2)$1 = (b:real^2)$1)
            ==> ~((real_sub:real->real->real) ((a:real^2)$1)
                  ((b:real^2)$1) =
                  (real_of_num:num->real)0) /\
                (real_mul:real->real->real)
                ((real_sub:real->real->real) ((b:real^2)$2)
                ((a:real^2)$2))
                ((real_sub:real->real->real) ((a:real^2)$1)
                ((b:real^2)$1)) =
                (real_mul:real->real->real)
                ((real_sub:real->real->real) ((b:real^2)$1)
                ((a:real^2)$1))
                ((real_sub:real->real->real) ((a:real^2)$2)
                ((b:real^2)$2)) [31] from CONV_TAC REAL_FIELD;
            ~((real_sub:real->real->real) ((a:real^2)$1) ((b:real^2)$1) =
              (real_of_num:num->real)0) /\
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((b:real^2)$2) ((a:real^2)$2))
            ((real_sub:real->real->real) ((a:real^2)$1) ((b:real^2)$1)) =
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((b:real^2)$1) ((a:real^2)$1))
            ((real_sub:real->real->real) ((a:real^2)$2) ((b:real^2)$2)) [32]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),16,21,31;
            ?(c:real).
                (real_sub:real->real->real) ((b:real^2)$1)
                ((a:real^2)$1) =
                (real_mul:real->real->real) (c:real)
                ((real_sub:real->real->real) ((a:real^2)$1)
                ((b:real^2)$1)) /\
                (real_sub:real->real->real) ((b:real^2)$2)
                ((a:real^2)$2) =
                (real_mul:real->real->real) (c:real)
                ((real_sub:real->real->real) ((a:real^2)$2)
                ((b:real^2)$2)) [33]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"~(y1 = &0) /\\\\ x2 * y1 = x1 * y2 ==> ?c. x1 = c * y1 /\\\\ x2 = c * y2\"),\n      (then_\n         (then_ (then_ STRIP_TAC (EXISTS_TAC (parse_term \"x1 / y1\")))\n            (REPEAT (POP_ASSUM MP_TAC))) (CONV_TAC REAL_FIELD))) in\nMATCH_MP_TAC lemma"),16,21,32;
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((a:real^2)$1) ((b:real^2)$1))
            ((real_sub:real->real->real) ((b:real^2)$2) ((c:real^2)$2)) =
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((a:real^2)$2) ((b:real^2)$2))
            ((real_sub:real->real->real) ((b:real^2)$1) ((c:real^2)$1))
            ==> ~((a:real^2)$1 = (b:real^2)$1)
            ==> ~((real_sub:real->real->real) ((a:real^2)$1)
                  ((b:real^2)$1) =
                  (real_of_num:num->real)0) /\
                (real_mul:real->real->real)
                ((real_sub:real->real->real) ((b:real^2)$2)
                ((b:real^2)$2))
                ((real_sub:real->real->real) ((a:real^2)$1)
                ((b:real^2)$1)) =
                (real_mul:real->real->real)
                ((real_sub:real->real->real) ((b:real^2)$1)
                ((b:real^2)$1))
                ((real_sub:real->real->real) ((a:real^2)$2)
                ((b:real^2)$2)) [34] from CONV_TAC REAL_FIELD;
            ~((real_sub:real->real->real) ((a:real^2)$1) ((b:real^2)$1) =
              (real_of_num:num->real)0) /\
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((b:real^2)$2) ((b:real^2)$2))
            ((real_sub:real->real->real) ((a:real^2)$1) ((b:real^2)$1)) =
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((b:real^2)$1) ((b:real^2)$1))
            ((real_sub:real->real->real) ((a:real^2)$2) ((b:real^2)$2)) [35]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),16,21,34;
            ?(c:real).
                (real_sub:real->real->real) ((b:real^2)$1)
                ((b:real^2)$1) =
                (real_mul:real->real->real) (c:real)
                ((real_sub:real->real->real) ((a:real^2)$1)
                ((b:real^2)$1)) /\
                (real_sub:real->real->real) ((b:real^2)$2)
                ((b:real^2)$2) =
                (real_mul:real->real->real) (c:real)
                ((real_sub:real->real->real) ((a:real^2)$2)
                ((b:real^2)$2)) [36]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"~(y1 = &0) /\\\\ x2 * y1 = x1 * y2 ==> ?c. x1 = c * y1 /\\\\ x2 = c * y2\"),\n      (then_\n         (then_ (then_ STRIP_TAC (EXISTS_TAC (parse_term \"x1 / y1\")))\n            (REPEAT (POP_ASSUM MP_TAC))) (CONV_TAC REAL_FIELD))) in\nMATCH_MP_TAC lemma"),16,21,35;
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((a:real^2)$1) ((b:real^2)$1))
            ((real_sub:real->real->real) ((b:real^2)$2) ((c:real^2)$2)) =
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((a:real^2)$2) ((b:real^2)$2))
            ((real_sub:real->real->real) ((b:real^2)$1) ((c:real^2)$1))
            ==> ~((a:real^2)$1 = (b:real^2)$1)
            ==> ~((real_sub:real->real->real) ((a:real^2)$1)
                  ((b:real^2)$1) =
                  (real_of_num:num->real)0) /\
                (real_mul:real->real->real)
                ((real_sub:real->real->real) ((b:real^2)$2)
                ((c:real^2)$2))
                ((real_sub:real->real->real) ((a:real^2)$1)
                ((b:real^2)$1)) =
                (real_mul:real->real->real)
                ((real_sub:real->real->real) ((b:real^2)$1)
                ((c:real^2)$1))
                ((real_sub:real->real->real) ((a:real^2)$2)
                ((b:real^2)$2)) [37] from CONV_TAC REAL_FIELD;
            ~((real_sub:real->real->real) ((a:real^2)$1) ((b:real^2)$1) =
              (real_of_num:num->real)0) /\
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((b:real^2)$2) ((c:real^2)$2))
            ((real_sub:real->real->real) ((a:real^2)$1) ((b:real^2)$1)) =
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((b:real^2)$1) ((c:real^2)$1))
            ((real_sub:real->real->real) ((a:real^2)$2) ((b:real^2)$2)) [38]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),16,21,37;
            ?(c':real).
                (real_sub:real->real->real) ((b:real^2)$1)
                ((c:real^2)$1) =
                (real_mul:real->real->real) (c':real)
                ((real_sub:real->real->real) ((a:real^2)$1)
                ((b:real^2)$1)) /\
                (real_sub:real->real->real) ((b:real^2)$2)
                ((c:real^2)$2) =
                (real_mul:real->real->real) (c':real)
                ((real_sub:real->real->real) ((a:real^2)$2)
                ((b:real^2)$2)) [39]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"~(y1 = &0) /\\\\ x2 * y1 = x1 * y2 ==> ?c. x1 = c * y1 /\\\\ x2 = c * y2\"),\n      (then_\n         (then_ (then_ STRIP_TAC (EXISTS_TAC (parse_term \"x1 / y1\")))\n            (REPEAT (POP_ASSUM MP_TAC))) (CONV_TAC REAL_FIELD))) in\nMATCH_MP_TAC lemma"),16,21,38;
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((a:real^2)$1) ((b:real^2)$1))
            ((real_sub:real->real->real) ((b:real^2)$2) ((c:real^2)$2)) =
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((a:real^2)$2) ((b:real^2)$2))
            ((real_sub:real->real->real) ((b:real^2)$1) ((c:real^2)$1))
            ==> ~((a:real^2)$1 = (b:real^2)$1)
            ==> ~((real_sub:real->real->real) ((a:real^2)$1)
                  ((b:real^2)$1) =
                  (real_of_num:num->real)0) /\
                (real_mul:real->real->real)
                ((real_sub:real->real->real) ((c:real^2)$2)
                ((a:real^2)$2))
                ((real_sub:real->real->real) ((a:real^2)$1)
                ((b:real^2)$1)) =
                (real_mul:real->real->real)
                ((real_sub:real->real->real) ((c:real^2)$1)
                ((a:real^2)$1))
                ((real_sub:real->real->real) ((a:real^2)$2)
                ((b:real^2)$2)) [40] from CONV_TAC REAL_FIELD;
            ~((real_sub:real->real->real) ((a:real^2)$1) ((b:real^2)$1) =
              (real_of_num:num->real)0) /\
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((c:real^2)$2) ((a:real^2)$2))
            ((real_sub:real->real->real) ((a:real^2)$1) ((b:real^2)$1)) =
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((c:real^2)$1) ((a:real^2)$1))
            ((real_sub:real->real->real) ((a:real^2)$2) ((b:real^2)$2)) [41]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),16,21,40;
            ?(c':real).
                (real_sub:real->real->real) ((c:real^2)$1)
                ((a:real^2)$1) =
                (real_mul:real->real->real) (c':real)
                ((real_sub:real->real->real) ((a:real^2)$1)
                ((b:real^2)$1)) /\
                (real_sub:real->real->real) ((c:real^2)$2)
                ((a:real^2)$2) =
                (real_mul:real->real->real) (c':real)
                ((real_sub:real->real->real) ((a:real^2)$2)
                ((b:real^2)$2)) [42]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"~(y1 = &0) /\\\\ x2 * y1 = x1 * y2 ==> ?c. x1 = c * y1 /\\\\ x2 = c * y2\"),\n      (then_\n         (then_ (then_ STRIP_TAC (EXISTS_TAC (parse_term \"x1 / y1\")))\n            (REPEAT (POP_ASSUM MP_TAC))) (CONV_TAC REAL_FIELD))) in\nMATCH_MP_TAC lemma"),16,21,41;
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((a:real^2)$1) ((b:real^2)$1))
            ((real_sub:real->real->real) ((b:real^2)$2) ((c:real^2)$2)) =
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((a:real^2)$2) ((b:real^2)$2))
            ((real_sub:real->real->real) ((b:real^2)$1) ((c:real^2)$1))
            ==> ~((a:real^2)$1 = (b:real^2)$1)
            ==> ~((real_sub:real->real->real) ((a:real^2)$1)
                  ((b:real^2)$1) =
                  (real_of_num:num->real)0) /\
                (real_mul:real->real->real)
                ((real_sub:real->real->real) ((c:real^2)$2)
                ((b:real^2)$2))
                ((real_sub:real->real->real) ((a:real^2)$1)
                ((b:real^2)$1)) =
                (real_mul:real->real->real)
                ((real_sub:real->real->real) ((c:real^2)$1)
                ((b:real^2)$1))
                ((real_sub:real->real->real) ((a:real^2)$2)
                ((b:real^2)$2)) [43] from CONV_TAC REAL_FIELD;
            ~((real_sub:real->real->real) ((a:real^2)$1) ((b:real^2)$1) =
              (real_of_num:num->real)0) /\
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((c:real^2)$2) ((b:real^2)$2))
            ((real_sub:real->real->real) ((a:real^2)$1) ((b:real^2)$1)) =
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((c:real^2)$1) ((b:real^2)$1))
            ((real_sub:real->real->real) ((a:real^2)$2) ((b:real^2)$2)) [44]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),16,21,43;
            ?(c':real).
                (real_sub:real->real->real) ((c:real^2)$1)
                ((b:real^2)$1) =
                (real_mul:real->real->real) (c':real)
                ((real_sub:real->real->real) ((a:real^2)$1)
                ((b:real^2)$1)) /\
                (real_sub:real->real->real) ((c:real^2)$2)
                ((b:real^2)$2) =
                (real_mul:real->real->real) (c':real)
                ((real_sub:real->real->real) ((a:real^2)$2)
                ((b:real^2)$2)) [45]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"~(y1 = &0) /\\\\ x2 * y1 = x1 * y2 ==> ?c. x1 = c * y1 /\\\\ x2 = c * y2\"),\n      (then_\n         (then_ (then_ STRIP_TAC (EXISTS_TAC (parse_term \"x1 / y1\")))\n            (REPEAT (POP_ASSUM MP_TAC))) (CONV_TAC REAL_FIELD))) in\nMATCH_MP_TAC lemma"),16,21,44;
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((a:real^2)$1) ((b:real^2)$1))
            ((real_sub:real->real->real) ((b:real^2)$2) ((c:real^2)$2)) =
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((a:real^2)$2) ((b:real^2)$2))
            ((real_sub:real->real->real) ((b:real^2)$1) ((c:real^2)$1))
            ==> ~((a:real^2)$1 = (b:real^2)$1)
            ==> ~((real_sub:real->real->real) ((a:real^2)$1)
                  ((b:real^2)$1) =
                  (real_of_num:num->real)0) /\
                (real_mul:real->real->real)
                ((real_sub:real->real->real) ((c:real^2)$2)
                ((c:real^2)$2))
                ((real_sub:real->real->real) ((a:real^2)$1)
                ((b:real^2)$1)) =
                (real_mul:real->real->real)
                ((real_sub:real->real->real) ((c:real^2)$1)
                ((c:real^2)$1))
                ((real_sub:real->real->real) ((a:real^2)$2)
                ((b:real^2)$2)) [46] from CONV_TAC REAL_FIELD;
            ~((real_sub:real->real->real) ((a:real^2)$1) ((b:real^2)$1) =
              (real_of_num:num->real)0) /\
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((c:real^2)$2) ((c:real^2)$2))
            ((real_sub:real->real->real) ((a:real^2)$1) ((b:real^2)$1)) =
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((c:real^2)$1) ((c:real^2)$1))
            ((real_sub:real->real->real) ((a:real^2)$2) ((b:real^2)$2)) [47]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),16,21,46;
            ?(c':real).
                (real_sub:real->real->real) ((c:real^2)$1)
                ((c:real^2)$1) =
                (real_mul:real->real->real) (c':real)
                ((real_sub:real->real->real) ((a:real^2)$1)
                ((b:real^2)$1)) /\
                (real_sub:real->real->real) ((c:real^2)$2)
                ((c:real^2)$2) =
                (real_mul:real->real->real) (c':real)
                ((real_sub:real->real->real) ((a:real^2)$2)
                ((b:real^2)$2)) [48]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"~(y1 = &0) /\\\\ x2 * y1 = x1 * y2 ==> ?c. x1 = c * y1 /\\\\ x2 = c * y2\"),\n      (then_\n         (then_ (then_ STRIP_TAC (EXISTS_TAC (parse_term \"x1 / y1\")))\n            (REPEAT (POP_ASSUM MP_TAC))) (CONV_TAC REAL_FIELD))) in\nMATCH_MP_TAC lemma"),16,21,47;
            ?(c:real).
                (real_sub:real->real->real) ((x:real^2)$1)
                ((y:real^2)$1) =
                (real_mul:real->real->real) (c:real)
                ((real_sub:real->real->real) ((a:real^2)$1)
                ((b:real^2)$1)) /\
                (real_sub:real->real->real) ((x:real^2)$2)
                ((y:real^2)$2) =
                (real_mul:real->real->real) (c:real)
                ((real_sub:real->real->real) ((a:real^2)$2)
                ((b:real^2)$2)) [49]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 9 (FIRST_X_ASSUM (CONJUNCTS_THEN (REPEAT_TCL STRIP_THM_THEN SUBST1_TAC))),16,19,21,24,27,30,33,36,39,42,45,48;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC
  [CART_EQ;
  DIMINDEX_2;
  FORALL_2;
  VECTOR_MUL_COMPONENT;
  VECTOR_SUB_COMPONENT;
  ARITH]),16,19,21,49;
          ~((a:real^2)$2 = (b:real^2)$2)
          ==> (?(c:real).
                   (vector_sub:real^2->real^2->real^2) (x:real^2)
                   (y:real^2) =
                   (c:real) %
                   (vector_sub:real^2->real^2->real^2) (a:real^2)
                   (b:real^2)) [50]
          proof
            assume ~((a:real^2)$2 = (b:real^2)$2) [51];
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((a:real^2)$1) ((b:real^2)$1))
            ((real_sub:real->real->real) ((b:real^2)$2) ((c:real^2)$2)) =
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((a:real^2)$2) ((b:real^2)$2))
            ((real_sub:real->real->real) ((b:real^2)$1) ((c:real^2)$1))
            ==> ~((a:real^2)$2 = (b:real^2)$2)
            ==> ~((real_sub:real->real->real) ((a:real^2)$2)
                  ((b:real^2)$2) =
                  (real_of_num:num->real)0) /\
                (real_mul:real->real->real)
                ((real_sub:real->real->real) ((a:real^2)$1)
                ((a:real^2)$1))
                ((real_sub:real->real->real) ((a:real^2)$2)
                ((b:real^2)$2)) =
                (real_mul:real->real->real)
                ((real_sub:real->real->real) ((a:real^2)$2)
                ((a:real^2)$2))
                ((real_sub:real->real->real) ((a:real^2)$1)
                ((b:real^2)$1)) [52] from CONV_TAC REAL_FIELD;
            ~((real_sub:real->real->real) ((a:real^2)$2) ((b:real^2)$2) =
              (real_of_num:num->real)0) /\
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((a:real^2)$1) ((a:real^2)$1))
            ((real_sub:real->real->real) ((a:real^2)$2) ((b:real^2)$2)) =
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((a:real^2)$2) ((a:real^2)$2))
            ((real_sub:real->real->real) ((a:real^2)$1) ((b:real^2)$1)) [53]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),16,51,52;
            ?(c:real).
                (real_sub:real->real->real) ((a:real^2)$2)
                ((a:real^2)$2) =
                (real_mul:real->real->real) (c:real)
                ((real_sub:real->real->real) ((a:real^2)$2)
                ((b:real^2)$2)) /\
                (real_sub:real->real->real) ((a:real^2)$1)
                ((a:real^2)$1) =
                (real_mul:real->real->real) (c:real)
                ((real_sub:real->real->real) ((a:real^2)$1)
                ((b:real^2)$1)) [54]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"~(y1 = &0) /\\\\ x2 * y1 = x1 * y2 ==> ?c. x1 = c * y1 /\\\\ x2 = c * y2\"),\n      (then_\n         (then_ (then_ STRIP_TAC (EXISTS_TAC (parse_term \"x1 / y1\")))\n            (REPEAT (POP_ASSUM MP_TAC))) (CONV_TAC REAL_FIELD))) in\nMATCH_MP_TAC lemma"),16,51,53;
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((a:real^2)$1) ((b:real^2)$1))
            ((real_sub:real->real->real) ((b:real^2)$2) ((c:real^2)$2)) =
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((a:real^2)$2) ((b:real^2)$2))
            ((real_sub:real->real->real) ((b:real^2)$1) ((c:real^2)$1))
            ==> ~((a:real^2)$2 = (b:real^2)$2)
            ==> ~((real_sub:real->real->real) ((a:real^2)$2)
                  ((b:real^2)$2) =
                  (real_of_num:num->real)0) /\
                (real_mul:real->real->real)
                ((real_sub:real->real->real) ((a:real^2)$1)
                ((b:real^2)$1))
                ((real_sub:real->real->real) ((a:real^2)$2)
                ((b:real^2)$2)) =
                (real_mul:real->real->real)
                ((real_sub:real->real->real) ((a:real^2)$2)
                ((b:real^2)$2))
                ((real_sub:real->real->real) ((a:real^2)$1)
                ((b:real^2)$1)) [55] from CONV_TAC REAL_FIELD;
            ~((real_sub:real->real->real) ((a:real^2)$2) ((b:real^2)$2) =
              (real_of_num:num->real)0) /\
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((a:real^2)$1) ((b:real^2)$1))
            ((real_sub:real->real->real) ((a:real^2)$2) ((b:real^2)$2)) =
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((a:real^2)$2) ((b:real^2)$2))
            ((real_sub:real->real->real) ((a:real^2)$1) ((b:real^2)$1)) [56]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),16,51,55;
            ?(c:real).
                (real_sub:real->real->real) ((a:real^2)$2)
                ((b:real^2)$2) =
                (real_mul:real->real->real) (c:real)
                ((real_sub:real->real->real) ((a:real^2)$2)
                ((b:real^2)$2)) /\
                (real_sub:real->real->real) ((a:real^2)$1)
                ((b:real^2)$1) =
                (real_mul:real->real->real) (c:real)
                ((real_sub:real->real->real) ((a:real^2)$1)
                ((b:real^2)$1)) [57]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"~(y1 = &0) /\\\\ x2 * y1 = x1 * y2 ==> ?c. x1 = c * y1 /\\\\ x2 = c * y2\"),\n      (then_\n         (then_ (then_ STRIP_TAC (EXISTS_TAC (parse_term \"x1 / y1\")))\n            (REPEAT (POP_ASSUM MP_TAC))) (CONV_TAC REAL_FIELD))) in\nMATCH_MP_TAC lemma"),16,51,56;
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((a:real^2)$1) ((b:real^2)$1))
            ((real_sub:real->real->real) ((b:real^2)$2) ((c:real^2)$2)) =
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((a:real^2)$2) ((b:real^2)$2))
            ((real_sub:real->real->real) ((b:real^2)$1) ((c:real^2)$1))
            ==> ~((a:real^2)$2 = (b:real^2)$2)
            ==> ~((real_sub:real->real->real) ((a:real^2)$2)
                  ((b:real^2)$2) =
                  (real_of_num:num->real)0) /\
                (real_mul:real->real->real)
                ((real_sub:real->real->real) ((a:real^2)$1)
                ((c:real^2)$1))
                ((real_sub:real->real->real) ((a:real^2)$2)
                ((b:real^2)$2)) =
                (real_mul:real->real->real)
                ((real_sub:real->real->real) ((a:real^2)$2)
                ((c:real^2)$2))
                ((real_sub:real->real->real) ((a:real^2)$1)
                ((b:real^2)$1)) [58] from CONV_TAC REAL_FIELD;
            ~((real_sub:real->real->real) ((a:real^2)$2) ((b:real^2)$2) =
              (real_of_num:num->real)0) /\
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((a:real^2)$1) ((c:real^2)$1))
            ((real_sub:real->real->real) ((a:real^2)$2) ((b:real^2)$2)) =
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((a:real^2)$2) ((c:real^2)$2))
            ((real_sub:real->real->real) ((a:real^2)$1) ((b:real^2)$1)) [59]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),16,51,58;
            ?(c':real).
                (real_sub:real->real->real) ((a:real^2)$2)
                ((c:real^2)$2) =
                (real_mul:real->real->real) (c':real)
                ((real_sub:real->real->real) ((a:real^2)$2)
                ((b:real^2)$2)) /\
                (real_sub:real->real->real) ((a:real^2)$1)
                ((c:real^2)$1) =
                (real_mul:real->real->real) (c':real)
                ((real_sub:real->real->real) ((a:real^2)$1)
                ((b:real^2)$1)) [60]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"~(y1 = &0) /\\\\ x2 * y1 = x1 * y2 ==> ?c. x1 = c * y1 /\\\\ x2 = c * y2\"),\n      (then_\n         (then_ (then_ STRIP_TAC (EXISTS_TAC (parse_term \"x1 / y1\")))\n            (REPEAT (POP_ASSUM MP_TAC))) (CONV_TAC REAL_FIELD))) in\nMATCH_MP_TAC lemma"),16,51,59;
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((a:real^2)$1) ((b:real^2)$1))
            ((real_sub:real->real->real) ((b:real^2)$2) ((c:real^2)$2)) =
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((a:real^2)$2) ((b:real^2)$2))
            ((real_sub:real->real->real) ((b:real^2)$1) ((c:real^2)$1))
            ==> ~((a:real^2)$2 = (b:real^2)$2)
            ==> ~((real_sub:real->real->real) ((a:real^2)$2)
                  ((b:real^2)$2) =
                  (real_of_num:num->real)0) /\
                (real_mul:real->real->real)
                ((real_sub:real->real->real) ((b:real^2)$1)
                ((a:real^2)$1))
                ((real_sub:real->real->real) ((a:real^2)$2)
                ((b:real^2)$2)) =
                (real_mul:real->real->real)
                ((real_sub:real->real->real) ((b:real^2)$2)
                ((a:real^2)$2))
                ((real_sub:real->real->real) ((a:real^2)$1)
                ((b:real^2)$1)) [61] from CONV_TAC REAL_FIELD;
            ~((real_sub:real->real->real) ((a:real^2)$2) ((b:real^2)$2) =
              (real_of_num:num->real)0) /\
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((b:real^2)$1) ((a:real^2)$1))
            ((real_sub:real->real->real) ((a:real^2)$2) ((b:real^2)$2)) =
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((b:real^2)$2) ((a:real^2)$2))
            ((real_sub:real->real->real) ((a:real^2)$1) ((b:real^2)$1)) [62]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),16,51,61;
            ?(c:real).
                (real_sub:real->real->real) ((b:real^2)$2)
                ((a:real^2)$2) =
                (real_mul:real->real->real) (c:real)
                ((real_sub:real->real->real) ((a:real^2)$2)
                ((b:real^2)$2)) /\
                (real_sub:real->real->real) ((b:real^2)$1)
                ((a:real^2)$1) =
                (real_mul:real->real->real) (c:real)
                ((real_sub:real->real->real) ((a:real^2)$1)
                ((b:real^2)$1)) [63]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"~(y1 = &0) /\\\\ x2 * y1 = x1 * y2 ==> ?c. x1 = c * y1 /\\\\ x2 = c * y2\"),\n      (then_\n         (then_ (then_ STRIP_TAC (EXISTS_TAC (parse_term \"x1 / y1\")))\n            (REPEAT (POP_ASSUM MP_TAC))) (CONV_TAC REAL_FIELD))) in\nMATCH_MP_TAC lemma"),16,51,62;
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((a:real^2)$1) ((b:real^2)$1))
            ((real_sub:real->real->real) ((b:real^2)$2) ((c:real^2)$2)) =
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((a:real^2)$2) ((b:real^2)$2))
            ((real_sub:real->real->real) ((b:real^2)$1) ((c:real^2)$1))
            ==> ~((a:real^2)$2 = (b:real^2)$2)
            ==> ~((real_sub:real->real->real) ((a:real^2)$2)
                  ((b:real^2)$2) =
                  (real_of_num:num->real)0) /\
                (real_mul:real->real->real)
                ((real_sub:real->real->real) ((b:real^2)$1)
                ((b:real^2)$1))
                ((real_sub:real->real->real) ((a:real^2)$2)
                ((b:real^2)$2)) =
                (real_mul:real->real->real)
                ((real_sub:real->real->real) ((b:real^2)$2)
                ((b:real^2)$2))
                ((real_sub:real->real->real) ((a:real^2)$1)
                ((b:real^2)$1)) [64] from CONV_TAC REAL_FIELD;
            ~((real_sub:real->real->real) ((a:real^2)$2) ((b:real^2)$2) =
              (real_of_num:num->real)0) /\
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((b:real^2)$1) ((b:real^2)$1))
            ((real_sub:real->real->real) ((a:real^2)$2) ((b:real^2)$2)) =
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((b:real^2)$2) ((b:real^2)$2))
            ((real_sub:real->real->real) ((a:real^2)$1) ((b:real^2)$1)) [65]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),16,51,64;
            ?(c:real).
                (real_sub:real->real->real) ((b:real^2)$2)
                ((b:real^2)$2) =
                (real_mul:real->real->real) (c:real)
                ((real_sub:real->real->real) ((a:real^2)$2)
                ((b:real^2)$2)) /\
                (real_sub:real->real->real) ((b:real^2)$1)
                ((b:real^2)$1) =
                (real_mul:real->real->real) (c:real)
                ((real_sub:real->real->real) ((a:real^2)$1)
                ((b:real^2)$1)) [66]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"~(y1 = &0) /\\\\ x2 * y1 = x1 * y2 ==> ?c. x1 = c * y1 /\\\\ x2 = c * y2\"),\n      (then_\n         (then_ (then_ STRIP_TAC (EXISTS_TAC (parse_term \"x1 / y1\")))\n            (REPEAT (POP_ASSUM MP_TAC))) (CONV_TAC REAL_FIELD))) in\nMATCH_MP_TAC lemma"),16,51,65;
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((a:real^2)$1) ((b:real^2)$1))
            ((real_sub:real->real->real) ((b:real^2)$2) ((c:real^2)$2)) =
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((a:real^2)$2) ((b:real^2)$2))
            ((real_sub:real->real->real) ((b:real^2)$1) ((c:real^2)$1))
            ==> ~((a:real^2)$2 = (b:real^2)$2)
            ==> ~((real_sub:real->real->real) ((a:real^2)$2)
                  ((b:real^2)$2) =
                  (real_of_num:num->real)0) /\
                (real_mul:real->real->real)
                ((real_sub:real->real->real) ((b:real^2)$1)
                ((c:real^2)$1))
                ((real_sub:real->real->real) ((a:real^2)$2)
                ((b:real^2)$2)) =
                (real_mul:real->real->real)
                ((real_sub:real->real->real) ((b:real^2)$2)
                ((c:real^2)$2))
                ((real_sub:real->real->real) ((a:real^2)$1)
                ((b:real^2)$1)) [67] from CONV_TAC REAL_FIELD;
            ~((real_sub:real->real->real) ((a:real^2)$2) ((b:real^2)$2) =
              (real_of_num:num->real)0) /\
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((b:real^2)$1) ((c:real^2)$1))
            ((real_sub:real->real->real) ((a:real^2)$2) ((b:real^2)$2)) =
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((b:real^2)$2) ((c:real^2)$2))
            ((real_sub:real->real->real) ((a:real^2)$1) ((b:real^2)$1)) [68]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),16,51,67;
            ?(c':real).
                (real_sub:real->real->real) ((b:real^2)$2)
                ((c:real^2)$2) =
                (real_mul:real->real->real) (c':real)
                ((real_sub:real->real->real) ((a:real^2)$2)
                ((b:real^2)$2)) /\
                (real_sub:real->real->real) ((b:real^2)$1)
                ((c:real^2)$1) =
                (real_mul:real->real->real) (c':real)
                ((real_sub:real->real->real) ((a:real^2)$1)
                ((b:real^2)$1)) [69]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"~(y1 = &0) /\\\\ x2 * y1 = x1 * y2 ==> ?c. x1 = c * y1 /\\\\ x2 = c * y2\"),\n      (then_\n         (then_ (then_ STRIP_TAC (EXISTS_TAC (parse_term \"x1 / y1\")))\n            (REPEAT (POP_ASSUM MP_TAC))) (CONV_TAC REAL_FIELD))) in\nMATCH_MP_TAC lemma"),16,51,68;
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((a:real^2)$1) ((b:real^2)$1))
            ((real_sub:real->real->real) ((b:real^2)$2) ((c:real^2)$2)) =
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((a:real^2)$2) ((b:real^2)$2))
            ((real_sub:real->real->real) ((b:real^2)$1) ((c:real^2)$1))
            ==> ~((a:real^2)$2 = (b:real^2)$2)
            ==> ~((real_sub:real->real->real) ((a:real^2)$2)
                  ((b:real^2)$2) =
                  (real_of_num:num->real)0) /\
                (real_mul:real->real->real)
                ((real_sub:real->real->real) ((c:real^2)$1)
                ((a:real^2)$1))
                ((real_sub:real->real->real) ((a:real^2)$2)
                ((b:real^2)$2)) =
                (real_mul:real->real->real)
                ((real_sub:real->real->real) ((c:real^2)$2)
                ((a:real^2)$2))
                ((real_sub:real->real->real) ((a:real^2)$1)
                ((b:real^2)$1)) [70] from CONV_TAC REAL_FIELD;
            ~((real_sub:real->real->real) ((a:real^2)$2) ((b:real^2)$2) =
              (real_of_num:num->real)0) /\
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((c:real^2)$1) ((a:real^2)$1))
            ((real_sub:real->real->real) ((a:real^2)$2) ((b:real^2)$2)) =
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((c:real^2)$2) ((a:real^2)$2))
            ((real_sub:real->real->real) ((a:real^2)$1) ((b:real^2)$1)) [71]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),16,51,70;
            ?(c':real).
                (real_sub:real->real->real) ((c:real^2)$2)
                ((a:real^2)$2) =
                (real_mul:real->real->real) (c':real)
                ((real_sub:real->real->real) ((a:real^2)$2)
                ((b:real^2)$2)) /\
                (real_sub:real->real->real) ((c:real^2)$1)
                ((a:real^2)$1) =
                (real_mul:real->real->real) (c':real)
                ((real_sub:real->real->real) ((a:real^2)$1)
                ((b:real^2)$1)) [72]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"~(y1 = &0) /\\\\ x2 * y1 = x1 * y2 ==> ?c. x1 = c * y1 /\\\\ x2 = c * y2\"),\n      (then_\n         (then_ (then_ STRIP_TAC (EXISTS_TAC (parse_term \"x1 / y1\")))\n            (REPEAT (POP_ASSUM MP_TAC))) (CONV_TAC REAL_FIELD))) in\nMATCH_MP_TAC lemma"),16,51,71;
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((a:real^2)$1) ((b:real^2)$1))
            ((real_sub:real->real->real) ((b:real^2)$2) ((c:real^2)$2)) =
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((a:real^2)$2) ((b:real^2)$2))
            ((real_sub:real->real->real) ((b:real^2)$1) ((c:real^2)$1))
            ==> ~((a:real^2)$2 = (b:real^2)$2)
            ==> ~((real_sub:real->real->real) ((a:real^2)$2)
                  ((b:real^2)$2) =
                  (real_of_num:num->real)0) /\
                (real_mul:real->real->real)
                ((real_sub:real->real->real) ((c:real^2)$1)
                ((b:real^2)$1))
                ((real_sub:real->real->real) ((a:real^2)$2)
                ((b:real^2)$2)) =
                (real_mul:real->real->real)
                ((real_sub:real->real->real) ((c:real^2)$2)
                ((b:real^2)$2))
                ((real_sub:real->real->real) ((a:real^2)$1)
                ((b:real^2)$1)) [73] from CONV_TAC REAL_FIELD;
            ~((real_sub:real->real->real) ((a:real^2)$2) ((b:real^2)$2) =
              (real_of_num:num->real)0) /\
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((c:real^2)$1) ((b:real^2)$1))
            ((real_sub:real->real->real) ((a:real^2)$2) ((b:real^2)$2)) =
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((c:real^2)$2) ((b:real^2)$2))
            ((real_sub:real->real->real) ((a:real^2)$1) ((b:real^2)$1)) [74]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),16,51,73;
            ?(c':real).
                (real_sub:real->real->real) ((c:real^2)$2)
                ((b:real^2)$2) =
                (real_mul:real->real->real) (c':real)
                ((real_sub:real->real->real) ((a:real^2)$2)
                ((b:real^2)$2)) /\
                (real_sub:real->real->real) ((c:real^2)$1)
                ((b:real^2)$1) =
                (real_mul:real->real->real) (c':real)
                ((real_sub:real->real->real) ((a:real^2)$1)
                ((b:real^2)$1)) [75]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"~(y1 = &0) /\\\\ x2 * y1 = x1 * y2 ==> ?c. x1 = c * y1 /\\\\ x2 = c * y2\"),\n      (then_\n         (then_ (then_ STRIP_TAC (EXISTS_TAC (parse_term \"x1 / y1\")))\n            (REPEAT (POP_ASSUM MP_TAC))) (CONV_TAC REAL_FIELD))) in\nMATCH_MP_TAC lemma"),16,51,74;
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((a:real^2)$1) ((b:real^2)$1))
            ((real_sub:real->real->real) ((b:real^2)$2) ((c:real^2)$2)) =
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((a:real^2)$2) ((b:real^2)$2))
            ((real_sub:real->real->real) ((b:real^2)$1) ((c:real^2)$1))
            ==> ~((a:real^2)$2 = (b:real^2)$2)
            ==> ~((real_sub:real->real->real) ((a:real^2)$2)
                  ((b:real^2)$2) =
                  (real_of_num:num->real)0) /\
                (real_mul:real->real->real)
                ((real_sub:real->real->real) ((c:real^2)$1)
                ((c:real^2)$1))
                ((real_sub:real->real->real) ((a:real^2)$2)
                ((b:real^2)$2)) =
                (real_mul:real->real->real)
                ((real_sub:real->real->real) ((c:real^2)$2)
                ((c:real^2)$2))
                ((real_sub:real->real->real) ((a:real^2)$1)
                ((b:real^2)$1)) [76] from CONV_TAC REAL_FIELD;
            ~((real_sub:real->real->real) ((a:real^2)$2) ((b:real^2)$2) =
              (real_of_num:num->real)0) /\
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((c:real^2)$1) ((c:real^2)$1))
            ((real_sub:real->real->real) ((a:real^2)$2) ((b:real^2)$2)) =
            (real_mul:real->real->real)
            ((real_sub:real->real->real) ((c:real^2)$2) ((c:real^2)$2))
            ((real_sub:real->real->real) ((a:real^2)$1) ((b:real^2)$1)) [77]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),16,51,76;
            ?(c':real).
                (real_sub:real->real->real) ((c:real^2)$2)
                ((c:real^2)$2) =
                (real_mul:real->real->real) (c':real)
                ((real_sub:real->real->real) ((a:real^2)$2)
                ((b:real^2)$2)) /\
                (real_sub:real->real->real) ((c:real^2)$1)
                ((c:real^2)$1) =
                (real_mul:real->real->real) (c':real)
                ((real_sub:real->real->real) ((a:real^2)$1)
                ((b:real^2)$1)) [78]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"~(y1 = &0) /\\\\ x2 * y1 = x1 * y2 ==> ?c. x1 = c * y1 /\\\\ x2 = c * y2\"),\n      (then_\n         (then_ (then_ STRIP_TAC (EXISTS_TAC (parse_term \"x1 / y1\")))\n            (REPEAT (POP_ASSUM MP_TAC))) (CONV_TAC REAL_FIELD))) in\nMATCH_MP_TAC lemma"),16,51,77;
            ?(c:real).
                (real_sub:real->real->real) ((x:real^2)$2)
                ((y:real^2)$2) =
                (real_mul:real->real->real) (c:real)
                ((real_sub:real->real->real) ((a:real^2)$2)
                ((b:real^2)$2)) /\
                (real_sub:real->real->real) ((x:real^2)$1)
                ((y:real^2)$1) =
                (real_mul:real->real->real) (c:real)
                ((real_sub:real->real->real) ((a:real^2)$1)
                ((b:real^2)$1)) [79]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 9 (FIRST_X_ASSUM (CONJUNCTS_THEN (REPEAT_TCL STRIP_THM_THEN SUBST1_TAC))),16,19,51,54,57,60,63,66,69,72,75,78;
            ?(c:real).
                (real_sub:real->real->real) ((x:real^2)$1)
                ((y:real^2)$1) =
                (real_mul:real->real->real) (c:real)
                ((real_sub:real->real->real) ((a:real^2)$1)
                ((b:real^2)$1)) /\
                (real_sub:real->real->real) ((x:real^2)$2)
                ((y:real^2)$2) =
                (real_mul:real->real->real) (c:real)
                ((real_sub:real->real->real) ((a:real^2)$2)
                ((b:real^2)$2)) [80]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [CONJ_SYM]),16,19,51,79;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC
  [CART_EQ;
  DIMINDEX_2;
  FORALL_2;
  VECTOR_MUL_COMPONENT;
  VECTOR_SUB_COMPONENT;
  ARITH]),16,19,51,80;
          ~((a:real^2)$1 = (b:real^2)$1) \/
          ~((a:real^2)$2 = (b:real^2)$2)
          ==> (?(c:real).
                   (vector_sub:real^2->real^2->real^2) (x:real^2)
                   (y:real^2) =
                   (c:real) %
                   (vector_sub:real^2->real^2->real^2) (a:real^2)
                   (b:real^2)) [81]
            by MIZ3_HOL_BRANCHES [""; ""] 2 (STRIP_TAC),16,19,20,50;
          ~(!(i:num).
                1 <= (i:num) /\
                (i:num) <= (dimindex:(2->bool)->num) (:2)
                ==> (a:real^2)$(i:num) = (b:real^2)$(i:num))
          ==> (?(c:real).
                   (vector_sub:real^2->real^2->real^2) (x:real^2)
                   (y:real^2) =
                   (c:real) %
                   (vector_sub:real^2->real^2->real^2) (a:real^2)
                   (b:real^2)) [82]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [DIMINDEX_2; FORALL_2; ARITH; DE_MORGAN_THM]),16,19,81;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [CART_EQ]))),6,16,19,82;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_TAC),6,16,18;
      !(x:real^2) (y:real^2).
          (x:real^2) IN {(a:real^2), (b:real^2), (c:real^2)} /\
          (y:real^2) IN {(a:real^2), (b:real^2), (c:real^2)}
          ==> (?(c:real).
                   (vector_sub:real^2->real^2->real^2) (x:real^2)
                   (y:real^2) =
                   (c:real) %
                   (vector_sub:real^2->real^2->real^2) (a:real^2)
                   (b:real^2)) [83]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY]),6,16,17;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "a - b:real^2")),6,16,83;
    (?(u:real^2).
    !(x:real^2) (y:real^2).
    (x:real^2) IN {(a:real^2), (b:real^2), (c:real^2)} /\
    (y:real^2) IN {(a:real^2), (b:real^2), (c:real^2)}
    ==> (?(c:real).
            (vector_sub:real^2->real^2->real^2) (x:real^2) (y:real^2) =
            (c:real) % (u:real^2))) =
    (real_mul:real->real->real)
    ((real_sub:real->real->real) ((a:real^2)$1) ((b:real^2)$1))
    ((real_sub:real->real->real) ((b:real^2)$2) ((c:real^2)$2)) =
    (real_mul:real->real->real)
    ((real_sub:real->real->real) ((a:real^2)$2) ((b:real^2)$2))
    ((real_sub:real->real->real) ((b:real^2)$1) ((c:real^2)$1)) [84]
      by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),6,14,15;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [collinear]),6,84;
qed
  by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "a:real^2 = b")),2,5;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* More or less automatic proof of the main direction.                       *)
(* ------------------------------------------------------------------------- *)

let CEVA_WEAK = Miz3_inline.prove
 (`!A B C X Y Z P:real^2.
        ~(collinear {A,B,C}) /\
        between X (B,C) /\ between Y (A,C) /\ between Z (A,B) /\
        between P (A,X) /\ between P (B,Y) /\ between P (C,Z)
        ==> dist(B,X) * dist(C,Y) * dist(A,Z) =
            dist(X,C) * dist(Y,A) * dist(Z,B)`,
  ("@binding:100/ceva.ml:75:4:CEVA_WEAK:0", {miz|!(A:real^2) (B:real^2) (C:real^2) (X:real^2) (Y:real^2) (Z:real^2) (P:real^2).
    ~(collinear:(real^2->bool)->bool)
     {(A:real^2), (B:real^2), (C:real^2)} /\
    (between:real^2->real^2#real^2->bool) (X:real^2)
    ((B:real^2),(C:real^2)) /\
    (between:real^2->real^2#real^2->bool) (Y:real^2)
    ((A:real^2),(C:real^2)) /\
    (between:real^2->real^2#real^2->bool) (Z:real^2)
    ((A:real^2),(B:real^2)) /\
    (between:real^2->real^2#real^2->bool) (P:real^2)
    ((A:real^2),(X:real^2)) /\
    (between:real^2->real^2#real^2->bool) (P:real^2)
    ((B:real^2),(Y:real^2)) /\
    (between:real^2->real^2#real^2->bool) (P:real^2)
    ((C:real^2),(Z:real^2))
    ==> (real_mul:real->real->real)
        ((distance:real^2#real^2->real) ((B:real^2),(X:real^2)))
        ((real_mul:real->real->real)
         ((distance:real^2#real^2->real) ((C:real^2),(Y:real^2)))
        ((distance:real^2#real^2->real) ((A:real^2),(Z:real^2)))) =
        (real_mul:real->real->real)
        ((distance:real^2#real^2->real) ((X:real^2),(C:real^2)))
        ((real_mul:real->real->real)
         ((distance:real^2#real^2->real) ((Y:real^2),(A:real^2)))
        ((distance:real^2#real^2->real) ((Z:real^2),(B:real^2)))) [1]
proof
  !(P:real^2) (X:real^2) (C:real^2) (Y:real^2) (A:real^2) (Z:real^2) (B:real^2).
      ~(collinear:(real^2->bool)->bool)
       {(A:real^2), (B:real^2), (C:real^2)} /\
      (between:real^2->real^2#real^2->bool) (X:real^2)
      ((B:real^2),(C:real^2)) /\
      (between:real^2->real^2#real^2->bool) (Y:real^2)
      ((A:real^2),(C:real^2)) /\
      (between:real^2->real^2#real^2->bool) (Z:real^2)
      ((A:real^2),(B:real^2)) /\
      (between:real^2->real^2#real^2->bool) (P:real^2)
      ((A:real^2),(X:real^2)) /\
      (between:real^2->real^2#real^2->bool) (P:real^2)
      ((B:real^2),(Y:real^2)) /\
      (between:real^2->real^2#real^2->bool) (P:real^2)
      ((C:real^2),(Z:real^2))
      ==> (real_mul:real->real->real)
          ((distance:real^2#real^2->real) ((B:real^2),(X:real^2)))
          ((real_mul:real->real->real)
           ((distance:real^2#real^2->real) ((C:real^2),(Y:real^2)))
          ((distance:real^2#real^2->real) ((A:real^2),(Z:real^2)))) =
          (real_mul:real->real->real)
          ((distance:real^2#real^2->real) ((X:real^2),(C:real^2)))
          ((real_mul:real->real->real)
           ((distance:real^2#real^2->real) ((Y:real^2),(A:real^2)))
          ((distance:real^2#real^2->real) ((Z:real^2),(B:real^2)))) [2]
  proof
    let P X C Y A Z B be real^2;
    !(u''''':real) (u'''':real) (u''':real) (u'':real) (u':real) (u:real).
    (P:real^2) =
    (vector_add:real^2->real^2->real^2) ((u''''':real) % (C:real^2))
    ((real_sub:real->real->real) ((real_of_num:num->real)1) (u''''':real) %
    (Z:real^2))
    ==> (real_le:real->real->bool) (u''''':real) ((real_of_num:num->real)1)
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0) (u''''':real)
    ==> (P:real^2) =
    (vector_add:real^2->real^2->real^2) ((u'''':real) % (B:real^2))
    ((real_sub:real->real->real) ((real_of_num:num->real)1) (u'''':real) %
    (Y:real^2))
    ==> (real_le:real->real->bool) (u'''':real) ((real_of_num:num->real)1)
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0) (u'''':real)
    ==> (P:real^2) =
    (vector_add:real^2->real^2->real^2) ((u''':real) % (A:real^2))
    ((real_sub:real->real->real) ((real_of_num:num->real)1) (u''':real) %
    (X:real^2))
    ==> (real_le:real->real->bool) (u''':real) ((real_of_num:num->real)1)
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0) (u''':real)
    ==> (Z:real^2) =
    (vector_add:real^2->real^2->real^2) ((u'':real) % (A:real^2))
    ((real_sub:real->real->real) ((real_of_num:num->real)1) (u'':real) %
    (B:real^2))
    ==> (real_le:real->real->bool) (u'':real) ((real_of_num:num->real)1)
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0) (u'':real)
    ==> (Y:real^2) =
    (vector_add:real^2->real^2->real^2) ((u':real) % (A:real^2))
    ((real_sub:real->real->real) ((real_of_num:num->real)1) (u':real) %
    (C:real^2))
    ==> (real_le:real->real->bool) (u':real) ((real_of_num:num->real)1)
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0) (u':real)
    ==> (X:real^2) =
    (vector_add:real^2->real^2->real^2) ((u:real) % (B:real^2))
    ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real) %
    (C:real^2))
    ==> (real_le:real->real->bool) (u:real) ((real_of_num:num->real)1)
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0) (u:real)
    ==> ~((real_mul:real->real->real)
    ((real_sub:real->real->real) ((A:real^2)$1) ((B:real^2)$1))
    ((real_sub:real->real->real) ((B:real^2)$2) ((C:real^2)$2)) =
    (real_mul:real->real->real)
    ((real_sub:real->real->real) ((A:real^2)$2) ((B:real^2)$2))
    ((real_sub:real->real->real) ((B:real^2)$1) ((C:real^2)$1)))
    ==> (real_mul:real->real->real)
    ((vector_sub:real^2->real^2->real^2) (B:real^2) (X:real^2) dot
    (vector_sub:real^2->real^2->real^2) (B:real^2) (X:real^2))
    ((real_mul:real->real->real)
    ((vector_sub:real^2->real^2->real^2) (C:real^2) (Y:real^2) dot
    (vector_sub:real^2->real^2->real^2) (C:real^2) (Y:real^2))
    ((vector_sub:real^2->real^2->real^2) (A:real^2) (Z:real^2) dot
    (vector_sub:real^2->real^2->real^2) (A:real^2) (Z:real^2))) =
    (real_mul:real->real->real)
    ((vector_sub:real^2->real^2->real^2) (X:real^2) (C:real^2) dot
    (vector_sub:real^2->real^2->real^2) (X:real^2) (C:real^2))
    ((real_mul:real->real->real)
    ((vector_sub:real^2->real^2->real^2) (Y:real^2) (A:real^2) dot
    (vector_sub:real^2->real^2->real^2) (Y:real^2) (A:real^2))
    ((vector_sub:real^2->real^2->real^2) (Z:real^2) (B:real^2) dot
    (vector_sub:real^2->real^2->real^2) (Z:real^2) (B:real^2))) [3]
    proof
      let u''''' u'''' u''' u'' u' u be real;
      assume (P:real^2) =
             (vector_add:real^2->real^2->real^2)
             ((u''''':real) % (C:real^2))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u''''':real) %
              (Z:real^2)) [4];
      assume (real_le:real->real->bool) (u''''':real)
             ((real_of_num:num->real)1) [5];
      assume (real_le:real->real->bool) ((real_of_num:num->real)0)
             (u''''':real) [6];
      assume (P:real^2) =
             (vector_add:real^2->real^2->real^2)
             ((u'''':real) % (B:real^2))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u'''':real) %
              (Y:real^2)) [7];
      assume (real_le:real->real->bool) (u'''':real)
             ((real_of_num:num->real)1) [8];
      assume (real_le:real->real->bool) ((real_of_num:num->real)0)
             (u'''':real) [9];
      assume (P:real^2) =
             (vector_add:real^2->real^2->real^2)
             ((u''':real) % (A:real^2))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u''':real) %
              (X:real^2)) [10];
      assume (real_le:real->real->bool) (u''':real)
             ((real_of_num:num->real)1) [11];
      assume (real_le:real->real->bool) ((real_of_num:num->real)0)
             (u''':real) [12];
      assume (Z:real^2) =
             (vector_add:real^2->real^2->real^2)
             ((u'':real) % (A:real^2))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u'':real) %
              (B:real^2)) [13];
      assume (real_le:real->real->bool) (u'':real)
             ((real_of_num:num->real)1) [14];
      assume (real_le:real->real->bool) ((real_of_num:num->real)0)
             (u'':real) [15];
      assume (Y:real^2) =
             (vector_add:real^2->real^2->real^2)
             ((u':real) % (A:real^2))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u':real) %
              (C:real^2)) [16];
      assume (real_le:real->real->bool) (u':real)
             ((real_of_num:num->real)1) [17];
      assume (real_le:real->real->bool) ((real_of_num:num->real)0)
             (u':real) [18];
      assume (X:real^2) =
             (vector_add:real^2->real^2->real^2)
             ((u:real) % (B:real^2))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u:real) %
              (C:real^2)) [19];
      assume (real_le:real->real->bool) (u:real)
             ((real_of_num:num->real)1) [20];
      assume (real_le:real->real->bool) ((real_of_num:num->real)0)
             (u:real) [21];
      assume ~((real_mul:real->real->real)
               ((real_sub:real->real->real) ((A:real^2)$1)
               ((B:real^2)$1))
               ((real_sub:real->real->real) ((B:real^2)$2)
               ((C:real^2)$2)) =
               (real_mul:real->real->real)
               ((real_sub:real->real->real) ((A:real^2)$2)
               ((B:real^2)$2))
               ((real_sub:real->real->real) ((B:real^2)$1)
               ((C:real^2)$1))) [22];
      (real_le:real->real->bool) (u''''':real)
      ((real_of_num:num->real)1)
      ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
          (u''''':real)
      ==> (vector_add:real^2->real^2->real^2)
          ((u''''':real) % (C:real^2))
          ((real_sub:real->real->real) ((real_of_num:num->real)1)
           (u''''':real) %
           (vector_add:real^2->real^2->real^2)
           ((u'':real) % (A:real^2))
           ((real_sub:real->real->real) ((real_of_num:num->real)1)
            (u'':real) %
            (B:real^2))) =
          (vector_add:real^2->real^2->real^2)
          ((u'''':real) % (B:real^2))
          ((real_sub:real->real->real) ((real_of_num:num->real)1)
           (u'''':real) %
           (vector_add:real^2->real^2->real^2) ((u':real) % (A:real^2))
           ((real_sub:real->real->real) ((real_of_num:num->real)1)
            (u':real) %
            (C:real^2)))
      ==> (real_le:real->real->bool) (u'''':real)
          ((real_of_num:num->real)1)
      ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
          (u'''':real)
      ==> (vector_add:real^2->real^2->real^2)
          ((u''''':real) % (C:real^2))
          ((real_sub:real->real->real) ((real_of_num:num->real)1)
           (u''''':real) %
           (vector_add:real^2->real^2->real^2)
           ((u'':real) % (A:real^2))
           ((real_sub:real->real->real) ((real_of_num:num->real)1)
            (u'':real) %
            (B:real^2))) =
          (vector_add:real^2->real^2->real^2)
          ((u''':real) % (A:real^2))
          ((real_sub:real->real->real) ((real_of_num:num->real)1)
           (u''':real) %
           (vector_add:real^2->real^2->real^2) ((u:real) % (B:real^2))
           ((real_sub:real->real->real) ((real_of_num:num->real)1)
            (u:real) %
            (C:real^2)))
      ==> (real_mul:real->real->real)
          ((vector_sub:real^2->real^2->real^2) (B:real^2)
           ((vector_add:real^2->real^2->real^2) ((u:real) % (B:real^2))
           ((real_sub:real->real->real) ((real_of_num:num->real)1)
            (u:real) %
            (C:real^2))) dot
           (vector_sub:real^2->real^2->real^2) (B:real^2)
           ((vector_add:real^2->real^2->real^2) ((u:real) % (B:real^2))
           ((real_sub:real->real->real) ((real_of_num:num->real)1)
            (u:real) %
            (C:real^2))))
          ((real_mul:real->real->real)
           ((vector_sub:real^2->real^2->real^2) (C:real^2)
            ((vector_add:real^2->real^2->real^2)
             ((u':real) % (A:real^2))
            ((real_sub:real->real->real) ((real_of_num:num->real)1)
             (u':real) %
             (C:real^2))) dot
            (vector_sub:real^2->real^2->real^2) (C:real^2)
            ((vector_add:real^2->real^2->real^2)
             ((u':real) % (A:real^2))
            ((real_sub:real->real->real) ((real_of_num:num->real)1)
             (u':real) %
             (C:real^2))))
          ((vector_sub:real^2->real^2->real^2) (A:real^2)
           ((vector_add:real^2->real^2->real^2)
            ((u'':real) % (A:real^2))
           ((real_sub:real->real->real) ((real_of_num:num->real)1)
            (u'':real) %
            (B:real^2))) dot
           (vector_sub:real^2->real^2->real^2) (A:real^2)
           ((vector_add:real^2->real^2->real^2)
            ((u'':real) % (A:real^2))
           ((real_sub:real->real->real) ((real_of_num:num->real)1)
            (u'':real) %
            (B:real^2))))) =
          (real_mul:real->real->real)
          ((vector_sub:real^2->real^2->real^2)
           ((vector_add:real^2->real^2->real^2) ((u:real) % (B:real^2))
           ((real_sub:real->real->real) ((real_of_num:num->real)1)
            (u:real) %
            (C:real^2)))
           (C:real^2) dot
           (vector_sub:real^2->real^2->real^2)
           ((vector_add:real^2->real^2->real^2) ((u:real) % (B:real^2))
           ((real_sub:real->real->real) ((real_of_num:num->real)1)
            (u:real) %
            (C:real^2)))
           (C:real^2))
          ((real_mul:real->real->real)
           ((vector_sub:real^2->real^2->real^2)
            ((vector_add:real^2->real^2->real^2)
             ((u':real) % (A:real^2))
            ((real_sub:real->real->real) ((real_of_num:num->real)1)
             (u':real) %
             (C:real^2)))
            (A:real^2) dot
            (vector_sub:real^2->real^2->real^2)
            ((vector_add:real^2->real^2->real^2)
             ((u':real) % (A:real^2))
            ((real_sub:real->real->real) ((real_of_num:num->real)1)
             (u':real) %
             (C:real^2)))
            (A:real^2))
          ((vector_sub:real^2->real^2->real^2)
           ((vector_add:real^2->real^2->real^2)
            ((u'':real) % (A:real^2))
           ((real_sub:real->real->real) ((real_of_num:num->real)1)
            (u'':real) %
            (B:real^2)))
           (B:real^2) dot
           (vector_sub:real^2->real^2->real^2)
           ((vector_add:real^2->real^2->real^2)
            ((u'':real) % (A:real^2))
           ((real_sub:real->real->real) ((real_of_num:num->real)1)
            (u'':real) %
            (B:real^2)))
           (B:real^2))) [23]
      proof
        assume (real_le:real->real->bool) (u''''':real)
               ((real_of_num:num->real)1) [24];
        assume (real_le:real->real->bool) ((real_of_num:num->real)0)
               (u''''':real) [25];
        assume (vector_add:real^2->real^2->real^2)
               ((u''''':real) % (C:real^2))
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
                (u''''':real) %
                (vector_add:real^2->real^2->real^2)
                ((u'':real) % (A:real^2))
                ((real_sub:real->real->real) ((real_of_num:num->real)1)
                 (u'':real) %
                 (B:real^2))) =
               (vector_add:real^2->real^2->real^2)
               ((u'''':real) % (B:real^2))
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
                (u'''':real) %
                (vector_add:real^2->real^2->real^2)
                ((u':real) % (A:real^2))
                ((real_sub:real->real->real) ((real_of_num:num->real)1)
                 (u':real) %
                 (C:real^2))) [26];
        assume (real_le:real->real->bool) (u'''':real)
               ((real_of_num:num->real)1) [27];
        assume (real_le:real->real->bool) ((real_of_num:num->real)0)
               (u'''':real) [28];
        assume (vector_add:real^2->real^2->real^2)
               ((u''''':real) % (C:real^2))
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
                (u''''':real) %
                (vector_add:real^2->real^2->real^2)
                ((u'':real) % (A:real^2))
                ((real_sub:real->real->real) ((real_of_num:num->real)1)
                 (u'':real) %
                 (B:real^2))) =
               (vector_add:real^2->real^2->real^2)
               ((u''':real) % (A:real^2))
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
                (u''':real) %
                (vector_add:real^2->real^2->real^2)
                ((u:real) % (B:real^2))
                ((real_sub:real->real->real) ((real_of_num:num->real)1)
                 (u:real) %
                 (C:real^2))) [29];
        ~((real_mul:real->real->real)
          ((real_sub:real->real->real) ((A:real^2)$1) ((B:real^2)$1))
          ((real_sub:real->real->real) ((B:real^2)$2) ((C:real^2)$2)) =
          (real_mul:real->real->real)
          ((real_sub:real->real->real) ((A:real^2)$2) ((B:real^2)$2))
          ((real_sub:real->real->real) ((B:real^2)$1) ((C:real^2)$1)))
        ==> (real_add:real->real->real)
            ((real_mul:real->real->real) (u''':real) ((A:real^2)$1))
            ((real_mul:real->real->real)
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
             (u''':real))
            ((real_add:real->real->real)
             ((real_mul:real->real->real) (u:real) ((B:real^2)$1))
            ((real_mul:real->real->real)
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
             (u:real))
            ((C:real^2)$1)))) =
            (real_add:real->real->real)
            ((real_mul:real->real->real) (u''''':real) ((C:real^2)$1))
            ((real_mul:real->real->real)
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
             (u''''':real))
            ((real_add:real->real->real)
             ((real_mul:real->real->real) (u'':real) ((A:real^2)$1))
            ((real_mul:real->real->real)
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
             (u'':real))
            ((B:real^2)$1)))) /\
            (real_add:real->real->real)
            ((real_mul:real->real->real) (u''':real) ((A:real^2)$2))
            ((real_mul:real->real->real)
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
             (u''':real))
            ((real_add:real->real->real)
             ((real_mul:real->real->real) (u:real) ((B:real^2)$2))
            ((real_mul:real->real->real)
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
             (u:real))
            ((C:real^2)$2)))) =
            (real_add:real->real->real)
            ((real_mul:real->real->real) (u''''':real) ((C:real^2)$2))
            ((real_mul:real->real->real)
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
             (u''''':real))
            ((real_add:real->real->real)
             ((real_mul:real->real->real) (u'':real) ((A:real^2)$2))
            ((real_mul:real->real->real)
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
             (u'':real))
            ((B:real^2)$2))))
        ==> (real_add:real->real->real)
            ((real_mul:real->real->real) (u'''':real) ((B:real^2)$1))
            ((real_mul:real->real->real)
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
             (u'''':real))
            ((real_add:real->real->real)
             ((real_mul:real->real->real) (u':real) ((A:real^2)$1))
            ((real_mul:real->real->real)
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
             (u':real))
            ((C:real^2)$1)))) =
            (real_add:real->real->real)
            ((real_mul:real->real->real) (u''''':real) ((C:real^2)$1))
            ((real_mul:real->real->real)
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
             (u''''':real))
            ((real_add:real->real->real)
             ((real_mul:real->real->real) (u'':real) ((A:real^2)$1))
            ((real_mul:real->real->real)
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
             (u'':real))
            ((B:real^2)$1)))) /\
            (real_add:real->real->real)
            ((real_mul:real->real->real) (u'''':real) ((B:real^2)$2))
            ((real_mul:real->real->real)
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
             (u'''':real))
            ((real_add:real->real->real)
             ((real_mul:real->real->real) (u':real) ((A:real^2)$2))
            ((real_mul:real->real->real)
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
             (u':real))
            ((C:real^2)$2)))) =
            (real_add:real->real->real)
            ((real_mul:real->real->real) (u''''':real) ((C:real^2)$2))
            ((real_mul:real->real->real)
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
             (u''''':real))
            ((real_add:real->real->real)
             ((real_mul:real->real->real) (u'':real) ((A:real^2)$2))
            ((real_mul:real->real->real)
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
             (u'':real))
            ((B:real^2)$2))))
        ==> (real_mul:real->real->real)
            ((real_add:real->real->real)
             ((real_mul:real->real->real)
              ((real_sub:real->real->real) ((B:real^2)$1)
              ((real_add:real->real->real)
               ((real_mul:real->real->real) (u:real) ((B:real^2)$1))
              ((real_mul:real->real->real)
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
               (u:real))
              ((C:real^2)$1))))
             ((real_sub:real->real->real) ((B:real^2)$1)
             ((real_add:real->real->real)
              ((real_mul:real->real->real) (u:real) ((B:real^2)$1))
             ((real_mul:real->real->real)
              ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u:real))
             ((C:real^2)$1)))))
            ((real_mul:real->real->real)
             ((real_sub:real->real->real) ((B:real^2)$2)
             ((real_add:real->real->real)
              ((real_mul:real->real->real) (u:real) ((B:real^2)$2))
             ((real_mul:real->real->real)
              ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u:real))
             ((C:real^2)$2))))
            ((real_sub:real->real->real) ((B:real^2)$2)
            ((real_add:real->real->real)
             ((real_mul:real->real->real) (u:real) ((B:real^2)$2))
            ((real_mul:real->real->real)
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
             (u:real))
            ((C:real^2)$2))))))
            ((real_mul:real->real->real)
             ((real_add:real->real->real)
              ((real_mul:real->real->real)
               ((real_sub:real->real->real) ((C:real^2)$1)
               ((real_add:real->real->real)
                ((real_mul:real->real->real) (u':real) ((A:real^2)$1))
               ((real_mul:real->real->real)
                ((real_sub:real->real->real) ((real_of_num:num->real)1)
                (u':real))
               ((C:real^2)$1))))
              ((real_sub:real->real->real) ((C:real^2)$1)
              ((real_add:real->real->real)
               ((real_mul:real->real->real) (u':real) ((A:real^2)$1))
              ((real_mul:real->real->real)
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
               (u':real))
              ((C:real^2)$1)))))
             ((real_mul:real->real->real)
              ((real_sub:real->real->real) ((C:real^2)$2)
              ((real_add:real->real->real)
               ((real_mul:real->real->real) (u':real) ((A:real^2)$2))
              ((real_mul:real->real->real)
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
               (u':real))
              ((C:real^2)$2))))
             ((real_sub:real->real->real) ((C:real^2)$2)
             ((real_add:real->real->real)
              ((real_mul:real->real->real) (u':real) ((A:real^2)$2))
             ((real_mul:real->real->real)
              ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u':real))
             ((C:real^2)$2))))))
            ((real_add:real->real->real)
             ((real_mul:real->real->real)
              ((real_sub:real->real->real) ((A:real^2)$1)
              ((real_add:real->real->real)
               ((real_mul:real->real->real) (u'':real) ((A:real^2)$1))
              ((real_mul:real->real->real)
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
               (u'':real))
              ((B:real^2)$1))))
             ((real_sub:real->real->real) ((A:real^2)$1)
             ((real_add:real->real->real)
              ((real_mul:real->real->real) (u'':real) ((A:real^2)$1))
             ((real_mul:real->real->real)
              ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u'':real))
             ((B:real^2)$1)))))
            ((real_mul:real->real->real)
             ((real_sub:real->real->real) ((A:real^2)$2)
             ((real_add:real->real->real)
              ((real_mul:real->real->real) (u'':real) ((A:real^2)$2))
             ((real_mul:real->real->real)
              ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u'':real))
             ((B:real^2)$2))))
            ((real_sub:real->real->real) ((A:real^2)$2)
            ((real_add:real->real->real)
             ((real_mul:real->real->real) (u'':real) ((A:real^2)$2))
            ((real_mul:real->real->real)
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
             (u'':real))
            ((B:real^2)$2))))))) =
            (real_mul:real->real->real)
            ((real_add:real->real->real)
             ((real_mul:real->real->real)
              ((real_sub:real->real->real)
               ((real_add:real->real->real)
                ((real_mul:real->real->real) (u:real) ((B:real^2)$1))
               ((real_mul:real->real->real)
                ((real_sub:real->real->real) ((real_of_num:num->real)1)
                (u:real))
               ((C:real^2)$1)))
              ((C:real^2)$1))
             ((real_sub:real->real->real)
              ((real_add:real->real->real)
               ((real_mul:real->real->real) (u:real) ((B:real^2)$1))
              ((real_mul:real->real->real)
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
               (u:real))
              ((C:real^2)$1)))
             ((C:real^2)$1)))
            ((real_mul:real->real->real)
             ((real_sub:real->real->real)
              ((real_add:real->real->real)
               ((real_mul:real->real->real) (u:real) ((B:real^2)$2))
              ((real_mul:real->real->real)
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
               (u:real))
              ((C:real^2)$2)))
             ((C:real^2)$2))
            ((real_sub:real->real->real)
             ((real_add:real->real->real)
              ((real_mul:real->real->real) (u:real) ((B:real^2)$2))
             ((real_mul:real->real->real)
              ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u:real))
             ((C:real^2)$2)))
            ((C:real^2)$2))))
            ((real_mul:real->real->real)
             ((real_add:real->real->real)
              ((real_mul:real->real->real)
               ((real_sub:real->real->real)
                ((real_add:real->real->real)
                 ((real_mul:real->real->real) (u':real) ((A:real^2)$1))
                ((real_mul:real->real->real)
                 ((real_sub:real->real->real)
                  ((real_of_num:num->real)1)
                 (u':real))
                ((C:real^2)$1)))
               ((A:real^2)$1))
              ((real_sub:real->real->real)
               ((real_add:real->real->real)
                ((real_mul:real->real->real) (u':real) ((A:real^2)$1))
               ((real_mul:real->real->real)
                ((real_sub:real->real->real) ((real_of_num:num->real)1)
                (u':real))
               ((C:real^2)$1)))
              ((A:real^2)$1)))
             ((real_mul:real->real->real)
              ((real_sub:real->real->real)
               ((real_add:real->real->real)
                ((real_mul:real->real->real) (u':real) ((A:real^2)$2))
               ((real_mul:real->real->real)
                ((real_sub:real->real->real) ((real_of_num:num->real)1)
                (u':real))
               ((C:real^2)$2)))
              ((A:real^2)$2))
             ((real_sub:real->real->real)
              ((real_add:real->real->real)
               ((real_mul:real->real->real) (u':real) ((A:real^2)$2))
              ((real_mul:real->real->real)
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
               (u':real))
              ((C:real^2)$2)))
             ((A:real^2)$2))))
            ((real_add:real->real->real)
             ((real_mul:real->real->real)
              ((real_sub:real->real->real)
               ((real_add:real->real->real)
                ((real_mul:real->real->real) (u'':real) ((A:real^2)$1))
               ((real_mul:real->real->real)
                ((real_sub:real->real->real) ((real_of_num:num->real)1)
                (u'':real))
               ((B:real^2)$1)))
              ((B:real^2)$1))
             ((real_sub:real->real->real)
              ((real_add:real->real->real)
               ((real_mul:real->real->real) (u'':real) ((A:real^2)$1))
              ((real_mul:real->real->real)
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
               (u'':real))
              ((B:real^2)$1)))
             ((B:real^2)$1)))
            ((real_mul:real->real->real)
             ((real_sub:real->real->real)
              ((real_add:real->real->real)
               ((real_mul:real->real->real) (u'':real) ((A:real^2)$2))
              ((real_mul:real->real->real)
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
               (u'':real))
              ((B:real^2)$2)))
             ((B:real^2)$2))
            ((real_sub:real->real->real)
             ((real_add:real->real->real)
              ((real_mul:real->real->real) (u'':real) ((A:real^2)$2))
             ((real_mul:real->real->real)
              ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u'':real))
             ((B:real^2)$2)))
            ((B:real^2)$2))))) [30]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (CONV_TAC REAL_RING),21,20,18,17,15,14,12,11,28,27,25,24;
        (real_add:real->real->real)
        ((real_mul:real->real->real) (u''':real) ((A:real^2)$1))
        ((real_mul:real->real->real)
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         (u''':real))
        ((real_add:real->real->real)
         ((real_mul:real->real->real) (u:real) ((B:real^2)$1))
        ((real_mul:real->real->real)
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         (u:real))
        ((C:real^2)$1)))) =
        (real_add:real->real->real)
        ((real_mul:real->real->real) (u''''':real) ((C:real^2)$1))
        ((real_mul:real->real->real)
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         (u''''':real))
        ((real_add:real->real->real)
         ((real_mul:real->real->real) (u'':real) ((A:real^2)$1))
        ((real_mul:real->real->real)
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         (u'':real))
        ((B:real^2)$1)))) /\
        (real_add:real->real->real)
        ((real_mul:real->real->real) (u''':real) ((A:real^2)$2))
        ((real_mul:real->real->real)
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         (u''':real))
        ((real_add:real->real->real)
         ((real_mul:real->real->real) (u:real) ((B:real^2)$2))
        ((real_mul:real->real->real)
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         (u:real))
        ((C:real^2)$2)))) =
        (real_add:real->real->real)
        ((real_mul:real->real->real) (u''''':real) ((C:real^2)$2))
        ((real_mul:real->real->real)
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         (u''''':real))
        ((real_add:real->real->real)
         ((real_mul:real->real->real) (u'':real) ((A:real^2)$2))
        ((real_mul:real->real->real)
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         (u'':real))
        ((B:real^2)$2))))
        ==> (real_add:real->real->real)
            ((real_mul:real->real->real) (u'''':real) ((B:real^2)$1))
            ((real_mul:real->real->real)
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
             (u'''':real))
            ((real_add:real->real->real)
             ((real_mul:real->real->real) (u':real) ((A:real^2)$1))
            ((real_mul:real->real->real)
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
             (u':real))
            ((C:real^2)$1)))) =
            (real_add:real->real->real)
            ((real_mul:real->real->real) (u''''':real) ((C:real^2)$1))
            ((real_mul:real->real->real)
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
             (u''''':real))
            ((real_add:real->real->real)
             ((real_mul:real->real->real) (u'':real) ((A:real^2)$1))
            ((real_mul:real->real->real)
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
             (u'':real))
            ((B:real^2)$1)))) /\
            (real_add:real->real->real)
            ((real_mul:real->real->real) (u'''':real) ((B:real^2)$2))
            ((real_mul:real->real->real)
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
             (u'''':real))
            ((real_add:real->real->real)
             ((real_mul:real->real->real) (u':real) ((A:real^2)$2))
            ((real_mul:real->real->real)
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
             (u':real))
            ((C:real^2)$2)))) =
            (real_add:real->real->real)
            ((real_mul:real->real->real) (u''''':real) ((C:real^2)$2))
            ((real_mul:real->real->real)
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
             (u''''':real))
            ((real_add:real->real->real)
             ((real_mul:real->real->real) (u'':real) ((A:real^2)$2))
            ((real_mul:real->real->real)
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
             (u'':real))
            ((B:real^2)$2))))
        ==> (real_mul:real->real->real)
            ((real_add:real->real->real)
             ((real_mul:real->real->real)
              ((real_sub:real->real->real) ((B:real^2)$1)
              ((real_add:real->real->real)
               ((real_mul:real->real->real) (u:real) ((B:real^2)$1))
              ((real_mul:real->real->real)
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
               (u:real))
              ((C:real^2)$1))))
             ((real_sub:real->real->real) ((B:real^2)$1)
             ((real_add:real->real->real)
              ((real_mul:real->real->real) (u:real) ((B:real^2)$1))
             ((real_mul:real->real->real)
              ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u:real))
             ((C:real^2)$1)))))
            ((real_mul:real->real->real)
             ((real_sub:real->real->real) ((B:real^2)$2)
             ((real_add:real->real->real)
              ((real_mul:real->real->real) (u:real) ((B:real^2)$2))
             ((real_mul:real->real->real)
              ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u:real))
             ((C:real^2)$2))))
            ((real_sub:real->real->real) ((B:real^2)$2)
            ((real_add:real->real->real)
             ((real_mul:real->real->real) (u:real) ((B:real^2)$2))
            ((real_mul:real->real->real)
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
             (u:real))
            ((C:real^2)$2))))))
            ((real_mul:real->real->real)
             ((real_add:real->real->real)
              ((real_mul:real->real->real)
               ((real_sub:real->real->real) ((C:real^2)$1)
               ((real_add:real->real->real)
                ((real_mul:real->real->real) (u':real) ((A:real^2)$1))
               ((real_mul:real->real->real)
                ((real_sub:real->real->real) ((real_of_num:num->real)1)
                (u':real))
               ((C:real^2)$1))))
              ((real_sub:real->real->real) ((C:real^2)$1)
              ((real_add:real->real->real)
               ((real_mul:real->real->real) (u':real) ((A:real^2)$1))
              ((real_mul:real->real->real)
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
               (u':real))
              ((C:real^2)$1)))))
             ((real_mul:real->real->real)
              ((real_sub:real->real->real) ((C:real^2)$2)
              ((real_add:real->real->real)
               ((real_mul:real->real->real) (u':real) ((A:real^2)$2))
              ((real_mul:real->real->real)
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
               (u':real))
              ((C:real^2)$2))))
             ((real_sub:real->real->real) ((C:real^2)$2)
             ((real_add:real->real->real)
              ((real_mul:real->real->real) (u':real) ((A:real^2)$2))
             ((real_mul:real->real->real)
              ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u':real))
             ((C:real^2)$2))))))
            ((real_add:real->real->real)
             ((real_mul:real->real->real)
              ((real_sub:real->real->real) ((A:real^2)$1)
              ((real_add:real->real->real)
               ((real_mul:real->real->real) (u'':real) ((A:real^2)$1))
              ((real_mul:real->real->real)
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
               (u'':real))
              ((B:real^2)$1))))
             ((real_sub:real->real->real) ((A:real^2)$1)
             ((real_add:real->real->real)
              ((real_mul:real->real->real) (u'':real) ((A:real^2)$1))
             ((real_mul:real->real->real)
              ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u'':real))
             ((B:real^2)$1)))))
            ((real_mul:real->real->real)
             ((real_sub:real->real->real) ((A:real^2)$2)
             ((real_add:real->real->real)
              ((real_mul:real->real->real) (u'':real) ((A:real^2)$2))
             ((real_mul:real->real->real)
              ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u'':real))
             ((B:real^2)$2))))
            ((real_sub:real->real->real) ((A:real^2)$2)
            ((real_add:real->real->real)
             ((real_mul:real->real->real) (u'':real) ((A:real^2)$2))
            ((real_mul:real->real->real)
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
             (u'':real))
            ((B:real^2)$2))))))) =
            (real_mul:real->real->real)
            ((real_add:real->real->real)
             ((real_mul:real->real->real)
              ((real_sub:real->real->real)
               ((real_add:real->real->real)
                ((real_mul:real->real->real) (u:real) ((B:real^2)$1))
               ((real_mul:real->real->real)
                ((real_sub:real->real->real) ((real_of_num:num->real)1)
                (u:real))
               ((C:real^2)$1)))
              ((C:real^2)$1))
             ((real_sub:real->real->real)
              ((real_add:real->real->real)
               ((real_mul:real->real->real) (u:real) ((B:real^2)$1))
              ((real_mul:real->real->real)
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
               (u:real))
              ((C:real^2)$1)))
             ((C:real^2)$1)))
            ((real_mul:real->real->real)
             ((real_sub:real->real->real)
              ((real_add:real->real->real)
               ((real_mul:real->real->real) (u:real) ((B:real^2)$2))
              ((real_mul:real->real->real)
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
               (u:real))
              ((C:real^2)$2)))
             ((C:real^2)$2))
            ((real_sub:real->real->real)
             ((real_add:real->real->real)
              ((real_mul:real->real->real) (u:real) ((B:real^2)$2))
             ((real_mul:real->real->real)
              ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u:real))
             ((C:real^2)$2)))
            ((C:real^2)$2))))
            ((real_mul:real->real->real)
             ((real_add:real->real->real)
              ((real_mul:real->real->real)
               ((real_sub:real->real->real)
                ((real_add:real->real->real)
                 ((real_mul:real->real->real) (u':real) ((A:real^2)$1))
                ((real_mul:real->real->real)
                 ((real_sub:real->real->real)
                  ((real_of_num:num->real)1)
                 (u':real))
                ((C:real^2)$1)))
               ((A:real^2)$1))
              ((real_sub:real->real->real)
               ((real_add:real->real->real)
                ((real_mul:real->real->real) (u':real) ((A:real^2)$1))
               ((real_mul:real->real->real)
                ((real_sub:real->real->real) ((real_of_num:num->real)1)
                (u':real))
               ((C:real^2)$1)))
              ((A:real^2)$1)))
             ((real_mul:real->real->real)
              ((real_sub:real->real->real)
               ((real_add:real->real->real)
                ((real_mul:real->real->real) (u':real) ((A:real^2)$2))
               ((real_mul:real->real->real)
                ((real_sub:real->real->real) ((real_of_num:num->real)1)
                (u':real))
               ((C:real^2)$2)))
              ((A:real^2)$2))
             ((real_sub:real->real->real)
              ((real_add:real->real->real)
               ((real_mul:real->real->real) (u':real) ((A:real^2)$2))
              ((real_mul:real->real->real)
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
               (u':real))
              ((C:real^2)$2)))
             ((A:real^2)$2))))
            ((real_add:real->real->real)
             ((real_mul:real->real->real)
              ((real_sub:real->real->real)
               ((real_add:real->real->real)
                ((real_mul:real->real->real) (u'':real) ((A:real^2)$1))
               ((real_mul:real->real->real)
                ((real_sub:real->real->real) ((real_of_num:num->real)1)
                (u'':real))
               ((B:real^2)$1)))
              ((B:real^2)$1))
             ((real_sub:real->real->real)
              ((real_add:real->real->real)
               ((real_mul:real->real->real) (u'':real) ((A:real^2)$1))
              ((real_mul:real->real->real)
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
               (u'':real))
              ((B:real^2)$1)))
             ((B:real^2)$1)))
            ((real_mul:real->real->real)
             ((real_sub:real->real->real)
              ((real_add:real->real->real)
               ((real_mul:real->real->real) (u'':real) ((A:real^2)$2))
              ((real_mul:real->real->real)
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
               (u'':real))
              ((B:real^2)$2)))
             ((B:real^2)$2))
            ((real_sub:real->real->real)
             ((real_add:real->real->real)
              ((real_mul:real->real->real) (u'':real) ((A:real^2)$2))
             ((real_mul:real->real->real)
              ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u'':real))
             ((B:real^2)$2)))
            ((B:real^2)$2))))) [31]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (check ((o) is_neg concl)))),22,21,20,18,17,15,14,12,11,28,27,25,24,30;
        (vector_add:real^2->real^2->real^2) ((u''':real) % (A:real^2))
        ((real_sub:real->real->real) ((real_of_num:num->real)1)
         (u''':real) %
         (vector_add:real^2->real^2->real^2) ((u:real) % (B:real^2))
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
          (u:real) %
          (C:real^2))) =
        (vector_add:real^2->real^2->real^2)
        ((u''''':real) % (C:real^2))
        ((real_sub:real->real->real) ((real_of_num:num->real)1)
         (u''''':real) %
         (vector_add:real^2->real^2->real^2) ((u'':real) % (A:real^2))
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
          (u'':real) %
          (B:real^2)))
        ==> (vector_add:real^2->real^2->real^2)
            ((u'''':real) % (B:real^2))
            ((real_sub:real->real->real) ((real_of_num:num->real)1)
             (u'''':real) %
             (vector_add:real^2->real^2->real^2)
             ((u':real) % (A:real^2))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u':real) %
              (C:real^2))) =
            (vector_add:real^2->real^2->real^2)
            ((u''''':real) % (C:real^2))
            ((real_sub:real->real->real) ((real_of_num:num->real)1)
             (u''''':real) %
             (vector_add:real^2->real^2->real^2)
             ((u'':real) % (A:real^2))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u'':real) %
              (B:real^2)))
        ==> (real_mul:real->real->real)
            ((vector_sub:real^2->real^2->real^2) (B:real^2)
             ((vector_add:real^2->real^2->real^2)
              ((u:real) % (B:real^2))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u:real) %
              (C:real^2))) dot
             (vector_sub:real^2->real^2->real^2) (B:real^2)
             ((vector_add:real^2->real^2->real^2)
              ((u:real) % (B:real^2))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u:real) %
              (C:real^2))))
            ((real_mul:real->real->real)
             ((vector_sub:real^2->real^2->real^2) (C:real^2)
              ((vector_add:real^2->real^2->real^2)
               ((u':real) % (A:real^2))
              ((real_sub:real->real->real) ((real_of_num:num->real)1)
               (u':real) %
               (C:real^2))) dot
              (vector_sub:real^2->real^2->real^2) (C:real^2)
              ((vector_add:real^2->real^2->real^2)
               ((u':real) % (A:real^2))
              ((real_sub:real->real->real) ((real_of_num:num->real)1)
               (u':real) %
               (C:real^2))))
            ((vector_sub:real^2->real^2->real^2) (A:real^2)
             ((vector_add:real^2->real^2->real^2)
              ((u'':real) % (A:real^2))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u'':real) %
              (B:real^2))) dot
             (vector_sub:real^2->real^2->real^2) (A:real^2)
             ((vector_add:real^2->real^2->real^2)
              ((u'':real) % (A:real^2))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u'':real) %
              (B:real^2))))) =
            (real_mul:real->real->real)
            ((vector_sub:real^2->real^2->real^2)
             ((vector_add:real^2->real^2->real^2)
              ((u:real) % (B:real^2))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u:real) %
              (C:real^2)))
             (C:real^2) dot
             (vector_sub:real^2->real^2->real^2)
             ((vector_add:real^2->real^2->real^2)
              ((u:real) % (B:real^2))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u:real) %
              (C:real^2)))
             (C:real^2))
            ((real_mul:real->real->real)
             ((vector_sub:real^2->real^2->real^2)
              ((vector_add:real^2->real^2->real^2)
               ((u':real) % (A:real^2))
              ((real_sub:real->real->real) ((real_of_num:num->real)1)
               (u':real) %
               (C:real^2)))
              (A:real^2) dot
              (vector_sub:real^2->real^2->real^2)
              ((vector_add:real^2->real^2->real^2)
               ((u':real) % (A:real^2))
              ((real_sub:real->real->real) ((real_of_num:num->real)1)
               (u':real) %
               (C:real^2)))
              (A:real^2))
            ((vector_sub:real^2->real^2->real^2)
             ((vector_add:real^2->real^2->real^2)
              ((u'':real) % (A:real^2))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u'':real) %
              (B:real^2)))
             (B:real^2) dot
             (vector_sub:real^2->real^2->real^2)
             ((vector_add:real^2->real^2->real^2)
              ((u'':real) % (A:real^2))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u'':real) %
              (B:real^2)))
             (B:real^2))) [32] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC
  [dot;
  SUM_2;
  VECTOR_SUB_COMPONENT;
  DIMINDEX_2;
  VECTOR_ADD_COMPONENT;
  CART_EQ;
  FORALL_2;
  VECTOR_MUL_COMPONENT;
  ARITH]),22,21,20,18,17,15,14,12,11,28,27,25,24,31;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM ((o) MP_TAC SYM))),22,21,20,18,17,15,14,12,11,29,28,27,26,25,24,32;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM ((o) SUBST_ALL_TAC (check ((o) ((o) is_var lhs) concl))))),22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,23;
    ~((real_mul:real->real->real)
    ((real_sub:real->real->real) ((A:real^2)$1) ((B:real^2)$1))
    ((real_sub:real->real->real) ((B:real^2)$2) ((C:real^2)$2)) =
    (real_mul:real->real->real)
    ((real_sub:real->real->real) ((A:real^2)$2) ((B:real^2)$2))
    ((real_sub:real->real->real) ((B:real^2)$1) ((C:real^2)$1))) /\
    (?(u:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (u:real) /\
    (real_le:real->real->bool) (u:real) ((real_of_num:num->real)1) /\
    (X:real^2) =
    (vector_add:real^2->real^2->real^2) ((u:real) % (B:real^2))
    ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real) %
    (C:real^2))) /\
    (?(u:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (u:real) /\
    (real_le:real->real->bool) (u:real) ((real_of_num:num->real)1) /\
    (Y:real^2) =
    (vector_add:real^2->real^2->real^2) ((u:real) % (A:real^2))
    ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real) %
    (C:real^2))) /\
    (?(u:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (u:real) /\
    (real_le:real->real->bool) (u:real) ((real_of_num:num->real)1) /\
    (Z:real^2) =
    (vector_add:real^2->real^2->real^2) ((u:real) % (A:real^2))
    ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real) %
    (B:real^2))) /\
    (?(u:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (u:real) /\
    (real_le:real->real->bool) (u:real) ((real_of_num:num->real)1) /\
    (P:real^2) =
    (vector_add:real^2->real^2->real^2) ((u:real) % (A:real^2))
    ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real) %
    (X:real^2))) /\
    (?(u:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (u:real) /\
    (real_le:real->real->bool) (u:real) ((real_of_num:num->real)1) /\
    (P:real^2) =
    (vector_add:real^2->real^2->real^2) ((u:real) % (B:real^2))
    ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real) %
    (Y:real^2))) /\
    (?(u:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (u:real) /\
    (real_le:real->real->bool) (u:real) ((real_of_num:num->real)1) /\
    (P:real^2) =
    (vector_add:real^2->real^2->real^2) ((u:real) % (C:real^2))
    ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real) %
    (Z:real^2)))
    ==> (real_mul:real->real->real)
    ((vector_sub:real^2->real^2->real^2) (B:real^2) (X:real^2) dot
    (vector_sub:real^2->real^2->real^2) (B:real^2) (X:real^2))
    ((real_mul:real->real->real)
    ((vector_sub:real^2->real^2->real^2) (C:real^2) (Y:real^2) dot
    (vector_sub:real^2->real^2->real^2) (C:real^2) (Y:real^2))
    ((vector_sub:real^2->real^2->real^2) (A:real^2) (Z:real^2) dot
    (vector_sub:real^2->real^2->real^2) (A:real^2) (Z:real^2))) =
    (real_mul:real->real->real)
    ((vector_sub:real^2->real^2->real^2) (X:real^2) (C:real^2) dot
    (vector_sub:real^2->real^2->real^2) (X:real^2) (C:real^2))
    ((real_mul:real->real->real)
    ((vector_sub:real^2->real^2->real^2) (Y:real^2) (A:real^2) dot
    (vector_sub:real^2->real^2->real^2) (Y:real^2) (A:real^2))
    ((vector_sub:real^2->real^2->real^2) (Z:real^2) (B:real^2) dot
    (vector_sub:real^2->real^2->real^2) (Z:real^2) (B:real^2))) [33]
      by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [dist; NORM_CROSS; COLLINEAR; BETWEEN_THM]),33;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* More laborious proof of equivalence.                                      *)
(* ------------------------------------------------------------------------- *)

let CEVA = Miz3_inline.prove
 (`!A B C X Y Z:real^2.
        ~(collinear {A,B,C}) /\
        between X (B,C) /\ between Y (C,A) /\ between Z (A,B)
        ==> (dist(B,X) * dist(C,Y) * dist(A,Z) =
             dist(X,C) * dist(Y,A) * dist(Z,B) <=>
             (?P. between P (A,X) /\ between P (B,Y) /\ between P (C,Z)))`,
  ("@binding:100/ceva.ml:95:4:CEVA:0", {miz|!(A:real^2) (B:real^2) (C:real^2) (X:real^2) (Y:real^2) (Z:real^2).
    ~(collinear:(real^2->bool)->bool)
     {(A:real^2), (B:real^2), (C:real^2)} /\
    (between:real^2->real^2#real^2->bool) (X:real^2)
    ((B:real^2),(C:real^2)) /\
    (between:real^2->real^2#real^2->bool) (Y:real^2)
    ((C:real^2),(A:real^2)) /\
    (between:real^2->real^2#real^2->bool) (Z:real^2)
    ((A:real^2),(B:real^2))
    ==> ((real_mul:real->real->real)
         ((distance:real^2#real^2->real) ((B:real^2),(X:real^2)))
         ((real_mul:real->real->real)
          ((distance:real^2#real^2->real) ((C:real^2),(Y:real^2)))
         ((distance:real^2#real^2->real) ((A:real^2),(Z:real^2)))) =
         (real_mul:real->real->real)
         ((distance:real^2#real^2->real) ((X:real^2),(C:real^2)))
         ((real_mul:real->real->real)
          ((distance:real^2#real^2->real) ((Y:real^2),(A:real^2)))
         ((distance:real^2#real^2->real) ((Z:real^2),(B:real^2))))) =
        (?(P:real^2).
             (between:real^2->real^2#real^2->bool) (P:real^2)
             ((A:real^2),(X:real^2)) /\
             (between:real^2->real^2#real^2->bool) (P:real^2)
             ((B:real^2),(Y:real^2)) /\
             (between:real^2->real^2#real^2->bool) (P:real^2)
             ((C:real^2),(Z:real^2))) [1]
proof
  !(A:real^2) (X:real^2) (B:real^2) (Y:real^2) (C:real^2) (Z:real^2).
      ~(collinear:(real^2->bool)->bool)
       {(A:real^2), (B:real^2), (C:real^2)} /\
      (between:real^2->real^2#real^2->bool) (X:real^2)
      ((B:real^2),(C:real^2)) /\
      (between:real^2->real^2#real^2->bool) (Y:real^2)
      ((C:real^2),(A:real^2)) /\
      (between:real^2->real^2#real^2->bool) (Z:real^2)
      ((A:real^2),(B:real^2))
      ==> ((real_mul:real->real->real)
           ((distance:real^2#real^2->real) ((B:real^2),(X:real^2)))
           ((real_mul:real->real->real)
            ((distance:real^2#real^2->real) ((C:real^2),(Y:real^2)))
           ((distance:real^2#real^2->real) ((A:real^2),(Z:real^2)))) =
           (real_mul:real->real->real)
           ((distance:real^2#real^2->real) ((X:real^2),(C:real^2)))
           ((real_mul:real->real->real)
            ((distance:real^2#real^2->real) ((Y:real^2),(A:real^2)))
           ((distance:real^2#real^2->real) ((Z:real^2),(B:real^2))))) =
          (?(P:real^2).
               (between:real^2->real^2#real^2->bool) (P:real^2)
               ((A:real^2),(X:real^2)) /\
               (between:real^2->real^2#real^2->bool) (P:real^2)
               ((B:real^2),(Y:real^2)) /\
               (between:real^2->real^2#real^2->bool) (P:real^2)
               ((C:real^2),(Z:real^2))) [2]
  proof
    let A X B Y C Z be real^2;
    (B:real^2) = (C:real^2)
    ==> (A:real^2) = (C:real^2)
    ==> (A:real^2) = (B:real^2)
    ==> ~(collinear:(real^2->bool)->bool) {(A:real^2), (B:real^2), (C:real^2)} /\
    (between:real^2->real^2#real^2->bool) (X:real^2) ((B:real^2),(C:real^2)) /\
    (between:real^2->real^2#real^2->bool) (Y:real^2) ((C:real^2),(A:real^2)) /\
    (between:real^2->real^2#real^2->bool) (Z:real^2) ((A:real^2),(B:real^2))
    ==> ((real_mul:real->real->real)
    ((distance:real^2#real^2->real) ((B:real^2),(X:real^2)))
    ((real_mul:real->real->real)
    ((distance:real^2#real^2->real) ((C:real^2),(Y:real^2)))
    ((distance:real^2#real^2->real) ((A:real^2),(Z:real^2)))) =
    (real_mul:real->real->real)
    ((distance:real^2#real^2->real) ((X:real^2),(C:real^2)))
    ((real_mul:real->real->real)
    ((distance:real^2#real^2->real) ((Y:real^2),(A:real^2)))
    ((distance:real^2#real^2->real) ((Z:real^2),(B:real^2))))) =
    (?(P:real^2).
    (between:real^2->real^2#real^2->bool) (P:real^2)
    ((A:real^2),(X:real^2)) /\
    (between:real^2->real^2#real^2->bool) (P:real^2)
    ((B:real^2),(Y:real^2)) /\
    (between:real^2->real^2#real^2->bool) (P:real^2)
    ((C:real^2),(Z:real^2))) [3]
    proof
      assume (B:real^2) = (C:real^2) [4];
      assume (A:real^2) = (C:real^2) [5];
      assume (A:real^2) = (B:real^2) [6];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [INSERT_AC; COLLINEAR_SING; COLLINEAR_2]),6,5,4;
    ~((B:real^2) = (C:real^2))
    ==> (A:real^2) = (C:real^2)
    ==> (A:real^2) = (B:real^2)
    ==> ~(collinear:(real^2->bool)->bool) {(A:real^2), (B:real^2), (C:real^2)} /\
    (between:real^2->real^2#real^2->bool) (X:real^2) ((B:real^2),(C:real^2)) /\
    (between:real^2->real^2#real^2->bool) (Y:real^2) ((C:real^2),(A:real^2)) /\
    (between:real^2->real^2#real^2->bool) (Z:real^2) ((A:real^2),(B:real^2))
    ==> ((real_mul:real->real->real)
    ((distance:real^2#real^2->real) ((B:real^2),(X:real^2)))
    ((real_mul:real->real->real)
    ((distance:real^2#real^2->real) ((C:real^2),(Y:real^2)))
    ((distance:real^2#real^2->real) ((A:real^2),(Z:real^2)))) =
    (real_mul:real->real->real)
    ((distance:real^2#real^2->real) ((X:real^2),(C:real^2)))
    ((real_mul:real->real->real)
    ((distance:real^2#real^2->real) ((Y:real^2),(A:real^2)))
    ((distance:real^2#real^2->real) ((Z:real^2),(B:real^2))))) =
    (?(P:real^2).
    (between:real^2->real^2#real^2->bool) (P:real^2)
    ((A:real^2),(X:real^2)) /\
    (between:real^2->real^2#real^2->bool) (P:real^2)
    ((B:real^2),(Y:real^2)) /\
    (between:real^2->real^2#real^2->bool) (P:real^2)
    ((C:real^2),(Z:real^2))) [7]
    proof
      assume ~((B:real^2) = (C:real^2)) [8];
      assume (A:real^2) = (C:real^2) [9];
      assume (A:real^2) = (B:real^2) [10];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [INSERT_AC; COLLINEAR_SING; COLLINEAR_2]),10,9,8;
    (B:real^2) = (C:real^2)
    ==> ~((A:real^2) = (C:real^2))
    ==> (A:real^2) = (B:real^2)
    ==> ~(collinear:(real^2->bool)->bool) {(A:real^2), (B:real^2), (C:real^2)} /\
    (between:real^2->real^2#real^2->bool) (X:real^2) ((B:real^2),(C:real^2)) /\
    (between:real^2->real^2#real^2->bool) (Y:real^2) ((C:real^2),(A:real^2)) /\
    (between:real^2->real^2#real^2->bool) (Z:real^2) ((A:real^2),(B:real^2))
    ==> ((real_mul:real->real->real)
    ((distance:real^2#real^2->real) ((B:real^2),(X:real^2)))
    ((real_mul:real->real->real)
    ((distance:real^2#real^2->real) ((C:real^2),(Y:real^2)))
    ((distance:real^2#real^2->real) ((A:real^2),(Z:real^2)))) =
    (real_mul:real->real->real)
    ((distance:real^2#real^2->real) ((X:real^2),(C:real^2)))
    ((real_mul:real->real->real)
    ((distance:real^2#real^2->real) ((Y:real^2),(A:real^2)))
    ((distance:real^2#real^2->real) ((Z:real^2),(B:real^2))))) =
    (?(P:real^2).
    (between:real^2->real^2#real^2->bool) (P:real^2)
    ((A:real^2),(X:real^2)) /\
    (between:real^2->real^2#real^2->bool) (P:real^2)
    ((B:real^2),(Y:real^2)) /\
    (between:real^2->real^2#real^2->bool) (P:real^2)
    ((C:real^2),(Z:real^2))) [11]
    proof
      assume (B:real^2) = (C:real^2) [12];
      assume ~((A:real^2) = (C:real^2)) [13];
      assume (A:real^2) = (B:real^2) [14];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [INSERT_AC; COLLINEAR_SING; COLLINEAR_2]),14,13,12;
    ~((B:real^2) = (C:real^2))
    ==> ~((A:real^2) = (C:real^2))
    ==> (A:real^2) = (B:real^2)
    ==> ~(collinear:(real^2->bool)->bool) {(A:real^2), (B:real^2), (C:real^2)} /\
    (between:real^2->real^2#real^2->bool) (X:real^2) ((B:real^2),(C:real^2)) /\
    (between:real^2->real^2#real^2->bool) (Y:real^2) ((C:real^2),(A:real^2)) /\
    (between:real^2->real^2#real^2->bool) (Z:real^2) ((A:real^2),(B:real^2))
    ==> ((real_mul:real->real->real)
    ((distance:real^2#real^2->real) ((B:real^2),(X:real^2)))
    ((real_mul:real->real->real)
    ((distance:real^2#real^2->real) ((C:real^2),(Y:real^2)))
    ((distance:real^2#real^2->real) ((A:real^2),(Z:real^2)))) =
    (real_mul:real->real->real)
    ((distance:real^2#real^2->real) ((X:real^2),(C:real^2)))
    ((real_mul:real->real->real)
    ((distance:real^2#real^2->real) ((Y:real^2),(A:real^2)))
    ((distance:real^2#real^2->real) ((Z:real^2),(B:real^2))))) =
    (?(P:real^2).
    (between:real^2->real^2#real^2->bool) (P:real^2)
    ((A:real^2),(X:real^2)) /\
    (between:real^2->real^2#real^2->bool) (P:real^2)
    ((B:real^2),(Y:real^2)) /\
    (between:real^2->real^2#real^2->bool) (P:real^2)
    ((C:real^2),(Z:real^2))) [15]
    proof
      assume ~((B:real^2) = (C:real^2)) [16];
      assume ~((A:real^2) = (C:real^2)) [17];
      assume (A:real^2) = (B:real^2) [18];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [INSERT_AC; COLLINEAR_SING; COLLINEAR_2]),18,17,16;
    (B:real^2) = (C:real^2)
    ==> (A:real^2) = (C:real^2)
    ==> ~((A:real^2) = (B:real^2))
    ==> ~(collinear:(real^2->bool)->bool) {(A:real^2), (B:real^2), (C:real^2)} /\
    (between:real^2->real^2#real^2->bool) (X:real^2) ((B:real^2),(C:real^2)) /\
    (between:real^2->real^2#real^2->bool) (Y:real^2) ((C:real^2),(A:real^2)) /\
    (between:real^2->real^2#real^2->bool) (Z:real^2) ((A:real^2),(B:real^2))
    ==> ((real_mul:real->real->real)
    ((distance:real^2#real^2->real) ((B:real^2),(X:real^2)))
    ((real_mul:real->real->real)
    ((distance:real^2#real^2->real) ((C:real^2),(Y:real^2)))
    ((distance:real^2#real^2->real) ((A:real^2),(Z:real^2)))) =
    (real_mul:real->real->real)
    ((distance:real^2#real^2->real) ((X:real^2),(C:real^2)))
    ((real_mul:real->real->real)
    ((distance:real^2#real^2->real) ((Y:real^2),(A:real^2)))
    ((distance:real^2#real^2->real) ((Z:real^2),(B:real^2))))) =
    (?(P:real^2).
    (between:real^2->real^2#real^2->bool) (P:real^2)
    ((A:real^2),(X:real^2)) /\
    (between:real^2->real^2#real^2->bool) (P:real^2)
    ((B:real^2),(Y:real^2)) /\
    (between:real^2->real^2#real^2->bool) (P:real^2)
    ((C:real^2),(Z:real^2))) [19]
    proof
      assume (B:real^2) = (C:real^2) [20];
      assume (A:real^2) = (C:real^2) [21];
      assume ~((A:real^2) = (B:real^2)) [22];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [INSERT_AC; COLLINEAR_SING; COLLINEAR_2]),22,21,20;
    ~((B:real^2) = (C:real^2))
    ==> (A:real^2) = (C:real^2)
    ==> ~((A:real^2) = (B:real^2))
    ==> ~(collinear:(real^2->bool)->bool) {(A:real^2), (B:real^2), (C:real^2)} /\
    (between:real^2->real^2#real^2->bool) (X:real^2) ((B:real^2),(C:real^2)) /\
    (between:real^2->real^2#real^2->bool) (Y:real^2) ((C:real^2),(A:real^2)) /\
    (between:real^2->real^2#real^2->bool) (Z:real^2) ((A:real^2),(B:real^2))
    ==> ((real_mul:real->real->real)
    ((distance:real^2#real^2->real) ((B:real^2),(X:real^2)))
    ((real_mul:real->real->real)
    ((distance:real^2#real^2->real) ((C:real^2),(Y:real^2)))
    ((distance:real^2#real^2->real) ((A:real^2),(Z:real^2)))) =
    (real_mul:real->real->real)
    ((distance:real^2#real^2->real) ((X:real^2),(C:real^2)))
    ((real_mul:real->real->real)
    ((distance:real^2#real^2->real) ((Y:real^2),(A:real^2)))
    ((distance:real^2#real^2->real) ((Z:real^2),(B:real^2))))) =
    (?(P:real^2).
    (between:real^2->real^2#real^2->bool) (P:real^2)
    ((A:real^2),(X:real^2)) /\
    (between:real^2->real^2#real^2->bool) (P:real^2)
    ((B:real^2),(Y:real^2)) /\
    (between:real^2->real^2#real^2->bool) (P:real^2)
    ((C:real^2),(Z:real^2))) [23]
    proof
      assume ~((B:real^2) = (C:real^2)) [24];
      assume (A:real^2) = (C:real^2) [25];
      assume ~((A:real^2) = (B:real^2)) [26];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [INSERT_AC; COLLINEAR_SING; COLLINEAR_2]),26,25,24;
    (B:real^2) = (C:real^2)
    ==> ~((A:real^2) = (C:real^2))
    ==> ~((A:real^2) = (B:real^2))
    ==> ~(collinear:(real^2->bool)->bool) {(A:real^2), (B:real^2), (C:real^2)} /\
    (between:real^2->real^2#real^2->bool) (X:real^2) ((B:real^2),(C:real^2)) /\
    (between:real^2->real^2#real^2->bool) (Y:real^2) ((C:real^2),(A:real^2)) /\
    (between:real^2->real^2#real^2->bool) (Z:real^2) ((A:real^2),(B:real^2))
    ==> ((real_mul:real->real->real)
    ((distance:real^2#real^2->real) ((B:real^2),(X:real^2)))
    ((real_mul:real->real->real)
    ((distance:real^2#real^2->real) ((C:real^2),(Y:real^2)))
    ((distance:real^2#real^2->real) ((A:real^2),(Z:real^2)))) =
    (real_mul:real->real->real)
    ((distance:real^2#real^2->real) ((X:real^2),(C:real^2)))
    ((real_mul:real->real->real)
    ((distance:real^2#real^2->real) ((Y:real^2),(A:real^2)))
    ((distance:real^2#real^2->real) ((Z:real^2),(B:real^2))))) =
    (?(P:real^2).
    (between:real^2->real^2#real^2->bool) (P:real^2)
    ((A:real^2),(X:real^2)) /\
    (between:real^2->real^2#real^2->bool) (P:real^2)
    ((B:real^2),(Y:real^2)) /\
    (between:real^2->real^2#real^2->bool) (P:real^2)
    ((C:real^2),(Z:real^2))) [27]
    proof
      assume (B:real^2) = (C:real^2) [28];
      assume ~((A:real^2) = (C:real^2)) [29];
      assume ~((A:real^2) = (B:real^2)) [30];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [INSERT_AC; COLLINEAR_SING; COLLINEAR_2]),30,29,28;
    ~((B:real^2) = (C:real^2))
    ==> ~((A:real^2) = (C:real^2))
    ==> ~((A:real^2) = (B:real^2))
    ==> ~(collinear:(real^2->bool)->bool) {(A:real^2), (B:real^2), (C:real^2)} /\
    (between:real^2->real^2#real^2->bool) (X:real^2) ((B:real^2),(C:real^2)) /\
    (between:real^2->real^2#real^2->bool) (Y:real^2) ((C:real^2),(A:real^2)) /\
    (between:real^2->real^2#real^2->bool) (Z:real^2) ((A:real^2),(B:real^2))
    ==> ((real_mul:real->real->real)
    ((distance:real^2#real^2->real) ((B:real^2),(X:real^2)))
    ((real_mul:real->real->real)
    ((distance:real^2#real^2->real) ((C:real^2),(Y:real^2)))
    ((distance:real^2#real^2->real) ((A:real^2),(Z:real^2)))) =
    (real_mul:real->real->real)
    ((distance:real^2#real^2->real) ((X:real^2),(C:real^2)))
    ((real_mul:real->real->real)
    ((distance:real^2#real^2->real) ((Y:real^2),(A:real^2)))
    ((distance:real^2#real^2->real) ((Z:real^2),(B:real^2))))) =
    (?(P:real^2).
    (between:real^2->real^2#real^2->bool) (P:real^2)
    ((A:real^2),(X:real^2)) /\
    (between:real^2->real^2#real^2->bool) (P:real^2)
    ((B:real^2),(Y:real^2)) /\
    (between:real^2->real^2#real^2->bool) (P:real^2)
    ((C:real^2),(Z:real^2))) [31]
    proof
      assume ~((B:real^2) = (C:real^2)) [32];
      assume ~((A:real^2) = (C:real^2)) [33];
      assume ~((A:real^2) = (B:real^2)) [34];
      ~(collinear:(real^2->bool)->bool)
       {(A:real^2), (B:real^2), (C:real^2)}
      ==> (between:real^2->real^2#real^2->bool) (X:real^2)
          ((B:real^2),(C:real^2)) /\
          (between:real^2->real^2#real^2->bool) (Y:real^2)
          ((C:real^2),(A:real^2)) /\
          (between:real^2->real^2#real^2->bool) (Z:real^2)
          ((A:real^2),(B:real^2))
      ==> ((real_mul:real->real->real)
           ((distance:real^2#real^2->real) ((B:real^2),(X:real^2)))
           ((real_mul:real->real->real)
            ((distance:real^2#real^2->real) ((C:real^2),(Y:real^2)))
           ((distance:real^2#real^2->real) ((A:real^2),(Z:real^2)))) =
           (real_mul:real->real->real)
           ((distance:real^2#real^2->real) ((X:real^2),(C:real^2)))
           ((real_mul:real->real->real)
            ((distance:real^2#real^2->real) ((Y:real^2),(A:real^2)))
           ((distance:real^2#real^2->real) ((Z:real^2),(B:real^2))))) =
          (?(P:real^2).
               (between:real^2->real^2#real^2->bool) (P:real^2)
               ((A:real^2),(X:real^2)) /\
               (between:real^2->real^2#real^2->bool) (P:real^2)
               ((B:real^2),(Y:real^2)) /\
               (between:real^2->real^2#real^2->bool) (P:real^2)
               ((C:real^2),(Z:real^2))) [35]
      proof
        assume ~(collinear:(real^2->bool)->bool)
                {(A:real^2), (B:real^2), (C:real^2)} [36];
        !(x:real).
            (real_le:real->real->bool) ((real_of_num:num->real)0)
            (x:real) /\
            (real_le:real->real->bool) (x:real)
            ((real_of_num:num->real)1) /\
            (X:real^2) =
            (vector_add:real^2->real^2->real^2) ((x:real) % (B:real^2))
            ((real_sub:real->real->real) ((real_of_num:num->real)1)
             (x:real) %
             (C:real^2))
            ==> (?(u:real).
                     (real_le:real->real->bool)
                     ((real_of_num:num->real)0)
                     (u:real) /\
                     (real_le:real->real->bool) (u:real)
                     ((real_of_num:num->real)1) /\
                     (Y:real^2) =
                     (vector_add:real^2->real^2->real^2)
                     ((u:real) % (C:real^2))
                     ((real_sub:real->real->real)
                      ((real_of_num:num->real)1)
                      (u:real) %
                      (A:real^2))) /\
                (?(u:real).
                     (real_le:real->real->bool)
                     ((real_of_num:num->real)0)
                     (u:real) /\
                     (real_le:real->real->bool) (u:real)
                     ((real_of_num:num->real)1) /\
                     (Z:real^2) =
                     (vector_add:real^2->real^2->real^2)
                     ((u:real) % (A:real^2))
                     ((real_sub:real->real->real)
                      ((real_of_num:num->real)1)
                      (u:real) %
                      (B:real^2)))
            ==> ((real_mul:real->real->real)
                 ((distance:real^2#real^2->real)
                 ((B:real^2),(X:real^2)))
                 ((real_mul:real->real->real)
                  ((distance:real^2#real^2->real)
                  ((C:real^2),(Y:real^2)))
                 ((distance:real^2#real^2->real)
                 ((A:real^2),(Z:real^2)))) =
                 (real_mul:real->real->real)
                 ((distance:real^2#real^2->real)
                 ((X:real^2),(C:real^2)))
                 ((real_mul:real->real->real)
                  ((distance:real^2#real^2->real)
                  ((Y:real^2),(A:real^2)))
                 ((distance:real^2#real^2->real)
                 ((Z:real^2),(B:real^2))))) =
                (?(P:real^2).
                     (?(u:real).
                          (real_le:real->real->bool)
                          ((real_of_num:num->real)0)
                          (u:real) /\
                          (real_le:real->real->bool) (u:real)
                          ((real_of_num:num->real)1) /\
                          (P:real^2) =
                          (vector_add:real^2->real^2->real^2)
                          ((u:real) % (A:real^2))
                          ((real_sub:real->real->real)
                           ((real_of_num:num->real)1)
                           (u:real) %
                           (X:real^2))) /\
                     (?(u:real).
                          (real_le:real->real->bool)
                          ((real_of_num:num->real)0)
                          (u:real) /\
                          (real_le:real->real->bool) (u:real)
                          ((real_of_num:num->real)1) /\
                          (P:real^2) =
                          (vector_add:real^2->real^2->real^2)
                          ((u:real) % (B:real^2))
                          ((real_sub:real->real->real)
                           ((real_of_num:num->real)1)
                           (u:real) %
                           (Y:real^2))) /\
                     (?(u:real).
                          (real_le:real->real->bool)
                          ((real_of_num:num->real)0)
                          (u:real) /\
                          (real_le:real->real->bool) (u:real)
                          ((real_of_num:num->real)1) /\
                          (P:real^2) =
                          (vector_add:real^2->real^2->real^2)
                          ((u:real) % (C:real^2))
                          ((real_sub:real->real->real)
                           ((real_of_num:num->real)1)
                           (u:real) %
                           (Z:real^2)))) [37]
        proof
          let x be real;
          assume (real_le:real->real->bool) ((real_of_num:num->real)0)
                 (x:real) /\
                 (real_le:real->real->bool) (x:real)
                 ((real_of_num:num->real)1) /\
                 (X:real^2) =
                 (vector_add:real^2->real^2->real^2)
                 ((x:real) % (B:real^2))
                 ((real_sub:real->real->real)
                  ((real_of_num:num->real)1)
                  (x:real) %
                  (C:real^2)) [38];
          !(z:real) (y:real).
              (real_le:real->real->bool) ((real_of_num:num->real)0)
              (z:real) /\
              (real_le:real->real->bool) (z:real)
              ((real_of_num:num->real)1) /\
              (Z:real^2) =
              (vector_add:real^2->real^2->real^2)
              ((z:real) % (A:real^2))
              ((real_sub:real->real->real) ((real_of_num:num->real)1)
               (z:real) %
               (B:real^2))
              ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
                  (y:real) /\
                  (real_le:real->real->bool) (y:real)
                  ((real_of_num:num->real)1) /\
                  (Y:real^2) =
                  (vector_add:real^2->real^2->real^2)
                  ((y:real) % (C:real^2))
                  ((real_sub:real->real->real)
                   ((real_of_num:num->real)1)
                   (y:real) %
                   (A:real^2))
              ==> ((real_mul:real->real->real)
                   ((distance:real^2#real^2->real)
                   ((B:real^2),(X:real^2)))
                   ((real_mul:real->real->real)
                    ((distance:real^2#real^2->real)
                    ((C:real^2),(Y:real^2)))
                   ((distance:real^2#real^2->real)
                   ((A:real^2),(Z:real^2)))) =
                   (real_mul:real->real->real)
                   ((distance:real^2#real^2->real)
                   ((X:real^2),(C:real^2)))
                   ((real_mul:real->real->real)
                    ((distance:real^2#real^2->real)
                    ((Y:real^2),(A:real^2)))
                   ((distance:real^2#real^2->real)
                   ((Z:real^2),(B:real^2))))) =
                  (?(P:real^2).
                       (?(u:real).
                            (real_le:real->real->bool)
                            ((real_of_num:num->real)0)
                            (u:real) /\
                            (real_le:real->real->bool) (u:real)
                            ((real_of_num:num->real)1) /\
                            (P:real^2) =
                            (vector_add:real^2->real^2->real^2)
                            ((u:real) % (A:real^2))
                            ((real_sub:real->real->real)
                             ((real_of_num:num->real)1)
                             (u:real) %
                             (X:real^2))) /\
                       (?(u:real).
                            (real_le:real->real->bool)
                            ((real_of_num:num->real)0)
                            (u:real) /\
                            (real_le:real->real->bool) (u:real)
                            ((real_of_num:num->real)1) /\
                            (P:real^2) =
                            (vector_add:real^2->real^2->real^2)
                            ((u:real) % (B:real^2))
                            ((real_sub:real->real->real)
                             ((real_of_num:num->real)1)
                             (u:real) %
                             (Y:real^2))) /\
                       (?(u:real).
                            (real_le:real->real->bool)
                            ((real_of_num:num->real)0)
                            (u:real) /\
                            (real_le:real->real->bool) (u:real)
                            ((real_of_num:num->real)1) /\
                            (P:real^2) =
                            (vector_add:real^2->real^2->real^2)
                            ((u:real) % (C:real^2))
                            ((real_sub:real->real->real)
                             ((real_of_num:num->real)1)
                             (u:real) %
                             (Z:real^2)))) [39]
          proof
            let z y be real;
            assume (real_le:real->real->bool)
                   ((real_of_num:num->real)0)
                   (z:real) /\
                   (real_le:real->real->bool) (z:real)
                   ((real_of_num:num->real)1) /\
                   (Z:real^2) =
                   (vector_add:real^2->real^2->real^2)
                   ((z:real) % (A:real^2))
                   ((real_sub:real->real->real)
                    ((real_of_num:num->real)1)
                    (z:real) %
                    (B:real^2)) [40];
            assume (real_le:real->real->bool)
                   ((real_of_num:num->real)0)
                   (y:real) /\
                   (real_le:real->real->bool) (y:real)
                   ((real_of_num:num->real)1) /\
                   (Y:real^2) =
                   (vector_add:real^2->real^2->real^2)
                   ((y:real) % (C:real^2))
                   ((real_sub:real->real->real)
                    ((real_of_num:num->real)1)
                    (y:real) %
                    (A:real^2)) [41];
            (X:real^2) =
            (vector_add:real^2->real^2->real^2) ((x:real) % (B:real^2))
            ((real_sub:real->real->real) ((real_of_num:num->real)1)
             (x:real) %
             (C:real^2))
            ==> (real_le:real->real->bool) (x:real)
                ((real_of_num:num->real)1)
            ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
                (x:real)
            ==> (Y:real^2) =
                (vector_add:real^2->real^2->real^2)
                ((y:real) % (C:real^2))
                ((real_sub:real->real->real) ((real_of_num:num->real)1)
                 (y:real) %
                 (A:real^2))
            ==> (real_le:real->real->bool) (y:real)
                ((real_of_num:num->real)1)
            ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
                (y:real)
            ==> (Z:real^2) =
                (vector_add:real^2->real^2->real^2)
                ((z:real) % (A:real^2))
                ((real_sub:real->real->real) ((real_of_num:num->real)1)
                 (z:real) %
                 (B:real^2))
            ==> (real_le:real->real->bool) (z:real)
                ((real_of_num:num->real)1)
            ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
                (z:real)
            ==> ((real_mul:real->real->real)
                 ((distance:real^2#real^2->real)
                 ((B:real^2),(X:real^2)))
                 ((real_mul:real->real->real)
                  ((distance:real^2#real^2->real)
                  ((C:real^2),(Y:real^2)))
                 ((distance:real^2#real^2->real)
                 ((A:real^2),(Z:real^2)))) =
                 (real_mul:real->real->real)
                 ((distance:real^2#real^2->real)
                 ((X:real^2),(C:real^2)))
                 ((real_mul:real->real->real)
                  ((distance:real^2#real^2->real)
                  ((Y:real^2),(A:real^2)))
                 ((distance:real^2#real^2->real)
                 ((Z:real^2),(B:real^2))))) =
                (?(P:real^2).
                     (?(u:real).
                          (real_le:real->real->bool)
                          ((real_of_num:num->real)0)
                          (u:real) /\
                          (real_le:real->real->bool) (u:real)
                          ((real_of_num:num->real)1) /\
                          (P:real^2) =
                          (vector_add:real^2->real^2->real^2)
                          ((u:real) % (A:real^2))
                          ((real_sub:real->real->real)
                           ((real_of_num:num->real)1)
                           (u:real) %
                           (X:real^2))) /\
                     (?(u:real).
                          (real_le:real->real->bool)
                          ((real_of_num:num->real)0)
                          (u:real) /\
                          (real_le:real->real->bool) (u:real)
                          ((real_of_num:num->real)1) /\
                          (P:real^2) =
                          (vector_add:real^2->real^2->real^2)
                          ((u:real) % (B:real^2))
                          ((real_sub:real->real->real)
                           ((real_of_num:num->real)1)
                           (u:real) %
                           (Y:real^2))) /\
                     (?(u:real).
                          (real_le:real->real->bool)
                          ((real_of_num:num->real)0)
                          (u:real) /\
                          (real_le:real->real->bool) (u:real)
                          ((real_of_num:num->real)1) /\
                          (P:real^2) =
                          (vector_add:real^2->real^2->real^2)
                          ((u:real) % (C:real^2))
                          ((real_sub:real->real->real)
                           ((real_of_num:num->real)1)
                           (u:real) %
                           (Z:real^2)))) [42]
            proof
              assume (X:real^2) =
                     (vector_add:real^2->real^2->real^2)
                     ((x:real) % (B:real^2))
                     ((real_sub:real->real->real)
                      ((real_of_num:num->real)1)
                      (x:real) %
                      (C:real^2)) [43];
              assume (real_le:real->real->bool) (x:real)
                     ((real_of_num:num->real)1) [44];
              assume (real_le:real->real->bool)
                     ((real_of_num:num->real)0)
                     (x:real) [45];
              assume (Y:real^2) =
                     (vector_add:real^2->real^2->real^2)
                     ((y:real) % (C:real^2))
                     ((real_sub:real->real->real)
                      ((real_of_num:num->real)1)
                      (y:real) %
                      (A:real^2)) [46];
              assume (real_le:real->real->bool) (y:real)
                     ((real_of_num:num->real)1) [47];
              assume (real_le:real->real->bool)
                     ((real_of_num:num->real)0)
                     (y:real) [48];
              assume (Z:real^2) =
                     (vector_add:real^2->real^2->real^2)
                     ((z:real) % (A:real^2))
                     ((real_sub:real->real->real)
                      ((real_of_num:num->real)1)
                      (z:real) %
                      (B:real^2)) [49];
              assume (real_le:real->real->bool) (z:real)
                     ((real_of_num:num->real)1) [50];
              assume (real_le:real->real->bool)
                     ((real_of_num:num->real)0)
                     (z:real) [51];
              (real_mul:real->real->real)
              ((real_mul:real->real->real)
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
               (x:real))
              ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (y:real)))
              ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (z:real)) =
              (real_mul:real->real->real)
              ((real_mul:real->real->real) (x:real) (y:real))
              (z:real)
              ==> (?(P:real^2).
                       (?(u:real).
                            (real_le:real->real->bool)
                            ((real_of_num:num->real)0)
                            (u:real) /\
                            (real_le:real->real->bool) (u:real)
                            ((real_of_num:num->real)1) /\
                            (P:real^2) =
                            (vector_add:real^2->real^2->real^2)
                            ((u:real) % (A:real^2))
                            ((real_sub:real->real->real)
                             ((real_of_num:num->real)1)
                             (u:real) %
                             (vector_add:real^2->real^2->real^2)
                             ((x:real) % (B:real^2))
                             ((real_sub:real->real->real)
                              ((real_of_num:num->real)1)
                              (x:real) %
                              (C:real^2)))) /\
                       (?(u:real).
                            (real_le:real->real->bool)
                            ((real_of_num:num->real)0)
                            (u:real) /\
                            (real_le:real->real->bool) (u:real)
                            ((real_of_num:num->real)1) /\
                            (P:real^2) =
                            (vector_add:real^2->real^2->real^2)
                            ((u:real) % (B:real^2))
                            ((real_sub:real->real->real)
                             ((real_of_num:num->real)1)
                             (u:real) %
                             (vector_add:real^2->real^2->real^2)
                             ((y:real) % (C:real^2))
                             ((real_sub:real->real->real)
                              ((real_of_num:num->real)1)
                              (y:real) %
                              (A:real^2)))) /\
                       (?(u:real).
                            (real_le:real->real->bool)
                            ((real_of_num:num->real)0)
                            (u:real) /\
                            (real_le:real->real->bool) (u:real)
                            ((real_of_num:num->real)1) /\
                            (P:real^2) =
                            (vector_add:real^2->real^2->real^2)
                            ((u:real) % (C:real^2))
                            ((real_sub:real->real->real)
                             ((real_of_num:num->real)1)
                             (u:real) %
                             (vector_add:real^2->real^2->real^2)
                             ((z:real) % (A:real^2))
                             ((real_sub:real->real->real)
                              ((real_of_num:num->real)1)
                              (z:real) %
                              (B:real^2))))) [52]
              proof
                assume (real_mul:real->real->real)
                       ((real_mul:real->real->real)
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        (x:real))
                       ((real_sub:real->real->real)
                        ((real_of_num:num->real)1)
                       (y:real)))
                       ((real_sub:real->real->real)
                        ((real_of_num:num->real)1)
                       (z:real)) =
                       (real_mul:real->real->real)
                       ((real_mul:real->real->real) (x:real) (y:real))
                       (z:real) [53];
                !(u:real).
                    (u:real) =
                    (real_mul:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    ((real_mul:real->real->real)
                     ((real_sub:real->real->real)
                      ((real_of_num:num->real)1)
                     (u:real))
                    (x:real)))
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    (y:real)) /\
                    (u:real) =
                    (real_mul:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    ((real_mul:real->real->real)
                     ((real_sub:real->real->real)
                      ((real_of_num:num->real)1)
                     (u:real))
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    (x:real))))
                    (z:real)
                    ==> (real_mul:real->real->real)
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        (u:real))
                        (x:real) =
                        (real_mul:real->real->real)
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        ((real_mul:real->real->real)
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         (u:real))
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        (x:real))))
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        (z:real)) /\
                        (real_mul:real->real->real)
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        (u:real))
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        (x:real)) =
                        (real_mul:real->real->real)
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        ((real_mul:real->real->real)
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         (u:real))
                        (x:real)))
                        (y:real) /\
                        (real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        (u:real) /\
                        (real_le:real->real->bool) (u:real)
                        ((real_of_num:num->real)1) /\
                        (real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((real_mul:real->real->real)
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         (u:real))
                        (x:real)) /\
                        (real_le:real->real->bool)
                        ((real_mul:real->real->real)
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         (u:real))
                        (x:real))
                        ((real_of_num:num->real)1) /\
                        (real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((real_mul:real->real->real)
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         (u:real))
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        (x:real))) /\
                        (real_le:real->real->bool)
                        ((real_mul:real->real->real)
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         (u:real))
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        (x:real)))
                        ((real_of_num:num->real)1) [54]
                proof
                  let u be real;
                  ((((((((((real_le:real->real->bool)
                           ((real_of_num:num->real)0)
                           (z:real) /\
                           (real_le:real->real->bool) (z:real)
                           ((real_of_num:num->real)1)) /\
                          (real_le:real->real->bool)
                          ((real_of_num:num->real)0)
                          (y:real)) /\
                         (real_le:real->real->bool) (y:real)
                         ((real_of_num:num->real)1)) /\
                        (real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        (x:real)) /\
                       (real_le:real->real->bool) (x:real)
                       ((real_of_num:num->real)1)) /\
                      (real_mul:real->real->real)
                      ((real_mul:real->real->real)
                       ((real_sub:real->real->real)
                        ((real_of_num:num->real)1)
                       (x:real))
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)1)
                      (y:real)))
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)1)
                      (z:real)) =
                      (real_mul:real->real->real)
                      ((real_mul:real->real->real) (x:real) (y:real))
                      (z:real)) /\
                     (u:real) =
                     (real_mul:real->real->real)
                     ((real_sub:real->real->real)
                      ((real_of_num:num->real)1)
                     ((real_mul:real->real->real)
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)1)
                      (u:real))
                     (x:real)))
                     ((real_sub:real->real->real)
                      ((real_of_num:num->real)1)
                     (y:real)) /\
                     (u:real) =
                     (real_mul:real->real->real)
                     ((real_sub:real->real->real)
                      ((real_of_num:num->real)1)
                     ((real_mul:real->real->real)
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)1)
                      (u:real))
                     ((real_sub:real->real->real)
                      ((real_of_num:num->real)1)
                     (x:real))))
                     (z:real)) /\
                    (real_mul:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    (u:real))
                    (x:real) =
                    (real_mul:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    ((real_mul:real->real->real)
                     ((real_sub:real->real->real)
                      ((real_of_num:num->real)1)
                     (u:real))
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    (x:real))))
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    (z:real)) /\
                    (real_mul:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    (u:real))
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    (x:real)) =
                    (real_mul:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    ((real_mul:real->real->real)
                     ((real_sub:real->real->real)
                      ((real_of_num:num->real)1)
                     (u:real))
                    (x:real)))
                    (y:real)) /\
                   (real_le:real->real->bool)
                   ((real_of_num:num->real)0)
                   (u:real) /\
                   (real_le:real->real->bool) (u:real)
                   ((real_of_num:num->real)1)) /\
                  (real_le:real->real->bool) ((real_of_num:num->real)0)
                  ((real_mul:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_of_num:num->real)1)
                   (u:real))
                  (x:real)) /\
                  (real_le:real->real->bool)
                  ((real_mul:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_of_num:num->real)1)
                   (u:real))
                  (x:real))
                  ((real_of_num:num->real)1)
                  ==> (real_le:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((real_mul:real->real->real)
                       ((real_sub:real->real->real)
                        ((real_of_num:num->real)1)
                       (u:real))
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)1)
                      (x:real))) /\
                      (real_le:real->real->bool)
                      ((real_mul:real->real->real)
                       ((real_sub:real->real->real)
                        ((real_of_num:num->real)1)
                       (u:real))
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)1)
                      (x:real)))
                      ((real_of_num:num->real)1) [55]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (CONV_TAC REAL_SOS),34,33,32,36;
                  (((((((real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        (z:real) /\
                        (real_le:real->real->bool) (z:real)
                        ((real_of_num:num->real)1)) /\
                       (real_le:real->real->bool)
                       ((real_of_num:num->real)0)
                       (y:real)) /\
                      (real_le:real->real->bool) (y:real)
                      ((real_of_num:num->real)1)) /\
                     (real_le:real->real->bool)
                     ((real_of_num:num->real)0)
                     (x:real)) /\
                    (real_le:real->real->bool) (x:real)
                    ((real_of_num:num->real)1)) /\
                   (real_mul:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    (x:real))
                   ((real_sub:real->real->real)
                    ((real_of_num:num->real)1)
                   (y:real)))
                   ((real_sub:real->real->real)
                    ((real_of_num:num->real)1)
                   (z:real)) =
                   (real_mul:real->real->real)
                   ((real_mul:real->real->real) (x:real) (y:real))
                   (z:real)) /\
                  (u:real) =
                  (real_mul:real->real->real)
                  ((real_sub:real->real->real)
                   ((real_of_num:num->real)1)
                  ((real_mul:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_of_num:num->real)1)
                   (u:real))
                  (x:real)))
                  ((real_sub:real->real->real)
                   ((real_of_num:num->real)1)
                  (y:real)) /\
                  (u:real) =
                  (real_mul:real->real->real)
                  ((real_sub:real->real->real)
                   ((real_of_num:num->real)1)
                  ((real_mul:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_of_num:num->real)1)
                   (u:real))
                  ((real_sub:real->real->real)
                   ((real_of_num:num->real)1)
                  (x:real))))
                  (z:real)
                  ==> (real_mul:real->real->real)
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)1)
                      (u:real))
                      (x:real) =
                      (real_mul:real->real->real)
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)1)
                      ((real_mul:real->real->real)
                       ((real_sub:real->real->real)
                        ((real_of_num:num->real)1)
                       (u:real))
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)1)
                      (x:real))))
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)1)
                      (z:real)) /\
                      (real_mul:real->real->real)
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)1)
                      (u:real))
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)1)
                      (x:real)) =
                      (real_mul:real->real->real)
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)1)
                      ((real_mul:real->real->real)
                       ((real_sub:real->real->real)
                        ((real_of_num:num->real)1)
                       (u:real))
                      (x:real)))
                      (y:real) /\
                      (real_le:real->real->bool)
                      ((real_of_num:num->real)0)
                      (u:real) /\
                      (real_le:real->real->bool) (u:real)
                      ((real_of_num:num->real)1) /\
                      (real_le:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((real_mul:real->real->real)
                       ((real_sub:real->real->real)
                        ((real_of_num:num->real)1)
                       (u:real))
                      (x:real)) /\
                      (real_le:real->real->bool)
                      ((real_mul:real->real->real)
                       ((real_sub:real->real->real)
                        ((real_of_num:num->real)1)
                       (u:real))
                      (x:real))
                      ((real_of_num:num->real)1) /\
                      (real_le:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((real_mul:real->real->real)
                       ((real_sub:real->real->real)
                        ((real_of_num:num->real)1)
                       (u:real))
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)1)
                      (x:real))) /\
                      (real_le:real->real->bool)
                      ((real_mul:real->real->real)
                       ((real_sub:real->real->real)
                        ((real_of_num:num->real)1)
                       (u:real))
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)1)
                      (x:real)))
                      ((real_of_num:num->real)1) [56]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT
  (thenl_
     (then_
        (MATCH_MP_TAC
           (TAUT
              (parse_term
                 "(a ==> b /\\ c) /\\ (a /\\ b /\\ c ==> d)\n                              ==> a ==> b /\\ c /\\ d")))
        CONJ_TAC) [orelse_ (CONV_TAC REAL_RING) (CONV_TAC REAL_SOS); ALL_TAC])),34,33,32,36,55;
                  (real_le:real->real->bool) ((real_of_num:num->real)0)
                  (z:real)
                  ==> (real_le:real->real->bool) (z:real)
                      ((real_of_num:num->real)1)
                  ==> (real_le:real->real->bool)
                      ((real_of_num:num->real)0)
                      (y:real)
                  ==> (real_le:real->real->bool) (y:real)
                      ((real_of_num:num->real)1)
                  ==> (real_le:real->real->bool)
                      ((real_of_num:num->real)0)
                      (x:real)
                  ==> (real_le:real->real->bool) (x:real)
                      ((real_of_num:num->real)1)
                  ==> (real_mul:real->real->real)
                      ((real_mul:real->real->real)
                       ((real_sub:real->real->real)
                        ((real_of_num:num->real)1)
                       (x:real))
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)1)
                      (y:real)))
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)1)
                      (z:real)) =
                      (real_mul:real->real->real)
                      ((real_mul:real->real->real) (x:real) (y:real))
                      (z:real)
                  ==> (u:real) =
                      (real_mul:real->real->real)
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)1)
                      ((real_mul:real->real->real)
                       ((real_sub:real->real->real)
                        ((real_of_num:num->real)1)
                       (u:real))
                      (x:real)))
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)1)
                      (y:real)) /\
                      (u:real) =
                      (real_mul:real->real->real)
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)1)
                      ((real_mul:real->real->real)
                       ((real_sub:real->real->real)
                        ((real_of_num:num->real)1)
                       (u:real))
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)1)
                      (x:real))))
                      (z:real)
                  ==> (real_mul:real->real->real)
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)1)
                      (u:real))
                      (x:real) =
                      (real_mul:real->real->real)
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)1)
                      ((real_mul:real->real->real)
                       ((real_sub:real->real->real)
                        ((real_of_num:num->real)1)
                       (u:real))
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)1)
                      (x:real))))
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)1)
                      (z:real)) /\
                      (real_mul:real->real->real)
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)1)
                      (u:real))
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)1)
                      (x:real)) =
                      (real_mul:real->real->real)
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)1)
                      ((real_mul:real->real->real)
                       ((real_sub:real->real->real)
                        ((real_of_num:num->real)1)
                       (u:real))
                      (x:real)))
                      (y:real) /\
                      (real_le:real->real->bool)
                      ((real_of_num:num->real)0)
                      (u:real) /\
                      (real_le:real->real->bool) (u:real)
                      ((real_of_num:num->real)1) /\
                      (real_le:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((real_mul:real->real->real)
                       ((real_sub:real->real->real)
                        ((real_of_num:num->real)1)
                       (u:real))
                      (x:real)) /\
                      (real_le:real->real->bool)
                      ((real_mul:real->real->real)
                       ((real_sub:real->real->real)
                        ((real_of_num:num->real)1)
                       (u:real))
                      (x:real))
                      ((real_of_num:num->real)1) /\
                      (real_le:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((real_mul:real->real->real)
                       ((real_sub:real->real->real)
                        ((real_of_num:num->real)1)
                       (u:real))
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)1)
                      (x:real))) /\
                      (real_le:real->real->bool)
                      ((real_mul:real->real->real)
                       ((real_sub:real->real->real)
                        ((real_of_num:num->real)1)
                       (u:real))
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)1)
                      (x:real)))
                      ((real_of_num:num->real)1) [57]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [IMP_IMP]),34,33,32,36,56;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM ((o) MP_TAC (check ((o) ((o) not is_neg) concl))))),34,33,32,36,51,50,48,47,45,44,53,57;
                (real_mul:real->real->real)
                ((real_mul:real->real->real)
                 ((real_sub:real->real->real)
                  ((real_of_num:num->real)1)
                 (x:real))
                ((real_sub:real->real->real) ((real_of_num:num->real)1)
                (y:real)))
                ((real_sub:real->real->real) ((real_of_num:num->real)1)
                (z:real)) =
                (real_mul:real->real->real)
                ((real_mul:real->real->real) (x:real) (y:real))
                (z:real)
                ==> (real_le:real->real->bool) (x:real)
                    ((real_of_num:num->real)1)
                ==> (real_le:real->real->bool)
                    ((real_of_num:num->real)0)
                    (x:real)
                ==> (real_le:real->real->bool) (y:real)
                    ((real_of_num:num->real)1)
                ==> (real_le:real->real->bool)
                    ((real_of_num:num->real)0)
                    (y:real)
                ==> (real_le:real->real->bool) (z:real)
                    ((real_of_num:num->real)1)
                ==> (real_le:real->real->bool)
                    ((real_of_num:num->real)0)
                    (z:real)
                ==> ~((real_mul:real->real->real)
                      ((real_sub:real->real->real) ((A:real^2)$1)
                      ((B:real^2)$1))
                      ((real_sub:real->real->real) ((B:real^2)$2)
                      ((C:real^2)$2)) =
                      (real_mul:real->real->real)
                      ((real_sub:real->real->real) ((A:real^2)$2)
                      ((B:real^2)$2))
                      ((real_sub:real->real->real) ((B:real^2)$1)
                      ((C:real^2)$1)))
                ==> (?(u:real).
                         (u:real) =
                         (real_mul:real->real->real)
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         ((real_mul:real->real->real)
                          ((real_sub:real->real->real)
                           ((real_of_num:num->real)1)
                          (u:real))
                         (x:real)))
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         (y:real)) /\
                         (u:real) =
                         (real_mul:real->real->real)
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         ((real_mul:real->real->real)
                          ((real_sub:real->real->real)
                           ((real_of_num:num->real)1)
                          (u:real))
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         (x:real))))
                         (z:real)) [58]
                proof
                  assume (real_mul:real->real->real)
                         ((real_mul:real->real->real)
                          ((real_sub:real->real->real)
                           ((real_of_num:num->real)1)
                          (x:real))
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         (y:real)))
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         (z:real)) =
                         (real_mul:real->real->real)
                         ((real_mul:real->real->real) (x:real)
                         (y:real))
                         (z:real) [59];
                  assume (real_le:real->real->bool) (x:real)
                         ((real_of_num:num->real)1) [60];
                  assume (real_le:real->real->bool)
                         ((real_of_num:num->real)0)
                         (x:real) [61];
                  assume (real_le:real->real->bool) (y:real)
                         ((real_of_num:num->real)1) [62];
                  assume (real_le:real->real->bool)
                         ((real_of_num:num->real)0)
                         (y:real) [63];
                  assume (real_le:real->real->bool) (z:real)
                         ((real_of_num:num->real)1) [64];
                  assume (real_le:real->real->bool)
                         ((real_of_num:num->real)0)
                         (z:real) [65];
                  assume ~((real_mul:real->real->real)
                           ((real_sub:real->real->real) ((A:real^2)$1)
                           ((B:real^2)$1))
                           ((real_sub:real->real->real) ((B:real^2)$2)
                           ((C:real^2)$2)) =
                           (real_mul:real->real->real)
                           ((real_sub:real->real->real) ((A:real^2)$2)
                           ((B:real^2)$2))
                           ((real_sub:real->real->real) ((B:real^2)$1)
                           ((C:real^2)$1))) [66];
                  (x:real) = (real_of_num:num->real)0
                  ==> (?(u:real).
                           (u:real) =
                           (real_mul:real->real->real)
                           ((real_sub:real->real->real)
                            ((real_of_num:num->real)1)
                           ((real_mul:real->real->real)
                            ((real_sub:real->real->real)
                             ((real_of_num:num->real)1)
                            (u:real))
                           (x:real)))
                           ((real_sub:real->real->real)
                            ((real_of_num:num->real)1)
                           (y:real)) /\
                           (u:real) =
                           (real_mul:real->real->real)
                           ((real_sub:real->real->real)
                            ((real_of_num:num->real)1)
                           ((real_mul:real->real->real)
                            ((real_sub:real->real->real)
                             ((real_of_num:num->real)1)
                            (u:real))
                           ((real_sub:real->real->real)
                            ((real_of_num:num->real)1)
                           (x:real))))
                           (z:real)) [67]
                  proof
                    assume (x:real) = (real_of_num:num->real)0 [68];
                    (real_le:real->real->bool)
                    ((real_of_num:num->real)0)
                    (z:real)
                    ==> (real_le:real->real->bool) (z:real)
                        ((real_of_num:num->real)1)
                    ==> (real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        (y:real)
                    ==> (real_le:real->real->bool) (y:real)
                        ((real_of_num:num->real)1)
                    ==> (real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        (x:real)
                    ==> (real_le:real->real->bool) (x:real)
                        ((real_of_num:num->real)1)
                    ==> (real_mul:real->real->real)
                        ((real_mul:real->real->real)
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         (x:real))
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        (y:real)))
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        (z:real)) =
                        (real_mul:real->real->real)
                        ((real_mul:real->real->real) (x:real) (y:real))
                        (z:real)
                    ==> (x:real) = (real_of_num:num->real)0
                    ==> (real_sub:real->real->real)
                        ((real_of_num:num->real)1)
                        ((real_div:real->real->real) (y:real)
                        ((real_add:real->real->real)
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         (x:real))
                        ((real_mul:real->real->real) (x:real) (y:real)))) =
                        (real_mul:real->real->real)
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        ((real_mul:real->real->real)
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         ((real_div:real->real->real) (y:real)
                         ((real_add:real->real->real)
                          ((real_sub:real->real->real)
                           ((real_of_num:num->real)1)
                          (x:real))
                         ((real_mul:real->real->real) (x:real)
                         (y:real))))))
                        (x:real)))
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        (y:real)) /\
                        (real_sub:real->real->real)
                        ((real_of_num:num->real)1)
                        ((real_div:real->real->real) (y:real)
                        ((real_add:real->real->real)
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         (x:real))
                        ((real_mul:real->real->real) (x:real) (y:real)))) =
                        (real_mul:real->real->real)
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        ((real_mul:real->real->real)
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         ((real_div:real->real->real) (y:real)
                         ((real_add:real->real->real)
                          ((real_sub:real->real->real)
                           ((real_of_num:num->real)1)
                          (x:real))
                         ((real_mul:real->real->real) (x:real)
                         (y:real))))))
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        (x:real))))
                        (z:real) [69]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (CONV_TAC REAL_FIELD),34,33,32,66;
                    (real_sub:real->real->real)
                    ((real_of_num:num->real)1)
                    ((real_div:real->real->real) (y:real)
                    ((real_add:real->real->real)
                     ((real_sub:real->real->real)
                      ((real_of_num:num->real)1)
                     (x:real))
                    ((real_mul:real->real->real) (x:real) (y:real)))) =
                    (real_mul:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    ((real_mul:real->real->real)
                     ((real_sub:real->real->real)
                      ((real_of_num:num->real)1)
                     ((real_sub:real->real->real)
                      ((real_of_num:num->real)1)
                     ((real_div:real->real->real) (y:real)
                     ((real_add:real->real->real)
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)1)
                      (x:real))
                     ((real_mul:real->real->real) (x:real) (y:real))))))
                    (x:real)))
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    (y:real)) /\
                    (real_sub:real->real->real)
                    ((real_of_num:num->real)1)
                    ((real_div:real->real->real) (y:real)
                    ((real_add:real->real->real)
                     ((real_sub:real->real->real)
                      ((real_of_num:num->real)1)
                     (x:real))
                    ((real_mul:real->real->real) (x:real) (y:real)))) =
                    (real_mul:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    ((real_mul:real->real->real)
                     ((real_sub:real->real->real)
                      ((real_of_num:num->real)1)
                     ((real_sub:real->real->real)
                      ((real_of_num:num->real)1)
                     ((real_div:real->real->real) (y:real)
                     ((real_add:real->real->real)
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)1)
                      (x:real))
                     ((real_mul:real->real->real) (x:real) (y:real))))))
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    (x:real))))
                    (z:real) [70]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM ((o) MP_TAC (check ((o) ((o) not is_neg) concl))))),34,33,32,66,65,64,63,62,61,60,59,68,69;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "&1 - y / (&1 - x + x * y)")),34,33,32,66,65,64,63,62,61,60,59,68,70;
                  ~((x:real) = (real_of_num:num->real)0)
                  ==> (?(u:real).
                           (u:real) =
                           (real_mul:real->real->real)
                           ((real_sub:real->real->real)
                            ((real_of_num:num->real)1)
                           ((real_mul:real->real->real)
                            ((real_sub:real->real->real)
                             ((real_of_num:num->real)1)
                            (u:real))
                           (x:real)))
                           ((real_sub:real->real->real)
                            ((real_of_num:num->real)1)
                           (y:real)) /\
                           (u:real) =
                           (real_mul:real->real->real)
                           ((real_sub:real->real->real)
                            ((real_of_num:num->real)1)
                           ((real_mul:real->real->real)
                            ((real_sub:real->real->real)
                             ((real_of_num:num->real)1)
                            (u:real))
                           ((real_sub:real->real->real)
                            ((real_of_num:num->real)1)
                           (x:real))))
                           (z:real)) [71]
                  proof
                    assume ~((x:real) = (real_of_num:num->real)0) [72];
                    (z:real) = (real_of_num:num->real)0
                    ==> (real_lt:real->real->bool)
                        ((real_mul:real->real->real) (z:real)
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        (x:real)))
                        ((real_of_num:num->real)1) [73]
                    proof
                      assume (z:real) = (real_of_num:num->real)0 [74];
                    qed
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [REAL_MUL_LZERO; REAL_LT_01]),34,33,32,66,65,64,63,62,61,60,59,72,74;
                    ~((z:real) = (real_of_num:num->real)0)
                    ==> (real_lt:real->real->bool)
                        ((real_mul:real->real->real) (z:real)
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        (x:real)))
                        ((real_of_num:num->real)1) [75]
                    proof
                      assume ~((z:real) = (real_of_num:num->real)0) [76];
                      (real_lt:real->real->bool)
                      ((real_mul:real->real->real)
                       ((real_of_num:num->real)1)
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)1)
                      (x:real)))
                      ((real_of_num:num->real)1) [77]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),34,33,32,66,65,64,63,62,61,60,59,72,76;
                      (real_le:real->real->bool)
                      ((real_mul:real->real->real) (z:real)
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)1)
                      (x:real)))
                      ((real_mul:real->real->real)
                       ((real_of_num:num->real)1)
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)1)
                      (x:real))) /\
                      (real_lt:real->real->bool)
                      ((real_mul:real->real->real)
                       ((real_of_num:num->real)1)
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)1)
                      (x:real)))
                      ((real_of_num:num->real)1) [78]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [REAL_LE_RMUL; REAL_ARITH (parse_term "x <= &1 ==> &0 <= &1 - x")]),34,33,32,66,65,64,63,62,61,60,59,72,76,77;
                      ?(y:real).
                          (real_le:real->real->bool)
                          ((real_mul:real->real->real) (z:real)
                          ((real_sub:real->real->real)
                           ((real_of_num:num->real)1)
                          (x:real)))
                          (y:real) /\
                          (real_lt:real->real->bool) (y:real)
                          ((real_of_num:num->real)1) [79]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "&1 * (&1 - x)")),34,33,32,66,65,64,63,62,61,60,59,72,76,78;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LET_TRANS),34,33,32,66,65,64,63,62,61,60,59,72,76,79;
                    (real_lt:real->real->bool)
                    ((real_mul:real->real->real) (z:real)
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    (x:real)))
                    ((real_of_num:num->real)1) [80]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "z = &0")),34,33,32,66,65,64,63,62,61,60,59,72,73,75;
                    ~((real_add:real->real->real) (x:real)
                      ((real_mul:real->real->real)
                       ((real_sub:real->real->real)
                        ((real_of_num:num->real)1)
                       (x:real))
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)1)
                      (z:real))) =
                      (real_of_num:num->real)0) [81]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term "z * (&1 - x) < &1 ==> ~(x + (&1 - x) * (&1 - z) = &0)"))),34,33,32,66,65,64,63,62,61,60,59,72,80;
                    (real_le:real->real->bool)
                    ((real_of_num:num->real)0)
                    (z:real)
                    ==> (real_le:real->real->bool) (z:real)
                        ((real_of_num:num->real)1)
                    ==> (real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        (y:real)
                    ==> (real_le:real->real->bool) (y:real)
                        ((real_of_num:num->real)1)
                    ==> (real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        (x:real)
                    ==> (real_le:real->real->bool) (x:real)
                        ((real_of_num:num->real)1)
                    ==> (real_mul:real->real->real)
                        ((real_mul:real->real->real)
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         (x:real))
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        (y:real)))
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        (z:real)) =
                        (real_mul:real->real->real)
                        ((real_mul:real->real->real) (x:real) (y:real))
                        (z:real)
                    ==> ~((real_add:real->real->real) (x:real)
                          ((real_mul:real->real->real)
                           ((real_sub:real->real->real)
                            ((real_of_num:num->real)1)
                           (x:real))
                          ((real_sub:real->real->real)
                           ((real_of_num:num->real)1)
                          (z:real))) =
                          (real_of_num:num->real)0)
                    ==> (real_sub:real->real->real)
                        ((real_of_num:num->real)1)
                        ((real_div:real->real->real)
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         (z:real))
                        ((real_add:real->real->real) (x:real)
                        ((real_mul:real->real->real)
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         (x:real))
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        (z:real))))) =
                        (real_mul:real->real->real)
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        ((real_mul:real->real->real)
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         ((real_div:real->real->real)
                          ((real_sub:real->real->real)
                           ((real_of_num:num->real)1)
                          (z:real))
                         ((real_add:real->real->real) (x:real)
                         ((real_mul:real->real->real)
                          ((real_sub:real->real->real)
                           ((real_of_num:num->real)1)
                          (x:real))
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         (z:real)))))))
                        (x:real)))
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        (y:real)) /\
                        (real_sub:real->real->real)
                        ((real_of_num:num->real)1)
                        ((real_div:real->real->real)
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         (z:real))
                        ((real_add:real->real->real) (x:real)
                        ((real_mul:real->real->real)
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         (x:real))
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        (z:real))))) =
                        (real_mul:real->real->real)
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        ((real_mul:real->real->real)
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         ((real_div:real->real->real)
                          ((real_sub:real->real->real)
                           ((real_of_num:num->real)1)
                          (z:real))
                         ((real_add:real->real->real) (x:real)
                         ((real_mul:real->real->real)
                          ((real_sub:real->real->real)
                           ((real_of_num:num->real)1)
                          (x:real))
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         (z:real)))))))
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        (x:real))))
                        (z:real) [82]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (CONV_TAC REAL_FIELD),34,33,32,66,72;
                    ~((real_add:real->real->real) (x:real)
                      ((real_mul:real->real->real)
                       ((real_sub:real->real->real)
                        ((real_of_num:num->real)1)
                       (x:real))
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)1)
                      (z:real))) =
                      (real_of_num:num->real)0)
                    ==> (real_sub:real->real->real)
                        ((real_of_num:num->real)1)
                        ((real_div:real->real->real)
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         (z:real))
                        ((real_add:real->real->real) (x:real)
                        ((real_mul:real->real->real)
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         (x:real))
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        (z:real))))) =
                        (real_mul:real->real->real)
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        ((real_mul:real->real->real)
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         ((real_div:real->real->real)
                          ((real_sub:real->real->real)
                           ((real_of_num:num->real)1)
                          (z:real))
                         ((real_add:real->real->real) (x:real)
                         ((real_mul:real->real->real)
                          ((real_sub:real->real->real)
                           ((real_of_num:num->real)1)
                          (x:real))
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         (z:real)))))))
                        (x:real)))
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        (y:real)) /\
                        (real_sub:real->real->real)
                        ((real_of_num:num->real)1)
                        ((real_div:real->real->real)
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         (z:real))
                        ((real_add:real->real->real) (x:real)
                        ((real_mul:real->real->real)
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         (x:real))
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        (z:real))))) =
                        (real_mul:real->real->real)
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        ((real_mul:real->real->real)
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         ((real_div:real->real->real)
                          ((real_sub:real->real->real)
                           ((real_of_num:num->real)1)
                          (z:real))
                         ((real_add:real->real->real) (x:real)
                         ((real_mul:real->real->real)
                          ((real_sub:real->real->real)
                           ((real_of_num:num->real)1)
                          (x:real))
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         (z:real)))))))
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        (x:real))))
                        (z:real) [83]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM ((o) MP_TAC (check ((o) ((o) not is_neg) concl))))),34,33,32,66,65,64,63,62,61,60,59,72,82;
                    (real_sub:real->real->real)
                    ((real_of_num:num->real)1)
                    ((real_div:real->real->real)
                     ((real_sub:real->real->real)
                      ((real_of_num:num->real)1)
                     (z:real))
                    ((real_add:real->real->real) (x:real)
                    ((real_mul:real->real->real)
                     ((real_sub:real->real->real)
                      ((real_of_num:num->real)1)
                     (x:real))
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    (z:real))))) =
                    (real_mul:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    ((real_mul:real->real->real)
                     ((real_sub:real->real->real)
                      ((real_of_num:num->real)1)
                     ((real_sub:real->real->real)
                      ((real_of_num:num->real)1)
                     ((real_div:real->real->real)
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)1)
                      (z:real))
                     ((real_add:real->real->real) (x:real)
                     ((real_mul:real->real->real)
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)1)
                      (x:real))
                     ((real_sub:real->real->real)
                      ((real_of_num:num->real)1)
                     (z:real)))))))
                    (x:real)))
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    (y:real)) /\
                    (real_sub:real->real->real)
                    ((real_of_num:num->real)1)
                    ((real_div:real->real->real)
                     ((real_sub:real->real->real)
                      ((real_of_num:num->real)1)
                     (z:real))
                    ((real_add:real->real->real) (x:real)
                    ((real_mul:real->real->real)
                     ((real_sub:real->real->real)
                      ((real_of_num:num->real)1)
                     (x:real))
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    (z:real))))) =
                    (real_mul:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    ((real_mul:real->real->real)
                     ((real_sub:real->real->real)
                      ((real_of_num:num->real)1)
                     ((real_sub:real->real->real)
                      ((real_of_num:num->real)1)
                     ((real_div:real->real->real)
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)1)
                      (z:real))
                     ((real_add:real->real->real) (x:real)
                     ((real_mul:real->real->real)
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)1)
                      (x:real))
                     ((real_sub:real->real->real)
                      ((real_of_num:num->real)1)
                     (z:real)))))))
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    (x:real))))
                    (z:real) [84]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(x + (&1 - x) * (&1 - z) = &0)") MP_TAC),34,33,32,66,65,64,63,62,61,60,59,72,81,83;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "&1 - (&1 - z) / (x + (&1 - x) * (&1 - z))")),34,33,32,66,65,64,63,62,61,60,59,72,84;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "x = &0")),34,33,32,66,65,64,63,62,61,60,59,67,71;
                ?(u:real).
                    (u:real) =
                    (real_mul:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    ((real_mul:real->real->real)
                     ((real_sub:real->real->real)
                      ((real_of_num:num->real)1)
                     (u:real))
                    (x:real)))
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    (y:real)) /\
                    (u:real) =
                    (real_mul:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    ((real_mul:real->real->real)
                     ((real_sub:real->real->real)
                      ((real_of_num:num->real)1)
                     (u:real))
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    (x:real))))
                    (z:real) [85]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [COLLINEAR])),34,33,32,36,51,50,48,47,45,44,53,58;
                (!(u:real).
                     (u:real) =
                     (real_mul:real->real->real)
                     ((real_sub:real->real->real)
                      ((real_of_num:num->real)1)
                     ((real_mul:real->real->real)
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)1)
                      (u:real))
                     (x:real)))
                     ((real_sub:real->real->real)
                      ((real_of_num:num->real)1)
                     (y:real)) /\
                     (u:real) =
                     (real_mul:real->real->real)
                     ((real_sub:real->real->real)
                      ((real_of_num:num->real)1)
                     ((real_mul:real->real->real)
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)1)
                      (u:real))
                     ((real_sub:real->real->real)
                      ((real_of_num:num->real)1)
                     (x:real))))
                     (z:real)
                     ==> (real_mul:real->real->real)
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         (u:real))
                         (x:real) =
                         (real_mul:real->real->real)
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         ((real_mul:real->real->real)
                          ((real_sub:real->real->real)
                           ((real_of_num:num->real)1)
                          (u:real))
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         (x:real))))
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         (z:real)) /\
                         (real_mul:real->real->real)
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         (u:real))
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         (x:real)) =
                         (real_mul:real->real->real)
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         ((real_mul:real->real->real)
                          ((real_sub:real->real->real)
                           ((real_of_num:num->real)1)
                          (u:real))
                         (x:real)))
                         (y:real) /\
                         (real_le:real->real->bool)
                         ((real_of_num:num->real)0)
                         (u:real) /\
                         (real_le:real->real->bool) (u:real)
                         ((real_of_num:num->real)1) /\
                         (real_le:real->real->bool)
                         ((real_of_num:num->real)0)
                         ((real_mul:real->real->real)
                          ((real_sub:real->real->real)
                           ((real_of_num:num->real)1)
                          (u:real))
                         (x:real)) /\
                         (real_le:real->real->bool)
                         ((real_mul:real->real->real)
                          ((real_sub:real->real->real)
                           ((real_of_num:num->real)1)
                          (u:real))
                         (x:real))
                         ((real_of_num:num->real)1) /\
                         (real_le:real->real->bool)
                         ((real_of_num:num->real)0)
                         ((real_mul:real->real->real)
                          ((real_sub:real->real->real)
                           ((real_of_num:num->real)1)
                          (u:real))
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         (x:real))) /\
                         (real_le:real->real->bool)
                         ((real_mul:real->real->real)
                          ((real_sub:real->real->real)
                           ((real_of_num:num->real)1)
                          (u:real))
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         (x:real)))
                         ((real_of_num:num->real)1)) /\
                (?(u:real).
                     (u:real) =
                     (real_mul:real->real->real)
                     ((real_sub:real->real->real)
                      ((real_of_num:num->real)1)
                     ((real_mul:real->real->real)
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)1)
                      (u:real))
                     (x:real)))
                     ((real_sub:real->real->real)
                      ((real_of_num:num->real)1)
                     (y:real)) /\
                     (u:real) =
                     (real_mul:real->real->real)
                     ((real_sub:real->real->real)
                      ((real_of_num:num->real)1)
                     ((real_mul:real->real->real)
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)1)
                      (u:real))
                     ((real_sub:real->real->real)
                      ((real_of_num:num->real)1)
                     (x:real))))
                     (z:real)) [86]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),34,33,32,36,51,50,48,47,45,44,53,54,85;
                ?(u:real).
                    (u:real) =
                    (real_mul:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    ((real_mul:real->real->real)
                     ((real_sub:real->real->real)
                      ((real_of_num:num->real)1)
                     (u:real))
                    (x:real)))
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    (y:real)) /\
                    (u:real) =
                    (real_mul:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    ((real_mul:real->real->real)
                     ((real_sub:real->real->real)
                      ((real_of_num:num->real)1)
                     (u:real))
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    (x:real))))
                    (z:real) /\
                    (real_mul:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    (u:real))
                    (x:real) =
                    (real_mul:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    ((real_mul:real->real->real)
                     ((real_sub:real->real->real)
                      ((real_of_num:num->real)1)
                     (u:real))
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    (x:real))))
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    (z:real)) /\
                    (real_mul:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    (u:real))
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    (x:real)) =
                    (real_mul:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    ((real_mul:real->real->real)
                     ((real_sub:real->real->real)
                      ((real_of_num:num->real)1)
                     (u:real))
                    (x:real)))
                    (y:real) /\
                    (real_le:real->real->bool)
                    ((real_of_num:num->real)0)
                    (u:real) /\
                    (real_le:real->real->bool) (u:real)
                    ((real_of_num:num->real)1) /\
                    (real_le:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_mul:real->real->real)
                     ((real_sub:real->real->real)
                      ((real_of_num:num->real)1)
                     (u:real))
                    (x:real)) /\
                    (real_le:real->real->bool)
                    ((real_mul:real->real->real)
                     ((real_sub:real->real->real)
                      ((real_of_num:num->real)1)
                     (u:real))
                    (x:real))
                    ((real_of_num:num->real)1) /\
                    (real_le:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_mul:real->real->real)
                     ((real_sub:real->real->real)
                      ((real_of_num:num->real)1)
                     (u:real))
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    (x:real))) /\
                    (real_le:real->real->bool)
                    ((real_mul:real->real->real)
                     ((real_sub:real->real->real)
                      ((real_of_num:num->real)1)
                     (u:real))
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    (x:real)))
                    ((real_of_num:num->real)1) [87]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (MESON []
     (parse_term
        "(!x. p x /\\ q x ==> r x) /\\ (?x. p x /\\ q x)\n    ==> (?x. p x /\\ q x /\\ r x)"))),34,33,32,36,51,50,48,47,45,44,53,86;
                ?(u:real) (v:real) (w:real).
                    (w:real) =
                    (real_mul:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    (u:real))
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    (x:real)) /\
                    (v:real) =
                    (real_mul:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    (u:real))
                    (x:real) /\
                    (u:real) =
                    (real_mul:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    (v:real))
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    (y:real)) /\
                    (u:real) =
                    (real_mul:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    (w:real))
                    (z:real) /\
                    (v:real) =
                    (real_mul:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    (w:real))
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    (z:real)) /\
                    (w:real) =
                    (real_mul:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    (v:real))
                    (y:real) /\
                    (real_le:real->real->bool)
                    ((real_of_num:num->real)0)
                    (u:real) /\
                    (real_le:real->real->bool) (u:real)
                    ((real_of_num:num->real)1) /\
                    (real_le:real->real->bool)
                    ((real_of_num:num->real)0)
                    (v:real) /\
                    (real_le:real->real->bool) (v:real)
                    ((real_of_num:num->real)1) /\
                    (real_le:real->real->bool)
                    ((real_of_num:num->real)0)
                    (w:real) /\
                    (real_le:real->real->bool) (w:real)
                    ((real_of_num:num->real)1) [88]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [UNWIND_THM2]),34,33,32,36,51,50,48,47,45,44,53,87;
                !(v:real) (u:real) (w:real).
                    (real_le:real->real->bool) (w:real)
                    ((real_of_num:num->real)1)
                    ==> (real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        (w:real)
                    ==> (real_le:real->real->bool) (v:real)
                        ((real_of_num:num->real)1)
                    ==> (real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        (v:real)
                    ==> (real_le:real->real->bool) (u:real)
                        ((real_of_num:num->real)1)
                    ==> (real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        (u:real)
                    ==> (real_mul:real->real->real)
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        (v:real))
                        (y:real) =
                        (w:real)
                    ==> (real_mul:real->real->real)
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        (w:real))
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        (z:real)) =
                        (v:real)
                    ==> (real_mul:real->real->real)
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        (w:real))
                        (z:real) =
                        (u:real)
                    ==> (real_mul:real->real->real)
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        (v:real))
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        (y:real)) =
                        (u:real)
                    ==> (real_mul:real->real->real)
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        (u:real))
                        (x:real) =
                        (v:real)
                    ==> (real_mul:real->real->real)
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        (u:real))
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        (x:real)) =
                        (w:real)
                    ==> (?(P:real^2).
                             (?(u:real).
                                  (real_le:real->real->bool)
                                  ((real_of_num:num->real)0)
                                  (u:real) /\
                                  (real_le:real->real->bool) (u:real)
                                  ((real_of_num:num->real)1) /\
                                  (P:real^2) =
                                  (vector_add:real^2->real^2->real^2)
                                  ((u:real) % (A:real^2))
                                  ((vector_add:real^2->real^2->real^2)
                                   ((real_mul:real->real->real)
                                    ((real_sub:real->real->real)
                                     ((real_of_num:num->real)1)
                                    (u:real))
                                    (x:real) %
                                    (B:real^2))
                                  ((real_mul:real->real->real)
                                   ((real_sub:real->real->real)
                                    ((real_of_num:num->real)1)
                                   (u:real))
                                   ((real_sub:real->real->real)
                                    ((real_of_num:num->real)1)
                                   (x:real)) %
                                   (C:real^2)))) /\
                             (?(u:real).
                                  (real_le:real->real->bool)
                                  ((real_of_num:num->real)0)
                                  (u:real) /\
                                  (real_le:real->real->bool) (u:real)
                                  ((real_of_num:num->real)1) /\
                                  (P:real^2) =
                                  (vector_add:real^2->real^2->real^2)
                                  ((u:real) % (B:real^2))
                                  ((vector_add:real^2->real^2->real^2)
                                   ((real_mul:real->real->real)
                                    ((real_sub:real->real->real)
                                     ((real_of_num:num->real)1)
                                    (u:real))
                                    (y:real) %
                                    (C:real^2))
                                  ((real_mul:real->real->real)
                                   ((real_sub:real->real->real)
                                    ((real_of_num:num->real)1)
                                   (u:real))
                                   ((real_sub:real->real->real)
                                    ((real_of_num:num->real)1)
                                   (y:real)) %
                                   (A:real^2)))) /\
                             (?(u:real).
                                  (real_le:real->real->bool)
                                  ((real_of_num:num->real)0)
                                  (u:real) /\
                                  (real_le:real->real->bool) (u:real)
                                  ((real_of_num:num->real)1) /\
                                  (P:real^2) =
                                  (vector_add:real^2->real^2->real^2)
                                  ((u:real) % (C:real^2))
                                  ((vector_add:real^2->real^2->real^2)
                                   ((real_mul:real->real->real)
                                    ((real_sub:real->real->real)
                                     ((real_of_num:num->real)1)
                                    (u:real))
                                    (z:real) %
                                    (A:real^2))
                                  ((real_mul:real->real->real)
                                   ((real_sub:real->real->real)
                                    ((real_of_num:num->real)1)
                                   (u:real))
                                   ((real_sub:real->real->real)
                                    ((real_of_num:num->real)1)
                                   (z:real)) %
                                   (B:real^2))))) [89]
                proof
                  let v u w be real;
                  assume (real_le:real->real->bool) (w:real)
                         ((real_of_num:num->real)1) [90];
                  assume (real_le:real->real->bool)
                         ((real_of_num:num->real)0)
                         (w:real) [91];
                  assume (real_le:real->real->bool) (v:real)
                         ((real_of_num:num->real)1) [92];
                  assume (real_le:real->real->bool)
                         ((real_of_num:num->real)0)
                         (v:real) [93];
                  assume (real_le:real->real->bool) (u:real)
                         ((real_of_num:num->real)1) [94];
                  assume (real_le:real->real->bool)
                         ((real_of_num:num->real)0)
                         (u:real) [95];
                  assume (real_mul:real->real->real)
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         (v:real))
                         (y:real) =
                         (w:real) [96];
                  assume (real_mul:real->real->real)
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         (w:real))
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         (z:real)) =
                         (v:real) [97];
                  assume (real_mul:real->real->real)
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         (w:real))
                         (z:real) =
                         (u:real) [98];
                  assume (real_mul:real->real->real)
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         (v:real))
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         (y:real)) =
                         (u:real) [99];
                  assume (real_mul:real->real->real)
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         (u:real))
                         (x:real) =
                         (v:real) [100];
                  assume (real_mul:real->real->real)
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         (u:real))
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         (x:real)) =
                         (w:real) [101];
                  (real_le:real->real->bool) ((real_of_num:num->real)0)
                  (u:real) /\
                  (real_le:real->real->bool) (u:real)
                  ((real_of_num:num->real)1) /\
                  (vector_add:real^2->real^2->real^2)
                  ((u:real) % (A:real^2))
                  ((vector_add:real^2->real^2->real^2)
                   ((v:real) % (B:real^2))
                  ((w:real) % (C:real^2))) =
                  (vector_add:real^2->real^2->real^2)
                  ((u:real) % (A:real^2))
                  ((vector_add:real^2->real^2->real^2)
                   ((real_mul:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    (u:real))
                    (x:real) %
                    (B:real^2))
                  ((real_mul:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_of_num:num->real)1)
                   (u:real))
                   ((real_sub:real->real->real)
                    ((real_of_num:num->real)1)
                   (x:real)) %
                   (C:real^2))) [102]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),34,33,32,36,51,50,48,47,45,44,53,101,100,99,98,97,96,95,94,93,92,91,90;
                  ?(u':real).
                      (real_le:real->real->bool)
                      ((real_of_num:num->real)0)
                      (u':real) /\
                      (real_le:real->real->bool) (u':real)
                      ((real_of_num:num->real)1) /\
                      (vector_add:real^2->real^2->real^2)
                      ((u:real) % (A:real^2))
                      ((vector_add:real^2->real^2->real^2)
                       ((v:real) % (B:real^2))
                      ((w:real) % (C:real^2))) =
                      (vector_add:real^2->real^2->real^2)
                      ((u':real) % (A:real^2))
                      ((vector_add:real^2->real^2->real^2)
                       ((real_mul:real->real->real)
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        (u':real))
                        (x:real) %
                        (B:real^2))
                      ((real_mul:real->real->real)
                       ((real_sub:real->real->real)
                        ((real_of_num:num->real)1)
                       (u':real))
                       ((real_sub:real->real->real)
                        ((real_of_num:num->real)1)
                       (x:real)) %
                       (C:real^2))) [103]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "u:real")),34,33,32,36,51,50,48,47,45,44,53,101,100,99,98,97,96,95,94,93,92,91,90,102;
                  (vector_add:real^2->real^2->real^2)
                  ((u:real) % (A:real^2))
                  ((vector_add:real^2->real^2->real^2)
                   ((v:real) % (B:real^2))
                  ((w:real) % (C:real^2))) =
                  (vector_add:real^2->real^2->real^2)
                  ((v:real) % (B:real^2))
                  ((vector_add:real^2->real^2->real^2)
                   ((w:real) % (C:real^2))
                  ((u:real) % (A:real^2))) [104]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (VECTOR_ARITH_TAC),34,33,32,36,51,50,48,47,45,44,53,101,100,99,98,97,96,95,94,93,92,91,90;
                  (real_le:real->real->bool) ((real_of_num:num->real)0)
                  (v:real) /\
                  (real_le:real->real->bool) (v:real)
                  ((real_of_num:num->real)1) /\
                  (vector_add:real^2->real^2->real^2)
                  ((u:real) % (A:real^2))
                  ((vector_add:real^2->real^2->real^2)
                   ((v:real) % (B:real^2))
                  ((w:real) % (C:real^2))) =
                  (vector_add:real^2->real^2->real^2)
                  ((v:real) % (B:real^2))
                  ((vector_add:real^2->real^2->real^2)
                   ((real_mul:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    (v:real))
                    (y:real) %
                    (C:real^2))
                  ((real_mul:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_of_num:num->real)1)
                   (v:real))
                   ((real_sub:real->real->real)
                    ((real_of_num:num->real)1)
                   (y:real)) %
                   (A:real^2))) [105]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),34,33,32,36,51,50,48,47,45,44,53,101,100,99,98,97,96,95,94,93,92,91,90,104;
                  ?(u':real).
                      (real_le:real->real->bool)
                      ((real_of_num:num->real)0)
                      (u':real) /\
                      (real_le:real->real->bool) (u':real)
                      ((real_of_num:num->real)1) /\
                      (vector_add:real^2->real^2->real^2)
                      ((u:real) % (A:real^2))
                      ((vector_add:real^2->real^2->real^2)
                       ((v:real) % (B:real^2))
                      ((w:real) % (C:real^2))) =
                      (vector_add:real^2->real^2->real^2)
                      ((u':real) % (B:real^2))
                      ((vector_add:real^2->real^2->real^2)
                       ((real_mul:real->real->real)
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        (u':real))
                        (y:real) %
                        (C:real^2))
                      ((real_mul:real->real->real)
                       ((real_sub:real->real->real)
                        ((real_of_num:num->real)1)
                       (u':real))
                       ((real_sub:real->real->real)
                        ((real_of_num:num->real)1)
                       (y:real)) %
                       (A:real^2))) [106]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "v:real")),34,33,32,36,51,50,48,47,45,44,53,101,100,99,98,97,96,95,94,93,92,91,90,105;
                  (vector_add:real^2->real^2->real^2)
                  ((u:real) % (A:real^2))
                  ((vector_add:real^2->real^2->real^2)
                   ((v:real) % (B:real^2))
                  ((w:real) % (C:real^2))) =
                  (vector_add:real^2->real^2->real^2)
                  ((w:real) % (C:real^2))
                  ((vector_add:real^2->real^2->real^2)
                   ((u:real) % (A:real^2))
                  ((v:real) % (B:real^2))) [107]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (VECTOR_ARITH_TAC),34,33,32,36,51,50,48,47,45,44,53,101,100,99,98,97,96,95,94,93,92,91,90;
                  (real_le:real->real->bool) ((real_of_num:num->real)0)
                  (w:real) /\
                  (real_le:real->real->bool) (w:real)
                  ((real_of_num:num->real)1) /\
                  (vector_add:real^2->real^2->real^2)
                  ((u:real) % (A:real^2))
                  ((vector_add:real^2->real^2->real^2)
                   ((v:real) % (B:real^2))
                  ((w:real) % (C:real^2))) =
                  (vector_add:real^2->real^2->real^2)
                  ((w:real) % (C:real^2))
                  ((vector_add:real^2->real^2->real^2)
                   ((real_mul:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    (w:real))
                    (z:real) %
                    (A:real^2))
                  ((real_mul:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_of_num:num->real)1)
                   (w:real))
                   ((real_sub:real->real->real)
                    ((real_of_num:num->real)1)
                   (z:real)) %
                   (B:real^2))) [108]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),34,33,32,36,51,50,48,47,45,44,53,101,100,99,98,97,96,95,94,93,92,91,90,107;
                  ?(u':real).
                      (real_le:real->real->bool)
                      ((real_of_num:num->real)0)
                      (u':real) /\
                      (real_le:real->real->bool) (u':real)
                      ((real_of_num:num->real)1) /\
                      (vector_add:real^2->real^2->real^2)
                      ((u:real) % (A:real^2))
                      ((vector_add:real^2->real^2->real^2)
                       ((v:real) % (B:real^2))
                      ((w:real) % (C:real^2))) =
                      (vector_add:real^2->real^2->real^2)
                      ((u':real) % (C:real^2))
                      ((vector_add:real^2->real^2->real^2)
                       ((real_mul:real->real->real)
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        (u':real))
                        (z:real) %
                        (A:real^2))
                      ((real_mul:real->real->real)
                       ((real_sub:real->real->real)
                        ((real_of_num:num->real)1)
                       (u':real))
                       ((real_sub:real->real->real)
                        ((real_of_num:num->real)1)
                       (z:real)) %
                       (B:real^2))) [109]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "w:real")),34,33,32,36,51,50,48,47,45,44,53,101,100,99,98,97,96,95,94,93,92,91,90,108;
                  (?(u':real).
                       (real_le:real->real->bool)
                       ((real_of_num:num->real)0)
                       (u':real) /\
                       (real_le:real->real->bool) (u':real)
                       ((real_of_num:num->real)1) /\
                       (vector_add:real^2->real^2->real^2)
                       ((u:real) % (A:real^2))
                       ((vector_add:real^2->real^2->real^2)
                        ((v:real) % (B:real^2))
                       ((w:real) % (C:real^2))) =
                       (vector_add:real^2->real^2->real^2)
                       ((u':real) % (A:real^2))
                       ((vector_add:real^2->real^2->real^2)
                        ((real_mul:real->real->real)
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         (u':real))
                         (x:real) %
                         (B:real^2))
                       ((real_mul:real->real->real)
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        (u':real))
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        (x:real)) %
                        (C:real^2)))) /\
                  (?(u':real).
                       (real_le:real->real->bool)
                       ((real_of_num:num->real)0)
                       (u':real) /\
                       (real_le:real->real->bool) (u':real)
                       ((real_of_num:num->real)1) /\
                       (vector_add:real^2->real^2->real^2)
                       ((u:real) % (A:real^2))
                       ((vector_add:real^2->real^2->real^2)
                        ((v:real) % (B:real^2))
                       ((w:real) % (C:real^2))) =
                       (vector_add:real^2->real^2->real^2)
                       ((u':real) % (B:real^2))
                       ((vector_add:real^2->real^2->real^2)
                        ((real_mul:real->real->real)
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         (u':real))
                         (y:real) %
                         (C:real^2))
                       ((real_mul:real->real->real)
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        (u':real))
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        (y:real)) %
                        (A:real^2)))) /\
                  (?(u':real).
                       (real_le:real->real->bool)
                       ((real_of_num:num->real)0)
                       (u':real) /\
                       (real_le:real->real->bool) (u':real)
                       ((real_of_num:num->real)1) /\
                       (vector_add:real^2->real^2->real^2)
                       ((u:real) % (A:real^2))
                       ((vector_add:real^2->real^2->real^2)
                        ((v:real) % (B:real^2))
                       ((w:real) % (C:real^2))) =
                       (vector_add:real^2->real^2->real^2)
                       ((u':real) % (C:real^2))
                       ((vector_add:real^2->real^2->real^2)
                        ((real_mul:real->real->real)
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         (u':real))
                         (z:real) %
                         (A:real^2))
                       ((real_mul:real->real->real)
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        (u':real))
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        (z:real)) %
                        (B:real^2)))) [110]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),34,33,32,36,51,50,48,47,45,44,53,101,100,99,98,97,96,95,94,93,92,91,90,103,106,109;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "u % A + v % B + w % C:real^2")),34,33,32,36,51,50,48,47,45,44,53,101,100,99,98,97,96,95,94,93,92,91,90,110;
                ?(P:real^2).
                    (?(u:real).
                         (real_le:real->real->bool)
                         ((real_of_num:num->real)0)
                         (u:real) /\
                         (real_le:real->real->bool) (u:real)
                         ((real_of_num:num->real)1) /\
                         (P:real^2) =
                         (vector_add:real^2->real^2->real^2)
                         ((u:real) % (A:real^2))
                         ((vector_add:real^2->real^2->real^2)
                          ((real_mul:real->real->real)
                           ((real_sub:real->real->real)
                            ((real_of_num:num->real)1)
                           (u:real))
                           (x:real) %
                           (B:real^2))
                         ((real_mul:real->real->real)
                          ((real_sub:real->real->real)
                           ((real_of_num:num->real)1)
                          (u:real))
                          ((real_sub:real->real->real)
                           ((real_of_num:num->real)1)
                          (x:real)) %
                          (C:real^2)))) /\
                    (?(u:real).
                         (real_le:real->real->bool)
                         ((real_of_num:num->real)0)
                         (u:real) /\
                         (real_le:real->real->bool) (u:real)
                         ((real_of_num:num->real)1) /\
                         (P:real^2) =
                         (vector_add:real^2->real^2->real^2)
                         ((u:real) % (B:real^2))
                         ((vector_add:real^2->real^2->real^2)
                          ((real_mul:real->real->real)
                           ((real_sub:real->real->real)
                            ((real_of_num:num->real)1)
                           (u:real))
                           (y:real) %
                           (C:real^2))
                         ((real_mul:real->real->real)
                          ((real_sub:real->real->real)
                           ((real_of_num:num->real)1)
                          (u:real))
                          ((real_sub:real->real->real)
                           ((real_of_num:num->real)1)
                          (y:real)) %
                          (A:real^2)))) /\
                    (?(u:real).
                         (real_le:real->real->bool)
                         ((real_of_num:num->real)0)
                         (u:real) /\
                         (real_le:real->real->bool) (u:real)
                         ((real_of_num:num->real)1) /\
                         (P:real^2) =
                         (vector_add:real^2->real^2->real^2)
                         ((u:real) % (C:real^2))
                         ((vector_add:real^2->real^2->real^2)
                          ((real_mul:real->real->real)
                           ((real_sub:real->real->real)
                            ((real_of_num:num->real)1)
                           (u:real))
                           (z:real) %
                           (A:real^2))
                         ((real_mul:real->real->real)
                          ((real_sub:real->real->real)
                           ((real_of_num:num->real)1)
                          (u:real))
                          ((real_sub:real->real->real)
                           ((real_of_num:num->real)1)
                          (z:real)) %
                          (B:real^2)))) [111] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "?u v w. w = (&1 - u) * (&1 - x) /\\\n            v = (&1 - u) * x /\\\n            u = (&1 - v) * (&1 - y) /\\\n            u = (&1 - w) * z /\\\n            v = (&1 - w) * (&1 - z) /\\\n            w = (&1 - v) * y /\\\n            &0 <= u /\\ u <= &1 /\\ &0 <= v /\\ v <= &1 /\\ &0 <= w /\\ w <= &1")
  ((o) STRIP_ASSUME_TAC GSYM)),34,33,32,36,51,50,48,47,45,44,53,88,89;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [VECTOR_ADD_LDISTRIB; VECTOR_MUL_ASSOC]),34,33,32,36,51,50,48,47,45,44,53,111;
              ~((real_mul:real->real->real)
                ((real_sub:real->real->real) ((A:real^2)$1)
                ((B:real^2)$1))
                ((real_sub:real->real->real) ((B:real^2)$2)
                ((C:real^2)$2)) =
                (real_mul:real->real->real)
                ((real_sub:real->real->real) ((A:real^2)$2)
                ((B:real^2)$2))
                ((real_sub:real->real->real) ((B:real^2)$1)
                ((C:real^2)$1)))
              ==> (?(P:real^2).
                       (?(u:real).
                            (real_le:real->real->bool)
                            ((real_of_num:num->real)0)
                            (u:real) /\
                            (real_le:real->real->bool) (u:real)
                            ((real_of_num:num->real)1) /\
                            (P:real^2)$1 =
                            (real_add:real->real->real)
                            ((real_mul:real->real->real) (u:real)
                            ((A:real^2)$1))
                            ((real_mul:real->real->real)
                             ((real_sub:real->real->real)
                              ((real_of_num:num->real)1)
                             (u:real))
                            ((real_add:real->real->real)
                             ((real_mul:real->real->real) (x:real)
                             ((B:real^2)$1))
                            ((real_mul:real->real->real)
                             ((real_sub:real->real->real)
                              ((real_of_num:num->real)1)
                             (x:real))
                            ((C:real^2)$1)))) /\
                            (P:real^2)$2 =
                            (real_add:real->real->real)
                            ((real_mul:real->real->real) (u:real)
                            ((A:real^2)$2))
                            ((real_mul:real->real->real)
                             ((real_sub:real->real->real)
                              ((real_of_num:num->real)1)
                             (u:real))
                            ((real_add:real->real->real)
                             ((real_mul:real->real->real) (x:real)
                             ((B:real^2)$2))
                            ((real_mul:real->real->real)
                             ((real_sub:real->real->real)
                              ((real_of_num:num->real)1)
                             (x:real))
                            ((C:real^2)$2))))) /\
                       (?(u:real).
                            (real_le:real->real->bool)
                            ((real_of_num:num->real)0)
                            (u:real) /\
                            (real_le:real->real->bool) (u:real)
                            ((real_of_num:num->real)1) /\
                            (P:real^2)$1 =
                            (real_add:real->real->real)
                            ((real_mul:real->real->real) (u:real)
                            ((B:real^2)$1))
                            ((real_mul:real->real->real)
                             ((real_sub:real->real->real)
                              ((real_of_num:num->real)1)
                             (u:real))
                            ((real_add:real->real->real)
                             ((real_mul:real->real->real) (y:real)
                             ((C:real^2)$1))
                            ((real_mul:real->real->real)
                             ((real_sub:real->real->real)
                              ((real_of_num:num->real)1)
                             (y:real))
                            ((A:real^2)$1)))) /\
                            (P:real^2)$2 =
                            (real_add:real->real->real)
                            ((real_mul:real->real->real) (u:real)
                            ((B:real^2)$2))
                            ((real_mul:real->real->real)
                             ((real_sub:real->real->real)
                              ((real_of_num:num->real)1)
                             (u:real))
                            ((real_add:real->real->real)
                             ((real_mul:real->real->real) (y:real)
                             ((C:real^2)$2))
                            ((real_mul:real->real->real)
                             ((real_sub:real->real->real)
                              ((real_of_num:num->real)1)
                             (y:real))
                            ((A:real^2)$2))))) /\
                       (?(u:real).
                            (real_le:real->real->bool)
                            ((real_of_num:num->real)0)
                            (u:real) /\
                            (real_le:real->real->bool) (u:real)
                            ((real_of_num:num->real)1) /\
                            (P:real^2)$1 =
                            (real_add:real->real->real)
                            ((real_mul:real->real->real) (u:real)
                            ((C:real^2)$1))
                            ((real_mul:real->real->real)
                             ((real_sub:real->real->real)
                              ((real_of_num:num->real)1)
                             (u:real))
                            ((real_add:real->real->real)
                             ((real_mul:real->real->real) (z:real)
                             ((A:real^2)$1))
                            ((real_mul:real->real->real)
                             ((real_sub:real->real->real)
                              ((real_of_num:num->real)1)
                             (z:real))
                            ((B:real^2)$1)))) /\
                            (P:real^2)$2 =
                            (real_add:real->real->real)
                            ((real_mul:real->real->real) (u:real)
                            ((C:real^2)$2))
                            ((real_mul:real->real->real)
                             ((real_sub:real->real->real)
                              ((real_of_num:num->real)1)
                             (u:real))
                            ((real_add:real->real->real)
                             ((real_mul:real->real->real) (z:real)
                             ((A:real^2)$2))
                            ((real_mul:real->real->real)
                             ((real_sub:real->real->real)
                              ((real_of_num:num->real)1)
                             (z:real))
                            ((B:real^2)$2))))))
              ==> (real_mul:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_of_num:num->real)1)
                   (x:real))
                  ((real_sub:real->real->real)
                   ((real_of_num:num->real)1)
                  (y:real)))
                  ((real_sub:real->real->real)
                   ((real_of_num:num->real)1)
                  (z:real)) =
                  (real_mul:real->real->real)
                  ((real_mul:real->real->real) (x:real) (y:real))
                  (z:real) [112]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (CONV_TAC REAL_RING),34,33,32,51,50,48,47,45,44;
              ~((real_mul:real->real->real)
                ((real_sub:real->real->real) ((A:real^2)$1)
                ((B:real^2)$1))
                ((real_sub:real->real->real) ((B:real^2)$2)
                ((C:real^2)$2)) =
                (real_mul:real->real->real)
                ((real_sub:real->real->real) ((A:real^2)$2)
                ((B:real^2)$2))
                ((real_sub:real->real->real) ((B:real^2)$1)
                ((C:real^2)$1)))
              ==> (?(P:real^2).
                       (?(u:real).
                            (real_le:real->real->bool)
                            ((real_of_num:num->real)0)
                            (u:real) /\
                            (real_le:real->real->bool) (u:real)
                            ((real_of_num:num->real)1) /\
                            (P:real^2) =
                            (vector_add:real^2->real^2->real^2)
                            ((u:real) % (A:real^2))
                            ((real_sub:real->real->real)
                             ((real_of_num:num->real)1)
                             (u:real) %
                             (vector_add:real^2->real^2->real^2)
                             ((x:real) % (B:real^2))
                             ((real_sub:real->real->real)
                              ((real_of_num:num->real)1)
                              (x:real) %
                              (C:real^2)))) /\
                       (?(u:real).
                            (real_le:real->real->bool)
                            ((real_of_num:num->real)0)
                            (u:real) /\
                            (real_le:real->real->bool) (u:real)
                            ((real_of_num:num->real)1) /\
                            (P:real^2) =
                            (vector_add:real^2->real^2->real^2)
                            ((u:real) % (B:real^2))
                            ((real_sub:real->real->real)
                             ((real_of_num:num->real)1)
                             (u:real) %
                             (vector_add:real^2->real^2->real^2)
                             ((y:real) % (C:real^2))
                             ((real_sub:real->real->real)
                              ((real_of_num:num->real)1)
                              (y:real) %
                              (A:real^2)))) /\
                       (?(u:real).
                            (real_le:real->real->bool)
                            ((real_of_num:num->real)0)
                            (u:real) /\
                            (real_le:real->real->bool) (u:real)
                            ((real_of_num:num->real)1) /\
                            (P:real^2) =
                            (vector_add:real^2->real^2->real^2)
                            ((u:real) % (C:real^2))
                            ((real_sub:real->real->real)
                             ((real_of_num:num->real)1)
                             (u:real) %
                             (vector_add:real^2->real^2->real^2)
                             ((z:real) % (A:real^2))
                             ((real_sub:real->real->real)
                              ((real_of_num:num->real)1)
                              (z:real) %
                              (B:real^2)))))
              ==> (real_mul:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_of_num:num->real)1)
                   (x:real))
                  ((real_sub:real->real->real)
                   ((real_of_num:num->real)1)
                  (y:real)))
                  ((real_sub:real->real->real)
                   ((real_of_num:num->real)1)
                  (z:real)) =
                  (real_mul:real->real->real)
                  ((real_mul:real->real->real) (x:real) (y:real))
                  (z:real) [113] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC
  [dot;
  SUM_2;
  VECTOR_SUB_COMPONENT;
  DIMINDEX_2;
  FORALL_2;
  VECTOR_ADD_COMPONENT;
  CART_EQ;
  VECTOR_MUL_COMPONENT;
  ARITH]),34,33,32,51,50,48,47,45,44,112;
              (?(P:real^2).
                   (?(u:real).
                        (real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        (u:real) /\
                        (real_le:real->real->bool) (u:real)
                        ((real_of_num:num->real)1) /\
                        (P:real^2) =
                        (vector_add:real^2->real^2->real^2)
                        ((u:real) % (A:real^2))
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                         (u:real) %
                         (vector_add:real^2->real^2->real^2)
                         ((x:real) % (B:real^2))
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                          (x:real) %
                          (C:real^2)))) /\
                   (?(u:real).
                        (real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        (u:real) /\
                        (real_le:real->real->bool) (u:real)
                        ((real_of_num:num->real)1) /\
                        (P:real^2) =
                        (vector_add:real^2->real^2->real^2)
                        ((u:real) % (B:real^2))
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                         (u:real) %
                         (vector_add:real^2->real^2->real^2)
                         ((y:real) % (C:real^2))
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                          (y:real) %
                          (A:real^2)))) /\
                   (?(u:real).
                        (real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        (u:real) /\
                        (real_le:real->real->bool) (u:real)
                        ((real_of_num:num->real)1) /\
                        (P:real^2) =
                        (vector_add:real^2->real^2->real^2)
                        ((u:real) % (C:real^2))
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                         (u:real) %
                         (vector_add:real^2->real^2->real^2)
                         ((z:real) % (A:real^2))
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                          (z:real) %
                          (B:real^2)))))
              ==> (real_mul:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_of_num:num->real)1)
                   (x:real))
                  ((real_sub:real->real->real)
                   ((real_of_num:num->real)1)
                  (y:real)))
                  ((real_sub:real->real->real)
                   ((real_of_num:num->real)1)
                  (z:real)) =
                  (real_mul:real->real->real)
                  ((real_mul:real->real->real) (x:real) (y:real))
                  (z:real) [114]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [COLLINEAR]))),34,33,32,36,51,50,48,47,45,44,113;
              ((real_mul:real->real->real)
               ((real_mul:real->real->real)
                ((real_sub:real->real->real) ((real_of_num:num->real)1)
                (x:real))
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
               (y:real)))
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
               (z:real)) =
               (real_mul:real->real->real)
               ((real_mul:real->real->real) (x:real) (y:real))
               (z:real)) =
              (?(P:real^2).
                   (?(u:real).
                        (real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        (u:real) /\
                        (real_le:real->real->bool) (u:real)
                        ((real_of_num:num->real)1) /\
                        (P:real^2) =
                        (vector_add:real^2->real^2->real^2)
                        ((u:real) % (A:real^2))
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                         (u:real) %
                         (vector_add:real^2->real^2->real^2)
                         ((x:real) % (B:real^2))
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                          (x:real) %
                          (C:real^2)))) /\
                   (?(u:real).
                        (real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        (u:real) /\
                        (real_le:real->real->bool) (u:real)
                        ((real_of_num:num->real)1) /\
                        (P:real^2) =
                        (vector_add:real^2->real^2->real^2)
                        ((u:real) % (B:real^2))
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                         (u:real) %
                         (vector_add:real^2->real^2->real^2)
                         ((y:real) % (C:real^2))
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                          (y:real) %
                          (A:real^2)))) /\
                   (?(u:real).
                        (real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        (u:real) /\
                        (real_le:real->real->bool) (u:real)
                        ((real_of_num:num->real)1) /\
                        (P:real^2) =
                        (vector_add:real^2->real^2->real^2)
                        ((u:real) % (C:real^2))
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                         (u:real) %
                         (vector_add:real^2->real^2->real^2)
                         ((z:real) % (A:real^2))
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                          (z:real) %
                          (B:real^2))))) [115]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (EQ_TAC),34,33,32,36,51,50,48,47,45,44,52,114;
              ((real_mul:real->real->real)
               ((real_mul:real->real->real)
                ((real_abs:real->real)
                ((real_sub:real->real->real) ((real_of_num:num->real)1)
                (x:real)))
               ((real_abs:real->real)
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
               (y:real))))
               ((real_abs:real->real)
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
               (z:real))) =
               (real_mul:real->real->real)
               ((real_mul:real->real->real)
                ((real_abs:real->real) (x:real))
               ((real_abs:real->real) (y:real)))
               ((real_abs:real->real) (z:real))) =
              (?(P:real^2).
                   (?(u:real).
                        (real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        (u:real) /\
                        (real_le:real->real->bool) (u:real)
                        ((real_of_num:num->real)1) /\
                        (P:real^2) =
                        (vector_add:real^2->real^2->real^2)
                        ((u:real) % (A:real^2))
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                         (u:real) %
                         (vector_add:real^2->real^2->real^2)
                         ((x:real) % (B:real^2))
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                          (x:real) %
                          (C:real^2)))) /\
                   (?(u:real).
                        (real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        (u:real) /\
                        (real_le:real->real->bool) (u:real)
                        ((real_of_num:num->real)1) /\
                        (P:real^2) =
                        (vector_add:real^2->real^2->real^2)
                        ((u:real) % (B:real^2))
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                         (u:real) %
                         (vector_add:real^2->real^2->real^2)
                         ((y:real) % (C:real^2))
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                          (y:real) %
                          (A:real^2)))) /\
                   (?(u:real).
                        (real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        (u:real) /\
                        (real_le:real->real->bool) (u:real)
                        ((real_of_num:num->real)1) /\
                        (P:real^2) =
                        (vector_add:real^2->real^2->real^2)
                        ((u:real) % (C:real^2))
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                         (u:real) %
                         (vector_add:real^2->real^2->real^2)
                         ((z:real) % (A:real^2))
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                          (z:real) %
                          (B:real^2))))) [116]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [REAL_ARITH (parse_term "&0 <= &1 - x <=> x <= &1"); real_abs]),34,33,32,36,51,50,48,47,45,44,115;
              ((real_mul:real->real->real)
               ((real_mul:real->real->real)
                ((real_abs:real->real)
                ((real_sub:real->real->real) ((real_of_num:num->real)1)
                (x:real)))
               ((real_abs:real->real)
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
               (y:real))))
               ((real_abs:real->real)
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
               (z:real))) =
               (real_mul:real->real->real)
               ((real_mul:real->real->real)
                ((real_abs:real->real) (x:real))
               ((real_abs:real->real) (y:real)))
               ((real_abs:real->real) (z:real)) \/
               (vector_norm:real^2->real)
               ((vector_sub:real^2->real^2->real^2) (B:real^2)
               (C:real^2)) =
               (real_of_num:num->real)0 \/
               (vector_norm:real^2->real)
               ((vector_sub:real^2->real^2->real^2) (C:real^2)
               (A:real^2)) =
               (real_of_num:num->real)0 \/
               (vector_norm:real^2->real)
               ((vector_sub:real^2->real^2->real^2) (A:real^2)
               (B:real^2)) =
               (real_of_num:num->real)0) =
              (?(P:real^2).
                   (?(u:real).
                        (real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        (u:real) /\
                        (real_le:real->real->bool) (u:real)
                        ((real_of_num:num->real)1) /\
                        (P:real^2) =
                        (vector_add:real^2->real^2->real^2)
                        ((u:real) % (A:real^2))
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                         (u:real) %
                         (vector_add:real^2->real^2->real^2)
                         ((x:real) % (B:real^2))
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                          (x:real) %
                          (C:real^2)))) /\
                   (?(u:real).
                        (real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        (u:real) /\
                        (real_le:real->real->bool) (u:real)
                        ((real_of_num:num->real)1) /\
                        (P:real^2) =
                        (vector_add:real^2->real^2->real^2)
                        ((u:real) % (B:real^2))
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                         (u:real) %
                         (vector_add:real^2->real^2->real^2)
                         ((y:real) % (C:real^2))
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                          (y:real) %
                          (A:real^2)))) /\
                   (?(u:real).
                        (real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        (u:real) /\
                        (real_le:real->real->bool) (u:real)
                        ((real_of_num:num->real)1) /\
                        (P:real^2) =
                        (vector_add:real^2->real^2->real^2)
                        ((u:real) % (C:real^2))
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                         (u:real) %
                         (vector_add:real^2->real^2->real^2)
                         ((z:real) % (A:real^2))
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                          (z:real) %
                          (B:real^2))))) [117]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [NORM_EQ_0; VECTOR_SUB_EQ]),34,33,32,36,51,50,48,47,45,44,116;
              ((real_mul:real->real->real)
               ((real_mul:real->real->real)
                ((real_abs:real->real)
                ((real_sub:real->real->real) ((real_of_num:num->real)1)
                (x:real)))
               ((real_mul:real->real->real)
                ((real_abs:real->real)
                ((real_sub:real->real->real) ((real_of_num:num->real)1)
                (y:real)))
               ((real_abs:real->real)
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
               (z:real)))))
               ((real_mul:real->real->real)
                ((vector_norm:real^2->real)
                ((vector_sub:real^2->real^2->real^2) (B:real^2)
                (C:real^2)))
               ((real_mul:real->real->real)
                ((vector_norm:real^2->real)
                ((vector_sub:real^2->real^2->real^2) (C:real^2)
                (A:real^2)))
               ((vector_norm:real^2->real)
               ((vector_sub:real^2->real^2->real^2) (A:real^2)
               (B:real^2))))) =
               (real_mul:real->real->real)
               ((real_mul:real->real->real)
                ((real_abs:real->real) (x:real))
               ((real_mul:real->real->real)
                ((real_abs:real->real) (y:real))
               ((real_abs:real->real) (z:real))))
               ((real_mul:real->real->real)
                ((vector_norm:real^2->real)
                ((vector_sub:real^2->real^2->real^2) (B:real^2)
                (C:real^2)))
               ((real_mul:real->real->real)
                ((vector_norm:real^2->real)
                ((vector_sub:real^2->real^2->real^2) (C:real^2)
                (A:real^2)))
               ((vector_norm:real^2->real)
               ((vector_sub:real^2->real^2->real^2) (A:real^2)
               (B:real^2)))))) =
              (?(P:real^2).
                   (?(u:real).
                        (real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        (u:real) /\
                        (real_le:real->real->bool) (u:real)
                        ((real_of_num:num->real)1) /\
                        (P:real^2) =
                        (vector_add:real^2->real^2->real^2)
                        ((u:real) % (A:real^2))
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                         (u:real) %
                         (vector_add:real^2->real^2->real^2)
                         ((x:real) % (B:real^2))
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                          (x:real) %
                          (C:real^2)))) /\
                   (?(u:real).
                        (real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        (u:real) /\
                        (real_le:real->real->bool) (u:real)
                        ((real_of_num:num->real)1) /\
                        (P:real^2) =
                        (vector_add:real^2->real^2->real^2)
                        ((u:real) % (B:real^2))
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                         (u:real) %
                         (vector_add:real^2->real^2->real^2)
                         ((y:real) % (C:real^2))
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                          (y:real) %
                          (A:real^2)))) /\
                   (?(u:real).
                        (real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        (u:real) /\
                        (real_le:real->real->bool) (u:real)
                        ((real_of_num:num->real)1) /\
                        (P:real^2) =
                        (vector_add:real^2->real^2->real^2)
                        ((u:real) % (C:real^2))
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                         (u:real) %
                         (vector_add:real^2->real^2->real^2)
                         ((z:real) % (A:real^2))
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                          (z:real) %
                          (B:real^2))))) [118]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_ASSOC; REAL_EQ_MUL_RCANCEL; REAL_ENTIRE]),34,33,32,36,51,50,48,47,45,44,117;
              ((real_mul:real->real->real)
               ((real_mul:real->real->real)
                ((real_abs:real->real)
                ((real_sub:real->real->real) ((real_of_num:num->real)1)
                (x:real)))
               ((vector_norm:real^2->real)
               ((vector_sub:real^2->real^2->real^2) (B:real^2)
               (C:real^2))))
               ((real_mul:real->real->real)
                ((real_mul:real->real->real)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real)
                  ((real_of_num:num->real)1)
                 (y:real)))
                ((vector_norm:real^2->real)
                ((vector_sub:real^2->real^2->real^2) (C:real^2)
                (A:real^2))))
               ((real_mul:real->real->real)
                ((real_abs:real->real)
                ((real_sub:real->real->real) ((real_of_num:num->real)1)
                (z:real)))
               ((vector_norm:real^2->real)
               ((vector_sub:real^2->real^2->real^2) (A:real^2)
               (B:real^2))))) =
               (real_mul:real->real->real)
               ((real_mul:real->real->real)
                ((real_abs:real->real) (x:real))
               ((vector_norm:real^2->real)
               ((vector_sub:real^2->real^2->real^2) (B:real^2)
               (C:real^2))))
               ((real_mul:real->real->real)
                ((real_mul:real->real->real)
                 ((real_abs:real->real) (y:real))
                ((vector_norm:real^2->real)
                ((vector_sub:real^2->real^2->real^2) (C:real^2)
                (A:real^2))))
               ((real_mul:real->real->real)
                ((real_abs:real->real) (z:real))
               ((vector_norm:real^2->real)
               ((vector_sub:real^2->real^2->real^2) (A:real^2)
               (B:real^2)))))) =
              (?(P:real^2).
                   (?(u:real).
                        (real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        (u:real) /\
                        (real_le:real->real->bool) (u:real)
                        ((real_of_num:num->real)1) /\
                        (P:real^2) =
                        (vector_add:real^2->real^2->real^2)
                        ((u:real) % (A:real^2))
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                         (u:real) %
                         (vector_add:real^2->real^2->real^2)
                         ((x:real) % (B:real^2))
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                          (x:real) %
                          (C:real^2)))) /\
                   (?(u:real).
                        (real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        (u:real) /\
                        (real_le:real->real->bool) (u:real)
                        ((real_of_num:num->real)1) /\
                        (P:real^2) =
                        (vector_add:real^2->real^2->real^2)
                        ((u:real) % (B:real^2))
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                         (u:real) %
                         (vector_add:real^2->real^2->real^2)
                         ((y:real) % (C:real^2))
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                          (y:real) %
                          (A:real^2)))) /\
                   (?(u:real).
                        (real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        (u:real) /\
                        (real_le:real->real->bool) (u:real)
                        ((real_of_num:num->real)1) /\
                        (P:real^2) =
                        (vector_add:real^2->real^2->real^2)
                        ((u:real) % (C:real^2))
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                         (u:real) %
                         (vector_add:real^2->real^2->real^2)
                         ((z:real) % (A:real^2))
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                          (z:real) %
                          (B:real^2))))) [119]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [REAL_ARITH
     (parse_term
        "(a * a') * (b * b') * (c * c') =\n                          (a * b * c) * (a' * b' * c')")]),34,33,32,36,51,50,48,47,45,44,118;
              ((real_mul:real->real->real)
               ((vector_norm:real^2->real)
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
                (x:real) %
                (vector_sub:real^2->real^2->real^2) (B:real^2)
                (C:real^2)))
               ((real_mul:real->real->real)
                ((vector_norm:real^2->real)
                ((real_sub:real->real->real) ((real_of_num:num->real)1)
                 (y:real) %
                 (vector_sub:real^2->real^2->real^2) (C:real^2)
                 (A:real^2)))
               ((vector_norm:real^2->real)
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
                (z:real) %
                (vector_sub:real^2->real^2->real^2) (A:real^2)
                (B:real^2)))) =
               (real_mul:real->real->real)
               ((vector_norm:real^2->real)
               ((x:real) %
                (vector_sub:real^2->real^2->real^2) (B:real^2)
                (C:real^2)))
               ((real_mul:real->real->real)
                ((vector_norm:real^2->real)
                ((y:real) %
                 (vector_sub:real^2->real^2->real^2) (C:real^2)
                 (A:real^2)))
               ((vector_norm:real^2->real)
               ((z:real) %
                (vector_sub:real^2->real^2->real^2) (A:real^2)
                (B:real^2))))) =
              (?(P:real^2).
                   (?(u:real).
                        (real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        (u:real) /\
                        (real_le:real->real->bool) (u:real)
                        ((real_of_num:num->real)1) /\
                        (P:real^2) =
                        (vector_add:real^2->real^2->real^2)
                        ((u:real) % (A:real^2))
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                         (u:real) %
                         (vector_add:real^2->real^2->real^2)
                         ((x:real) % (B:real^2))
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                          (x:real) %
                          (C:real^2)))) /\
                   (?(u:real).
                        (real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        (u:real) /\
                        (real_le:real->real->bool) (u:real)
                        ((real_of_num:num->real)1) /\
                        (P:real^2) =
                        (vector_add:real^2->real^2->real^2)
                        ((u:real) % (B:real^2))
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                         (u:real) %
                         (vector_add:real^2->real^2->real^2)
                         ((y:real) % (C:real^2))
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                          (y:real) %
                          (A:real^2)))) /\
                   (?(u:real).
                        (real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        (u:real) /\
                        (real_le:real->real->bool) (u:real)
                        ((real_of_num:num->real)1) /\
                        (P:real^2) =
                        (vector_add:real^2->real^2->real^2)
                        ((u:real) % (C:real^2))
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                         (u:real) %
                         (vector_add:real^2->real^2->real^2)
                         ((z:real) % (A:real^2))
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                          (z:real) %
                          (B:real^2))))) [120]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NORM_MUL]),34,33,32,36,51,50,48,47,45,44,119;
              ((real_mul:real->real->real)
               ((vector_norm:real^2->real)
               ((vector_sub:real^2->real^2->real^2) (B:real^2)
               ((vector_add:real^2->real^2->real^2)
                ((x:real) % (B:real^2))
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
                (x:real) %
                (C:real^2)))))
               ((real_mul:real->real->real)
                ((vector_norm:real^2->real)
                ((vector_sub:real^2->real^2->real^2) (C:real^2)
                ((vector_add:real^2->real^2->real^2)
                 ((y:real) % (C:real^2))
                ((real_sub:real->real->real) ((real_of_num:num->real)1)
                 (y:real) %
                 (A:real^2)))))
               ((vector_norm:real^2->real)
               ((vector_sub:real^2->real^2->real^2) (A:real^2)
               ((vector_add:real^2->real^2->real^2)
                ((z:real) % (A:real^2))
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
                (z:real) %
                (B:real^2)))))) =
               (real_mul:real->real->real)
               ((vector_norm:real^2->real)
               ((vector_sub:real^2->real^2->real^2)
                ((vector_add:real^2->real^2->real^2)
                 ((x:real) % (B:real^2))
                ((real_sub:real->real->real) ((real_of_num:num->real)1)
                 (x:real) %
                 (C:real^2)))
               (C:real^2)))
               ((real_mul:real->real->real)
                ((vector_norm:real^2->real)
                ((vector_sub:real^2->real^2->real^2)
                 ((vector_add:real^2->real^2->real^2)
                  ((y:real) % (C:real^2))
                 ((real_sub:real->real->real)
                  ((real_of_num:num->real)1)
                  (y:real) %
                  (A:real^2)))
                (A:real^2)))
               ((vector_norm:real^2->real)
               ((vector_sub:real^2->real^2->real^2)
                ((vector_add:real^2->real^2->real^2)
                 ((z:real) % (A:real^2))
                ((real_sub:real->real->real) ((real_of_num:num->real)1)
                 (z:real) %
                 (B:real^2)))
               (B:real^2))))) =
              (?(P:real^2).
                   (?(u:real).
                        (real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        (u:real) /\
                        (real_le:real->real->bool) (u:real)
                        ((real_of_num:num->real)1) /\
                        (P:real^2) =
                        (vector_add:real^2->real^2->real^2)
                        ((u:real) % (A:real^2))
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                         (u:real) %
                         (vector_add:real^2->real^2->real^2)
                         ((x:real) % (B:real^2))
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                          (x:real) %
                          (C:real^2)))) /\
                   (?(u:real).
                        (real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        (u:real) /\
                        (real_le:real->real->bool) (u:real)
                        ((real_of_num:num->real)1) /\
                        (P:real^2) =
                        (vector_add:real^2->real^2->real^2)
                        ((u:real) % (B:real^2))
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                         (u:real) %
                         (vector_add:real^2->real^2->real^2)
                         ((y:real) % (C:real^2))
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                          (y:real) %
                          (A:real^2)))) /\
                   (?(u:real).
                        (real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        (u:real) /\
                        (real_le:real->real->bool) (u:real)
                        ((real_of_num:num->real)1) /\
                        (P:real^2) =
                        (vector_add:real^2->real^2->real^2)
                        ((u:real) % (C:real^2))
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                         (u:real) %
                         (vector_add:real^2->real^2->real^2)
                         ((z:real) % (A:real^2))
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                          (z:real) %
                          (B:real^2))))) [121]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [VECTOR_ARITH
     (parse_term "B - (x % B + (&1 - x) % C) = (&1 - x) % (B - C)");
  VECTOR_ARITH (parse_term "(x % B + (&1 - x) % C) - C = x % (B - C)")]),34,33,32,36,51,50,48,47,45,44,120;
              ((real_mul:real->real->real)
               ((distance:real^2#real^2->real)
               ((B:real^2),
                (vector_add:real^2->real^2->real^2)
                ((x:real) % (B:real^2))
                ((real_sub:real->real->real) ((real_of_num:num->real)1)
                 (x:real) %
                 (C:real^2))))
               ((real_mul:real->real->real)
                ((distance:real^2#real^2->real)
                ((C:real^2),
                 (vector_add:real^2->real^2->real^2)
                 ((y:real) % (C:real^2))
                 ((real_sub:real->real->real)
                  ((real_of_num:num->real)1)
                  (y:real) %
                  (A:real^2))))
               ((distance:real^2#real^2->real)
               ((A:real^2),
                (vector_add:real^2->real^2->real^2)
                ((z:real) % (A:real^2))
                ((real_sub:real->real->real) ((real_of_num:num->real)1)
                 (z:real) %
                 (B:real^2))))) =
               (real_mul:real->real->real)
               ((distance:real^2#real^2->real)
               ((vector_add:real^2->real^2->real^2)
                ((x:real) % (B:real^2))
                ((real_sub:real->real->real) ((real_of_num:num->real)1)
                 (x:real) %
                 (C:real^2)),
                (C:real^2)))
               ((real_mul:real->real->real)
                ((distance:real^2#real^2->real)
                ((vector_add:real^2->real^2->real^2)
                 ((y:real) % (C:real^2))
                 ((real_sub:real->real->real)
                  ((real_of_num:num->real)1)
                  (y:real) %
                  (A:real^2)),
                 (A:real^2)))
               ((distance:real^2#real^2->real)
               ((vector_add:real^2->real^2->real^2)
                ((z:real) % (A:real^2))
                ((real_sub:real->real->real) ((real_of_num:num->real)1)
                 (z:real) %
                 (B:real^2)),
                (B:real^2))))) =
              (?(P:real^2).
                   (?(u:real).
                        (real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        (u:real) /\
                        (real_le:real->real->bool) (u:real)
                        ((real_of_num:num->real)1) /\
                        (P:real^2) =
                        (vector_add:real^2->real^2->real^2)
                        ((u:real) % (A:real^2))
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                         (u:real) %
                         (vector_add:real^2->real^2->real^2)
                         ((x:real) % (B:real^2))
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                          (x:real) %
                          (C:real^2)))) /\
                   (?(u:real).
                        (real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        (u:real) /\
                        (real_le:real->real->bool) (u:real)
                        ((real_of_num:num->real)1) /\
                        (P:real^2) =
                        (vector_add:real^2->real^2->real^2)
                        ((u:real) % (B:real^2))
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                         (u:real) %
                         (vector_add:real^2->real^2->real^2)
                         ((y:real) % (C:real^2))
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                          (y:real) %
                          (A:real^2)))) /\
                   (?(u:real).
                        (real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        (u:real) /\
                        (real_le:real->real->bool) (u:real)
                        ((real_of_num:num->real)1) /\
                        (P:real^2) =
                        (vector_add:real^2->real^2->real^2)
                        ((u:real) % (C:real^2))
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                         (u:real) %
                         (vector_add:real^2->real^2->real^2)
                         ((z:real) % (A:real^2))
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                          (z:real) %
                          (B:real^2))))) [122]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [dist]),34,33,32,36,51,50,48,47,45,44,121;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM SUBST_ALL_TAC)),34,33,32,36,51,50,49,48,47,46,45,44,43,122;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM (CONJUNCTS_THEN STRIP_ASSUME_TAC))),34,33,32,36,38,41,40,42;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 (X_CHOOSE_TAC (parse_term "y:real"))
     (X_CHOOSE_TAC (parse_term "z:real")))),34,33,32,36,38,39;
        (?(u:real).
             (real_le:real->real->bool) ((real_of_num:num->real)0)
             (u:real) /\
             (real_le:real->real->bool) (u:real)
             ((real_of_num:num->real)1) /\
             (X:real^2) =
             (vector_add:real^2->real^2->real^2)
             ((u:real) % (B:real^2))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u:real) %
              (C:real^2))) /\
        (?(u:real).
             (real_le:real->real->bool) ((real_of_num:num->real)0)
             (u:real) /\
             (real_le:real->real->bool) (u:real)
             ((real_of_num:num->real)1) /\
             (Y:real^2) =
             (vector_add:real^2->real^2->real^2)
             ((u:real) % (C:real^2))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u:real) %
              (A:real^2))) /\
        (?(u:real).
             (real_le:real->real->bool) ((real_of_num:num->real)0)
             (u:real) /\
             (real_le:real->real->bool) (u:real)
             ((real_of_num:num->real)1) /\
             (Z:real^2) =
             (vector_add:real^2->real^2->real^2)
             ((u:real) % (A:real^2))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u:real) %
              (B:real^2)))
        ==> ((real_mul:real->real->real)
             ((distance:real^2#real^2->real) ((B:real^2),(X:real^2)))
             ((real_mul:real->real->real)
              ((distance:real^2#real^2->real) ((C:real^2),(Y:real^2)))
             ((distance:real^2#real^2->real) ((A:real^2),(Z:real^2)))) =
             (real_mul:real->real->real)
             ((distance:real^2#real^2->real) ((X:real^2),(C:real^2)))
             ((real_mul:real->real->real)
              ((distance:real^2#real^2->real) ((Y:real^2),(A:real^2)))
             ((distance:real^2#real^2->real) ((Z:real^2),(B:real^2))))) =
            (?(P:real^2).
                 (?(u:real).
                      (real_le:real->real->bool)
                      ((real_of_num:num->real)0)
                      (u:real) /\
                      (real_le:real->real->bool) (u:real)
                      ((real_of_num:num->real)1) /\
                      (P:real^2) =
                      (vector_add:real^2->real^2->real^2)
                      ((u:real) % (A:real^2))
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)1)
                       (u:real) %
                       (X:real^2))) /\
                 (?(u:real).
                      (real_le:real->real->bool)
                      ((real_of_num:num->real)0)
                      (u:real) /\
                      (real_le:real->real->bool) (u:real)
                      ((real_of_num:num->real)1) /\
                      (P:real^2) =
                      (vector_add:real^2->real^2->real^2)
                      ((u:real) % (B:real^2))
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)1)
                       (u:real) %
                       (Y:real^2))) /\
                 (?(u:real).
                      (real_le:real->real->bool)
                      ((real_of_num:num->real)0)
                      (u:real) /\
                      (real_le:real->real->bool) (u:real)
                      ((real_of_num:num->real)1) /\
                      (P:real^2) =
                      (vector_add:real^2->real^2->real^2)
                      ((u:real) % (C:real^2))
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)1)
                       (u:real) %
                       (Z:real^2)))) [123]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 (X_CHOOSE_TAC (parse_term "x:real")) MP_TAC)),34,33,32,36,37;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [BETWEEN_THM]),34,33,32,36,123;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),34,33,32,35;
  qed by MIZ3_HOL_BRANCHES [] 8 (MAP_EVERY ASM_CASES_TAC
  [parse_term "A:real^2 = B";
  parse_term "A:real^2 = C";
  parse_term "B:real^2 = C"]),3,7,11,15,19,23,27,31;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Just for geometric intuition, verify metrical version of "between".       *)
(* This isn't actually needed in the proof. Moreover, this is now actually   *)
(* the definition of "between" so this is all a relic.                       *)
(* ------------------------------------------------------------------------- *)

let BETWEEN_SYM = Miz3_inline.prove
 (`!u v w. between v (u,w) <=> between v (w,u)`,
  ("@binding:100/ceva.ml:176:4:BETWEEN_SYM:0", {miz|!(u:real^?907470) (v:real^?907470) (w:real^?907470).
    (between:real^?907470->real^?907470#real^?907470->bool)
    (v:real^?907470)
    ((u:real^?907470),(w:real^?907470)) =
    (between:real^?907470->real^?907470#real^?907470->bool)
    (v:real^?907470)
    ((w:real^?907470),(u:real^?907470)) [1]
proof
  !(v:real^?907470) (w:real^?907470) (u:real^?907470).
      (between:real^?907470->real^?907470#real^?907470->bool)
      (v:real^?907470)
      ((u:real^?907470),(w:real^?907470)) =
      (between:real^?907470->real^?907470#real^?907470->bool)
      (v:real^?907470)
      ((w:real^?907470),(u:real^?907470)) [2]
  proof
    let v w u be real^?907470;
    !(u':real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (u':real) /\
    (real_le:real->real->bool) (u':real) ((real_of_num:num->real)1) /\
    (v:real^?907470) =
    (vector_add:real^?907470->real^?907470->real^?907470)
    ((u':real) % (u:real^?907470))
    ((real_sub:real->real->real) ((real_of_num:num->real)1) (u':real) %
    (w:real^?907470))
    ==> (?(u':real).
       (real_le:real->real->bool) ((real_of_num:num->real)0) (u':real) /\
       (real_le:real->real->bool) (u':real) ((real_of_num:num->real)1) /\
       (v:real^?907470) =
       (vector_add:real^?907470->real^?907470->real^?907470)
       ((u':real) % (w:real^?907470))
       ((real_sub:real->real->real) ((real_of_num:num->real)1)
        (u':real) %
        (u:real^?907470))) [3]
    proof
      let u be real;
      assume (real_le:real->real->bool) ((real_of_num:num->real)0)
             (u:real) /\
             (real_le:real->real->bool) (u:real)
             ((real_of_num:num->real)1) /\
             (v:real^?907470) =
             (vector_add:real^?907470->real^?907470->real^?907470)
             ((u:real) % (u:real^?907470))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u:real) %
              (w:real^?907470)) [4];
      (real_le:real->real->bool) ((real_of_num:num->real)0) (u:real) /\
      (real_le:real->real->bool) (u:real) ((real_of_num:num->real)1) /\
      (v:real^?907470) =
      (vector_add:real^?907470->real^?907470->real^?907470)
      ((u:real) % (u:real^?907470))
      ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real) %
       (w:real^?907470))
      ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_sub:real->real->real) ((real_of_num:num->real)1)
          (u:real)) [5] from REAL_ARITH_TAC;
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real)) [6]
        by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),4,5;
      (real_le:real->real->bool) ((real_of_num:num->real)0) (u:real) /\
      (real_le:real->real->bool) (u:real) ((real_of_num:num->real)1) /\
      (v:real^?907470) =
      (vector_add:real^?907470->real^?907470->real^?907470)
      ((u:real) % (u:real^?907470))
      ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real) %
       (w:real^?907470))
      ==> (real_le:real->real->bool)
          ((real_sub:real->real->real) ((real_of_num:num->real)1)
          (u:real))
          ((real_of_num:num->real)1) [7] from REAL_ARITH_TAC;
      (real_le:real->real->bool)
      ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real))
      ((real_of_num:num->real)1) [8]
        by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),4,7;
      (vector_add:real^?907470->real^?907470->real^?907470)
      ((u:real) % (u:real^?907470))
      ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real) %
       (w:real^?907470)) =
      (vector_add:real^?907470->real^?907470->real^?907470)
      ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real) %
       (w:real^?907470))
      ((real_sub:real->real->real) ((real_of_num:num->real)1)
       ((real_sub:real->real->real) ((real_of_num:num->real)1)
       (u:real)) %
       (u:real^?907470)) [9]
        by MIZ3_HOL_CONTEXT [""] (TRY VECTOR_ARITH_TAC),4;
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real)) /\
      (real_le:real->real->bool)
      ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real))
      ((real_of_num:num->real)1) /\
      (vector_add:real^?907470->real^?907470->real^?907470)
      ((u:real) % (u:real^?907470))
      ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real) %
       (w:real^?907470)) =
      (vector_add:real^?907470->real^?907470->real^?907470)
      ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real) %
       (w:real^?907470))
      ((real_sub:real->real->real) ((real_of_num:num->real)1)
       ((real_sub:real->real->real) ((real_of_num:num->real)1)
       (u:real)) %
       (u:real^?907470)) [10]
        by MIZ3_HOL_BRANCHES [""] 3 (REPEAT CONJ_TAC),4,6,8,9;
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real)) /\
      (real_le:real->real->bool)
      ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real))
      ((real_of_num:num->real)1) /\
      (v:real^?907470) =
      (vector_add:real^?907470->real^?907470->real^?907470)
      ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real) %
       (w:real^?907470))
      ((real_sub:real->real->real) ((real_of_num:num->real)1)
       ((real_sub:real->real->real) ((real_of_num:num->real)1)
       (u:real)) %
       (u:real^?907470)) [11]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),4,10;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "&1 - u")),4,11;
    (?(u':real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (u':real) /\
    (real_le:real->real->bool) (u':real) ((real_of_num:num->real)1) /\
    (v:real^?907470) =
    (vector_add:real^?907470->real^?907470->real^?907470)
    ((u':real) % (u:real^?907470))
    ((real_sub:real->real->real) ((real_of_num:num->real)1) (u':real) %
    (w:real^?907470)))
    ==> (?(u':real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (u':real) /\
    (real_le:real->real->bool) (u':real) ((real_of_num:num->real)1) /\
    (v:real^?907470) =
    (vector_add:real^?907470->real^?907470->real^?907470)
    ((u':real) % (w:real^?907470))
    ((real_sub:real->real->real) ((real_of_num:num->real)1) (u':real) %
    (u:real^?907470))) [12]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "u:real"))),3;
    !(u':real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (u':real) /\
    (real_le:real->real->bool) (u':real) ((real_of_num:num->real)1) /\
    (v:real^?907470) =
    (vector_add:real^?907470->real^?907470->real^?907470)
    ((u':real) % (w:real^?907470))
    ((real_sub:real->real->real) ((real_of_num:num->real)1) (u':real) %
    (u:real^?907470))
    ==> (?(u':real).
       (real_le:real->real->bool) ((real_of_num:num->real)0) (u':real) /\
       (real_le:real->real->bool) (u':real) ((real_of_num:num->real)1) /\
       (v:real^?907470) =
       (vector_add:real^?907470->real^?907470->real^?907470)
       ((u':real) % (u:real^?907470))
       ((real_sub:real->real->real) ((real_of_num:num->real)1)
        (u':real) %
        (w:real^?907470))) [13]
    proof
      let u be real;
      assume (real_le:real->real->bool) ((real_of_num:num->real)0)
             (u:real) /\
             (real_le:real->real->bool) (u:real)
             ((real_of_num:num->real)1) /\
             (v:real^?907470) =
             (vector_add:real^?907470->real^?907470->real^?907470)
             ((u:real) % (w:real^?907470))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (u:real) %
              (u:real^?907470)) [14];
      (real_le:real->real->bool) ((real_of_num:num->real)0) (u:real) /\
      (real_le:real->real->bool) (u:real) ((real_of_num:num->real)1) /\
      (v:real^?907470) =
      (vector_add:real^?907470->real^?907470->real^?907470)
      ((u:real) % (w:real^?907470))
      ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real) %
       (u:real^?907470))
      ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_sub:real->real->real) ((real_of_num:num->real)1)
          (u:real)) [15] from REAL_ARITH_TAC;
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real)) [16]
        by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),14,15;
      (real_le:real->real->bool) ((real_of_num:num->real)0) (u:real) /\
      (real_le:real->real->bool) (u:real) ((real_of_num:num->real)1) /\
      (v:real^?907470) =
      (vector_add:real^?907470->real^?907470->real^?907470)
      ((u:real) % (w:real^?907470))
      ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real) %
       (u:real^?907470))
      ==> (real_le:real->real->bool)
          ((real_sub:real->real->real) ((real_of_num:num->real)1)
          (u:real))
          ((real_of_num:num->real)1) [17] from REAL_ARITH_TAC;
      (real_le:real->real->bool)
      ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real))
      ((real_of_num:num->real)1) [18]
        by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),14,17;
      (vector_add:real^?907470->real^?907470->real^?907470)
      ((u:real) % (w:real^?907470))
      ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real) %
       (u:real^?907470)) =
      (vector_add:real^?907470->real^?907470->real^?907470)
      ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real) %
       (u:real^?907470))
      ((real_sub:real->real->real) ((real_of_num:num->real)1)
       ((real_sub:real->real->real) ((real_of_num:num->real)1)
       (u:real)) %
       (w:real^?907470)) [19]
        by MIZ3_HOL_CONTEXT [""] (TRY VECTOR_ARITH_TAC),14;
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real)) /\
      (real_le:real->real->bool)
      ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real))
      ((real_of_num:num->real)1) /\
      (vector_add:real^?907470->real^?907470->real^?907470)
      ((u:real) % (w:real^?907470))
      ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real) %
       (u:real^?907470)) =
      (vector_add:real^?907470->real^?907470->real^?907470)
      ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real) %
       (u:real^?907470))
      ((real_sub:real->real->real) ((real_of_num:num->real)1)
       ((real_sub:real->real->real) ((real_of_num:num->real)1)
       (u:real)) %
       (w:real^?907470)) [20]
        by MIZ3_HOL_BRANCHES [""] 3 (REPEAT CONJ_TAC),14,16,18,19;
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real)) /\
      (real_le:real->real->bool)
      ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real))
      ((real_of_num:num->real)1) /\
      (v:real^?907470) =
      (vector_add:real^?907470->real^?907470->real^?907470)
      ((real_sub:real->real->real) ((real_of_num:num->real)1) (u:real) %
       (u:real^?907470))
      ((real_sub:real->real->real) ((real_of_num:num->real)1)
       ((real_sub:real->real->real) ((real_of_num:num->real)1)
       (u:real)) %
       (w:real^?907470)) [21]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),14,20;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "&1 - u")),14,21;
    (?(u':real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (u':real) /\
    (real_le:real->real->bool) (u':real) ((real_of_num:num->real)1) /\
    (v:real^?907470) =
    (vector_add:real^?907470->real^?907470->real^?907470)
    ((u':real) % (w:real^?907470))
    ((real_sub:real->real->real) ((real_of_num:num->real)1) (u':real) %
    (u:real^?907470)))
    ==> (?(u':real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (u':real) /\
    (real_le:real->real->bool) (u':real) ((real_of_num:num->real)1) /\
    (v:real^?907470) =
    (vector_add:real^?907470->real^?907470->real^?907470)
    ((u':real) % (u:real^?907470))
    ((real_sub:real->real->real) ((real_of_num:num->real)1) (u':real) %
    (w:real^?907470))) [22]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "u:real"))),13;
    (?(u':real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (u':real) /\
    (real_le:real->real->bool) (u':real) ((real_of_num:num->real)1) /\
    (v:real^?907470) =
    (vector_add:real^?907470->real^?907470->real^?907470)
    ((u':real) % (u:real^?907470))
    ((real_sub:real->real->real) ((real_of_num:num->real)1) (u':real) %
    (w:real^?907470))) =
    (?(u':real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (u':real) /\
    (real_le:real->real->bool) (u':real) ((real_of_num:num->real)1) /\
    (v:real^?907470) =
    (vector_add:real^?907470->real^?907470->real^?907470)
    ((u':real) % (w:real^?907470))
    ((real_sub:real->real->real) ((real_of_num:num->real)1) (u':real) %
    (u:real^?907470))) [23] by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),12,22;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [BETWEEN_THM]),23;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let BETWEEN_METRICAL = Miz3_inline.prove
 (`!u v w:real^N. between v (u,w) <=> dist(u,v) + dist(v,w) = dist(u,w)`,
  ("@binding:100/ceva.ml:183:4:BETWEEN_METRICAL:0", {miz|!(u:real^N) v w. (between v (u,w) <=> dist (u,v) + dist (v,w) = dist (u,w))
proof
  let u v w be real^N;
  norm (u - v) % (v - w) = norm (v - w) % (u - v)
  ==> (exists u'. &0 <= u' /\ u' <= &1 /\ v = u + u' % (w - u)) [forward]
  proof
    assume norm (u - v) % (v - w) = norm (v - w) % (u - v) [hyp];
    cases;
    suppose &0 < norm (u - v) + norm (v - w) [case_hyp];
      take norm (u - v) / (norm (u - v) + norm (v - w));
      exists a.
          ~(a = &0) /\
          a % v =
          a % (u + norm (u - v) / (norm (u - v) + norm (v - w)) % (w - u)) [sufficient9]
      proof
        take norm (u - v) + norm (v - w);
        norm (v - w) % (u - v) = norm (u - v) % (v - w)
        ==> (norm (u - v) + norm (v - w)) % v =
            (norm (u - v) + norm (v - w)) % u + norm (u - v) % (w - u) [sufficient13] by VECTOR_ARITH_TAC, case_hyp;
        (norm (u - v) + norm (v - w)) % v =
        (norm (u - v) + norm (v - w)) % u + norm (u - v) % (w - u) [sufficient12] by FIRST_X_ASSUM ((o) MP_TAC SYM), hyp, case_hyp, sufficient13;
        (norm (u - v) + norm (v - w)) % v =
        (norm (u - v) + norm (v - w)) % u +
        ((norm (u - v) + norm (v - w)) *
         norm (u - v) / (norm (u - v) + norm (v - w))) %
        (w - u) [sufficient11] by ASM_SIMP_TAC [REAL_LT_IMP_NZ; REAL_DIV_LMUL], hyp, case_hyp, sufficient12;
        (norm (u - v) + norm (v - w)) % v =
        (norm (u - v) + norm (v - w)) %
        (u + norm (u - v) / (norm (u - v) + norm (v - w)) % (w - u)) [sufficient10] by REWRITE_TAC
          [VECTOR_ARITH `x % (y + z % v) = x % y + (x * z) % v`], sufficient11;
      qed by ASM_SIMP_TAC [REAL_LT_IMP_NZ], hyp, case_hyp, sufficient10;
      v = u + norm (u - v) / (norm (u - v) + norm (v - w)) % (w - u) [sufficient8] by MATCH_MP_TAC VECTOR_MUL_LCANCEL_IMP, sufficient9;
    qed by ASM_SIMP_TAC
      [REAL_LE_RDIV_EQ;
      REAL_LE_LDIV_EQ;
      REAL_MUL_LZERO;
      REAL_MUL_LID;
      REAL_LE_ADDR;
      NORM_POS_LE], hyp, case_hyp, sufficient8;
    suppose ~(&0 < norm (u - v) + norm (v - w)) [case_hyp2];
      &0 <= norm (u - v) /\ &0 <= norm (v - w)
      ==> norm (u - v) = &0 /\ norm (v - w) = &0 [fact] by MATCH_MP
        (REAL_ARITH
           `~(&0 < x + y) ==> &0 <= x /\ &0 <= y ==> x = &0 /\ y = &0`), case_hyp2;
      u = v /\ v = w
      ==> (exists u'. &0 <= u' /\ u' <= &1 /\ v = u + u' % (w - u)) [sufficient15]
      proof
        assume u = v /\ v = w [hyp2];
        take &0;
      qed by (ASM_REWRITE_TAC [REAL_POS] THEN VECTOR_ARITH_TAC), hyp, hyp2;
      (&0 <= norm (u - v) /\ &0 <= norm (v - w)
       ==> norm (u - v) = &0 /\ norm (v - w) = &0)
      ==> (exists u'. &0 <= u' /\ u' <= &1 /\ v = u + u' % (w - u)) [sufficient14] by REWRITE_TAC [NORM_POS_LE; NORM_EQ_0; VECTOR_SUB_EQ], sufficient15;
    qed by MATCH_MP_TAC, sufficient14, fact;
  end;
  (exists u'. &0 <= u' /\ u' <= &1 /\ v = u + u' % (w - u))
  ==> norm (u - v) % (v - w) = norm (v - w) % (u - v) [backward]
  proof
    now [sufficient16]
      let u' be real;
      assume &0 <= u' [hyp3];
      assume u' <= &1 [hyp4];
      assume v = u + u' % (w - u) [hyp5];
      thus norm (u - v) % (v - w) = norm (v - w) % (u - v)
      proof
        ((u' * norm (w - u)) * (&1 - u')) % (u - w) =
        (((&1 - u') * norm (u - w)) * u') % (u - w) [sufficient21] by REWRITE_TAC [NORM_SUB; REAL_MUL_AC];
        ((abs u' * norm (w - u)) * (&1 - u')) % (u - w) =
        ((abs (&1 - u') * norm (u - w)) * u') % (u - w) [sufficient20] by ASM_SIMP_TAC
          [REAL_ARITH `c <= &1 ==> abs(&1 - c) = &1 - c`;
          REAL_ARITH `&0 <= c ==> abs c = c`], hyp3, hyp4, hyp5, sufficient21;
        norm (u' % (w - u)) % (&1 - u') % (u - w) =
        (norm ((&1 - u') % (u - w)) * u') % (u - w) [sufficient19] by REWRITE_TAC [VECTOR_MUL_ASSOC; NORM_MUL], sufficient20;
        norm (u' % (w - u)) % (&1 - u') % (u - w) =
        norm ((&1 - u') % (u - w)) % --(u' % (w - u)) [sufficient18] by REWRITE_TAC
          [VECTOR_ARITH `a % --(c % (x - y)) = (a * c) % (y - x)`], sufficient19;
        norm (u - (u + u' % (w - u))) % ((u + u' % (w - u)) - w) =
        norm ((u + u' % (w - u)) - w) % (u - (u + u' % (w - u))) [sufficient17] by REWRITE_TAC
          [VECTOR_ARITH `u - (u + x):real^N = --x`;
          NORM_NEG;
          VECTOR_ARITH `(u + c % (w - u)) - w = (&1 - c) % (u - w)`], sufficient18;
      qed by ASM_REWRITE_TAC [], hyp3, hyp4, hyp5, sufficient17;
    end;
  qed by STRIP_TAC, sufficient16;
  norm (u - v) % (v - w) = norm (v - w) % (u - v) <=>
  (exists u'. &0 <= u' /\ u' <= &1 /\ v = u + u' % (w - u)) [sufficient7] by EQ_TAC, forward, backward;
  norm (u - v + v - w) = norm (u - v) + norm (v - w) <=>
  (exists u'. &0 <= u' /\ u' <= &1 /\ v = u + u' % (w - u)) [sufficient6] by REWRITE_TAC [NORM_TRIANGLE_EQ], sufficient7;
  norm (u - v) + norm (v - w) = norm (u - v + v - w) <=>
  (exists u'. &0 <= u' /\ u' <= &1 /\ v = u + u' % (w - u)) [sufficient5] by CONV_TAC (LAND_CONV SYM_CONV), sufficient6;
  norm (u - v) + norm (v - w) = norm (u - w) <=>
  (exists u'. &0 <= u' /\ u' <= &1 /\ v = u + u' % (w - u)) [sufficient4] by SUBST1_TAC (VECTOR_ARITH `u - w:real^N = (u - v) + (v - w)`), sufficient5;
  norm (u - v) + norm (v - w) = norm (u - w) <=>
  (exists u'. &0 <= u' /\ u' <= &1 /\ v = u' % w + (&1 - u') % u) [sufficient3] by REWRITE_TAC
    [VECTOR_ARITH `x % u + (&1 - x) % v = v + x % (u - v)`], sufficient4;
  dist (u,v) + dist (v,w) = dist (u,w) <=> between v (w,u) [sufficient2] by REWRITE_TAC [BETWEEN_THM; dist], sufficient3;
  dist (u,v) + dist (v,w) = dist (u,w) <=> between v (u,w) [sufficient] by ONCE_REWRITE_TAC [BETWEEN_SYM], sufficient2;
qed by CONV_TAC SYM_CONV, sufficient;
|miz}));;
